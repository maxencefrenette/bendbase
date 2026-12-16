#!/usr/bin/env bash
set -euo pipefail

runs=${BEND_RUNS:-1}
threads=${BEND_THREADS:-11}
pgo=${BEND_PGO:-1}
if ! [[ $runs =~ ^[1-9][0-9]*$ && $threads =~ ^[1-9][0-9]{0,2}$ && $threads -le 128 && $pgo =~ ^[01]$ ]]; then
  echo 'Expected positive BEND_RUNS, BEND_THREADS from 1 to 128 and BEND_PGO of 0 or 1' >&2
  exit 2
fi

# Reuse only the compiled generator. Its identity includes the sources,
# compiler versions and profile mode. Every invocation builds tables anew.
case ${1:-} in
  three_man|four_man) ;;
  *) echo 'Expected three_man or four_man' >&2; exit 2 ;;
esac
key=$(
  {
    uname -sm
    bend version
    clang --version
    echo "$pgo"
    shasum -a 256 mise.toml benchmarks/run.sh benchmarks/*.bend laws/*.bend src/*.bend
  } | shasum -a 256
)
binary="$PWD/build/benchmarks/$1-${key%% *}"

build() (
  mkdir -p build/benchmarks
  work=$(mktemp -d "$PWD/build/benchmarks/.build.XXXXXXXX")
  trap 'rm -rf "$work"' EXIT
  bend "benchmarks/$1.bend" -o "$work/generate.c"
  cd "$work"

  # Use the same compiler for both builds of the unmodified Bend output.
  case $(uname -m) in
    arm64|aarch64) cpu=-mcpu=native ;;
    *) cpu=-march=native ;;
  esac

  compile() {
    clang -std=c11 -O3 "$cpu" "$@" generate.c -lpthread -lm -o generate
  }

  if [[ $pgo == 1 ]]; then
    # One worker keeps the profile counters deterministic. Only compiler
    # statistics survive the training process. Each timed run starts empty.
    profdata="$(clang -print-resource-dir)/../../../bin/llvm-profdata"
    if [[ ! -x $profdata ]]; then
      profdata=llvm-profdata
    fi
    compile -mllvm -inline-threshold=11000 -fprofile-generate
    echo 'Training Clang with one untimed generation (BEND_PGO=0 skips training)' >&2
    LLVM_PROFILE_FILE=generate.profraw ./generate +RTS --threads 1 -RTS >/dev/null
    "$profdata" merge generate.profraw -o generate.profdata
    # Inline the frequent move loops and keep rare fallback paths out of them.
    compile -fprofile-use=generate.profdata -mllvm -inline-threshold=8900 \
      -mllvm -inline-cold-callsite-threshold=0 -mllvm -inlinecold-threshold=0 \
      -mllvm -enable-ext-tsp-block-placement=true
  else
    compile -mllvm -inline-threshold=11000
  fi
  mv generate "$binary"
)

if [[ ! -x "$binary" ]]; then
  echo "Building $1 generator" >&2
  build "$1"
fi

case $(uname -s) in
  Darwin) measure=(/usr/bin/time -l) ;;
  *) measure=(/usr/bin/time -v) ;;
esac

for ((i=0; i<runs; i++)); do
  echo "Generating from scratch with $threads threads (run $((i+1)) of $runs)" >&2
  "${measure[@]}" "$binary" +RTS --threads "$threads" -RTS
done
