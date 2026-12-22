#!/bin/bash
# Boss #7644/#7670: route setup split (AE_ROUTES_SPLIT, print-only), e2fsck k=4 and barcode, flag off; the run is
# stopped (own PID) once route setup has printed its total.
H=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207/dep-order/det/memokey-ps
P=/Users/xavier/Projects/agentic-progressive-analysis/relational-ai/parallel-dep-20261207
B=/Users/xavier/External/Data/relational-ai/bench-select-bc/mnt/scratch/PAG/yjw/projects/parallel-dep-20261207
FLAGS=(-ae-sparsity=sparse -stat=false -extapi=$P/mem-20261219/inputs/extapi.bc -ae-reach-error-queries -overflow=true -null-deref=true -ae-libc-values -ae-hosted-argv -ae-getopt-bounds -ae-strlen-bound -ae-summary-cache=false -ae-loop-address-growth=2 -ae-sparse-routes -ae-component-memo-skip-shared-calls=false -ae-component-memo-skip-internal-calls=false -ae-component-memo-call-rule=false -field-limit=0 -widen-delay=1 -ae-string-model=coarse -ae-context-post=false -ae-recursive-top=on -ae-dep-order -ae-walk-markers=false)
mkdir -p $H/routes
one() { # one <tag> <bc> [extra]
  local tag=$1 bc=$2; shift 2
  env AE_ACT_EMPTY=1 AE_ENTRY_CALLER=1 AE_OVL=1 AE_OVL_STRICT=1 AE_MEMO_RET_PHASE=0 AE_D074=0 AE_MEMO_INPUT_KEY=1 AE_ROUTES_SPLIT=1 \
    $P/bin/ae-memokey-ps7 "${FLAGS[@]}" "$@" -ae-query-ledger=$H/routes/$tag.tsv $bc > $H/routes/$tag.out 2> $H/routes/$tag.err &
  local pid=$!
  for i in $(seq 1 180); do grep -q 'AE_ROUTES_SPLIT total_s' $H/routes/$tag.err 2>/dev/null && break; kill -0 $pid 2>/dev/null || break; sleep 1; done
  kill $pid 2>/dev/null; wait $pid 2>/dev/null
  echo "$tag load=$(sysctl -n vm.loadavg)"; grep AE_ROUTES_SPLIT $H/routes/$tag.err
}
one e2fsck.off $B/pikos/rootfs/pikos_popl2020/benchmarks/OSS/e2fsprogs-1.45.0/e2fsck.bc -ae-context-depth=4
one barcode.off $P/ceiling-20261214/inputs/barcode-0.96.bc
