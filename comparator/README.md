# Comparator gate

This directory packages the main theorem and the lower bound for
[leanprover/comparator](https://github.com/leanprover/comparator), which checks that a Lean proof
proves exactly the statement a reader sees.

There is one group, [`Headline/`](Headline/):

| File | Purpose |
|---|---|
| `Challenge.lean` | imports Mathlib only; restates every definition used and states the two theorems with `sorry` proofs |
| `Solution.lean` | imports the project; same definitions and same statements, proved from the project theorems |
| `config.json` | the comparator configuration |
| `axiom-audit.lean` | one `#print axioms` line for each listed theorem |
| `formalization.yaml` | metadata about the formalization |

| Name in the gate | Project theorem | External hypotheses |
|---|---|---|
| `Headline.main` | `Erdos535.main` | `BellChueluechaWarnke` |
| `Headline.lower_half` | `Erdos535.lower_half` | none |

To know what is claimed, read `Challenge.lean`; nothing else in the repository has to be trusted for
that. Both files use the namespace `Headline` because the comparator looks up each theorem under the
same full name in both modules.

`BellChueluechaWarnke` is Theorem 1 of T. Bell, S. Chueluecha and L. Warnke, *Note on sunflowers*
([arXiv:2009.09327v2](https://arxiv.org/abs/2009.09327v2)). It is a published theorem that is not in
Mathlib and is not proved here. It is an explicit hypothesis of `Headline.main`, so that theorem is
conditional on it. The comparator and `#print axioms` report axioms, not hypotheses: to see the
hypothesis, read the statement in `Challenge.lean`.

## Quick check

This builds both modules and checks the axioms. It does not need the comparator.

```bash
lake exe cache get
comparator/check-conformance.sh
```

It does not check that the two statements agree; the comparator does.

## Full check

The comparator exports both modules with `lean4export`, checks that the statements agree and that
only the permitted axioms are used, and replays the proof in the Lean kernel and in
[nanoda](https://github.com/ammkrn/nanoda_lib). A successful run ends with
`Your solution is okay!`.

As of December 2026 the comparator has no tag for Lean v4.37. Use commit
`865edc14486c3388e9225daa971da8e157488c3e` with its toolchain set to v4.37.0, and a one-line patch.
From the root of this repository:

```bash
TOOLS="$(mktemp -d)"

git clone https://github.com/leanprover/comparator "$TOOLS/cmp"
( cd "$TOOLS/cmp"
  git checkout 865edc14486c3388e9225daa971da8e157488c3e
  echo 'leanprover/lean4:v4.37.0' > lean-toolchain
  # The first build fetches lean4export and stops at the line patched next; this is expected.
  lake build || true
  # Patch lean4export (see below), then build again.
  perl -pi -e 's/\QJson.Parser.anyCore.run line\E/Json.parse line/' \
    .lake/packages/lean4export/Export/Parse.lean
  grep -F 'Json.parse line' .lake/packages/lean4export/Export/Parse.lean
  lake build && lake build lean4export )

git clone https://github.com/ammkrn/nanoda_lib "$TOOLS/nanoda"
( cd "$TOOLS/nanoda"
  git checkout 7aa17cf6d5aca6a298db935f5a317076db2d1e25
  cargo build --release )

lake build Erdos535 Headline
COMPARATOR_LANDRUN="$TOOLS/cmp/scripts/fake-landrun.sh" \
COMPARATOR_LEAN4EXPORT="$TOOLS/cmp/.lake/packages/lean4export/.lake/build/bin/lean4export" \
COMPARATOR_NANODA="$TOOLS/nanoda/target/release/nanoda_bin" \
  lake env "$TOOLS/cmp/.lake/build/bin/comparator" comparator/Headline/config.json
```

`lake update` is not needed in the comparator checkout.

**The patch.** In `.lake/packages/lean4export/Export/Parse.lean`, the function `parseJsonObj` parses
each line of the export with `Json.Parser.anyCore.run line`. We replace this with
`Json.parse line`. The patch concerns only how the comparator reads its own export file; it changes
neither the statements nor the kernels.

**Sandbox.** `fake-landrun.sh` is the comparator's stand-in for systems without
[landrun](https://github.com/Zouuup/landrun), such as macOS; it does not sandbox anything. On Linux,
use the real `landrun`, as the CI workflow does.
