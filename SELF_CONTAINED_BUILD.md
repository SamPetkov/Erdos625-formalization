# Self-contained Lean build

`Erdos625SelfContained.lean` is generated deterministically from the complete
local import closure of `Erdos625.lean`. It contains no local import commands;
the only remaining imports are external Mathlib modules supplied by the pinned
toolchain. Thus the artifact is standalone with respect to this project, not
with respect to Lean or Mathlib.

```text
lake exe cache get
python scripts/generate_self_contained.py --check
lake env lean -DwarningAsError=true Erdos625SelfContained.lean
```

Generated source metrics:

- local source modules: 480;
- external Mathlib imports: 86;
- lines: 89,533;
- normalized-LF SHA-256: `2799b741f7453eb8b11acea2bfcd4106c0177a5228f244de02b3be7d28c10d8e`.

The top-level theorem is
`Erdos625.erdos625 : Erdos625.Erdos625Statement`. Its printed axiom closure
contains only `propext`, `Classical.choice`, and `Quot.sound`.
Relative to source commit
`824e4b609466d2e26b216a76ecf103184dac2663`, the current proof differs only
by factoring the elementary certificate `(1 : ℝ) / 2 ∈ Set.Icc 0 1` into a
named theorem so that Comparator can audit the `unitInterval` definition
without depending on tactic-generated proof-term identity.
