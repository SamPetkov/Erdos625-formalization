# Lean 4 formalization of Erdős Problem 625

[Hexagon 2611.00562v1](https://hexagonmath.org/2611.00562v1) · [Single-column PDF](reading-edition/main.pdf) · [LaTeX source](reading-edition/main.tex)

This repository contains a complete Lean 4 formalization of the explicit
uniform quantitative consequence below. That consequence resolves Erdős
Problem 625. The companion manuscript additionally proves the phase-resolved
refinement involving `A_4(delta_n)`; that refinement is not claimed as part of
the current Lean theorem.

The exact top-level result is

```lean
theorem Erdos625.erdos625 : Erdos625.Erdos625Statement
```

where `Erdos625Statement` says that, for `G(n,1/2)`, the probability of

```text
chromaticNumber - cochromaticNumber
  >= ((log 2)^2 / 4 * log (200 / 153)) * n / (log n)^3
```

tends to one along the full sequence of natural numbers.

The manuscript and its exact release provenance are preserved in the source
repository at
[`SamPetkov/Erdos`](https://github.com/SamPetkov/Erdos/tree/d02c8b6c541f916170fc9d0cd2fef7d727074629/625).
This clean repository contains the substantive Lean development and its
Palomar statement adapter. `Challenge.lean` is the small Mathlib-only statement
surface; `Solution.lean` imports the complete proof; `comparator.json` selects
the theorem checked by Comparator and NanoDa.

<!-- mathematical-illustration -->
## How many colors can you save by letting friends sit together?

Draw a graph with one vertex per person and an edge between each pair of friends. An ordinary coloring seats only mutual strangers at the same table. A *cocoloring* also allows a table of mutual friends. In the example, A through D all know each other, forcing four tables under the first rule. Under the second, they share one table and the four mutual strangers E through H take another.

Erdős and Gimbel asked whether the saving grows without bound when each friendship is decided by an independent fair coin. The Lean proof here gives a quantitative answer. As $n$ grows through all integers, the probability tends to one that the saving is at least a fixed positive multiple of $n/(\ln n)^3$.

![Four pairs of nonadjacent vertices regroup into a four-vertex clique and four independent vertices, cutting the number of groups from four to two.](docs/intuition/motion.gif)

Both group counts are optimal for this eight-vertex example, which illustrates the two rules on a fixed graph. [Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## Reproduce the modular proof

The project pins Lean and mathlib at version `v4.31.0`. From this directory:

```text
lake exe cache get
lake build --wfail
```

The final declaration is in `Erdos625/Section15FinalInstantiation.lean`.
`Erdos625.lean` is the project root and imports the complete proof closure.

## Reproduce the one-file proof

`Erdos625SelfContained.lean` concatenates the complete transitive local import
closure of the release root into one Lean source file. It retains only external
Mathlib imports; "one-file" therefore means one project source file, not a
copy of Mathlib or a toolchain-free artifact.

Check that it is current:

```text
python scripts/generate_self_contained.py --check
```

Compile it independently:

```text
lake env lean -DwarningAsError=true Erdos625SelfContained.lean
```

The checked source contains 480 local source modules, 86 external imports,
and 89,538 lines. Its normalized-LF SHA-256 (the value printed by the
generator on every platform) is
`c2a488d59670d67e5515b7d737d41591c7dae1bfd53632cf178eb2130121fc45`.

The project directory also retains four superseded midpoint-route modules for
historical comparison:

- `Erdos625/Section12CanonicalBareSkeletonAsymptotic.lean`;
- `Erdos625/Section12ConcreteSignedFirstMoment.lean`;
- `Erdos625/Section12PartialDiagonalAssembly.lean`;
- `Erdos625/Section13GlobalMidpointSeed.lean`.

They are not imported by `Erdos625.lean`, are not members of the 480-module
release closure, and are not needed for `Erdos625.erdos625`.

## Trust boundary

The proof sources contain no `sorry`, `admit`, project-defined axiom,
`unsafe`, `native_decide`, or `implemented_by`. The final theorem's axiom
audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

## Public cloud replay evidence

The exact standalone file at source commit
`824e4b609466d2e26b216a76ecf103184dac2663` was independently replayed in a
clean Aristotle cloud workspace. The raw download, primary-command stdout,
stderr, and exit-code records, supplementary check output, source and
toolchain revisions, file checksums, and axiom audit are preserved at
immutable public commit
`31bbe00c529a996bdb61b880120d71240172d18f` in
[`replay/aristotle-03e8124e-c359-4219-8b37-442060dae209`](https://github.com/SamPetkov/Erdos/tree/31bbe00c529a996bdb61b880120d71240172d18f/625/formalization/replay/aristotle-03e8124e-c359-4219-8b37-442060dae209).

The sibling replay directory
`replay/aristotle-76792321-4b5f-4367-8885-d1470db80091` is a historical replay
of the superseded source commit
`86c4422f9b41c4ce50e7c920dc7349a9f07f24a8`; it is preserved as provenance and
is not the replay record for the sharp release.
