import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.NatCard
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

/-!
# Erdős Problem 625: protected statement

This module states the exact full-sequence theorem checked by Comparator.  It
uses only Mathlib.  The implementation in `Solution.lean` imports the complete
proof development, but none of that project-specific source is trusted when
reading or compiling this statement.
-/

namespace Erdos625

open Filter MeasureTheory

universe u v

/-- A labelled simple graph on `n` vertices. -/
abbrev LabeledGraph (n : ℕ) := SimpleGraph (Fin n)

/-- The two kinds of parts allowed in a cocolouring. -/
inductive PartKind where
  | independent
  | clique
  deriving DecidableEq

/-- A vertex colouring whose colour classes are each declared to induce either
an independent set or a clique. -/
structure CoColoring {V : Type u} (G : SimpleGraph V) (κ : Type v) where
  color : V → κ
  kind : κ → PartKind
  valid : ∀ c,
    match kind c with
    | .independent => G.IsIndepSet {v | color v = c}
    | .clique => G.IsClique {v | color v = c}

namespace CoColoring

variable {V : Type u} {κ : Type v} {κ₂ : Type*} {G : SimpleGraph V}

/-- Every proper colouring is a cocolouring with independent colour classes. -/
def ofColoring (C : G.Coloring κ) : CoColoring G κ where
  color := fun v => C v
  kind := fun _ => .independent
  valid := fun c => by
    simpa [SimpleGraph.Coloring.colorClass] using C.isIndepSet_colorClass c

end CoColoring

/-- `G` can be partitioned into at most `k` clique-or-independent parts. -/
def CoColorable {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  Nonempty (CoColoring G (Fin k))

variable {V : Type u} {G : SimpleGraph V} {k : ℕ}

theorem coColorable_of_colorable (h : G.Colorable k) : CoColorable G k :=
  ⟨CoColoring.ofColoring h.some⟩

theorem coColorable_card [Fintype V] (G : SimpleGraph V) :
    CoColorable G (Fintype.card V) :=
  coColorable_of_colorable (SimpleGraph.colorable_of_fintype G)

theorem exists_coColorable [Fintype V] (G : SimpleGraph V) :
    ∃ k : ℕ, CoColorable G k :=
  ⟨Fintype.card V, coColorable_card G⟩

/-- The minimum number of clique-or-independent parts in a finite graph. -/
noncomputable def cochromaticNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  by
    classical
    exact Nat.find (exists_coColorable G)

/-- The natural-valued chromatic number of a finite graph. -/
noncomputable def chromaticNumberNat [Fintype V] (G : SimpleGraph V) : ℕ :=
  ENat.toNat G.chromaticNumber

/-- The explicit coefficient in the quantitative gap theorem. -/
noncomputable def gapConstant : ℝ :=
  (Real.log 2)^2 / 4 * Real.log (200 / 153 : ℝ)

/-- The asserted gap scale at `n` vertices. -/
noncomputable def gapScale (n : ℕ) : ℝ :=
  gapConstant * (n : ℝ) / (Real.log (n : ℝ))^3

/-- The edge probability `1/2`, as a point of the unit interval. -/
noncomputable def halfProbability : unitInterval := by
  sorry

/-- The packaged edge probability has underlying real value exactly `1/2`. -/
theorem coe_halfProbability : (halfProbability : ℝ) = (1 : ℝ) / 2 := by
  sorry

/-- The law `G(n,1/2)` on labelled simple graphs with vertex type `Fin n`. -/
noncomputable def randomGraphMeasure (n : ℕ) : Measure (LabeledGraph n) :=
  SimpleGraph.binomialRandom (Fin n) halfProbability

/-- Graphs whose real chromatic–cochromatic gap is at least `gapScale n`. -/
noncomputable def gapEvent (n : ℕ) : Set (LabeledGraph n) :=
  {G | gapScale n ≤
    (chromaticNumberNat G : ℝ) - (cochromaticNumber G : ℝ)}

/-- The probability of the gap event under `G(n,1/2)`. -/
noncomputable def gapProbability (n : ℕ) : ENNReal :=
  randomGraphMeasure n (gapEvent n)

/-- Along the full sequence of natural numbers, the probability of the
explicit chromatic–cochromatic gap tends to one. -/
def Erdos625Statement : Prop :=
  Tendsto gapProbability atTop (nhds 1)

/-- The formalized positive resolution of Erdős Problem 625. -/
theorem erdos625 : Erdos625Statement := by
  sorry

end Erdos625
