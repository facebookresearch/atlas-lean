/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.ScottishBook163.Example
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Von Neumann's conditions do not suffice for a measure

Talagrand's submeasure on the algebra of clopen sets is nonzero and exhaustive, but no nonzero
finitely additive measure is absolutely continuous with respect to it. Its separated metric
completion satisfies both order conditions. A von Neumann measure there would restrict to a
nonzero absolutely continuous measure on the clopens, giving a contradiction.

## References

* [J. von Neumann, *The Scottish Book*
  (Problem 163, English typescript)][scottishBookTypescript] (not read; unverified).
* [M. Talagrand, *Maharam's problem* (Theorems 1.1–1.3, §§4–7)][talagrand2006maharam]
-/

@[expose] public section

namespace MathlibExt.MeasureTheory.ScottishBook163Wanted

/-- **Von Neumann measures on a complete Boolean algebra.** A real-valued function $\mu$ on a
complete Boolean algebra $B$ is a measure in von Neumann's sense when $\mu(\bot) = 0$,
$\mu(a) > 0$ for every $a \ne \bot$, and $\mu$ is countably additive: for every sequence
$(a_i)_{i \in \mathbb{N}}$ of pairwise disjoint elements of $B$ (that is, $a_i \wedge a_j = \bot$
whenever $i \ne j$), the series $\sum_i \mu(a_i)$ converges and
$\mu(\bigvee_i a_i) = \sum_i \mu(a_i)$.

Von Neumann's conditions (1)-(4) are the axioms of a complete Boolean algebra. -/
def IsVonNeumannMeasure (B : Type*) [CompleteBooleanAlgebra B] (μ : B → ℝ) : Prop :=
  μ ⊥ = 0 ∧ (∀ a, a ≠ ⊥ → 0 < μ a) ∧
    ∀ a : ℕ → B, (∀ i j, i ≠ j → a i ⊓ a j = ⊥) →
      Summable (fun i => μ (a i)) ∧ μ (⨆ i, a i) = ∑' i, μ (a i)

/-- **The countable chain condition for complete Boolean algebras.** A complete Boolean algebra
$B$ satisfies the countable chain condition (von Neumann's condition (5)) when every subset
$S \subseteq B$ whose distinct elements are pairwise disjoint (that is, $a \wedge b = \bot$ for
all distinct $a, b \in S$) is at most countable. -/
def SatisfiesCountableChainCondition (B : Type*) [CompleteBooleanAlgebra B] : Prop :=
  ∀ S : Set B, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a ⊓ b = ⊥) → S.Countable

/-- **Von Neumann's generalized distributivity law.** A complete Boolean algebra $B$ satisfies
the generalized distributivity law (von Neumann's condition (6)) when, for every double sequence
$(a_{i,j})_{i, j \in \mathbb{N}}$ of elements of $B$ that is increasing in $j$ for each fixed $i$
(that is, $a_{i,0} \le a_{i,1} \le \cdots$ for every $i$),
$$\bigwedge_{i} \bigvee_{j} a_{i,j} = \bigvee_{f} \bigwedge_{i} a_{i,f(i)},$$
where $f$ ranges over all functions $\mathbb{N} \to \mathbb{N}$. -/
def SatisfiesGeneralizedDistributivity (B : Type*) [CompleteBooleanAlgebra B] : Prop :=
  ∀ a : ℕ → ℕ → B, (∀ i, Monotone (a i)) →
    (⨅ i, ⨆ j, a i j) = ⨆ (f : ℕ → ℕ), ⨅ i, a i (f i)

/-- **Von Neumann's sufficiency claim.** The statement that every complete Boolean algebra
satisfying the countable chain condition and the generalized distributivity law carries a
measure in von Neumann's sense. -/
def VonNeumannSufficiencyClaim : Prop :=
  ∀ (B : Type*) [CompleteBooleanAlgebra B],
    SatisfiesCountableChainCondition B → SatisfiesGeneralizedDistributivity B →
      ∃ μ : B → ℝ, IsVonNeumannMeasure B μ

/--
**Von Neumann's conditions do not guarantee a measure.** There is a complete Boolean algebra that
satisfies the countable chain condition and the generalized distributivity law but carries no
measure in von Neumann's sense; that is, von Neumann's sufficiency claim is false. This answers
Problem 163 of the Scottish Book in the negative, in its stated form.

The typescript's complement clause prints its two constants swapped relative to its own usage
elsewhere; it is read here as the standard complement laws, with bottom $\bot$ and top $\top$.

Source: J. von Neumann, Problem 163 of the Scottish Book; refuted by
M. Talagrand, "Maharam's problem", arXiv:math/0601689 (2006), who
constructed an exhaustive submeasure not equivalent to a measure, solving
the problems of J. von Neumann (1937) and D. Maharam (1947).
-/
theorem vonNeumannConditionsNotSufficient : ¬ VonNeumannSufficiencyClaim := by
  intro hc
  obtain ⟨B, instB, ν, e, instNontrivialB, hpos, hagree⟩ := Talagrand.exists_completed_example
  have hccc : SatisfiesCountableChainCondition B := by
    intro S hS
    exact BooleanSubmeasure.countable_of_exhaustive ν.val hpos ν.exhaustive S
      (fun x hx y hy hxy ↦ disjoint_iff.mpr (hS x hx y hy hxy))
  obtain ⟨μ, h0, hμpos, hμ⟩ := hc B hccc (ν.diagonal hpos)
  have hn (x : B) : 0 ≤ μ x := by
    by_cases hx : x = ⊥
    · simp [hx, h0]
    · exact (hμpos x hx).le
  have hadd (a : ℕ → B) (ha : Pairwise (fun i j ↦ Disjoint (a i) (a j))) :
      HasSum (fun n ↦ μ (a n)) (μ (iSup a)) := by
    obtain ⟨hs, heq⟩ := hμ a fun _ _ h ↦ disjoint_iff.mp (ha h)
    exact heq.symm ▸ hs.hasSum
  let contμ := BooleanSubmeasure.ContinuousSubmeasure.ofCountablyAdditive h0 hn hadd
  have hzero := Talagrand.mass_pathological (fun x ↦ μ (e x)) (by simpa using h0) (fun _ ↦ hn _) (by
    intro x y hxy
    rw [map_sup]
    apply BooleanSubmeasure.map_disjoint_sup h0 hadd
    rw [disjoint_iff, ← map_inf, disjoint_iff.mp hxy, map_bot]) (by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := ν.absolutelyContinuous hpos contμ hε
    exact ⟨δ, hδ, fun x hx ↦ h (e x) ((hagree x).symm ▸ hx)⟩)
  exact (hμpos ⊤ top_ne_bot).ne' (by simpa using congrFun hzero ⊤)

end MathlibExt.MeasureTheory.ScottishBook163Wanted
