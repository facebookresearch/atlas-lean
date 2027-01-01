/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Nearest local charges that match a package bid -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PackagePaymentProjection

open Finset

/-- **Capped common increase.** Each of finitely many local auction winners receives one
item and has nonnegative value $v_i$ and an initial charge $q_i$ between zero and that
value. A package competitor offers $G$ for the whole set. To protect the seller's package
alternative, local charges must total at least $G$, without exceeding any winner's value.
At increase level $t≥0$, add $t$ to each initial charge but stop at the individual value.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 16.2.8, pp. 292–293, gives a package
versus local bidders. The payment adjustment studied here is defined here. -/
def charge {I : Type*} (v q : I → ℝ) (t : ℝ) (i : I) := min (v i) (q i + t)

/-- **Unique nearest feasible local charges.** Suppose $0≤q_i≤v_i$ and $0≤G≤\sum_i v_i$. If the
initial charges cover the package, they are already optimal. Otherwise some common increase,
capped at each value, collects exactly $G$. The resulting vector uniquely minimizes the sum of
squared deviations from the initial charges over all individually feasible payments collecting at
least $G$. Moreover every feasible alternative collecting at least $G$ has squared error at least
the minimum error plus its squared distance from this vector. The vector is unique even if several
increase levels produce it.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 16.2.8, pp. 292–293, motivates a
package alternative. The nearest-payment rule and the squared-error bound are proved here. -/
theorem projection {I : Type*} [Fintype I] (v q : I → ℝ) (G : ℝ)
    (base : ∀ i, q i ∈ Set.Icc 0 (v i)) (cover : G ≤ ∑ i, v i) :
    let fit := fun x : I → ℝ => (∀ i, x i ∈ Set.Icc 0 (v i)) ∧ G ≤ ∑ i, x i
    let cost := fun x : I → ℝ => ∑ i, (x i - q i) ^ 2
    ∃ t ≥ 0, let p := charge v q t
      fit p ∧ (G ≤ ∑ i, q i → t=0) ∧ (t=0 ∨ (∑ i, p i)=G) ∧ ∀ x, fit x →
        cost p + (∑ i, (x i - p i) ^ 2) ≤ cost x ∧ (cost x=cost p ↔ x=p) := by
  classical
  intro fit cost
  let F := fun t => ∑ i, charge v q t i
  let H := ∑ i, (v i - q i)
  have nn i : 0 ≤ v i - q i := sub_nonneg.mpr (base i).2
  have hH : 0 ≤ H := sum_nonneg fun i _ => nn i
  have start : F 0=∑ i, q i := by dsimp [F, charge]; simp [min_eq_right (base _).2]
  have stop : F H=∑ i, v i := by
    apply sum_congr rfl; intro i _; apply min_eq_left
    have h := single_le_sum (fun j _ => nn j) (mem_univ i); dsimp [H]; linarith
  have select : ∃ t ≥ 0, G ≤ F t ∧ (G ≤ ∑ i, q i → t=0) ∧ (t=0 ∨ F t=G) := by
    by_cases ok : G ≤ ∑ i, q i
    · exact ⟨0, le_rfl, start.symm ▸ ok, fun _ => rfl, Or.inl rfl⟩
    · have cont : ContinuousOn F (Set.Icc 0 H) := by dsimp [F, charge]; fun_prop
      obtain ⟨t, bounds, eq⟩ := intermediate_value_Icc hH cont (show G ∈ Set.Icc (F 0) (F H) by
        rw [start, stop]; exact ⟨le_of_not_ge ok, cover⟩)
      exact ⟨t, bounds.1, eq.ge, fun bad => (ok bad).elim, Or.inr eq⟩
  obtain ⟨t, nt, fG, id, comp⟩ := select; refine ⟨t, nt, ?_, id, comp, ?_⟩
  · exact ⟨fun i =>
      ⟨le_min ((base i).1.trans (base i).2) (by linarith [(base i).1]), min_le_left ..⟩, fG⟩
  · intro x fx; let p := charge v q t
    have w (i) : t * (x i - p i) ≤ (p i - q i) * (x i - p i) := by
      dsimp [p, charge]; rcases le_total (v i) (q i + t) with h | h
      · rw [min_eq_left h]
        exact mul_le_mul_of_nonpos_right (by linarith) (sub_nonpos.mpr (fx.1 i).2)
      · rw [min_eq_right h]; ring_nf; exact le_rfl
    have cross := sum_le_sum (s := univ) fun i _ => w i; rw [← mul_sum, sum_sub_distrib] at cross
    have raw : 0 ≤ t * ((∑ i, x i)-∑ i, p i) := by
      rcases comp with e|e
      · rw [e, zero_mul]
      · exact mul_nonneg nt (sub_nonneg.mpr (e.le.trans fx.2))
    have expand i : (x i - q i) ^ 2=(p i - q i) ^ 2 + (x i - p i) ^ 2+
        2 * ((p i - q i) * (x i - p i)) := by ring
    have bound : cost p + (∑ i, (x i - p i) ^ 2) ≤ cost x := by
      change _ ≤ ∑ i, (x i - q i) ^ 2
      simp_rw [expand, sum_add_distrib,← mul_sum]; dsimp [cost]; linarith
    refine ⟨bound,⟨?_, ?_⟩⟩
    · intro equal; have zero : (∑ i, (x i - p i) ^ 2)=0 := by
        linarith [sum_nonneg (s := univ) fun i _ => sq_nonneg (x i - p i)]
      funext i; have e := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i - p i))).1 zero
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (e i (mem_univ _)))
    · rintro rfl; rfl

end MathlibExt.GameTheory.PackagePaymentProjection
