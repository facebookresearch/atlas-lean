/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Recovering hidden stages of a distribution chain -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MarkupConsolidationGaps
open Finset

/-- **Profit multiplier for a surviving dealer after a vertical consolidation.**
Index the ordered survivors from zero. Take the sequential linear-demand pricing
response as given: each dealer adds half the remaining margin to the incoming unit
price. Hence moving the dealer forward by one old stage doubles its markup. Write
$h_i$ for the cumulative number of removed stages before survivor $i$. Its ratio of
new to old profit is a common positive sales and scale factor $s$ times $2^{h_i}$.
The common factor is not observed separately, nor are the removed stages.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
returns. The markup response and consolidation experiment are specified here. -/
def ratio {I : Type*} (s : ℝ) (h : I → ℕ) (i : I) := s * 2 ^ (h i)

/-- **Only two relative scales can minimize the cost of a contiguous reporting gap.**
Take any nonempty finite row of $n+1$ ordered surviving dealers. Fix the observed
positive common multiplier and two profiles of nonnegative cumulative stage counts.
Counts are naturally nondecreasing in a chain, but the test also works for arbitrary
counts. The alternative multiplier may be any positive real. Removing a contiguous
interval of readings costs the sum of its strictly positive dealer weights; removing
none or all is allowed. All retained profit ratios must agree. For each endpoint,
fit the multiplier to that dealer, then delete the interval spanned by all resulting
mismatches (empty if there are none). The cheaper of those two deletions is optimal.
These are the only optimal scale and deletion pairs, allowing ties. Fitting just an
interior cluster cannot be cheaper, regardless of the weights assigned to it.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
returns. The two competing consolidation plans and the contiguous audit are analyzed here. -/
theorem audit (n : ℕ) (h g : Fin (n + 1) → ℕ) (s : ℝ) (scale : 0 < s)
    (w : Fin (n + 1) → ℝ) (cost : ∀ i, 0 < w i) :
    let scaleAt := fun i => ratio s h i / (2 : ℝ) ^ (g i)
    let hull := fun t : ℝ => univ.filter (fun i =>
      (∃ j ≤ i, scaleAt j≠t) ∧ ∃ j ≥ i, scaleAt j≠t)
    let fee := fun (S : Finset (Fin (n + 1))) => ∑ i ∈ S, w i
    let ok := fun t (S : Finset (Fin (n + 1))) => 0<t ∧
      (∀ i ∈ S,∀ j ∈ S,∀ k, i≤k → k≤j → k ∈ S) ∧
      ∀ i, i ∉ S → ratio t g i=ratio s h i
    let A := scaleAt 0; let B := scaleAt (Fin.last n); let M := min (fee (hull A)) (fee (hull B))
    ok A (hull A) ∧ ok B (hull B) ∧ ∀ t S, ok t S → M≤fee S ∧
      (fee S=M ↔ ((t=A ∨ t=B) ∧ S=hull t ∧ fee (hull t)=M)) := by
  classical
  intro k H fee ok A B M
  have pos i : 0<k i := by dsimp [k, ratio]; positivity
  have matchAt t i : ratio t g i=ratio s h i ↔ k i=t := by
    dsimp [k]; rw [div_eq_iff (by positivity : (2 : ℝ) ^ g i≠0)]; exact eq_comm
  have mem t i : i ∈ H t ↔ (∃ j ≤ i, k j≠t) ∧ ∃ j ≥ i, k j≠t := by simp [H]
  have eligible t (tp : 0<t) : ok t (H t) := by
    refine ⟨tp, ?_, ?_⟩
    · intro i hi j hj r ir rj; obtain ⟨v, vi, vk⟩ := ((mem t i).1 hi).1
      obtain ⟨z, jz, zk⟩ := ((mem t j).1 hj).2
      exact (mem ..).2 ⟨⟨v, vi.trans ir, vk⟩,⟨z, rj.trans jz, zk⟩⟩
    · intro i out; apply (matchAt ..).2; by_contra ne
      exact out ((mem ..).2 ⟨⟨i, le_rfl, ne⟩,⟨i, le_rfl, ne⟩⟩)
  have inc t S (fit : ok t S) : H t ⊆ S := by
    have inside j (diff : k j≠t) : j ∈ S := by
      by_contra out; exact diff ((matchAt ..).1 (fit.2.2 j out))
    intro i hi; obtain ⟨⟨j, ji, a⟩,⟨r, ir, b⟩⟩ := (mem ..).1 hi
    exact fit.2.1 j (inside _ a) r (inside _ b) i ji ir
  have mono (S T : Finset (Fin (n + 1))) (sub : S ⊆ T) : fee S≤fee T :=
    sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (cost i).le)
  have strict (S T : Finset (Fin (n + 1))) (sub : S ⊂ T) : fee S<fee T := by
    obtain ⟨j, jT, jS⟩ := exists_of_ssubset sub
    have lt : fee S<fee (insert j S) := by
      dsimp [fee]; rw [sum_insert jS]; linarith only [cost j]
    exact lt.trans_le (mono _ _ (insert_subset jT sub.1))
  have proper : H A ⊂ univ := by
    apply ssubset_univ_iff.mpr; intro all
    have z : 0 ∈ H A := all ▸ mem_univ 0
    obtain ⟨j, ji, ne⟩ := ((mem ..).1 z).1; have e : j=0 := le_antisymm ji (Fin.zero_le _)
    exact ne (congrArg k e)
  have expensive : M<fee univ := (min_le_left ..).trans_lt (strict _ _ proper)
  refine ⟨eligible A (pos _), eligible B (pos _), ?_⟩; intro t S fit
  have sub := inc t S fit
  have both (na : t≠A) (nb : t≠B) : S=univ := by
    apply eq_univ_of_forall; intro i; apply sub; apply (mem ..).2
    exact ⟨⟨0, Fin.zero_le _, Ne.symm na⟩,⟨Fin.last n, Fin.le_last _, Ne.symm nb⟩⟩
  have floor : M≤fee (H t) := by
    by_cases a : t=A
    · rw [a]; exact min_le_left ..
    by_cases b : t=B
    · rw [b]; exact min_le_right ..
    have all : H t=univ := by
      apply eq_univ_of_forall; intro i; apply (mem ..).2
      exact ⟨⟨0, Fin.zero_le _, Ne.symm a⟩,⟨Fin.last n, Fin.le_last _, Ne.symm b⟩⟩
    rw [all]; exact expensive.le
  refine ⟨floor.trans (mono _ _ sub), ?_, ?_⟩
  · intro eq; have endpoint : t=A ∨ t=B := by
      by_contra! no; rw [both no.1 no.2] at eq; linarith only [eq, expensive]
    have setEq : S=H t := by
      by_contra ne; have g := strict _ _ (ssubset_of_subset_of_ne sub (Ne.symm ne))
      linarith only [g, eq, floor]
    exact ⟨endpoint, setEq, setEq ▸ eq⟩
  · rintro ⟨_, rfl, eq⟩; exact eq

end MathlibExt.GameTheory.MarkupConsolidationGaps
