/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Untied larger- and smaller-label histograms recover an ordered finite law.**
Take two independent draws from the same law, with positive mass at every label
$0,\ldots,n-1$, where $n\ge3$. Discard ties. For the higher and lower draw, keep the
exact conditional label probabilities given no tie, not their pairing or the tie
frequency. Equality of both normalized histograms for
two candidate laws forces equality at every site. In fact the higher-label histogram
and just the first two entries of the lower-label histogram suffice.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), pp. 37–38, asks for the collision chance for
independent samples of a cube density. Recovery from two endpoint marginals after deleting all
collisions is proved here. -/
theorem untied_extrema_marginals (n : ℕ) (hn : 3 ≤ n) (p q : ℕ → ℝ)
    (pp : ∀ i < n, 0 < p i) (pq : ∀ i < n, 0 < q i)
    (sp : ∑ i ∈ range n, p i = 1) (sq : ∑ i ∈ range n, q i = 1) :
    let F := fun (u : ℕ → ℝ) i => ∑ j∈range i,u j
    let Z := fun u => ∑ i∈range n,u i*F u i
    let H := fun u i => u i*F u i/Z u
    let L := fun u i => u i*(1-F u (i+1))/Z u
    ((∀ i<n,H p i=H q i) ∧ L p 0=L q 0 ∧ L p 1=L q 1) ↔ ∀ i<n,p i=q i := by
  intro F Z H L
  have pre u (pos : ∀ i<n,0<u i) i (hi : i≤n) : 0≤F u i :=
    sum_nonneg (fun j hj => (pos j ((mem_range.mp hj).trans_le hi)).le)
  have one u : F u 1=u 0 := by simp [F]
  have two u : F u 2=u 0+u 1 := by dsimp only [F]; rw [sum_range_succ]; simp
  have zp u (pos : ∀ i<n,0<u i) : 0<Z u := by
    apply sum_pos'
      (fun i hi => mul_nonneg (pos i (mem_range.mp hi)).le (pre _ pos i (mem_range.mp hi).le))
    exact ⟨1,mem_range.mpr (by omega),mul_pos (pos 1 (by omega)) (one u ▸ pos 0 (by omega))⟩
  have tail (u : ℕ → ℝ) (pos : ∀ i<n,0<u i) (unit : ∑ i∈range n,u i=1) : 0<1-u 0-u 1 := by
    have e := sum_le_sum_of_subset_of_nonneg (range_mono (show 3≤n by omega))
      (fun i hi _ => (pos i (mem_range.mp hi)).le)
    change (∑ j∈range 3,u j)≤∑ j∈range n,u j at e
    rw [sum_range_succ,unit] at e; change F u 2+u 2≤1 at e; rw [two] at e
    linarith only [e,pos 2 (by omega)]
  constructor
  · rintro ⟨h,l0,l1⟩
    let P := 1-p 0-p 1; let Q := 1-q 0-q 1
    have pP : 0<P := tail _ pp sp; have pQ : 0<Q := tail _ pq sq
    have za := zp p pp; have zb := zp q pq
    have e := h 1 (by omega); dsimp only [H] at e; rw [one,one] at e
    dsimp only [L] at l0 l1; rw [one,one] at l0; rw [two,two] at l1
    field_simp [za.ne',zb.ne'] at e l0 l1
    have ac : p 0*P*Z q=q 0*Q*Z p := by dsimp only [P,Q]; linear_combination l0-e
    have bc : p 1*P*Z q=q 1*Q*Z p := by dsimp only [P,Q]; linear_combination l1
    have ab : p 0*p 1*Z q=q 0*q 1*Z p := by linear_combination e
    have x : p 0*q 1=p 1*q 0 := by
      apply mul_right_cancel₀ (mul_pos pP zb).ne'; linear_combination q 1*ac-q 0*bc
    have y : p 0*Q=P*q 0 := by
      apply mul_right_cancel₀ (mul_pos (pp 1 (by omega)) zb).ne'; linear_combination Q*ab-q 0*bc
    have p0 : p 0=q 0 := by dsimp only [P,Q] at y; linarith only [x,y]
    have p1 : p 1=q 1 := by
      rw [p0] at x; apply mul_left_cancel₀ (pq 0 (by omega)).ne'; linarith only [x]
    have zz : Z p=Z q := by
      rw [p0,p1] at ab
      exact (mul_left_cancel₀ (mul_pos (pq 0 (by omega)) (pq 1 (by omega))).ne' ab).symm
    intro i; induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi; by_cases iz : i=0; · simpa [iz] using p0
      have same : F p i=F q i :=
        sum_congr rfl (fun j hj => ih j (mem_range.mp hj) ((mem_range.mp hj).trans hi))
      have pos : 0<F q i :=
        sum_pos (fun j hj => pq j ((mem_range.mp hj).trans hi)) ⟨0,mem_range.mpr (by omega)⟩
      have v := h i hi; dsimp only [H] at v; rw [zz,same] at v
      exact mul_right_cancel₀ pos.ne' (div_left_inj₀ zb.ne' |>.mp v)
  · intro same
    have f i (hi : i≤n) : F p i=F q i :=
      sum_congr rfl (fun j hj => same j ((mem_range.mp hj).trans_le hi))
    have zz : Z p=Z q :=
      sum_congr rfl (fun i hi => by rw [same _ (mem_range.mp hi),f _ (mem_range.mp hi).le])
    exact ⟨fun i hi => by dsimp only [H]; rw [same _ hi,f i hi.le,zz],
      by dsimp only [L]; rw [same 0 (by omega),f _ (by omega),zz],
      by dsimp only [L]; rw [same 1 (by omega),f _ (by omega),zz]⟩

end MathlibExt.Probability
