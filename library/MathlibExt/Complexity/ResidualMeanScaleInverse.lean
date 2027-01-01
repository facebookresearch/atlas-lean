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

/-- **A terminal survival mass calibrates an entire residual-mean profile with unknown scale.**
Fix $n>0$. For a nonnegative integer-valued lifetime $X$, let $S_i=\Pr(X\ge i)>0$ for
$0\le i\le n$. Report a common unknown positive multiple of
$\mathbb E[\min(X,n)-i\mid X\ge i]$.
Multiplying the ratios of consecutive survivals gives the displayed terminal calibration
curve. Its value strictly decreases with the candidate reporting scale, so one terminal
survival mass resolves both the scale and all the intervening survivals.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.17, p. 237, studies conditional expectations on successive
reveals. The lifetime inverse from scaled conditional mean residuals and a terminal mass is
proved here. -/
theorem residual_mean_scale_inverse (n : ℕ) (hn : 0 < n) (S T : ℕ → ℝ)
    (pS : ∀ i ≤ n, 0 < S i) (pT : ∀ i ≤ n, 0 < T i) (s0 : S 0 = 1) (t0 : T 0 = 1)
    (a b : ℝ) (pa : 0 < a) (pb : 0 < b) :
    let rest := fun (S : ℕ → ℝ) i => ∑ j∈Ico (i+1) (n+1),S j
    let M := fun a S i => a*rest S i/S i
    let y := M a S
    let fit := fun c (k : ℕ) => ∏ i∈range k,y i/(c+y (i+1))
    (∀ k≤n,S k=fit a k) ∧ (∀ c d : ℝ,0<c → c<d → fit d n<fit c n) ∧
      ((S n=T n ∧ (∀ i≤n,y i=M b T i)) ↔ a=b ∧ ∀ i≤n,S i=T i) := by
  intro rest M y fit
  have non (U : ℕ → ℝ) (pos : ∀ i≤n,0<U i) i : 0≤rest U i :=
    sum_nonneg (fun j hj => (pos j (by have z := (mem_Ico.mp hj).2; omega)).le)
  have pos i (hi : i < n) : 0<y i := by
    apply div_pos _ (pS _ hi.le); apply mul_pos pa
    apply sum_pos _ ⟨i+1,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
    exact fun j hj => pS j (by have z := (mem_Ico.mp hj).2; omega)
  have nn i (hi : i≤n) : 0≤y i := div_nonneg (mul_nonneg pa.le (non S pS i)) (pS _ hi).le
  have profiles (U : ℕ → ℝ) (pos : ∀ i≤n,0<U i) (one : U 0=1) (c : ℝ) (pc : 0<c)
      (reads : ∀ i≤n,y i=M c U i) k (hk : k≤n) : U k=fit c k := by
    induction k with
    | zero => simpa only [fit,prod_range_zero] using one
    | succ k ih =>
      have rel : rest U k=U (k+1)+rest U (k+1) := by
        dsimp only [rest]; rw [sum_eq_sum_Ico_succ_bot (by omega : k+1<n+1)]
      have u := (eq_div_iff (pos k (by omega)).ne').mp (reads k (by omega))
      have v := (eq_div_iff (pos (k+1) hk).ne').mp (reads (k+1) hk)
      have dn := add_pos_of_pos_of_nonneg pc (nn (k+1) hk)
      change U (k+1)=(∏ i∈range (k+1),y i/(c+y (i+1)))
      rw [prod_range_succ]; change U (k+1)=fit c k*(y k/(c+y (k+1)))
      rw [←ih (by omega)]; field_simp [dn.ne']; linear_combination -u+v-c*rel
  have own := profiles S pS s0 a pa (fun _ _ => rfl)
  have mono c d (pc : 0<c) (lt : c<d) : fit d n<fit c n := by
    have p i (hi : i < n) : 0<y i/(d+y (i+1)) :=
      div_pos (pos i hi) (add_pos_of_pos_of_nonneg (pc.trans lt) (nn _ (by omega)))
    have l i (hi : i < n) : y i/(d+y (i+1))<y i/(c+y (i+1)) := by
      exact div_lt_div_of_pos_left (pos i hi) (add_pos_of_pos_of_nonneg pc (nn _ (by omega)))
        (by linarith only [lt])
    dsimp only [fit]; apply prod_lt_prod₀ (fun i hi => p i (mem_range.mp hi))
      (fun i hi => (l i (mem_range.mp hi)).le) ⟨0,mem_range.mpr hn,l 0 hn⟩
  refine ⟨own,mono,⟨?_,?_⟩⟩
  · rintro ⟨endp,obs⟩; have other := profiles T pT t0 b pb obs
    have eq : fit a n=fit b n := (own n le_rfl).symm.trans (endp.trans (other n le_rfl))
    have rate : a=b := by
      rcases lt_trichotomy a b with h|h|h
      · exact False.elim ((mono _ _ pa h).ne eq.symm)
      · exact h
      · exact False.elim ((mono _ _ pb h).ne eq)
    refine ⟨rate,fun i hi => ?_⟩; rw [own _ hi,other _ hi,rate]
  · rintro ⟨rfl,eq⟩; refine ⟨eq n le_rfl,fun i hi => ?_⟩; dsimp only [y,M,rest]; rw [eq _ hi]
    have v : (∑ j∈Ico (i+1) (n+1),S j)=∑ j∈Ico (i+1) (n+1),T j := by
      apply sum_congr rfl; intro j hj; exact eq j (by have lt := (mem_Ico.mp hj).2; omega)
    rw [v]

end MathlibExt.Probability
