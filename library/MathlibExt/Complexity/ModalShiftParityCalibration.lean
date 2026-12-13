/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

private theorem diagonalLaw {I : Type*} [Fintype I] [Nonempty I] (s : I → Equiv.Perm I)
    (p P g h G H : I → ℝ) (nn : ∀ i, 0 ≤ p i ∧ 0 ≤ P i)
    (pos : ∀ i, 0 < g i ∧ 0 < h i ∧ 0 < G i ∧ 0 < H i)
    (mass : (∑ i, p i) = 1 ∧ (∑ i, P i) = 1)
    (same : ∀ l i, p l * g i * h (s l i) = P l * G i * H (s l i)) : p=P := by
  classical
  let n := Fintype.card I
  have nz : n≠0 := Fintype.card_ne_zero
  let u := (∏ i,g i)*(∏ i,h i); let v := (∏ i,G i)*(∏ i,H i)
  have pu : 0<u := mul_pos (prod_pos fun i _ => (pos i).1) (prod_pos fun i _ => (pos i).2.1)
  have pv : 0<v := mul_pos (prod_pos fun i _ => (pos i).2.2.1) (prod_pos fun i _ => (pos i).2.2.2)
  have e l : p l^n*u=P l^n*v := by
    have z := prod_congr (s₁:=univ) rfl (fun i _ => same l i)
    simp only [prod_mul_distrib,prod_const,card_univ,Equiv.prod_comp] at z
    dsimp only [u,v,n]; linear_combination z
  have order (a b : I → ℝ) (U V : ℝ) (uu : 0<U) (vv : 0<V) (uv : U≤V)
      (zero : ∀ i,0≤a i ∧ 0≤b i) (eq : ∀ i,a i^n*U=b i^n*V) : ∀ i,b i≤a i := by
    intro i; by_contra! bad
    have h := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ bad (zero i).1 nz) uu
    have h' := mul_le_mul_of_nonneg_left uv (pow_nonneg (zero i).2 n); linarith only [h,h',eq i]
  rcases le_total u v with l|l
  · have h := order p P u v pu pv l nn e
    exact (funext fun i => (sum_eq_sum_iff_of_le (fun i _ => h i)).mp
      (mass.2.trans mass.1.symm) i (mem_univ i)).symm
  · have h := order P p v u pv pu l (fun i => ⟨(nn i).2,(nn i).1⟩) (fun i => (e i).symm)
    exact funext fun i => (sum_eq_sum_iff_of_le (fun i _ => h i)).mp
      (mass.1.trans mass.2.symm) i (mem_univ i)

/-- **One parity pair at a modal lag calibrates whether a whole word shares its shift.**
A uniform independent sign word is read twice on a finite cyclic grid of at least three
sites. Draw the mixing coin and all lags independently of the sign word. For the second
read, with probability $r$ use one lag for the whole word; otherwise draw iid lags by
site. Both choices use the same unknown lag law.
Unknown positive gains in both banks multiply across distinct sites.
All singleton cross readings determine the lag law even if some lags have zero weight.
Choose any most probable lag $l$ with mass below one and a pair of sites whose two crossed
assignments require distinct lags $a,b$, both different from $l$. One cross reading of
the two-site parities at the aligned lag then identifies $r$, including zero and one.
Only the algebraic formulas below allow arbitrary permutations for the lags and arbitrary
real mixing weights. The sampling interpretation uses the cyclic shifts and the specified
crossed assignments.
The regression shows why a nonmodal aligned lag need not work even on three sites.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, relates parity degree to its noise response. The
modal-lag shift-sharing calibration is derived here. -/
theorem modal_shift_parity_calibration {I : Type*} [Fintype I] (s : I → Equiv.Perm I)
    (l a b i j : I) (diff : l ≠ a ∧ l ≠ b ∧ a ≠ b) (p P g h G H : I → ℝ)
    (nn : ∀ k, 0 ≤ p k ∧ 0 ≤ P k) (pos : ∀ k, 0 < g k ∧ 0 < h k ∧ 0 < G k ∧ 0 < H k)
    (mass : (∑ k, p k) = 1 ∧ (∑ k, P k) = 1) (modal : ∀ k, p k ≤ p l) (unc : p l < 1)
    (r R : ℝ) :
    let single := fun (p g h : I → ℝ) k x => p k*g x*h (s k x)
    let pair := fun (p g h : I → ℝ) r => (g i*h (s l i))*(g j*h (s l j))*
      (r*p l+(1-r)*(p l^2+p a*p b))
    (∀ k x,single p g h k x=single P G H k x) →
      p=P ∧ (pair p g h r=pair P G H R ↔ r=R) := by
  classical
  let : Nonempty I := ⟨i⟩
  intro single pair eq; have pp := diagonalLaw s p P g h G H nn pos mass eq
  subst P; refine ⟨rfl,?_⟩
  have pl : 0<p l := by
    by_contra! z; have zero (k : I) : p k=0 := le_antisymm ((modal k).trans z) (nn k).1
    have bad := mass.1; simp only [zero,sum_const_zero] at bad; norm_num at bad
  have sum : p l+p a+p b≤1 := by
    have z := sum_le_sum_of_subset_of_nonneg (show ({l,a,b} : Finset I)⊆univ from subset_univ _)
      (fun k _ _ => (nn k).1)
    simpa [diff.1,diff.2.1,diff.2.2,mass.1,add_assoc] using z
  have gap : p l^2+p a*p b<p l := by
    by_cases zero : p a=0
    · rw [zero,zero_mul,add_zero]; nlinarith only [mul_pos pl (sub_pos.mpr unc)]
    have plus := lt_of_le_of_ne (nn a).1 (Ne.symm zero)
    have h0 := mul_pos pl plus; have h1 := mul_le_mul_of_nonneg_right (modal a) (nn b).1
    have h2 := mul_le_mul_of_nonneg_left sum pl.le; nlinarith only [h0,h1,h2]
  have keep k : g k*h (s l k)=G k*H (s l k) := by
    apply mul_left_cancel₀ pl.ne'; linear_combination eq l k
  have gain := mul_pos (mul_pos (pos i).1 (pos (s l i)).2.1)
    (mul_pos (pos j).1 (pos (s l j)).2.1)
  dsimp only [pair]; rw [←keep,←keep]; constructor
  · intro e; have z := mul_left_cancel₀ gain.ne' e
    apply mul_right_cancel₀ (sub_pos.mpr gap).ne'; linear_combination z
  · rintro rfl; rfl

end MathlibExt.Probability
