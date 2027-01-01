/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-!
# The four-element boundary for class number one

The class number formula and the norms of the reciprocal roots are explicit inputs.
At the lower endpoint over four elements every factor attains equality in the reverse
triangle inequality. The point-count formula then bounds the genus.
-/

namespace MetaMathlibExt
noncomputable section
open Finset

private abbrev Four := GaloisField 2 2
private def boundaryCurve (u : Four) : WeierstrassCurve Four := ⟨0,0,1,0,u⟩
private theorem witness : ∃ u : Four, u^2 + u + 1 = 0 ∧ (boundaryCurve u).IsElliptic ∧
    ∀ P : (boundaryCurve u).toAffine.Point, P = .zero := by
  classical
  let : Fintype Four := Fintype.ofFinite _
  have card : Fintype.card Four = 4 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by decide)
  have two : (2 : Four) = 0 := CharP.cast_eq_zero _ 2
  have pow4 (x : Four) : x^4=x := by simpa only [card] using FiniteField.pow_card x
  have cube (x : Four) (hx : x ≠ 0) : x^3 = 1 := by
    apply mul_right_cancel₀ hx; simpa only [← pow_succ,one_mul] using pow4 x
  have all : ∃ u : Four, u ≠ 0 ∧ u ≠ 1 := by
    by_contra! h
    obtain ⟨a,b,c,ab,ac,bc⟩ := Fintype.two_lt_card_iff.mp (show 2<Fintype.card Four by omega)
    by_cases a0 : a=0 <;> by_cases b0 : b=0 <;> by_cases c0 : c=0 <;> aesop
  obtain ⟨u,u0,u1⟩ := all
  have quad : u^2+u+1=0 := by
    exact (mul_eq_zero.mp (show (u^2+u+1)*(u-1)=0 by linear_combination cube u u0)).resolve_right
      (sub_ne_zero.mpr u1)
  have delta : (boundaryCurve u).Δ ≠ 0 := by
    simp only [boundaryCurve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]; ring_nf
    have h27 : (27 : Four) = 1 := by linear_combination 13 * two
    have h216 : (216 : Four) = 0 := by linear_combination 108 * two
    have h432 : (432 : Four) = 0 := by linear_combination 216 * two
    simp [h27,h216,h432]
  refine ⟨u,quad,⟨isUnit_iff_ne_zero.mpr delta⟩,?_⟩
  intro P; cases P with
  | zero => rfl
  | some x y h =>
    have eq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
    change y^2 + 0*x*y + 1*y = x^3 + 0*x^2 + 0*x + u at eq
    simp only [zero_mul,add_zero,one_mul] at eq
    have ys : (y^2+y)^2 = y^2+y := by linear_combination pow4 y + y^3 * two
    have xs : x^3 = 0 ∨ x^3 = 1 := by
      by_cases hx : x = 0
      · simp [hx]
      · exact Or.inr (cube x hx)
    exfalso
    rcases eq_zero_or_one_of_sq_eq_self ys with h|h <;> rcases xs with e|e <;>
      rw [h,e] at eq
    · exact u0 (by linear_combination -eq)
    · exact u1 (by linear_combination -eq - two)
    · exact u1 (by linear_combination -eq)
    · exact u0 (by linear_combination -eq)


/-- **A positive-genus curve of class number one has at most four constants, and four is sharp.**
For natural numbers $q,g,h$ with $q\ge2$ and $g>0$, and $2g$ complex numbers $\alpha_i$ of
modulus $\sqrt q$ with $h=\prod_i(1-\alpha_i)$, one has $(\sqrt q-1)^{2g}\le h\le(\sqrt q+1)^{2g}$.
If $h=1$ then $q\le4$; if also $q=4$, then every $\alpha_i=2$, and $g=1$ provided some natural
number $N$ satisfies $N=q+1-\sum_i\alpha_i$. The hypotheses are meant for a curve of genus $g$
over a field of $q$ constants, with $h=P(1)$ for the numerator $P$ of its zeta function, the
$\alpha_i$ the reciprocal roots of $P$ and $N$ its number of rational points; Weil's bound
$|\alpha_i|=\sqrt q$ is taken as known, not proved here. The elliptic curve $y^2+y=x^3+u$ over
$\mathbb F_4=\mathbb F_2(u)$, $u^2=u+1$, has only the point at infinity.

Source: Kiran S. Kedlaya, UCSD Math 204C, Spring 2015, *More about zeta functions for
function fields*, Theorem 1 and the class-number-one application, pp. 1–2,
<https://kskedlaya.org/math204c-spr15/function-field2.pdf#page=2>.
The equality analysis and the example $y^2+y=x^3+u$ are derived here. -/
public theorem weil_class_number_one_boundary {q g h : ℕ} (hq : 2 ≤ q) (hg : 0 < g)
    (α : Fin (2 * g) → ℂ) (weil : ∀ i, ‖α i‖ = Real.sqrt q)
    (classNumber : (h : ℂ) = ∏ i, (1 - α i)) :
    (Real.sqrt q - 1)^(2 * g) ≤ h ∧ (h : ℝ) ≤ (Real.sqrt q + 1)^(2 * g) ∧
    (h = 1 → q ≤ 4) ∧ (h = 1 → q = 4 → (∀ i, α i = 2) ∧
      (∀ N : ℕ, (N : ℂ) = q + 1 - ∑ i, α i → g = 1)) ∧
    (∃ u : GaloisField 2 2, u^2 + u + 1 = 0 ∧
      (⟨0,0,1,0,u⟩ : WeierstrassCurve _).IsElliptic ∧
      ∀ P : (⟨0,0,1,0,u⟩ : WeierstrassCurve _).toAffine.Point, P = .zero) := by
  classical
  have sq := Real.sq_sqrt (show 0≤(q:ℝ) by positivity)
  have root := Real.sqrt_nonneg (q:ℝ)
  have r1 : 1 ≤ Real.sqrt q := by
    have hq' : (2:ℝ)≤q := by exact_mod_cast hq
    nlinarith
  have prod : (h:ℝ) = ∏ i, ‖1-α i‖ := by simpa using congrArg norm classNumber
  have low (i) : Real.sqrt q-1 ≤ ‖1-α i‖ := by
    simpa [← weil i,norm_sub_rev] using (norm_sub_norm_le (α i) (1:ℂ))
  have up (i) : ‖1-α i‖ ≤ Real.sqrt q+1 := by simpa [weil i,add_comm] using norm_sub_le (1:ℂ) (α i)
  have lo : (Real.sqrt q - 1)^(2 * g) ≤ h := by
    rw [prod]; calc
      _ = ∏ _i : Fin (2 * g), (Real.sqrt q-1) := by simp
      _ ≤ _ := by gcongr with i; exact low i
  have hi : (h:ℝ) ≤ (Real.sqrt q + 1)^(2 * g) := by
    rw [prod]; calc
      _ ≤ ∏ _i : Fin (2 * g), (Real.sqrt q+1) := by gcongr with i; exact up i
      _ = _ := by simp
  refine ⟨lo,hi,?_,?_,witness⟩
  · rintro rfl; by_contra! bad
    have q4 : (4:ℝ)<q := by exact_mod_cast bad
    have gt : 1 < Real.sqrt q-1 := by nlinarith
    have := one_lt_pow₀ gt (by omega : 2 * g ≠ 0); norm_num at lo; linarith
  · rintro rfl rfl
    norm_num at low weil prod
    have all (i) : ‖1-α i‖=1 := by
      have hrest : 1 ≤ ∏ j ∈ univ.erase i, ‖1-α j‖ := by
        calc 1 = ∏ _j ∈ univ.erase i, (1:ℝ) := by simp
             _ ≤ _ := by gcongr with j; exact low j
      have H := Finset.mul_prod_erase univ (fun j ↦ ‖1-α j‖) (mem_univ i)
      rw [←prod] at H; nlinarith [low i,mul_nonneg (sub_nonneg.mpr (low i)) (sub_nonneg.mpr hrest)]
    have roots (i) : α i = 2 := by
      have H := Complex.sq_norm (α i); have J := Complex.sq_norm (1-α i)
      rw [weil] at H; rw [all] at J
      simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.one_re,Complex.one_im] at H J
      apply Complex.ext <;> norm_num <;> nlinarith [sq_nonneg (α i).im]
    refine ⟨roots,?_⟩; intro N hn
    simp only [roots,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
      Nat.cast_ofNat] at hn
    have re := congrArg Complex.re hn; norm_num at re
    have gpos : (1:ℝ) ≤ g := by exact_mod_cast hg
    have Npos : 0 ≤ (N:ℝ) := by positivity
    have : (g:ℝ)<2 := by linarith
    exact_mod_cast (show (g:ℝ)=1 by norm_cast at *; omega)

end
end MetaMathlibExt
