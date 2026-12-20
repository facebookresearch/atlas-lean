/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PosDef.GreedyMinima
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prove the sharp planar Hermite constant

## References

* P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf), 2015, §9.5, Lemma 9.12, Theorem 9.13 and Corollary 9.14, pp. 48–49.
-/

namespace Matrix

private def q (A B C x y : ℝ) := A*x^2 + 2*B*x*y + C*y^2

private lemma q_eval {Y : Matrix (Fin 2) (Fin 2) ℝ} (h : Y.IsHermitian) (v : Fin 2 → ℝ) :
    v ⬝ᵥ Y *ᵥ v = q (Y 0 0) (Y 0 1) (Y 1 1) (v 0) (v 1) := by
  have hs : Y 1 0 = Y 0 1 := by simpa using h.apply 0 1
  simp [dotProduct, mulVec, Fin.sum_univ_two, q, hs]; ring

private lemma primitive_min {A B C m : ℝ} (hm : 0 < m) {x y : ℤ}
    (hxy : x ≠ 0 ∨ y ≠ 0) (he : q A B C x y = m)
    (hmin : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → m ≤ q A B C i j) : Int.gcd x y = 1 := by
  have h₀ : Int.gcd x y ≠ 0 := fun e ↦ by obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp e; simp at hxy
  by_contra! hn
  have hg : 1 < Int.gcd x y := by omega
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left x y
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right x y
  have hne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! H; simp only [H.1, H.2, mul_zero] at hu hv
    exact hxy.elim (· hu) (· hv)
  have hle := hmin u v hne
  have hmul : m = (Int.gcd x y : ℝ)^2 * q A B C u v := by
    calc m = q A B C x y := he.symm
         _ = _ := by
           nth_rw 1 [hu]
           conv_lhs => arg 5; rw [hv]
           unfold q; push_cast; ring
  have hgr : 1 < (Int.gcd x y : ℝ) := by exact_mod_cast hg
  have HH := mul_lt_mul_of_pos_right (show (1 : ℝ) < (Int.gcd x y : ℝ)^2 by nlinarith)
    (lt_of_lt_of_le hm hle)
  linarith

private lemma reduced_bound {A B C m : ℝ} (hm : 0 < m) {x y : ℤ}
    (hxy : x ≠ 0 ∨ y ≠ 0) (he : q A B C x y = m)
    (hmin : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → m ≤ q A B C i j) : 3*m^2 ≤ 4*(A*C-B^2) := by
  have hg := primitive_min hm hxy he hmin
  let u := -Int.gcdB x y; let v := Int.gcdA x y
  have hdet : x*v-y*u = 1 := by
    have h := Int.gcd_eq_gcd_ab x y; rw [hg, Nat.cast_one] at h; dsimp [u,v]; linear_combination -h
  let dot (i j : ℝ) := A*x*i+B*(x*j+y*i)+C*y*j
  let t := round (dot u v/m)
  let U := u - t*x; let V := v - t*y
  have hD : x*V-y*U = 1 := by dsimp [U,V]; linear_combination hdet
  have hm' := hmin U V (by by_contra! H; simp [H.1,H.2] at hD)
  have hd : dot U V = dot u v - t*m := by
    dsimp [U,V,dot]; push_cast; unfold q at he; linear_combination -t*he
  have ⟨hl,hh⟩ := abs_le.mp (abs_sub_round (dot u v/m))
  change -(1/2 : ℝ) ≤ dot u v / m - (t : ℝ) at hl
  change dot u v / m - (t : ℝ) ≤ 1/2 at hh
  have hl' := (le_div_iff₀ hm).mp (show (t : ℝ)-1/2 ≤ dot u v/m by linarith)
  have hh' := (div_le_iff₀ hm).mp (show dot u v/m ≤ (t : ℝ)+1/2 by linarith)
  have hsq := mul_nonneg (show 0 ≤ m/2-dot U V by linarith) (show 0 ≤ m/2+dot U V by linarith)
  have detR : (x : ℝ)*V-(y : ℝ)*U = 1 := by exact_mod_cast hD
  have id : m*q A B C U V - (dot U V)^2 = A*C-B^2 := by
    calc m*q A B C U V - (dot U V)^2 = (A*C-B^2)*((x : ℝ)*V-(y : ℝ)*U)^2 := by
          rw [← he]; unfold dot q; ring
         _ = _ := by rw [detR]; ring
  nlinarith only [id,hsq,mul_le_mul_of_nonneg_left hm' hm.le]

private lemma first_le {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.PosDef) :
    3 * (hY.succMin 0)^2 ≤ 4*Y.det := by
  let v := hY.greedyMinVec 0
  let m := hY.succMin 0
  have hm : 0 < m := hY.succMin_pos 0
  have he : q (Y 0 0) (Y 0 1) (Y 1 1) (v 0) (v 1) = m :=
    (q_eval hY.isHermitian (Int.cast ∘ v)).symm
  have hn : v 0 ≠ 0 ∨ v 1 ≠ 0 := by by_contra! H; simp [H.1,H.2,q] at he; linarith
  have hmin (i j : ℤ) (hne : i ≠ 0 ∨ j ≠ 0) : m ≤ q (Y 0 0) (Y 0 1) (Y 1 1) i j := by
    have hz : (![i,j] : Fin 2 → ℤ) ≠ 0 := by
      intro e; exact hne.elim (· (congrFun e 0)) (· (congrFun e 1))
    have hh := hY.isGreedyMinima_greedyMinVec.le_of_ne_zero (by decide : 0 < 2) hz
    rw [q_eval hY.isHermitian (Int.cast ∘ ![i,j])] at hh
    exact hh
  have hs : Y 1 0 = Y 0 1 := by simpa using hY.isHermitian.apply 0 1
  rw [det_fin_two,hs]; simpa only [pow_two] using reduced_bound hm hn he hmin

/-- **The planar Hermite constant.** Among real positive-definite binary Gram matrices,
the greatest ratio of the first nonzero integer quadratic minimum to the square root
of the determinant is $2/\sqrt3$. The hexagonal form $x^2+xy+y^2$ attains the ratio.

Source: P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf), 2015, §9.5, Lemma 9.12, Theorem 9.13 and Corollary 9.14, pp. 48–49. -/
public theorem isGreatest_planar_hermite_invariant :
    IsGreatest {r : ℝ | ∃ (Y : Matrix (Fin 2) (Fin 2) ℝ) (hY : Y.PosDef),
      r = hY.succMin 0 / Real.sqrt Y.det} (2 / Real.sqrt 3) := by
  let Y : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1/2; 1/2, 1]
  have hs : Y.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hval (v : Fin 2 → ℝ) : v ⬝ᵥ Y *ᵥ v = (v 0)^2+v 0*v 1+(v 1)^2 := by
    rw [q_eval hs]; dsimp [q,Y]; ring
  have hY : Y.PosDef := by
    apply posDef_iff_dotProduct_mulVec.mpr; refine ⟨hs,fun v hv ↦ ?_⟩
    rw [star_trivial, hval]; by_contra! H
    have hz : v 0 = 0 ∧ v 1 = 0 := by
      constructor <;> nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
    apply hv; funext i; fin_cases i <;> simp [hz]
  have hdet : Y.det = 3/4 := by rw [det_fin_two]; norm_num [Y]
  have hmin : hY.succMin 0 = 1 := by
    have hle := hY.isGreedyMinima_greedyMinVec.le_of_ne_zero (by decide : 0 < 2)
      (y := ![1,0]) (fun h ↦ one_ne_zero (congrFun h 0))
    change hY.succMin 0 ≤ _ at hle; rw [hval] at hle
    have hupper : hY.succMin 0 ≤ 1 := by simpa using hle
    apply le_antisymm hupper
    have hp := hY.succMin_pos 0
    let v := hY.greedyMinVec 0
    have he : hY.succMin 0 = ((v 0^2+v 0*v 1+v 1^2 : ℤ) : ℝ) := by
      change (Int.cast ∘ v : Fin 2 → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v) = _
      rw [hval]; push_cast; rfl
    rw [he] at hp ⊢; exact_mod_cast (by exact_mod_cast hp : 0 < v 0^2+v 0*v 1+v 1^2)
  constructor
  · refine ⟨Y,hY,?_⟩
    have h₄ : Real.sqrt 4 = 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_nonneg 4]
    rw [hmin, hdet, Real.sqrt_div (by norm_num), h₄]
    ring
  · rintro r ⟨M,hM,rfl⟩
    have h := first_le hM
    have hd := hM.det_pos; have h0 := hM.succMin_pos 0
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hd) (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (hM.succMin 0 * Real.sqrt 3)^2 ≤ (2*Real.sqrt M.det)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; nlinarith
    nlinarith only [hsq, Real.sqrt_nonneg M.det, mul_nonneg h0.le (Real.sqrt_nonneg 3)]

end Matrix
