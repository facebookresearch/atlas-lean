/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import MathlibExt.NumberTheory.PrimeCounting.WeightedLargeSieve
import MathlibExt.Analysis.Fourier.FiniteAbelianUncertainty
import Mathlib.Tactic

/-!
# A bilinear estimate on a rectangular mesh

Separate a primitive character modulo `q > 0` from a real drift `β`. On a rectangle with
positive side lengths `P,M`, use `J ≥ 2(1 + |βPM|)` cells per side. Approximate each
coordinate by a left endpoint to within a cell width and bound the absolute weight in each
cell and residue class. Plancherel on the residues and the large sieve on the cells act on
separate coordinates.
-/

open Finset
open scoped FourierTransform
open MathlibExt.NumberTheory.PrimeCounting
open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted
open MathlibExt.Analysis.Fourier.FiniteAbelianUncertainty

namespace MathlibExt.NumberTheory.PrimeClosure

variable {J q : ℕ} [NeZero q]

private theorem separated {b : ℝ} (hb : 0 < |b|) (hj : 2 * |b| ≤ J)
    (x y : Fin J) (hxy : x ≠ y) :
    |b| / (J : ℝ) ^ 2 ≤
      ‖((b * x.val / (J : ℝ) ^ 2 - b * y.val / (J : ℝ) ^ 2 : ℝ) : AddCircle (1 : ℝ))‖ := by
  have hp : (0 : ℝ) < J := by linarith
  have hx : (x.val : ℝ) < J := by exact_mod_cast x.isLt
  have hy : (y.val : ℝ) < J := by exact_mod_cast y.isLt
  have hi : x.val ≠ y.val := fun e => hxy (Fin.ext e)
  have hh : 1 ≤ |(x.val : ℝ) - y.val| := by
    rcases lt_or_gt_of_ne hi with h | h
    · have : (x.val : ℝ) + 1 ≤ y.val := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_trans (by linarith : (1 : ℝ) ≤ -((x.val : ℝ) - y.val)) (neg_le_abs _)
    · have : (y.val : ℝ) + 1 ≤ x.val := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_trans (by linarith : (1 : ℝ) ≤ (x.val : ℝ) - y.val) (le_abs_self _)
  have hu : |(x.val : ℝ) - y.val| ≤ J :=
    abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) x.val],
      by linarith [Nat.cast_nonneg (α := ℝ) y.val]⟩
  rw [← sub_div, ← mul_sub, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr]
  · rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (J : ℝ))]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  · rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (J : ℝ)), abs_one,
      div_le_iff₀ (by positivity : 0 < (J : ℝ) ^ 2)]
    nlinarith

private noncomputable def kernel (b : ℝ) (i j : Fin J) : ℂ :=
  𝐞 (j.val * (b * i.val / (J : ℝ) ^ 2))

private theorem cell_bound (b : ℝ) (hj : 2 * (1 + |b|) ≤ J) (g : Fin J → ℂ) :
    ∑ i : Fin J, ‖∑ j, kernel b i j * g j‖ ^ 2 ≤
      4 * (J : ℝ) ^ 2 / (1 + |b|) * ∑ j, ‖g j‖ ^ 2 := by
  have hJ : (0 : ℝ) < J := by linarith [abs_nonneg b]
  have hpos : 0 < 1 + |b| := by positivity
  rcases le_total |b| 1 with h | h
  · have hc : (J : ℝ) ^ 2 ≤ 4 * (J : ℝ) ^ 2 / (1 + |b|) := by
      rw [le_div_iff₀ hpos]
      nlinarith [mul_nonneg (sq_nonneg (J : ℝ)) (sub_nonneg.mpr h)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
    have ht (i : Fin J) : ‖∑ j, kernel b i j * g j‖ ^ 2 ≤
        (J : ℝ) * ∑ j, ‖g j‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      simpa [kernel, norm_mul] using
        sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin J => (1 : ℝ)) (fun j => ‖g j‖)
    refine (sum_le_sum (s := univ) fun i _ => ht i).trans ?_
    simp [sq, mul_assoc]
  · have hb : 0 < |b| := by linarith
    have hp : 0 < |b| / (J : ℝ) ^ 2 := by positivity
    let a (n : ℕ) := if hn : n < J then g ⟨n, hn⟩ else 0
    have hs := weightedLargeSieve J (fun i : Fin J => b * i.val / (J : ℝ) ^ 2)
      (fun _ => |b| / (J : ℝ) ^ 2) a (fun _ => hp)
      (fun i j hij => separated hb (by linarith) i j hij)
    rw [← mul_sum, inv_mul_le_iff₀ (by positivity : 0 < (J : ℝ) + 3 / (2 * (|b| / (J : ℝ) ^ 2)))]
      at hs
    simp_rw [← Fin.sum_univ_eq_sum_range] at hs
    have hc : (J : ℝ) + 3 / (2 * (|b| / (J : ℝ) ^ 2)) ≤
        4 * (J : ℝ) ^ 2 / (1 + |b|) := by
      have h₁ : (J : ℝ) ≤ (J : ℝ) ^ 2 / (1 + |b|) := by
        rw [le_div_iff₀ hpos]
        nlinarith
      have h₂ : 3 / (2 * (|b| / (J : ℝ) ^ 2)) ≤ 3 * (J : ℝ) ^ 2 / (1 + |b|) := by
        field_simp
        nlinarith
      linarith [show 4 * (J : ℝ) ^ 2 / (1 + |b|) =
        (J : ℝ) ^ 2 / (1 + |b|) + 3 * (J : ℝ) ^ 2 / (1 + |b|) by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
    simpa [kernel, a, Real.fourierChar_apply, mul_comm (g _)] using hs

private theorem tensor (ψ : AddChar (ZMod q) ℂ) (hψ : ψ.IsPrimitive)
    (A B : Fin J → ZMod q → ℂ) (b : ℝ) (hj : 2 * (1 + |b|) ≤ J) :
    ‖∑ i, ∑ r, A i r * (∑ j, kernel b i j * ∑ s, ψ (r * s) * B j s)‖ ^ 2 ≤
      (∑ i, ∑ r, ‖A i r‖ ^ 2) *
        (4 * (J : ℝ) ^ 2 / (1 + |b|) * (q * ∑ j, ∑ s, ‖B j s‖ ^ 2)) := by
  classical
  let U (j : Fin J) (r : ZMod q) := ∑ s, ψ (r * s) * B j s
  have hu (j : Fin J) : ∑ r, ‖U j r‖ ^ 2 ≤ q * ∑ s, ‖B j s‖ ^ 2 := by
    have h := sum_norm_sq_dftFun (B j)
    rw [ZMod.card] at h
    rw [← h]
    change ∑ r, ‖dftFun (B j) (ψ.mulShift r)‖ ^ 2 ≤ _
    rw [← Finset.sum_image (AddChar.to_mulShift_inj_of_isPrimitive hψ).injOn (s := univ)
      (f := fun χ => ‖dftFun (B j) χ‖ ^ 2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  let V (i : Fin J) (r : ZMod q) := ∑ j, kernel b i j * U j r
  have hv : ∑ i, ∑ r, ‖V i r‖ ^ 2 ≤
      4 * (J : ℝ) ^ 2 / (1 + |b|) * (q * ∑ j, ∑ s, ‖B j s‖ ^ 2) := by
    rw [sum_comm]
    refine (sum_le_sum (s := univ) fun r _ => cell_bound b hj (fun j => U j r)).trans ?_
    rw [← mul_sum, sum_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum]
    exact sum_le_sum fun j _ => hu j
  let a (p : Fin J × ZMod q) := A p.1 p.2
  let v (p : Fin J × ZMod q) := V p.1 p.2
  have h : ‖∑ p, a p * v p‖ ^ 2 ≤ (∑ p, ‖a p‖ ^ 2) * (∑ p, ‖v p‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp_rw [norm_mul]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  simp only [Fintype.sum_prod_type, a, v] at h
  exact h.trans (mul_le_mul_of_nonneg_left hv (by positivity))

private noncomputable def bucket (S : Finset ℕ) (f : ℕ → ℂ) (u : ℕ → Fin J)
    (i : Fin J) (r : ZMod q) : ℂ :=
  ∑ x ∈ S with (u x, (x : ZMod q)) = (i, r), f x

private theorem group_sum (S : Finset ℕ) (f : ℕ → ℂ) (u : ℕ → Fin J)
    (w : Fin J → ZMod q → ℂ) :
    (∑ i, ∑ r, bucket S f u i r * w i r) = ∑ x ∈ S, f x * w (u x) x := by
  have h := S.sum_fiberwise (fun x => (u x, (x : ZMod q))) (fun x => f x * w (u x) x)
  rw [Fintype.sum_prod_type] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun i _ => sum_congr rfl fun r _ => ?_
  rw [bucket, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (mem_filter.mp hx).2
  rw [h₁, h₂]

private theorem group_box (S T : Finset ℕ) (f g : ℕ → ℂ) (u v : ℕ → Fin J)
    (ψ : AddChar (ZMod q) ℂ) (b : ℝ) :
    (∑ x ∈ S, ∑ y ∈ T, f x * g y * ψ (x * y) * kernel b (u x) (v y)) =
      ∑ i, ∑ r, bucket S f u i r *
        (∑ j, kernel b i j * ∑ s, ψ (r * s) * bucket T g v j s) := by
  rw [group_sum S f u (fun i r => ∑ j, kernel b i j *
    ∑ s, ψ (r * s) * bucket T g v j s)]
  refine sum_congr rfl fun x _ => ?_
  have h := group_sum T g v (fun j (s : ZMod q) => ψ ((x : ZMod q) * s) * kernel b (u x) j)
  have he : (∑ j, kernel b (u x) j * ∑ s, ψ (x * s) * bucket T g v j s) =
      ∑ y ∈ T, g y * (ψ (x * y) * kernel b (u x) (v y)) := by
    refine Eq.trans ?_ h
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [he, mul_sum]
  exact sum_congr rfl fun y _ => by ring

/-- The chord bound for the real Fourier character at two real arguments,
from `Real.norm_exp_I_mul_ofReal_sub_one_le`. -/
public theorem norm_fourierChar_sub_le (x y : ℝ) :
    ‖(𝐞 x : ℂ) - 𝐞 y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : (𝐞 x : ℂ) = 𝐞 (x - y) * (𝐞 y : ℂ) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_add_cancel]
  rw [h, ← sub_one_mul, norm_mul, Circle.norm_coe, mul_one, Real.fourierChar_apply,
    mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]


private theorem freeze {x y P M β : ℝ} (hp : 0 < P) (hm : 0 < M) (hj : (0 : ℝ) < J)
    (i j : Fin J) (hy : |y| ≤ M)
    (hx : |x - P * i.val / J| ≤ P / J) (hz : |y - M * j.val / J| ≤ M / J) :
    ‖(𝐞 (β * x * y) : ℂ) - kernel (β * P * M) i j‖ ≤
      4 * Real.pi * |β * P * M| / J := by
  let a := P * i.val / J
  let c := M * j.val / J
  have ha : |a| ≤ P := by
    have hi : (i.val : ℝ) ≤ J := by exact_mod_cast i.isLt.le
    rw [abs_of_nonneg (show 0 ≤ a by unfold a; positivity)]
    exact (div_le_iff₀ hj).mpr (by gcongr)
  have h : |x * y - a * c| ≤ P / J * M + P * (M / J) := by
    rw [show x * y - a * c = (x - a) * y + a * (y - c) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hx hy (abs_nonneg _) (by positivity))
      (mul_le_mul ha hz (abs_nonneg _) hp.le)
  refine (norm_fourierChar_sub_le _ _).trans ?_
  rw [show β * x * y - j.val * (β * P * M * i.val / (J : ℝ) ^ 2) =
      β * (x * y - a * c) by unfold a c; ring, abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (abs_nonneg _))
    (by positivity : 0 ≤ 2 * Real.pi)).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hm]
  exact le_of_eq (by ring)

private theorem bucket_squares (S : Finset ℕ) (f : ℕ → ℂ) (u : ℕ → Fin J)
    {A : ℝ} (h : ∀ i r, (∑ x ∈ S with (u x, (x : ZMod q)) = (i, r), ‖f x‖) ≤ A) :
    ∑ i, ∑ r : ZMod q, ‖bucket S f u i r‖ ^ 2 ≤ A * ∑ x ∈ S, ‖f x‖ := by
  rw [← S.sum_fiberwise (fun x => (u x, (x : ZMod q))) (fun x => ‖f x‖),
    Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [sq]
  have h₁ : ‖bucket S f u i r‖ ≤ ∑ x ∈ S with (u x, (x : ZMod q)) = (i, r), ‖f x‖ :=
    norm_sum_le _ _
  exact mul_le_mul (h₁.trans (h i r)) h₁ (norm_nonneg _) ((norm_nonneg _).trans (h₁.trans (h i r)))

/-- For a positive modulus `q`, a primitive additive character `ψ` modulo `q`
and real drift `β`, bound the bilinear sum over finite sets of naturals in
`[0,P] × [0,M]` with positive side lengths. The maps `u,v` approximate the
coordinates by the left endpoints of `J` equal cells to within one cell
width. Assume `J ≥ 2(1 + |βPM|)`, and bound the sums of absolute weights
in each cell and residue class by `A,D`, respectively.
The square root term comes from the two transforms, the other term from
replacing both coordinates by the cell endpoints. -/
public theorem mesh_bound (S T : Finset ℕ) (f g : ℕ → ℂ) (u v : ℕ → Fin J)
    (ψ : AddChar (ZMod q) ℂ) (hψ : ψ.IsPrimitive) {P M β A D : ℝ}
    (hp : 0 < P) (hm : 0 < M) (hj : 2 * (1 + |β * P * M|) ≤ J)
    (hu : ∀ x ∈ S, (x : ℝ) ≤ P ∧ |(x : ℝ) - P * (u x).val / J| ≤ P / J)
    (hv : ∀ y ∈ T, (y : ℝ) ≤ M ∧ |(y : ℝ) - M * (v y).val / J| ≤ M / J)
    (hf : ∀ i r, (∑ x ∈ S with (u x, (x : ZMod q)) = (i, r), ‖f x‖) ≤ A)
    (hg : ∀ j s, (∑ y ∈ T with (v y, (y : ZMod q)) = (j, s), ‖g y‖) ≤ D) :
    ‖∑ x ∈ S, ∑ y ∈ T, f x * g y * ψ (x * y) * (𝐞 (β * x * y) : ℂ)‖ ≤
      Real.sqrt (4 * q * (J : ℝ) ^ 2 / (1 + |β * P * M|) *
        (A * ∑ x ∈ S, ‖f x‖) * (D * ∑ y ∈ T, ‖g y‖)) +
      4 * Real.pi * |β * P * M| / J * (∑ x ∈ S, ‖f x‖) * ∑ y ∈ T, ‖g y‖ := by
  let b := β * P * M
  have hJ : (0 : ℝ) < J := by linarith [abs_nonneg (β * P * M)]
  let G := ∑ x ∈ S, ∑ y ∈ T, f x * g y * ψ (x * y) * kernel b (u x) (v y)
  refine (norm_le_norm_add_norm_sub G _).trans (add_le_add ?_ ?_)
  · apply Real.le_sqrt_of_sq_le
    unfold G
    rw [group_box]
    refine (tensor ψ hψ _ _ b hj).trans ?_
    have h₁ := bucket_squares S f u hf
    have h₂ := bucket_squares T g v hg
    have hA := le_trans (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) h₁
    calc
      _ ≤ (A * ∑ x ∈ S, ‖f x‖) * (4 * (J : ℝ) ^ 2 / (1 + |b|) *
          (q * (D * ∑ y ∈ T, ‖g y‖))) := by gcongr
      _ = _ := by unfold b; ring
  · unfold G
    rw [norm_sub_rev, ← sum_sub_distrib, mul_sum S, sum_mul]
    refine norm_sum_le_of_le _ fun x hx => ?_
    rw [← sum_sub_distrib, mul_sum]
    refine norm_sum_le_of_le _ fun y hy => ?_
    rw [← mul_sub, norm_mul, norm_mul, ψ.norm_apply, mul_one, norm_mul]
    have hy' : |(y : ℝ)| ≤ M := by simpa using (hv y hy).1
    refine (mul_le_mul_of_nonneg_left
      (freeze (β := β) hp hm hJ (u x) (v y) hy' (hu x hx).2 (hv y hy).2)
      (by positivity : 0 ≤ ‖f x‖ * ‖g y‖)).trans ?_
    exact le_of_eq (by ring)

end MathlibExt.NumberTheory.PrimeClosure
