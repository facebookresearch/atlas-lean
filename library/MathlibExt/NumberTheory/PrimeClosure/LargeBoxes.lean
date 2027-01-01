/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.GeometricCover
import MathlibExt.NumberTheory.PrimeCounting.WeightedLargeSieve
import Mathlib.Tactic

/-!
# Bilinear sums for large denominators

For a reduced rational `r` with `|θ-r| ≤ 1/r.den²`, split the first side into intervals of
length half the denominator. Differences within each interval give separated frequencies on
the circle. The large sieve then controls the second moment.
-/

open Finset Real MathlibExt.NumberTheory.PrimeCounting
open scoped FourierTransform

namespace MathlibExt.NumberTheory.PrimeClosure

variable {Y P M θ : ℝ} {r : ℚ} {S T : Finset ℕ}

private noncomputable def block (r : ℚ) (x : ℕ) := ⌊2 * (x : ℝ) / r.den⌋₊

private theorem block_sep (hr : |θ - r| * (r.den : ℝ) ^ 2 ≤ 1)
    {x y : ℕ} (h : block r x = block r y) (hne : x ≠ y) :
    1 / (2 * (r.den : ℝ)) ≤ ‖((θ * x - θ * y : ℝ) : UnitAddCircle)‖ := by
  have hq : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have aux (i j : ℕ) (he : block r i = block r j) (hij : j < i) :
      1 / (2 * (r.den : ℝ)) ≤ ‖((θ * i - θ * j : ℝ) : UnitAddCircle)‖ := by
    have hf := Nat.lt_floor_add_one (2 * (i : ℝ) / r.den)
    unfold block at he
    rw [he] at hf
    have ht := hf.trans_le (add_le_add_left
      (Nat.floor_le (by positivity : 0 ≤ 2 * (j : ℝ) / r.den)) _)
    rw [← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ hq, one_mul] at ht
    rw [← mul_sub, ← Nat.cast_sub hij.le]
    apply phase_separation hr (Nat.sub_pos_of_lt hij)
    exact_mod_cast (show (2 : ℝ) * ↑(i - j) ≤ r.den by
      rw [Nat.cast_sub hij.le]; linarith)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [← norm_neg, ← AddCircle.coe_neg, neg_sub]
    exact aux y x h.symm hlt
  exact aux x y h hlt

private noncomputable def inner (T : Finset ℕ) (θ : ℝ) (x : ℕ) : ℂ :=
  ∑ y ∈ T, (𝐞 (θ * x * y) : ℂ)

private theorem block_bound (hr : |θ - r| * (r.den : ℝ) ^ 2 ≤ 1)
    (hm : 0 < M) (ht : Side Y M T)
    (hs : ∀ x ∈ S, ∀ y ∈ S, block r x = block r y) :
    ∑ x ∈ S, ‖inner T θ x‖ ^ 2 ≤ (M + 4 * r.den) * T.card := by
  let a (n : ℕ) : ℂ := if n ∈ T then 1 else 0
  let K := ⌊M⌋₊ + 1
  let δ := 1 / (2 * (r.den : ℝ))
  have hq : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hδ : 0 < δ := by unfold δ; positivity
  have hk : (range K).filter (· ∈ T) = T := by
    ext y
    simp only [K, mem_filter, mem_range, Nat.lt_succ_iff]
    exact and_iff_right_of_imp fun hy => Nat.le_floor (ht y hy).2.2
  have ha : ∑ n ∈ range K, ‖a n‖ ^ 2 = (T.card : ℝ) := by
    simp only [a, apply_ite norm, ite_pow, norm_zero, norm_one, one_pow,
      zero_pow (by decide : 2 ≠ 0), ← sum_filter, hk]
    simp
  have he (x : S) : (∑ n ∈ range K, a n *
      Complex.exp (((2 * π * (n * (θ * x.val)) : ℝ) : ℂ) * Complex.I)) =
      inner T θ x.val := by
    simp only [a, ite_mul, one_mul, zero_mul, ← sum_filter, hk, inner, fourierChar_apply]
    exact sum_congr rfl fun n _ => by rw [mul_comm (n : ℝ)]
  have h := weightedLargeSieve K (fun x : S => θ * x.val) (fun _ => δ) a (fun _ => hδ)
    (fun x y hxy => block_sep hr (hs x x.property y y.property) (Subtype.val_injective.ne hxy))
  rw [← mul_sum, inv_mul_le_iff₀ (by positivity : 0 < (K : ℝ) + 3 / (2 * δ)), ha] at h
  simp_rw [he] at h
  rw [← sum_attach]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show 3 / (2 * δ) = 3 * r.den by unfold δ; field_simp]
  have h₁ : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  unfold K
  push_cast
  linarith [Nat.floor_le hm.le]

private theorem second_moment (hr : |θ - r| * (r.den : ℝ) ^ 2 ≤ 1)
    (hp : 0 < P) (hm : 0 < M) (hs : Side Y P S) (ht : Side Y M T) :
    ∑ x ∈ S, ‖inner T θ x‖ ^ 2 ≤
      (2 * P / r.den + 1) * ((M + 4 * r.den) * T.card) := by
  let K := ⌊2 * P / r.den⌋₊ + 1
  have hk (x) (hx : x ∈ S) : block r x ∈ range K := mem_range.mpr
    (Nat.lt_succ_iff.mpr (Nat.floor_mono (by gcongr; exact (hs x hx).2.2)))
  rw [← sum_fiberwise_of_maps_to hk]
  have h (j : ℕ) (_ : j ∈ range K) := block_bound (S := S.filter fun x => block r x = j)
    hr hm ht (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  refine (sum_le_sum h).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  unfold K
  push_cast
  exact mul_le_mul_of_nonneg_right (by gcongr; exact Nat.floor_le (by positivity)) (by positivity)

private theorem side_card (hs : Side Y P S) (hp : 0 < P) : (S.card : ℝ) ≤ P := by
  have h : S ⊆ Ioc 0 ⌊P⌋₊ := fun x hx =>
    mem_Ioc.mpr ⟨(hs x hx).1.pos, Nat.le_floor (hs x hx).2.2⟩
  have he := card_le_card h
  rw [Nat.card_Ioc, Nat.sub_zero] at he
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le hp.le)

private theorem scale {q X N : ℝ} (hx : 1 ≤ X) (hp : X ≤ P) (hm : X ≤ M)
    (hq : X ≤ q) (hu : q * X ≤ N) (hb : P * M ≤ 2 * N) :
    (2 * P / q + 1) * (M + 4 * q) ≤ 32 * N / X := by
  have hx₀ : 0 < X := by linarith
  have hp₀ : 0 < P := by linarith
  have hm₀ : 0 < M := by linarith
  have hq₀ : 0 < q := by linarith
  have h₁ : P ≤ 2 * N / X := (le_div_iff₀ hx₀).mpr
    ((mul_le_mul_of_nonneg_left hm hp₀.le).trans hb)
  have h₂ : M ≤ 2 * N / X := (le_div_iff₀ hx₀).mpr
    (by rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hp hm₀.le).trans hb)
  have h₃ : q ≤ N / X := (le_div_iff₀ hx₀).mpr hu
  have hn := (mul_pos hq₀ hx₀).trans_le hu
  have h₄ : P * M / q ≤ 2 * N / X := by gcongr
  rw [show (2 * P / q + 1) * (M + 4 * q) =
    2 * (P * M / q) + 8 * P + M + 4 * q by field_simp; ring]
  simp only [mul_div_assoc] at h₁ h₂ h₄ ⊢
  linarith

/-- For `N > 0` and a reduced approximant within the inverse square of
its denominator, let `S,T` be sides of nonunit `Y`-rough numbers through
`P,M`. If `X ≥ 1`, `P,M ≥ X`, `P M ≤ 2 N`, and the denominator is in
`[X,N/X]`, the box sum has norm at most `8 log(2 N) N / √X`. -/
public theorem box_large {N : ℕ} {X : ℝ} (hn : 0 < N)
    (hr : |θ - r| * (r.den : ℝ) ^ 2 ≤ 1)
    (hx : 1 ≤ X) (hp : X ≤ P) (hm : X ≤ M) (hq : X ≤ r.den) (hu : r.den * X ≤ N)
    (hb : P * M ≤ 2 * N) (hs : Side Y P S) (ht : Side Y M T) :
    ‖pairSum (S ×ˢ T) θ‖ ≤ 8 * log (2 * N) * N / √X := by
  have hx₀ : 0 < X := by linarith
  have hp₀ : 0 < P := by linarith
  have hm₀ : 0 < M := by linarith
  have hn₀ : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hlog := log_nonneg (show 1 ≤ 2 * (N : ℝ) by linarith)
  have he : pairSum (S ×ˢ T) θ = ∑ x ∈ S, (ArithmeticFunction.vonMangoldt x : ℂ) *
      inner T θ x := by
    rw [pairSum, sum_product]
    simp only [inner, mul_sum, Nat.cast_mul, mul_assoc]
  have h₁ : ∑ x ∈ S, ‖(ArithmeticFunction.vonMangoldt x : ℂ)‖ ^ 2 ≤
      P * log (2 * N) ^ 2 := by
    have hf (x : ℕ) (hx : x ∈ S) : ‖(ArithmeticFunction.vonMangoldt x : ℂ)‖ ^ 2 ≤
        log (2 * N) ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      refine pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
        (ArithmeticFunction.vonMangoldt_le_log.trans (log_le_log
          (by exact_mod_cast (hs x hx).1.pos) ?_)) _
      exact (hs x hx).2.2.trans ((le_mul_of_one_le_right hp₀.le (by linarith : 1 ≤ M)).trans hb)
    refine (sum_le_sum hf).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (side_card hs hp₀) (sq_nonneg _)
  have h₂ := second_moment hr hp₀ hm₀ hs ht
  rw [← mul_assoc] at h₂
  have h₃ := h₂.trans (mul_le_mul (scale hx hp hm hq hu hb) (side_card ht hm₀)
    (by positivity) (by positivity))
  rw [he, ← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq S _ _).trans
    ((mul_le_mul h₁ h₃ (by positivity) (by positivity)).trans ?_)
  rw [div_pow, sq_sqrt hx₀.le]
  calc
    _ = 32 * N * (P * M) * log (2 * N) ^ 2 / X := by ring
    _ ≤ 32 * N * (2 * N) * log (2 * N) ^ 2 / X := by gcongr
    _ = _ := by ring

end MathlibExt.NumberTheory.PrimeClosure
