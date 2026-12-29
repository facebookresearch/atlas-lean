/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.CellCounts
import MathlibExt.NumberTheory.PrimeClosure.MeshInequality
import Mathlib.Tactic

/-!
# Bilinear sums for small denominators

Assume `Counts C` for `C > 0`, `N > 0`, `2 ≤ X ≤ Z`, `r.den ≤ Z` and `|θ-r| r.den N ≤ Z`. For
nonunit `Y`-rough sides through `P,M ≥ Y ≥ Z^14` with `N ≤ P M ≤ 2N`, choose a mesh growing
with the drift. Sifted cell counts bound the absolute weights in each cell and residue class.
-/

open Finset Real
open scoped FourierTransform

namespace MathlibExt.NumberTheory.PrimeClosure

/-- Factor from averaging a phase `θ` on scale `N` with rational part `r`.
It combines the denominator, its totient and the scaled drift `|θ-r| N`. -/
@[expose] public noncomputable def loss (N : ℕ) (θ : ℝ) (r : ℚ) : ℝ :=
  √((r.den : ℝ) / ((1 + |θ - r| * N) * (r.den.totient : ℝ) ^ 2))

private theorem mesh_size {X Z B q : ℝ} (hx : 2 ≤ X) (hz : X ≤ Z) (hq : 1 ≤ q)
    (hu : q ≤ Z) (hb : 0 ≤ B) (ht : B * q ≤ 2 * Z) :
    ∃ J : ℕ, 0 < J ∧ 2 * (1 + B) ≤ J ∧ B / J ≤ 1 / X ∧ q ^ 2 * Z ^ 9 * J ≤ Z ^ 14 := by
  let J := ⌈X * (1 + B)⌉₊
  have hx₀ : 0 < X := by linarith
  have hz₀ : 0 < Z := by linarith
  have hq₀ : 0 < q := by linarith
  have hj : X * (1 + B) ≤ J := Nat.le_ceil _
  have hj₀ : 0 < (J : ℝ) := (by positivity : 0 < X * (1 + B)).trans_le hj
  have h₁ : q * J ≤ Z ^ 3 * 2 := by
    have h₂ : q * J ≤ X * (q + B * q) + q := by
      linarith [mul_le_mul_of_nonneg_left
        (Nat.ceil_lt_add_one (by positivity : 0 ≤ X * (1 + B))).le hq₀.le]
    have h₃ : q + B * q ≤ 3 * Z := by linarith
    have h₄ : 4 * Z ^ 2 ≤ Z ^ 3 * 2 := by
      nlinarith [mul_le_mul_of_nonneg_right
        (by linarith : 2 ≤ Z) (sq_nonneg Z)]
    exact h₂.trans ((add_le_add (mul_le_mul hz h₃ (by positivity) hz₀.le) hu).trans
      (by nlinarith))
  refine ⟨J, by exact_mod_cast hj₀, le_trans (by gcongr) hj,
    (div_le_div_iff₀ hj₀ hx₀).mpr (by linarith), ?_⟩
  calc
    _ = q * (q * J) * Z ^ 9 := by ring
    _ ≤ Z * (Z ^ 3 * 2) * Z ^ 9 := by gcongr
    _ = 2 * Z ^ 13 := by ring
    _ ≤ Z * Z ^ 13 := by gcongr; linarith
    _ = _ := by ring

private theorem simplify_mesh {C P M X Z q φ B b J L : ℝ}
    (hc : 0 < C) (hp : 0 < P) (hm : 0 < M) (hz : 0 < Z)
    (hq : 0 < q) (hφ : 0 < φ) (hb : 0 ≤ b) (hB : b ≤ B)
    (hj : 0 < J) (he : B / J ≤ 1 / X) (hl : 0 ≤ L) :
    √(4 * q * J ^ 2 / (1 + B) *
        ((C * (P / J) / (φ * Z) * L) * (C * P / Z * L)) *
        (C * (M / J) / (φ * Z) * (C * M / Z))) +
      4 * π * B / J * (C * P / Z * L) * (C * M / Z) ≤
      (2 * √(q / ((1 + b) * φ ^ 2)) + 4 * π / X) *
        (C ^ 2 * (P * M) * L / Z ^ 2) := by
  have hb₀ := hb.trans hB
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [← sq_le_sq₀ (by positivity) (by positivity), sq_sqrt (by positivity), mul_pow,
      mul_pow, sq_sqrt (by positivity)]
    calc
      _ = 2 ^ 2 * (q / ((1 + B) * φ ^ 2)) * (C ^ 2 * (P * M) * L / Z ^ 2) ^ 2 := by
        field_simp; ring
      _ ≤ _ := by gcongr
  · calc
      _ = 4 * π * (B / J) * (C ^ 2 * (P * M) * L / Z ^ 2) := by ring
      _ ≤ 4 * π * (1 / X) * (C ^ 2 * (P * M) * L / Z ^ 2) := by gcongr
      _ = _ := by ring

private theorem weight_bound {N : ℕ} {Y P : ℝ} {S : Finset ℕ}
    (hn : 0 < N) (hp : P ≤ 2 * N) (hs : Side Y P S) {A : ℝ}
    {T : Finset ℕ} (ht : T ⊆ S) (ha : (T.card : ℝ) ≤ A) :
    ∑ x ∈ T, ‖(ArithmeticFunction.vonMangoldt x : ℂ)‖ ≤ A * log (2 * N) := by
  have hl := log_nonneg (show 1 ≤ 2 * (N : ℝ) from
    le_trans (by exact_mod_cast hn : (1 : ℝ) ≤ N) (by linarith))
  refine (sum_le_sum (g := fun _ => log (2 * N)) fun x hx => ?_).trans ?_
  · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log.trans (log_le_log
      (by exact_mod_cast (hs x (ht hx)).1.pos) ((hs x (ht hx)).2.2.trans hp))
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ha hl

/-- Assume `C > 0`, `Counts C`, `N > 0`, `2 ≤ X ≤ Z`, `r.den ≤ Z` and
`r.den * |θ-r| * N ≤ Z`. For sides of nonunit `Y`-rough numbers through
`P,M` with `N ≤ P M ≤ 2N` and `P,M ≥ Y ≥ Z^14`, the von Mangoldt
weighted box sum satisfies this bound in terms of `loss N θ r`. -/
public theorem box_small {C : ℝ} (hc : 0 < C) (h : Counts C)
    {N : ℕ} (hn : 0 < N) {X Z P M Y θ : ℝ} {r : ℚ} (hx : 2 ≤ X)
    (hz : X ≤ Z) (hq : (r.den : ℝ) ≤ Z) (hd : |θ - r| * r.den * N ≤ Z)
    (hy : Z ^ 14 ≤ Y) (hp : Y ≤ P) (hm : Y ≤ M) (ha : (N : ℝ) ≤ P * M)
    (hb : P * M ≤ 2 * N) {S T : Finset ℕ} (hs : Side Y P S) (ht : Side Y M T) :
    ‖pairSum (S ×ˢ T) θ‖ ≤ (2 * loss N θ r + 4 * π / X) *
      (C ^ 2 * (2 * N) * log (2 * N) / log Z ^ 2) := by
  let : NeZero r.den := ⟨r.den_ne_zero⟩
  let B := |(θ - r) * P * M|
  have hx₀ : 0 < X := by linarith
  have hz₁ : 1 < Z := by linarith
  have hz₀ : 0 < Z := by linarith
  have hlog := log_pos hz₁
  have hy₁ : Z ≤ Y := (le_self_pow₀ hz₁.le (by decide : 14 ≠ 0)).trans hy
  have hp₀ : 0 < P := hz₀.trans_le (hy₁.trans hp)
  have hm₀ : 1 ≤ M := hz₁.le.trans (hy₁.trans hm)
  have hm₁ : 0 < M := by linarith
  have hφ : (0 : ℝ) < r.den.totient := by exact_mod_cast Nat.totient_pos.mpr r.pos
  have hq₀ : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hl : 0 ≤ log (2 * (N : ℝ)) :=
    log_nonneg (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hn])
  have hp' := (le_mul_of_one_le_right hp₀.le hm₀).trans hb
  have he : B = |θ - r| * (P * M) := by
    unfold B
    rw [mul_assoc, abs_mul, abs_of_pos (mul_pos hp₀ hm₁)]
  have hd' : B * r.den ≤ 2 * Z := by
    rw [he]
    calc
      _ ≤ |θ - r| * (2 * N) * r.den := by gcongr
      _ = 2 * (|θ - r| * r.den * N) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨J, hj, h₁, h₂, h₃⟩ := mesh_size hx hz hq₀ hq (abs_nonneg _) hd'
  obtain ⟨cs, u, hu, hsu⟩ := h.cells hj (by linarith) hq hy₁ (h₃.trans (hy.trans hp)) hs
  obtain ⟨ct, v, hv, htv⟩ := h.cells hj (by linarith) hq hy₁ (h₃.trans (hy.trans hm)) ht
  let f (x : ℕ) : ℂ := ArithmeticFunction.vonMangoldt x
  let g (_ : ℕ) : ℂ := 1
  let ψ := ZMod.stdAddChar (N := r.den) |>.mulShift r.num
  have hf (i s) := weight_bound hn hp' hs (filter_subset ..) (hsu i s)
  have hg (i s) : ∑ y ∈ T with (v y, (y : ZMod r.den)) = (i, s), ‖g y‖ ≤
      C * (M / J) / (r.den.totient * log Z) := by simpa [g] using htv i s
  have he' : pairSum (S ×ˢ T) θ =
      ∑ x ∈ S, ∑ y ∈ T, f x * g y * ψ (x * y) * (𝐞 ((θ - r) * x * y) : ℂ) := by
    rw [pairSum, sum_product]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [split_phase θ r]
    simp only [ψ, f, g, mul_one, AddChar.mulShift_apply, Nat.cast_mul, mul_assoc]
  rw [he']
  have hs' := weight_bound hn hp' hs (Subset.refl _) cs
  have ht' : ∑ y ∈ T, ‖g y‖ ≤ C * M / log Z := by simpa [g] using ct
  have hB : |θ - r| * N ≤ B := he.symm ▸ mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have hB₀ : 0 ≤ B := abs_nonneg _
  refine (mesh_bound S T f g u v ψ (primitive_shift r) hp₀ hm₁ h₁ hu hv hf hg).trans ?_
  refine le_trans ?_ ((simplify_mesh hc hp₀ hm₁ hlog (Nat.cast_pos.mpr r.pos) hφ
    (by positivity) hB (by positivity) h₂ hl).trans ?_)
  · dsimp only [B, f]
    gcongr
  · unfold loss
    gcongr

end MathlibExt.NumberTheory.PrimeClosure
