/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorAuxiliary
public import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorMesh
import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorInterpolation
import MathlibExt.Analysis.Normed.Algebra.ExponentialLimit

/-!
# Extrapolation on a rational trace grid

For a `K × L` integer array with entries of norm at most `A`, bound its evaluation on
`|x| ≤ X`, `|y| ≤ Y` for `X,Y ≥ 1`. To transfer exact zeros, take a positive integer
`n`, radius `d > 0`, and `X ≥ max 1 (16dn)`. Write `M = K L X^K 2^L A`. Assume
`M L δ ≤ ε`, `ε ≥ 0`, and `M exp(128Ld) ≤ H`.

Use `N` zeros at pairs `(x,y)` with distinct integer abscissas, `|x/n| ≤ d`, `|y| ≤ 2`,
and `|wave(x/n) - y| ≤ δ`. For a nonzero integer `b` with
`|b|^L (H (1/4)^N + ε (4 + 4dn)^N + ε) < 1`, the array vanishes at any pair
satisfying the same bounds with integral abscissa and integral `b y`.
-/

open Finset Real

namespace MetaMathlibExt.Somer

variable {K L : ℕ}

/-- If the entries of a `K × L` integer array have norm at most `A`, its value at
complex `x,y` with `|x| ≤ X` and `|y| ≤ Y` has norm at most `K L X^K Y^L A` whenever
`X ≥ 1` and `Y ≥ 1`. -/
public theorem norm_evaluate_le {a : Fin K × Fin L → ℤ} {A X Y : ℝ}
    (ha : ∀ i, ‖(a i : ℂ)‖ ≤ A) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    {x y : ℂ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) :
    ‖evaluate a x y‖ ≤ (K : ℝ) * L * (X ^ K * Y ^ L * A) := by
  have h (i : Fin K × Fin L) : ‖x ^ i.1.val * y ^ i.2.val * (a i : ℂ)‖ ≤ X ^ K * Y ^ L * A := by
    simp only [norm_mul, norm_pow]
    exact mul_le_mul (mul_le_mul
      ((pow_le_pow_left₀ (norm_nonneg _) hx _).trans (pow_le_pow_right₀ hX i.1.isLt.le))
      ((pow_le_pow_left₀ (norm_nonneg _) hy _).trans (pow_le_pow_right₀ hY i.2.isLt.le))
      (by positivity) (by positivity)) (ha i) (by positivity) (by positivity)
  simpa only [evaluate, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul] using
    norm_sum_le_of_le univ (n := fun _ ↦ X ^ K * Y ^ L * A) (fun i _ ↦ h i)

private lemma evaluate_diff {a : Fin K × Fin L → ℤ} {A X ε : ℝ}
    (ha : ∀ i, ‖(a i : ℂ)‖ ≤ A) (hX : 1 ≤ X)
    {x y z : ℂ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ 2) (hz : ‖z‖ ≤ 2) (he : ‖y - z‖ ≤ ε) :
    ‖evaluate a x y - evaluate a x z‖ ≤
      (K : ℝ) * L * (X ^ K * 2 ^ L * A) * L * ε := by
  have h (i : Fin K × Fin L) :
      ‖x ^ i.1.val * y ^ i.2.val * (a i : ℂ) - x ^ i.1.val * z ^ i.2.val * (a i : ℂ)‖ ≤
      X ^ K * (L * (2 : ℝ) ^ L * ε) * A := by
    have hdiff : ‖y ^ i.2.val - z ^ i.2.val‖ ≤ L * (2 : ℝ) ^ L * ε := by
      refine (NormedSpace.norm_pow_sub_pow_le y z i.2.val).trans ?_
      rw [mul_right_comm]
      have hp : max ‖y‖ ‖z‖ ^ (i.2.val - 1) ≤ (2 : ℝ) ^ L :=
        (pow_le_pow_left₀ (by positivity) (max_le hy hz) _).trans
          (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ _).trans i.2.isLt.le))
      exact mul_le_mul (mul_le_mul (Nat.cast_le.mpr i.2.isLt.le) hp (by positivity)
        (by positivity)) he (norm_nonneg _) (by positivity)
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_pow]
    exact mul_le_mul (mul_le_mul
      ((pow_le_pow_left₀ (norm_nonneg _) hx _).trans (pow_le_pow_right₀ hX i.1.isLt.le))
      hdiff (norm_nonneg _) (by positivity)) (ha i) (norm_nonneg _)
      (by have := (norm_nonneg _).trans he; positivity)
  unfold evaluate
  rw [← sum_sub_distrib]
  refine (norm_sum_le_of_le univ (n := fun _ ↦ X ^ K * (L * (2 : ℝ) ^ L * ε) * A)
    (fun i _ ↦ h i)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul]
  exact le_of_eq (by ring)

private lemma mesh_sep {n : ℕ} (hn : 0 < n) {a b : ℤ} (hab : a ≠ b) :
    1 ≤ (n : ℝ) * ‖(a : ℂ) / n - (b : ℂ) / n‖ := by
  rw [← sub_div, norm_div, Complex.norm_natCast, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0),
    ← Int.cast_sub, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hab)

/-- Let `n` be a positive integer, `d > 0`, `X ≥ max 1 (16dn)`, and `ε ≥ 0`.
For a `K × L` integer array with coefficients bounded in norm by `A`, put
`M = K L X^K 2^L A`. Suppose `M L δ ≤ ε` and `M exp(128Ld) ≤ H`. Assume the array
vanishes at `N` pairs `(x,y)` with distinct integer abscissas, `|x/n| ≤ d`,
`|y| ≤ 2`, and `|wave(x/n) - y| ≤ δ`. Let `b` be a nonzero integer satisfying
`|b|^L (H (1/4)^N + ε (4 + 4dn)^N + ε) < 1`. Then the array also vanishes at
`(u,t)` for any integer `u` and complex `t` satisfying these same three bounds
with `b t = c` for some integer `c`. -/
public theorem extrapolate {ι : Type*} [Fintype ι] (x : ι → ℤ) (y : ι → ℂ)
    {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 < d) (hx : Function.Injective x)
    (hinner : ∀ i, ‖(x i : ℂ) / n‖ ≤ d)
    {a : Fin K × Fin L → ℤ} {X A δ H ε : ℝ} (ha : ∀ i, ‖(a i : ℂ)‖ ≤ A)
    (hX : 1 ≤ X) (hD : (n : ℝ) * (16 * d) ≤ X)
    (he : 0 ≤ ε) (her : (K : ℝ) * L * (X ^ K * 2 ^ L * A) * L * δ ≤ ε)
    (hout : (K : ℝ) * L * (X ^ K * 2 ^ L * A) * exp (L * (8 * (16 * d))) ≤ H)
    (hy : ∀ i, ‖y i‖ ≤ 2) (hδ : ∀ i, ‖wave ((x i : ℂ) / n) - y i‖ ≤ δ)
    (hvan : ∀ i, evaluate a (x i) (y i) = 0)
    {b : ℤ} (hb : b ≠ 0) (hround : ‖(b : ℂ)‖ ^ L *
      (H * (1 / 4) ^ Fintype.card ι + ε * (4 + 4 * d * n) ^ Fintype.card ι + ε) < 1)
    (u : ℤ) (t : ℂ) (hu : ‖(u : ℂ) / n‖ ≤ d) (ht : ‖t‖ ≤ 2)
    (hut : ‖wave ((u : ℂ) / n) - t‖ ≤ δ) (hbt : ∃ c : ℤ, (b : ℂ) * t = c) :
    evaluate a u t = 0 := by
  let f (w : ℂ) := evaluate a (n * w) (wave w)
  have hf : Differentiable ℂ f := by unfold f evaluate wave; fun_prop
  have houter (w : ℂ) (hw : ‖w‖ = 16 * d) : ‖f w‖ ≤ H := by
    have hbnd : 1 ≤ 2 * exp (8 * (16 * d)) :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_exp (by positivity))
    refine (norm_evaluate_le ha hX hbnd (x := (n : ℂ) * w)
      (by rwa [norm_mul, Complex.norm_natCast, hw]) (norm_wave_le hw.le)).trans ?_
    rw [mul_pow, ← exp_nat_mul]
    exact le_trans (le_of_eq (by ring)) hout
  have hnear (p : ℤ) (q : ℂ) (hp : ‖(p : ℂ) / n‖ ≤ d) (hq : ‖q‖ ≤ 2)
      (hpq : ‖wave ((p : ℂ) / n) - q‖ ≤ δ) : ‖f ((p : ℂ) / n) - evaluate a p q‖ ≤ ε := by
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hp' : ‖(p : ℂ)‖ ≤ X := by
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)] at hp
      exact hp.trans ((by nlinarith [Nat.cast_nonneg (α := ℝ) n] : d * n ≤ n * (16 * d)).trans hD)
    unfold f
    rw [mul_div_cancel₀ _ hn']
    exact (evaluate_diff ha hX hp' (norm_wave_node_le p n) hq hpq).trans her
  have hs (i : ι) (_ : i ∈ univ) : ‖f ((x i : ℂ) / n)‖ ≤ ε := by
    simpa only [hvan, sub_zero] using hnear (x i) (y i) (hinner i) (hy i) (hδ i)
  have hz := norm_le_of_separated_nodes univ (fun i ↦ (x i : ℂ) / n) hd (Nat.cast_nonneg n)
    (fun i _ ↦ hinner i) (fun _ _ _ _ hij ↦ mesh_sep hn (hx.ne hij)) hf he houter hs hu
  rw [card_univ] at hz
  refine evaluate_eq_zero_of_small a u hb hbt (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) hround)
  have hh := hnear u t hu ht hut
  rw [norm_sub_rev] at hh
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hh hz).trans_eq (add_comm _ _))

end MetaMathlibExt.Somer
