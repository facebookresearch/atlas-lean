/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.Burgess.ShortInterval
public import MathlibExt.NumberTheory.LSeries.Burgess.Completion
public import MathlibExt.NumberTheory.LSeries.DirichletSubconvexity
import MathlibExt.NumberTheory.DirichletAbelSeries
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Burgess's bound for Dirichlet central values

Combine the short interval estimate with completion above length `q^(5/8)`.
In Abel's series at the central point, the first `q` terms then cost a
harmonic sum. The remaining weights telescope, so the completion estimate
alone suffices for the tail.
-/

open Filter Finset

namespace DirichletCharacter

private lemma primitive_ne_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : 2 ≤ q) : χ ≠ 1 := by
  rw [Ne, eq_one_iff_conductor_eq_one, show χ.conductor = q from hχ]
  omega

/-- Burgess's character sum bound with parameter two. For every positive
`ε` and all sufficiently large levels `q`, the sum of a primitive character
over any interval of length `H` has absolute value at most `2 q^(3/16 + ε) √H`. -/
public theorem eventually_burgess {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ (H : ℕ) (x : ZMod q),
        ‖∑ i ∈ range H, χ (x + i)‖ ≤ 2 * (q : ℝ) ^ (3 / 16 + ε) * Real.sqrt H := by
  filter_upwards [eventually_burgess_short hε, Real.eventually_one_add_log_natCast_le_rpow hε,
    eventually_ge_atTop 2] with q hs hl hq
  intro _ χ hχ H x
  rcases le_total (H : ℝ) ((q : ℝ) ^ (5 / 8 : ℝ)) with hH | hH
  · exact hs χ hχ H hH x
  have hq0 : 0 < (q : ℝ) := by positivity
  apply (hχ.norm_interval_le (primitive_ne_one hχ hq) x H).trans
  calc
    _ ≤ Real.sqrt q * (q : ℝ) ^ ε := by gcongr
    _ = (q : ℝ) ^ (3 / 16 + ε) * Real.sqrt ((q : ℝ) ^ (5 / 8 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hq0.le,
        ← Real.rpow_add hq0, ← Real.rpow_add hq0]
      ring_nf
    _ ≤ _ := by
      apply mul_le_mul _ (Real.sqrt_le_sqrt hH) (by positivity) (by positivity)
      exact le_mul_of_one_le_left (by positivity) (by norm_num)

private noncomputable def weight (n : ℕ) : ℝ := (Real.sqrt n)⁻¹

private lemma weight_eq (n : ℕ) : (n : ℂ) ^ (-(1 / 2 : ℂ)) = (weight n : ℂ) := by
  rw [weight, Real.sqrt_eq_rpow, Complex.ofReal_inv, Complex.ofReal_cpow (by positivity),
    Complex.cpow_neg]
  norm_num

private lemma weight_diff {n : ℕ} (hn : 0 < n) :
    0 ≤ weight n - weight (n + 1) := by
  exact sub_nonneg.mpr (inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by simp)))

private lemma weight_diff_le {n : ℕ} (hn : 0 < n) :
    Real.sqrt n * (weight n - weight (n + 1)) ≤ (n : ℝ)⁻¹ := by
  have hn' : (0 : ℝ) < n := by positivity
  have hs : Real.sqrt n ≤ Real.sqrt (n + 1 : ℝ) := by gcongr; linarith
  have h : (n : ℝ) / (n + 1) ≤ Real.sqrt n / Real.sqrt (n + 1 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = Real.sqrt n * (Real.sqrt n * Real.sqrt (n + 1 : ℝ)) := by
        rw [← mul_assoc, Real.mul_self_sqrt hn'.le]
      _ ≤ Real.sqrt n * (Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ)) := by gcongr
      _ = _ := by rw [Real.mul_self_sqrt (by positivity)]
  unfold weight
  rw [Nat.cast_add_one, mul_sub, mul_inv_cancel₀ (by positivity), ← div_eq_mul_inv]
  calc
    _ ≤ 1 - (n : ℝ) / (n + 1) := by gcongr
    _ = ((n : ℝ) + 1)⁻¹ := by field_simp; ring
    _ ≤ _ := inv_anti₀ hn' (by linarith)


variable {q : ℕ} {χ : DirichletCharacter ℂ q}

private noncomputable def abelTerm (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (∑ j ∈ range (n + 1), χ (1 + j)) * ((weight (n + 1) - weight (n + 2) : ℝ) : ℂ)

private lemma abelTerm_hasSum [NeZero q] (hne : χ ≠ 1) :
    HasSum (abelTerm χ) (χ.LFunction (1 / 2)) := by
  have h := MathlibExt.NumberTheory.dirichlet_abel_series χ hne (1 / 2) (by norm_num)
  refine h.congr_fun (fun n => ?_)
  rw [weight_eq, weight_eq, abelTerm, Complex.ofReal_sub, ← Ico_add_one_right_eq_Icc,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [Nat.cast_add, Nat.cast_one]

private lemma abelTerm_norm (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖abelTerm χ n‖ =
      ‖∑ j ∈ range (n + 1), χ (1 + j)‖ * (weight (n + 1) - weight (n + 2)) := by
  rw [abelTerm, norm_mul, Complex.norm_of_nonneg (weight_diff (Nat.succ_pos n))]

private lemma initial_bound {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i ∈ range n, χ (1 + i)‖ ≤ M * Real.sqrt n) :
    ∑ n ∈ range q, ‖abelTerm χ n‖ ≤ M * (1 + Real.log q) := by
  calc
    _ ≤ ∑ n ∈ range q, M * (((n + 1 : ℕ) : ℝ)⁻¹) := by
      apply sum_le_sum
      intro n _
      rw [abelTerm_norm]
      exact (mul_le_mul_of_nonneg_right (h _) (weight_diff (Nat.succ_pos n))).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (weight_diff_le (Nat.succ_pos n)) hM)
    _ = M * harmonic q := by
      rw [← mul_sum, harmonic_eq_sum_Icc, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
        Nat.add_sub_cancel]
      simp [add_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) hM

variable [NeZero q]

private lemma tail_bound (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (N : ℕ) :
    ∑ n ∈ range N, ‖abelTerm χ (q + n)‖ ≤ 1 + Real.log q := by
  have hl := Real.log_natCast_nonneg q
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  let f (n : ℕ) := weight (q + n + 1)
  calc
    _ ≤ ∑ n ∈ range N, Real.sqrt q * (1 + Real.log q) * (f n - f (n + 1)) := by
      apply sum_le_sum
      intro n _
      rw [abelTerm_norm]
      simp only [f, ← Nat.add_assoc]
      exact mul_le_mul_of_nonneg_right (hχ.norm_interval_le hne _ _)
        (weight_diff (Nat.succ_pos _))
    _ = Real.sqrt q * (1 + Real.log q) * (f 0 - f N) := by rw [← mul_sum, sum_range_sub']
    _ ≤ Real.sqrt q * (1 + Real.log q) * weight q := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h0 : 0 ≤ f N := by unfold f weight; positivity
      apply (sub_le_self _ h0).trans
      simpa [f] using sub_nonneg.mp (weight_diff (NeZero.pos q))
    _ = 1 + Real.log q := by unfold weight; field_simp


/-- For a nontrivial primitive character of positive level `q`, suppose the
sum from `1` to `n` has absolute value at most `M √n` for every `n`, with
`M ≥ 0`. Then the central value has norm at most `(M + 1)(1 + log q)`. -/
public theorem IsPrimitive.norm_LFunction_half_le (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ n : ℕ, ‖∑ i ∈ range n, χ (1 + i)‖ ≤ M * Real.sqrt n) :
    ‖χ.LFunction (1 / 2)‖ ≤ (M + 1) * (1 + Real.log q) := by
  apply le_of_tendsto (abelTerm_hasSum hne).tendsto_sum_nat.norm
  filter_upwards [eventually_ge_atTop q] with N hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  apply (norm_sum_le _ _).trans
  rw [sum_range_add, add_mul, one_mul]
  exact add_le_add (initial_bound hM h) (tail_bound hχ hne k)

/-- For every positive `ε` and all sufficiently large levels `q`, every
primitive character modulo `q` satisfies `|L(1/2, χ)| ≤ 3 q^(3/16 + ε)`. -/
public theorem eventually_burgess_central {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ‖χ.LFunction (1 / 2)‖ ≤ 3 * (q : ℝ) ^ (3 / 16 + ε) := by
  have hδ : 0 < ε / 2 := by positivity
  filter_upwards [eventually_burgess hδ, Real.eventually_one_add_log_natCast_le_rpow hδ,
    eventually_ge_atTop 2] with q hs hl hq
  intro _ χ hχ
  have hg : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have h1 : 1 ≤ (q : ℝ) ^ (3 / 16 + ε / 2) := Real.one_le_rpow hg (by positivity)
  apply (hχ.norm_LFunction_half_le (primitive_ne_one hχ hq) (by positivity)
    (fun n => hs χ hχ n 1)).trans
  calc
    _ ≤ (3 * (q : ℝ) ^ (3 / 16 + ε / 2)) * (q : ℝ) ^ (ε / 2) := by
      have := Real.log_natCast_nonneg q
      exact mul_le_mul (by linarith) hl (by positivity) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add (by positivity)]
      ring_nf

end DirichletCharacter

namespace MathlibExt.NumberTheory.DirichletSubconvexity

/-- **Burgess's bound for Dirichlet central values.** The number $3/16$ is an admissible
conductor-aspect exponent for primitive Dirichlet characters: for every $\varepsilon > 0$ there are
a real number $C > 0$ and a natural number $Q$ such that for every positive integer $q \ge Q$ and
every primitive Dirichlet character $\chi$ modulo $q$, the analytically continued Dirichlet
$L$-function satisfies $|L(1/2, \chi)| \le C q^{3/16 + \varepsilon}$.

Source: Petrow and Young, *The Weyl bound for Dirichlet L-functions of
cube-free conductor*, Annals of Mathematics 192 (2020), introduction equation
(1.2), quoting Burgess's 1963 theorem. -/
public theorem burgessThreeSixteenths_admissible :
    IsDirichletSubconvexityExponent ((3 : ℝ) / 16) := by
  refine ⟨by norm_num, fun ε hε => ⟨3, by norm_num, ?_⟩⟩
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp (DirichletCharacter.eventually_burgess_central hε)
  refine ⟨Q, fun q hq hpos _ => ?_⟩
  let _ : NeZero q := ⟨hpos.ne'⟩
  exact hQ q hq

end MathlibExt.NumberTheory.DirichletSubconvexity
