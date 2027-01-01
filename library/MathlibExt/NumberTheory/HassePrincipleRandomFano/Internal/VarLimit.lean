/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Variance
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A squared-discrepancy bound for large coefficient balls
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open Filter Real

variable (d n : ℕ)

/-- The exponent of the point scale. -/
noncomputable def ex : ℝ := (1 : ℝ) / (n + 1 - d) + 1 / (8 * n * (n + 1 - d))

variable {d n}

/-- For `d ≤ n` and `n ≥ 4`, the exponent `ex d n` lies in `(0,2)` and its product with `n + 1 - d`
is `1 + 1/(8n)`. -/
lemma ex_facts (h₁ : d ≤ n) (hn : 4 ≤ n) :
    0 < ex d n ∧ ex d n < 2 ∧ ex d n * ((n + 1 - d : ℕ) : ℝ) = 1 + 1 / (8 * n) := by
  have hm : (1 : ℝ) ≤ (n + 1 - d : ℝ) := by
    have : (d : ℝ) ≤ n := by exact_mod_cast h₁
    linarith
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : ((n + 1 - d : ℕ) : ℝ) = (n + 1 - d : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  refine ⟨by unfold ex; positivity, ?_, ?_⟩
  · unfold ex
    have h1 : (1 : ℝ) / (n + 1 - d) ≤ 1 := by rw [div_le_one (by linarith)]; exact hm
    have h2 : (1 : ℝ) / (8 * n * (n + 1 - d)) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  · unfold ex
    rw [hcast]
    field_simp

/-- The point scale is `A` raised to the exponent `ex d n`. -/
lemma scale_eq (A : ℝ) : scale d n A = A ^ ex d n := rfl

private lemma scale_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ scale d n A := Real.rpow_nonneg hA _

/-- For `d ≤ n`, `n ≥ 4` and `A ≥ 1`, the point scale is at least one. -/
lemma one_le_scale (h₁ : d ≤ n) (hn : 4 ≤ n) {A : ℝ} (hA : 1 ≤ A) : 1 ≤ scale d n A :=
  Real.one_le_rpow hA (ex_facts h₁ hn).1.le

private lemma size_eq (h₁ : d ≤ n) (hn : 4 ≤ n) {A : ℝ} (hA : 0 < A) :
    size d n A = A ^ ((1 : ℝ) / (8 * n)) := by
  unfold size
  rw [scale_eq, ← Real.rpow_natCast, ← Real.rpow_mul hA.le, (ex_facts h₁ hn).2.2,
    add_comm, Real.rpow_add_one hA.ne']
  field_simp

/-- For `n ≥ 4` and `A ≥ 0`, raising the `1/n` power of the point scale to `n` recovers it. -/
lemma scale_rpow_inv (hn : 4 ≤ n) {A : ℝ} (hA : 0 ≤ A) :
    (scale d n A ^ ((1 : ℝ) / n)) ^ n = scale d n A := by
  simpa only [one_div] using Real.rpow_inv_natCast_pow (scale_nonneg hA) (show n ≠ 0 by omega)

/-- For `A ≥ 0`, the `1/n` power of the point scale is `A ^ (ex d n / n)`. -/
lemma scale_rpow_inv_eq {A : ℝ} (hA : 0 ≤ A) :
    scale d n A ^ ((1 : ℝ) / n) = A ^ (ex d n / n) := by
  rw [scale_eq, ← Real.rpow_mul hA]; congr 1; ring

/-- For real `c` and `p < 1`, eventually `c A^p ≤ A` as `A` tends to infinity. -/
lemma eventually_mul_rpow_le (c : ℝ) {p : ℝ} (hp : p < 1) :
    ∀ᶠ A : ℝ in atTop, c * A ^ p ≤ A := by
  have h := tendsto_rpow_neg_atTop (show 0 < 1 - p by linarith)
  have h2 := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (|c| + 1) by positivity))
  filter_upwards [h2, eventually_gt_atTop 0] with A hA hA0
  have e : A ^ p = A ^ (-(1 - p)) * A := by
    rw [← Real.rpow_add_one hA0.ne']; congr 1; ring
  have hpos : 0 ≤ A ^ (-(1 - p)) := Real.rpow_nonneg hA0.le _
  have h3 : (|c| + 1) * A ^ (-(1 - p)) < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hA; linarith
  calc c * A ^ p ≤ |c| * A ^ p := mul_le_mul_of_nonneg_right (le_abs_self c)
        (Real.rpow_nonneg hA0.le _)
    _ ≤ (|c| + 1) * A ^ p := by gcongr; linarith
    _ = (|c| + 1) * A ^ (-(1 - p)) * A := by rw [e]; ring
    _ ≤ 1 * A := by gcongr
    _ = A := one_mul A

open Classical in
/-- Under the parameter hypotheses of `var_explicit`, if the combined coefficient in `hbr` is at
most `δ'`, the sum over `forms d n A` of squared discrepancies between exact and normalised
near-zero counts on `balPts n B K` is at most `#forms · δ' · (B^(n+1-d)/A)²`. -/
private theorem var_le_of (hd : 3 ≤ d) (h₁ : d ≤ n) (hn : 4 ≤ n) {A B K Q θ τ δ' : ℝ} {w k : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hK : 0 < K) (hKn : K ^ n = Q ^ n * B) (hθ : 0 < θ) (hτ : 0 ≤ τ)
    (hρ₁ : 4 * (((Fintype.card (Mon d n) - 1 : ℕ) : ℝ) * ((n + 1) * K)) ≤ A)
    (hρ₂ : 8 * (((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K))) ≤ A)
    (hτθ : 16 * τ * ((Nat.factorial d : ℝ) * 2 ^ d) ≤ θ)
    (hbr : (8 * 9 ^ (Fintype.card (Mon d n) - 1) * (Nat.factorial d : ℝ) * 3 ^ (n + 1) * 2 ^ d) /
        (B ^ (n + 1 - d) / A) +
      (3 ^ (n + 1) * 64 * 9 ^ (Fintype.card (Mon d n) - 2) * (Nat.factorial d : ℝ) ^ 2 *
        4 ^ (d - 2) * 80 * 3 ^ n * 4) * Q ^ n * (θ ^ (n - 2) + (2 / (w + 1) + 1 / 4 ^ k)) +
      (3 ^ (2 * (n + 1)) * 512 * ((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) *
        5 ^ (Fintype.card (Mon d n) - 2 - 1) * ((Nat.factorial d : ℝ) * 2 ^ d) ^ 2) *
        (modulus w k : ℝ) ^ 2 / θ ^ 2 *
        ((((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K))) / A +
          2 * τ * ((Nat.factorial d : ℝ) * 2 ^ d) / θ) ≤ δ') :
    ∑ a ∈ forms d n A, (zeros d n (balPts n B K) a -
        near d n (balPts n B K) (modulus w k) (τ * A * B ^ d) a) ^ 2 ≤
      (forms d n A).card * δ' * (B ^ (n + 1 - d) / A) ^ 2 := by
  have hv := var_explicit (w := w) (k := k) hd h₁ hn hA hB hK hKn hθ hτ hρ₁ hρ₂ hτθ
  refine hv.trans (le_of_le_of_eq ?_ rfl)
  have hS : 0 < B ^ (n + 1 - d) / A := by
    have : 0 < A := by linarith
    have : 0 < B := by linarith
    positivity
  have hF : (0 : ℝ) ≤ (forms d n A).card := Nat.cast_nonneg _
  have key := mul_le_mul_of_nonneg_left hbr (mul_nonneg hF (sq_nonneg (B ^ (n + 1 - d) / A)))
  have e1 : (8 * 9 ^ (Fintype.card (Mon d n) - 1) * (Nat.factorial d : ℝ) * 3 ^ (n + 1) * 2 ^ d) /
      (B ^ (n + 1 - d) / A) * (B ^ (n + 1 - d) / A) ^ 2 =
      (8 * 9 ^ (Fintype.card (Mon d n) - 1) * (Nat.factorial d : ℝ) * 3 ^ (n + 1) * 2 ^ d) *
        (B ^ (n + 1 - d) / A) := by
    field_simp
  nlinarith [key, e1]

variable (d n) in
/-- For `3 ≤ d ≤ n`, `n ≥ 4`, `Q ≥ 1` and `δ,τ₀ > 0`, there exist a cutoff `w`, an exponent `k ≥ 1`
and `0 < τ ≤ τ₀` such that the sum over `forms d n A` of squared discrepancies between the exact and
normalised near-zero counts on balanced points is eventually at most `δ A^N (size d n A)²`, where
`N` is the number of monomials. With `B = scale d n A`, the balance cutoff is `Q B^(1/n)` and the
window has modulus `modulus w k` and radius `τ A B^d`. -/
theorem variance_proof (hd : 3 ≤ d) (h₁ : d ≤ n) (hn : 4 ≤ n) (Q δ τ₀ : ℝ) (hQ : 1 ≤ Q)
    (hδ : 0 < δ) (hτ₀ : 0 < τ₀) :
    ∃ w : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ₀ ∧ ∀ᶠ A : ℝ in atTop,
      ∑ a ∈ forms d n A,
        (zeros d n (balPts n (scale d n A) (Q * scale d n A ^ ((1 : ℝ) / n))) a -
          near d n (balPts n (scale d n A) (Q * scale d n A ^ ((1 : ℝ) / n))) (modulus w k)
            (τ * A * scale d n A ^ d) a) ^ 2 ≤
        δ * A ^ Fintype.card (Mon d n) * size d n A ^ 2 := by
  classical
  obtain ⟨he0, he2, -⟩ := ex_facts h₁ hn
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : ex d n / n < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hp2 : 2 * (ex d n / n) < 1 := by linarith
  have hp1 : ex d n / n < 1 := by linarith
  set N := Fintype.card (Mon d n)
  have hf : 0 < (Nat.factorial d : ℝ) := by positivity
  set cD : ℝ := 8 * 9 ^ (N - 1) * (Nat.factorial d : ℝ) * 3 ^ (n + 1) * 2 ^ d with hcD
  set cS : ℝ := 3 ^ (n + 1) * 64 * 9 ^ (N - 2) * (Nat.factorial d : ℝ) ^ 2 * 4 ^ (d - 2) * 80 *
    3 ^ n * 4 with hcS
  set cG : ℝ := 3 ^ (2 * (n + 1)) * 512 * ((N - 2 : ℕ) : ℝ) * 5 ^ (N - 2 - 1) *
    ((Nat.factorial d : ℝ) * 2 ^ d) ^ 2 with hcG
  have hcD0 : 0 < cD := by positivity
  have hcS0 : 0 < cS := by positivity
  have hcG0 : 0 ≤ cG := by positivity
  set δ' := δ / 3 ^ N
  have hδ' : 0 < δ' := by positivity
  have hQn : 0 < Q ^ n := by positivity
  set θ := min 1 (δ' / (4 * cS * Q ^ n))
  have hθ : 0 < θ := lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθS : cS * Q ^ n * θ ^ (n - 2) ≤ δ' / 4 := by
    have h1 : θ ^ (n - 2) ≤ θ := pow_le_of_le_one hθ.le hθ1 (by omega)
    have h2 : θ ≤ δ' / (4 * cS * Q ^ n) := min_le_right _ _
    calc cS * Q ^ n * θ ^ (n - 2) ≤ cS * Q ^ n * (δ' / (4 * cS * Q ^ n)) := by
          gcongr; exact h1.trans h2
      _ = δ' / 4 := by field_simp
  set w := ⌈16 * cS * Q ^ n / δ'⌉₊
  set k := ⌈8 * cS * Q ^ n / δ'⌉₊ + 1
  have hw : cS * Q ^ n * (2 / (w + 1)) ≤ δ' / 8 := by
    have h1 : 16 * cS * Q ^ n / δ' ≤ w := Nat.le_ceil _
    rw [div_le_iff₀ hδ'] at h1
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hk : cS * Q ^ n * (1 / 4 ^ k) ≤ δ' / 8 := by
    have h1 : 8 * cS * Q ^ n / δ' ≤ ⌈8 * cS * Q ^ n / δ'⌉₊ := Nat.le_ceil _
    have h2 : ⌈8 * cS * Q ^ n / δ'⌉₊ < 4 ^ k :=
      (Nat.lt_succ_self _).trans (Nat.lt_pow_self (by norm_num))
    have h3 : (8 * cS * Q ^ n / δ' : ℝ) ≤ (4 : ℝ) ^ k := by
      refine h1.trans ?_
      exact_mod_cast h2.le
    rw [div_le_iff₀ hδ'] at h3
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set M : ℝ := (modulus w k : ℝ)
  set c4 : ℝ := (Nat.factorial d : ℝ) * 2 ^ d
  have hc4 : 0 < c4 := by positivity
  set τ := min τ₀ (min (θ / (16 * c4)) (δ' * θ ^ 3 / (16 * c4 * (cG * M ^ 2 + 1))))
  have hτ : 0 < τ := lt_min hτ₀ (lt_min (by positivity) (by positivity))
  have hτθ : 16 * τ * c4 ≤ θ := by
    have : τ ≤ θ / (16 * c4) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hτG : cG * M ^ 2 / θ ^ 2 * (2 * τ * c4 / θ) ≤ δ' / 8 := by
    have h1 : τ ≤ δ' * θ ^ 3 / (16 * c4 * (cG * M ^ 2 + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hM0 : 0 ≤ cG * M ^ 2 := by positivity
    calc cG * M ^ 2 / θ ^ 2 * (2 * τ * c4 / θ) = (cG * M ^ 2) * (2 * c4) * τ / θ ^ 3 := by
          field_simp
      _ ≤ (cG * M ^ 2) * (2 * c4) * (δ' * θ ^ 3 / (16 * c4 * (cG * M ^ 2 + 1))) / θ ^ 3 := by
          gcongr
      _ = δ' / 8 * ((cG * M ^ 2) / (cG * M ^ 2 + 1)) := by field_simp; ring
      _ ≤ δ' / 8 * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
      _ = δ' / 8 := mul_one _
  refine ⟨w, k, by omega, τ, hτ, min_le_left _ _, ?_⟩
  set r₁ : ℝ := ((N - 1 : ℕ) : ℝ)
  set r₂ : ℝ := ((N - 2 : ℕ) : ℝ)
  have ev1 := eventually_mul_rpow_le (4 * (r₁ * ((n + 1) * Q))) hp1
  have ev2 := eventually_mul_rpow_le (8 * (r₂ * ((n + 1) ^ 2 * Q ^ 2))) hp2
  have ev3 := eventually_mul_rpow_le (8 / δ' * (cG * M ^ 2 / θ ^ 2) * (r₂ * ((n + 1) ^ 2 * Q ^ 2)))
    hp2
  have ev4 : ∀ᶠ A : ℝ in atTop, 4 * cD / δ' ≤ A ^ ((1 : ℝ) / (8 * n)) :=
    (tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 1, ev1, ev2, ev3, ev4] with A hA h1 h2 h3 h4
  have hA0 : 0 < A := by linarith
  set B := scale d n A
  have hB : 1 ≤ B := one_le_scale h₁ hn hA
  set p := ex d n / n
  have hKeq : B ^ ((1 : ℝ) / n) = A ^ p := scale_rpow_inv_eq hA0.le
  set K := Q * B ^ ((1 : ℝ) / n)
  have hK : 0 < K := by
    have : 0 < B ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hKn : K ^ n = Q ^ n * B := by rw [mul_pow, scale_rpow_inv hn hA0.le]
  have hApp : A ^ p * A ^ p = A ^ (2 * p) := by
    rw [← Real.rpow_add hA0]; congr 1; ring
  have hKK : K * K = Q ^ 2 * A ^ (2 * p) := by
    simp only [K, hKeq]; rw [← hApp]; ring
  have hρ₁ : 4 * (r₁ * ((n + 1) * K)) ≤ A := by
    simp only [K, hKeq]; linarith [h1]
  have hρ₂ : 8 * (r₂ * ((n + 1) ^ 2 * (K * K))) ≤ A := by
    rw [hKK]; linarith [h2]
  have hS : size d n A = B ^ (n + 1 - d) / A := rfl
  have hSeq : B ^ (n + 1 - d) / A = A ^ ((1 : ℝ) / (8 * n)) := size_eq h₁ hn hA0
  have hSpos : 0 < B ^ (n + 1 - d) / A := by rw [hSeq]; positivity
  have hDS : cD / (B ^ (n + 1 - d) / A) ≤ δ' / 4 := by
    rw [hSeq, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ'] at h4
    linarith
  have hGρ : cG * M ^ 2 / θ ^ 2 * (r₂ * ((n + 1) ^ 2 * (K * K)) / A) ≤ δ' / 8 := by
    rw [hKK, le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    have hZ : cG * M ^ 2 / θ ^ 2 * (r₂ * ((n + 1) ^ 2 * (Q ^ 2 * A ^ (2 * p))) / A) * 8 =
        (8 / δ' * (cG * M ^ 2 / θ ^ 2) * (r₂ * ((n + 1) ^ 2 * Q ^ 2)) * A ^ (2 * p)) * δ' / A := by
      field_simp
    rw [hZ, div_le_iff₀ hA0]
    have := mul_le_mul_of_nonneg_right h3 hδ'.le
    linarith
  have hbr : cD / (B ^ (n + 1 - d) / A) +
      cS * Q ^ n * (θ ^ (n - 2) + (2 / (w + 1) + 1 / 4 ^ k)) +
      cG * M ^ 2 / θ ^ 2 * (r₂ * ((n + 1) ^ 2 * (K * K)) / A + 2 * τ * c4 / θ) ≤ δ' := by
    have e1 : cS * Q ^ n * (θ ^ (n - 2) + (2 / (w + 1) + 1 / 4 ^ k)) =
        cS * Q ^ n * θ ^ (n - 2) + cS * Q ^ n * (2 / (w + 1)) + cS * Q ^ n * (1 / 4 ^ k) := by ring
    have e2 : cG * M ^ 2 / θ ^ 2 * (r₂ * ((n + 1) ^ 2 * (K * K)) / A + 2 * τ * c4 / θ) =
        cG * M ^ 2 / θ ^ 2 * (r₂ * ((n + 1) ^ 2 * (K * K)) / A) +
          cG * M ^ 2 / θ ^ 2 * (2 * τ * c4 / θ) := by ring
    rw [e1, e2]
    linarith
  have hv := var_le_of (w := w) (k := k) (δ' := δ') hd h₁ hn hA hB hK hKn hθ hτ.le hρ₁ hρ₂ hτθ hbr
  rw [hS]
  refine hv.trans ?_
  have hF := card_forms_le (d := d) (n := n) hA
  have : (3 * A) ^ N * δ' = δ * A ^ N := by
    rw [mul_pow]; simp only [δ']; field_simp
  calc ((forms d n A).card : ℝ) * δ' * (B ^ (n + 1 - d) / A) ^ 2 ≤
      (3 * A) ^ N * δ' * (B ^ (n + 1 - d) / A) ^ 2 := by gcongr
    _ = δ * A ^ N * (B ^ (n + 1 - d) / A) ^ 2 := by rw [this]

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
