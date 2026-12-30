/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic

/-!
# Algebraic steps of the energy bound

This file proves two algebraic steps of Section 11 of
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]:

* the discrete second moment of $R_W$ (Lemma 11.5) from Heath-Brown's double sum bound, via the
  identity $\sum_{n_1, n_2} |R_W(n_1/n_2)|^2 = \sum_{t_1, t_2 \in W}
  |\sum_n n^{i(t_1 - t_2)}|^2$;
* the bound for the energy (Proposition 11.1) from the discrete third moment bound
  (Lemma 11.4) and the small and large gcd bounds (Lemmas 11.8 and 11.9), solving
  $E \le a + b E^{1/2}$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex

/-! ### The double sum identity -/

/-- **Double sums of a Dirichlet polynomial over differences.** For a finite set $W$ of reals and
a finite set $S$ of positive integers,
$\sum_{n_1, n_2 \in S} |R_W(n_1/n_2)|^2 = \sum_{t_1, t_2 \in W} |\sum_{n \in S}
n^{i(t_1 - t_2)}|^2$. -/
public theorem sum_norm_sq_expSum_div_eq (W : Finset ℝ) (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) :
    ∑ n₁ ∈ S, ∑ n₂ ∈ S, ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 2 =
      ∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖∑ n ∈ S, (n : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ofReal_norm_sq]
  have hpos : ∀ n ∈ S, (0 : ℝ) < n := fun n hn => by exact_mod_cast hS n hn
  -- Left side.
  have hL : ∀ n₁ ∈ S, ∀ n₂ ∈ S, expSum W ((n₁ : ℝ) / n₂) *
      (starRingEnd ℂ) (expSum W ((n₁ : ℝ) / n₂)) =
      ∑ t₁ ∈ W, ∑ t₂ ∈ W, ((((n₁ : ℝ) / n₂ : ℝ)) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ)) := by
    intro n₁ h₁ n₂ h₂
    have hq : (0 : ℝ) < (n₁ : ℝ) / n₂ := div_pos (hpos n₁ h₁) (hpos n₂ h₂)
    rw [expSum, map_sum, Finset.sum_mul_sum, abs_of_pos hq]
    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
    rw [cpow_I_mul_conj_same hq]
    push_cast
    ring_nf
  -- Right side.
  have hR : ∀ t₁ ∈ W, ∀ t₂ ∈ W, (∑ n ∈ S, (n : ℂ) ^ (I * ((t₁ : ℂ) - t₂))) *
      (starRingEnd ℂ) (∑ n ∈ S, (n : ℂ) ^ (I * ((t₁ : ℂ) - t₂))) =
      ∑ n₁ ∈ S, ∑ n₂ ∈ S, ((((n₁ : ℝ) / n₂ : ℝ)) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ)) := by
    intro t₁ _ t₂ _
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n₁ h₁ => Finset.sum_congr rfl fun n₂ h₂ => ?_
    have e : ∀ n : ℕ, (n : ℂ) ^ (I * ((t₁ : ℂ) - t₂)) = ((n : ℝ) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ)) :=
      fun n => by push_cast; rfl
    rw [e, e, cpow_I_mul_conj_div (hpos n₁ h₁) (hpos n₂ h₂)]
  rw [Finset.sum_congr rfl fun n₁ h₁ => Finset.sum_congr rfl fun n₂ h₂ => hL n₁ h₁ n₂ h₂,
    Finset.sum_congr rfl fun t₁ h₁ => Finset.sum_congr rfl fun t₂ h₂ => hR t₁ h₁ t₂ h₂]
  calc ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ t₁ ∈ W, ∑ t₂ ∈ W,
        ((((n₁ : ℝ) / n₂ : ℝ)) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ))
      = ∑ n₁ ∈ S, ∑ t₁ ∈ W, ∑ n₂ ∈ S, ∑ t₂ ∈ W,
        ((((n₁ : ℝ) / n₂ : ℝ)) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ t₁ ∈ W, ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ t₂ ∈ W,
        ((((n₁ : ℝ) / n₂ : ℝ)) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ)) := Finset.sum_comm
    _ = ∑ t₁ ∈ W, ∑ n₁ ∈ S, ∑ t₂ ∈ W, ∑ n₂ ∈ S,
        ((((n₁ : ℝ) / n₂ : ℝ)) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ n₁ ∈ S, ∑ n₂ ∈ S,
        ((((n₁ : ℝ) / n₂ : ℝ)) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **Discrete second moment from Heath-Brown's bound.** Heath-Brown's
double sum bound with coefficients $1$ is the discrete second moment bound for $R_W$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.5)][guth2024largevalues]. -/
public theorem discreteSecondMomentBound_of_heathBrown (hHB : HeathBrownBound) :
    DiscreteSecondMomentBound := by
  intro η hη
  obtain ⟨C, hC⟩ := hHB η hη
  refine ⟨C, fun M T T₀ W hM hT hW hsep => ?_⟩
  rw [sum_norm_sq_expSum_div_eq W _ fun n hn => by
    have := (Finset.mem_Icc.mp hn).1; omega]
  have h := hC M (fun _ => 1) 1 T T₀ W hM hT (fun _ => by simp) hW hsep
  simpa using h

/-! ### The energy bound -/

set_option maxHeartbeats 400000 in
-- The exponent bookkeeping below is elementary but long; it needs twice the default budget.
/-- **Bound for the energy from the gcd split.** The bound for
the energy follows from the discrete third moment bound (Lemma 11.4) and the small and large gcd
bounds (Lemmas 11.8 and 11.9) with the split at $\gcd(n_1, n_2) = N^2/T$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 11.1)][guth2024largevalues]. -/
public theorem energyBound_of_gcdBounds (h4 : EnergyCubicMomentBound) (h8 : SmallGcdBound)
    (h9 : LargeGcdBound) : EnergyBound := by
  intro η hη
  obtain ⟨C₄, hC₄⟩ := h4 (η / 4) (by positivity)
  obtain ⟨C₈, hC₈⟩ := h8 (η / 4) (by positivity)
  obtain ⟨C₉, hC₉⟩ := h9 (η / 4) (by positivity)
  set K₄ := |C₄|
  set K₈ := |C₈|
  set K₉ := |C₉|
  have hK₄ : 0 ≤ K₄ := abs_nonneg _
  have hK₈ : 0 ≤ K₈ := abs_nonneg _
  have hK₉ : 0 ≤ K₉ := abs_nonneg _
  refine ⟨K₄ ^ 2 * (2 * K₈ + K₉) ^ 2 + 2 * K₄ * K₉,
    fun N b σ T T₀ W hN hT34 hNT hb hW hsep hlarge => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  set X : ℝ := (W.card : ℝ) with hX
  set E : ℝ := (energy W : ℝ) with hEdef
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  set D : ℝ := (N : ℝ) ^ 2 / T with hD
  have hDT : D * T = (N : ℝ) ^ 2 := by rw [hD]; field_simp
  have hD1 : 1 ≤ D := by
    rw [hD, le_div_iff₀ hT0, one_mul]
    have h1 : T ^ ((3 : ℝ) / 4) * T ^ ((3 : ℝ) / 4) ≤ (N : ℝ) * N :=
      mul_le_mul hT34 hT34 (by positivity) hN0.le
    have h2 : T ^ ((3 : ℝ) / 4) * T ^ ((3 : ℝ) / 4) = T ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_add hT0]; norm_num
    have h3 : T ≤ T ^ ((3 : ℝ) / 2) := by
      calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
        _ ≤ T ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
    nlinarith
  set f : ℕ → ℕ → ℝ := fun n₁ n₂ => ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 3 with hf
  set Sa := ∑ n₁ ∈ Finset.Icc N (2 * N), ∑ n₂ ∈ Finset.Icc N (2 * N), f n₁ n₂ with hSa
  set Ss := ∑ n₁ ∈ Finset.Icc N (2 * N), ∑ n₂ ∈ Finset.Icc N (2 * N),
    (if (Nat.gcd n₁ n₂ : ℝ) ≤ D then f n₁ n₂ else 0) with hSs
  set Sl := ∑ n₁ ∈ Finset.Icc N (2 * N), ∑ n₂ ∈ Finset.Icc N (2 * N),
    (if (N : ℝ) ^ 2 / T ≤ (Nat.gcd n₁ n₂ : ℝ) then f n₁ n₂ else 0) with hSl
  have hsplit : Sa ≤ Ss + Sl := by
    rw [hSa, hSs, hSl, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n₂ _ => ?_
    have hf0 : 0 ≤ f n₁ n₂ := by positivity
    split_ifs with h1 h2 h2
    · linarith only [hf0]
    · linarith only [hf0]
    · linarith only [hf0]
    · exact absurd (by rw [← hD]; exact (not_le.mp h1).le) h2
  set τ : ℝ := T ^ (η / 4) with hτ
  have hτ1 : 1 ≤ τ := Real.one_le_rpow hT1 (by positivity)
  set ν : ℝ := (N : ℝ) ^ (-2 * σ) with hν
  have hν0 : 0 < ν := Real.rpow_pos_of_pos hN0 _
  set s : ℝ := E ^ ((1 : ℝ) / 2) with hs
  set x : ℝ := X ^ ((1 : ℝ) / 2) with hx
  have hs0 : 0 ≤ s := Real.rpow_nonneg hE0 _
  have hx0 : 0 ≤ x := Real.rpow_nonneg hX0 _
  have hss : s * s = E := by
    rw [hs, ← Real.rpow_add' hE0 (by norm_num)]; norm_num
  have hxx : x * x = X := by
    rw [hx, ← Real.rpow_add' hX0 (by norm_num)]; norm_num
  have hE4 : E ≤ K₄ * τ * ν * Sa :=
    (hC₄ N b σ T T₀ W hN hNT hb hW hsep hlarge).trans (by
      have : 0 ≤ Sa := by positivity
      have hτν : 0 ≤ τ * ν := by positivity
      calc C₄ * T ^ (η / 4) * (N : ℝ) ^ (-2 * σ) * Sa = C₄ * (τ * ν * Sa) := by ring
        _ ≤ K₄ * (τ * ν * Sa) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ = K₄ * τ * ν * Sa := by ring)
  have h8' : Ss ≤ K₈ * τ * (2 * (N : ℝ) ^ 2) * x * s := by
    have h := hC₈ N T T₀ D W hN hNT hD1 hW hsep
    rw [hDT] at h
    calc Ss ≤ C₈ * τ * ((N : ℝ) ^ 2 + (N : ℝ) ^ 2) * x * s := h
      _ ≤ K₈ * τ * ((N : ℝ) ^ 2 + (N : ℝ) ^ 2) * x * s := by
          have : 0 ≤ τ * ((N : ℝ) ^ 2 + (N : ℝ) ^ 2) * x * s := by positivity
          nlinarith [le_abs_self C₈]
      _ = K₈ * τ * (2 * (N : ℝ) ^ 2) * x * s := by ring
  have h9' : Sl ≤ K₉ * τ * ((N : ℝ) * X ^ 3 + N * T ^ ((1 : ℝ) / 4) * X ^ ((21 : ℝ) / 8) +
      s * x * (N : ℝ) ^ 2) := by
    have h := hC₉ N T T₀ W hN hT34 hNT hW hsep
    refine h.trans ?_
    have : 0 ≤ τ * ((N : ℝ) * X ^ 3 + N * T ^ ((1 : ℝ) / 4) * X ^ ((21 : ℝ) / 8) +
      s * x * (N : ℝ) ^ 2) := by positivity
    calc C₉ * T ^ (η / 4) * ((N : ℝ) * X ^ 3 + N * T ^ ((1 : ℝ) / 4) * X ^ ((21 : ℝ) / 8) +
          E ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) * (N : ℝ) ^ 2)
        = C₉ * (τ * ((N : ℝ) * X ^ 3 + N * T ^ ((1 : ℝ) / 4) * X ^ ((21 : ℝ) / 8) +
          s * x * (N : ℝ) ^ 2)) := by ring
      _ ≤ K₉ * (τ * ((N : ℝ) * X ^ 3 + N * T ^ ((1 : ℝ) / 4) * X ^ ((21 : ℝ) / 8) +
          s * x * (N : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right (le_abs_self _) this
      _ = _ := by ring
  -- $E \le a + b E^{1/2}$.
  set P := (N : ℝ) * X ^ 3 + N * T ^ ((1 : ℝ) / 4) * X ^ ((21 : ℝ) / 8) with hP
  have hP0 : 0 ≤ P := by positivity
  set a := K₄ * K₉ * τ ^ 2 * ν * P with ha
  set bb := K₄ * (2 * K₈ + K₉) * τ ^ 2 * ν * (N : ℝ) ^ 2 * x with hbb
  have hEab : E ≤ a + bb * s := by
    have hSum : Sa ≤ K₈ * τ * (2 * (N : ℝ) ^ 2) * x * s +
        K₉ * τ * (P + s * x * (N : ℝ) ^ 2) := by
      have := add_le_add h8' h9'
      rw [hP]
      linarith
    have hK : 0 ≤ K₄ * τ * ν := by positivity
    calc E ≤ K₄ * τ * ν * Sa := hE4
      _ ≤ K₄ * τ * ν * (K₈ * τ * (2 * (N : ℝ) ^ 2) * x * s +
          K₉ * τ * (P + s * x * (N : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hSum hK
      _ = a + bb * s := by rw [ha, hbb]; ring
  have hE2 : E ≤ 2 * a + bb ^ 2 := by
    rw [← hss] at hEab ⊢
    nlinarith only [hEab, sq_nonneg (s - bb)]
  -- Converting to powers of $N$.
  have hνN : ν * N = (N : ℝ) ^ (1 - 2 * σ) := by
    rw [hν, show (1 : ℝ) - 2 * σ = -2 * σ + 1 by ring, Real.rpow_add hN0, Real.rpow_one]
  have hν2 : ν ^ 2 * (N : ℝ) ^ 4 = (N : ℝ) ^ (4 - 4 * σ) := by
    rw [hν, ← Real.rpow_natCast, ← Real.rpow_natCast (N : ℝ) 4, ← Real.rpow_mul hN0.le,
      ← Real.rpow_add hN0]
    congr 1
    push_cast
    ring
  have hτ4 : τ ^ 4 = T ^ η := by
    rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    congr 1
    push_cast
    ring
  have hτ2 : τ ^ 2 ≤ T ^ η := by
    rw [← hτ4]
    exact pow_le_pow_right₀ hτ1 (by norm_num)
  have hb2 : bb ^ 2 = K₄ ^ 2 * (2 * K₈ + K₉) ^ 2 * T ^ η * (X * (N : ℝ) ^ (4 - 4 * σ)) := by
    rw [hbb, ← hτ4, ← hν2, ← hxx]
    ring
  have ha2 : 2 * a ≤ 2 * K₄ * K₉ * T ^ η * (X ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) *
      (N : ℝ) ^ (1 - 2 * σ) + X ^ 3 * (N : ℝ) ^ (1 - 2 * σ)) := by
    have e : 2 * a = 2 * K₄ * K₉ * τ ^ 2 * (X ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) *
        (ν * N) + X ^ 3 * (ν * N)) := by rw [ha, hP]; ring
    rw [e, hνN]
    have : 0 ≤ X ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (1 - 2 * σ) +
        X ^ 3 * (N : ℝ) ^ (1 - 2 * σ) := by positivity
    have hKK : 0 ≤ 2 * K₄ * K₉ := by positivity
    calc 2 * K₄ * K₉ * τ ^ 2 * (X ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) *
          (N : ℝ) ^ (1 - 2 * σ) + X ^ 3 * (N : ℝ) ^ (1 - 2 * σ))
        = (2 * K₄ * K₉) * τ ^ 2 * (X ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) *
          (N : ℝ) ^ (1 - 2 * σ) + X ^ 3 * (N : ℝ) ^ (1 - 2 * σ)) := by ring
      _ ≤ (2 * K₄ * K₉) * T ^ η * (X ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) *
          (N : ℝ) ^ (1 - 2 * σ) + X ^ 3 * (N : ℝ) ^ (1 - 2 * σ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ2 hKK) this
  have hA : 0 ≤ X * (N : ℝ) ^ (4 - 4 * σ) := by positivity
  have hB : 0 ≤ X ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (1 - 2 * σ) := by positivity
  have hC : 0 ≤ X ^ 3 * (N : ℝ) ^ (1 - 2 * σ) := by positivity
  have hTη : 0 ≤ T ^ η := by positivity
  have hc1 : 0 ≤ K₄ ^ 2 * (2 * K₈ + K₉) ^ 2 := by positivity
  have hc2 : 0 ≤ 2 * K₄ * K₉ := by positivity
  calc (energy W : ℝ) = E := rfl
    _ ≤ 2 * a + bb ^ 2 := hE2
    _ ≤ 2 * K₄ * K₉ * T ^ η * (X ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) *
          (N : ℝ) ^ (1 - 2 * σ) + X ^ 3 * (N : ℝ) ^ (1 - 2 * σ)) +
        K₄ ^ 2 * (2 * K₈ + K₉) ^ 2 * T ^ η * (X * (N : ℝ) ^ (4 - 4 * σ)) := by
        rw [hb2]; linarith only [ha2]
    _ ≤ (K₄ ^ 2 * (2 * K₈ + K₉) ^ 2 + 2 * K₄ * K₉) * T ^ η * (X * (N : ℝ) ^ (4 - 4 * σ) +
        X ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (1 - 2 * σ) +
        X ^ 3 * (N : ℝ) ^ (1 - 2 * σ)) := by
        have hdiff : (K₄ ^ 2 * (2 * K₈ + K₉) ^ 2 + 2 * K₄ * K₉) * T ^ η *
            (X * (N : ℝ) ^ (4 - 4 * σ) +
              X ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (1 - 2 * σ) +
              X ^ 3 * (N : ℝ) ^ (1 - 2 * σ)) -
            (2 * K₄ * K₉ * T ^ η * (X ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) *
              (N : ℝ) ^ (1 - 2 * σ) + X ^ 3 * (N : ℝ) ^ (1 - 2 * σ)) +
            K₄ ^ 2 * (2 * K₈ + K₉) ^ 2 * T ^ η * (X * (N : ℝ) ^ (4 - 4 * σ))) =
            K₄ ^ 2 * (2 * K₈ + K₉) ^ 2 * T ^ η *
              (X ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (1 - 2 * σ)) +
            K₄ ^ 2 * (2 * K₈ + K₉) ^ 2 * T ^ η * (X ^ 3 * (N : ℝ) ^ (1 - 2 * σ)) +
            2 * K₄ * K₉ * T ^ η * (X * (N : ℝ) ^ (4 - 4 * σ)) := by ring
        have h1 := mul_nonneg (mul_nonneg hc1 hTη) hB
        have h2 := mul_nonneg (mul_nonneg hc1 hTη) hC
        have h3 := mul_nonneg (mul_nonneg hc2 hTη) hA
        rw [← sub_nonneg, hdiff]
        exact add_nonneg (add_nonneg h1 h2) h3

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
