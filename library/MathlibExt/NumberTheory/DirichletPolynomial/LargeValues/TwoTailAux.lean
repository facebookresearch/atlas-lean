/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
public import Mathlib.Algebra.Order.Antidiag.Nat
import MathlibExt.NumberTheory.ArithmeticFunction.DivisorCountRpowBound
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Moments of Dirichlet polynomials over differences of a separated set

This file proves the step of the bound for the piece $S_2$ in
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§6, proof of Proposition 6.1)][guth2024largevalues] that controls, for $1$-bounded
coefficients $a_m$ and every natural $k \ge 1$,
$$\sum_{t_1, t_2 \in W} \Bigl|\sum_{1 \le m \le L} a_m m^{i(t_1 - t_2)}\Bigr|^2
\lessapprox |W|^2 L + |W|^{2 - 1/k} L^2 + |W|^{2 - 3/(4k)} T^{1/(2k)} L$$
for a $1$-separated set $W$ in an interval of length $T$ and $L \le T^2$. The proof applies
the power mean inequality to the $k$-th powers, writes the $k$-th power of the polynomial as a
Dirichlet polynomial of length $L^k$ whose coefficients are bounded by the number of ordered
factorizations into $k$ factors, splits it into dyadic blocks and applies Heath-Brown's double
sum bound to each block.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex Finset

/-! ### Powers of Dirichlet polynomials -/

private lemma natCast_prod_cpow {ι : Type*} (s : Finset ι) (f : ι → ℕ) (z : ℂ) :
    (((∏ i ∈ s, f i : ℕ) : ℂ)) ^ z = ∏ i ∈ s, ((f i : ℕ) : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, Nat.cast_mul, natCast_mul_natCast_cpow, ih]

/-- The coefficient of $n^{s}$ in the $k$-th power of $\sum_{1 \le m \le L} a_m m^{s}$. -/
private def powCoeff (k L : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ (Fintype.piFinset fun _ : Fin k => Icc 1 L) with ∏ j, p j = n, ∏ j, a (p j)

private lemma pow_sum_cpow_eq (k L : ℕ) (a : ℕ → ℂ) (s : ℂ) :
    (∑ m ∈ Icc 1 L, a m * (m : ℂ) ^ s) ^ k =
      ∑ n ∈ Icc 1 (L ^ k), powCoeff k L a n * (n : ℂ) ^ s := by
  classical
  have hmaps : ∀ p ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 L), ∏ j, p j ∈ Icc 1 (L ^ k) := by
    intro p hp
    rw [Fintype.mem_piFinset] at hp
    refine mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr
      (Finset.prod_pos fun j _ => (mem_Icc.mp (hp j)).1).ne', ?_⟩
    calc ∏ j, p j ≤ ∏ _j : Fin k, L := Finset.prod_le_prod fun j _ => (mem_Icc.mp (hp j)).2
      _ = L ^ k := by simp
  rw [← Fin.prod_const, prod_univ_sum, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun n _ => ?_
  rw [powCoeff, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_filter] at hp
  rw [prod_mul_distrib, ← natCast_prod_cpow, hp.2]

private lemma norm_powCoeff_le (k L : ℕ) (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (n : ℕ) :
    ‖powCoeff k L a n‖ ≤ (Nat.finMulAntidiag k n).card := by
  classical
  rw [powCoeff]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ (Fintype.piFinset fun _ : Fin k => Icc 1 L) with ∏ j, p j = n, ‖∏ j, a (p j)‖
      ≤ ∑ p ∈ (Fintype.piFinset fun _ : Fin k => Icc 1 L) with ∏ j, p j = n, (1 : ℝ) := by
        refine sum_le_sum fun p _ => ?_
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => ha _
    _ = (((Fintype.piFinset fun _ : Fin k => Icc 1 L).filter fun p => ∏ j, p j = n).card : ℝ) := by
        simp
    _ ≤ (Nat.finMulAntidiag k n).card := by
        exact_mod_cast card_le_card fun p hp => by
          rw [mem_filter, Fintype.mem_piFinset] at hp
          rw [Nat.mem_finMulAntidiag]
          refine ⟨hp.2, ?_⟩
          rw [← hp.2]
          exact (Finset.prod_pos fun j _ => (mem_Icc.mp (hp.1 j)).1).ne'

private lemma powCoeff_eq_zero (k L : ℕ) (a : ℕ → ℂ) {n : ℕ} (hn : L ^ k < n) :
    powCoeff k L a n = 0 := by
  classical
  rw [powCoeff]
  refine sum_eq_zero fun p hp => ?_
  rw [mem_filter, Fintype.mem_piFinset] at hp
  exfalso
  have : ∏ j, p j ≤ L ^ k := by
    calc ∏ j, p j ≤ ∏ _j : Fin k, L := Finset.prod_le_prod fun j _ => (mem_Icc.mp (hp.1 j)).2
      _ = L ^ k := by simp
  omega

/-! ### Heath-Brown's bound for polynomials supported on $[1, K]$ -/

private lemma sum_Icc_one_eq_sum_dyadic (K : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ Icc 1 K, f n = ∑ j ∈ range (Nat.log 2 K + 1),
      ∑ n ∈ Icc (2 ^ j) (2 * 2 ^ j), (if Nat.log 2 n = j ∧ n ≤ K then f n else 0) := by
  have hmaps : ∀ n ∈ Icc 1 K, Nat.log 2 n ∈ range (Nat.log 2 K + 1) := fun n hn =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hn).2))
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hn0 : n ≠ 0 := by omega
    refine ⟨⟨?_, ?_⟩, h3, h2⟩
    · rw [← h3]
      exact Nat.pow_log_le_self 2 hn0
    · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      rw [h3, pow_succ] at this
      omega
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by have := Nat.one_le_two_pow (n := j); omega, h4⟩, h3⟩

private lemma heathBrown_Icc_one (hH : HeathBrownBound) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (b : ℕ → ℂ) (A T T₀ : ℝ) (𝒯 : Finset ℝ),
      1 ≤ T → (∀ n, ‖b n‖ ≤ A) → (∀ t ∈ 𝒯, t ∈ Set.Icc T₀ (T₀ + T)) → Separated 𝒯 1 →
      ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖∑ n ∈ Icc 1 K, b n * (n : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2 ≤
        C * T ^ η * A ^ 2 * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
          ((𝒯.card : ℝ) ^ 2 * K + 𝒯.card * (K : ℝ) ^ 2 +
            (𝒯.card : ℝ) ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * K) := by
  obtain ⟨C, hC⟩ := hH η hη
  refine ⟨|C|, abs_nonneg C, fun K b A T T₀ 𝒯 hT hb hW hsep => ?_⟩
  have hA : 0 ≤ A := (norm_nonneg _).trans (hb 0)
  set R := (𝒯.card : ℝ) ^ 2 * K + 𝒯.card * (K : ℝ) ^ 2 +
    (𝒯.card : ℝ) ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * K with hR
  have hT0 : 0 < T := by linarith
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [Icc_eq_empty_of_lt one_pos, sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sum_const_zero]
    positivity
  set J := Nat.log 2 K + 1 with hJ
  set c : ℕ → ℕ → ℂ := fun j n => if Nat.log 2 n = j ∧ n ≤ K then b n else 0 with hc
  set X : ℕ → ℝ → ℝ → ℂ := fun j t₁ t₂ =>
    ∑ n ∈ Icc (2 ^ j) (2 * 2 ^ j), c j n * (n : ℂ) ^ (I * (t₁ - t₂)) with hX
  have hsplit : ∀ t₁ t₂ : ℝ, ∑ n ∈ Icc 1 K, b n * (n : ℂ) ^ (I * (t₁ - t₂)) =
      ∑ j ∈ range J, X j t₁ t₂ := by
    intro t₁ t₂
    rw [sum_Icc_one_eq_sum_dyadic]
    refine sum_congr rfl fun j _ => sum_congr rfl fun n _ => ?_
    simp only [hc]
    split_ifs <;> simp
  have hpt : ∀ t₁ t₂ : ℝ, ‖∑ j ∈ range J, X j t₁ t₂‖ ^ 2 ≤
      J * ∑ j ∈ range J, ‖X j t₁ t₂‖ ^ 2 := by
    intro t₁ t₂
    calc ‖∑ j ∈ range J, X j t₁ t₂‖ ^ 2 ≤ (∑ j ∈ range J, ‖X j t₁ t₂‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ J * ∑ j ∈ range J, ‖X j t₁ t₂‖ ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := range J) (f := fun j => ‖X j t₁ t₂‖)
  have hblock : ∀ j ∈ range J, ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖X j t₁ t₂‖ ^ 2 ≤ |C| * T ^ η * A ^ 2 * R := by
    intro j hj
    have hjK : 2 ^ j ≤ K := by
      have hj' : j ≤ Nat.log 2 K := Nat.lt_succ_iff.mp (mem_range.mp hj)
      exact (Nat.pow_le_pow_right (by norm_num) hj').trans (Nat.pow_log_le_self 2 hK.ne')
    have hjK' : ((2 ^ j : ℕ) : ℝ) ≤ K := by exact_mod_cast hjK
    have hcb : ∀ n, ‖c j n‖ ≤ A := fun n => by
      simp only [hc]
      split_ifs
      · exact hb n
      · simpa using hA
    have h := hC (2 ^ j) (c j) A T T₀ 𝒯 Nat.one_le_two_pow hT hcb hW hsep
    refine h.trans ?_
    have hR0 : 0 ≤ (𝒯.card : ℝ) ^ 2 * ((2 ^ j : ℕ) : ℝ) + 𝒯.card * ((2 ^ j : ℕ) : ℝ) ^ 2 +
        (𝒯.card : ℝ) ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * ((2 ^ j : ℕ) : ℝ) := by positivity
    calc C * T ^ η * A ^ 2 * ((𝒯.card : ℝ) ^ 2 * ((2 ^ j : ℕ) : ℝ) +
          𝒯.card * ((2 ^ j : ℕ) : ℝ) ^ 2 +
          (𝒯.card : ℝ) ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * ((2 ^ j : ℕ) : ℝ))
        ≤ |C| * T ^ η * A ^ 2 * ((𝒯.card : ℝ) ^ 2 * ((2 ^ j : ℕ) : ℝ) +
          𝒯.card * ((2 ^ j : ℕ) : ℝ) ^ 2 +
          (𝒯.card : ℝ) ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * ((2 ^ j : ℕ) : ℝ)) := by
          gcongr
          exact le_abs_self C
      _ ≤ |C| * T ^ η * A ^ 2 * R := by
          rw [hR]
          gcongr
  calc ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖∑ n ∈ Icc 1 K, b n * (n : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2
      = ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖∑ j ∈ range J, X j t₁ t₂‖ ^ 2 := by
        simp_rw [hsplit]
    _ ≤ ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, (J : ℝ) * ∑ j ∈ range J, ‖X j t₁ t₂‖ ^ 2 :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => hpt _ _
    _ = (J : ℝ) * ∑ j ∈ range J, ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖X j t₁ t₂‖ ^ 2 := by
        simp_rw [mul_sum]
        exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
    _ ≤ (J : ℝ) * ∑ _j ∈ range J, |C| * T ^ η * A ^ 2 * R := by
        gcongr with j hj
        exact hblock j hj
    _ = |C| * T ^ η * A ^ 2 * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 * R := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

/-- **Logarithms are bounded by small powers.** For every $\delta > 0$ there is $C \ge 0$ such
that $\lfloor \log_2 K \rfloor + 1 \le C K^{\delta}$ for every natural $K \ge 1$. -/
public theorem natLog_two_add_one_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → ((Nat.log 2 K + 1 : ℕ) : ℝ) ≤ C * (K : ℝ) ^ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 + 1 / (δ * Real.log 2), by positivity, fun K hK => ?_⟩
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (Nat.log 2 K : ℝ) * Real.log 2 ≤ Real.log K := by
    have h := Nat.pow_log_le_self 2 (by omega : K ≠ 0)
    have h' : ((2 : ℝ) ^ Nat.log 2 K) ≤ K := by exact_mod_cast h
    calc (Nat.log 2 K : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.log 2 K) := by
          rw [Real.log_pow]
      _ ≤ Real.log K := Real.log_le_log (by positivity) h'
  have h2 : Real.log K ≤ (K : ℝ) ^ δ / δ := Real.log_le_rpow_div (by positivity) hδ
  have h3 : 1 ≤ (K : ℝ) ^ δ := Real.one_le_rpow hK1 hδ.le
  have h4 : (Nat.log 2 K : ℝ) ≤ (K : ℝ) ^ δ / (δ * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc (Nat.log 2 K : ℝ) * (δ * Real.log 2) = ((Nat.log 2 K : ℝ) * Real.log 2) * δ := by ring
      _ ≤ ((K : ℝ) ^ δ / δ) * δ := by gcongr; exact h1.trans h2
      _ = (K : ℝ) ^ δ := by field_simp
  push_cast
  calc (Nat.log 2 K : ℝ) + 1 ≤ (K : ℝ) ^ δ / (δ * Real.log 2) + (K : ℝ) ^ δ := by linarith
    _ = (1 + 1 / (δ * Real.log 2)) * (K : ℝ) ^ δ := by field_simp; ring

/-! ### The moment bound -/

/-- **Moments of Dirichlet polynomials over differences of a separated set.** For every natural
$k \ge 1$ and every $\eta > 0$ there is $C$ such that for natural $L$, real $T \ge 1$ with
$L \le T^2$, complex coefficients with $|a_m| \le 1$ and every $1$-separated finite set $W$
contained in an interval of length $T$,
$$\sum_{t_1, t_2 \in W} \Bigl|\sum_{1 \le m \le L} a_m m^{i(t_1 - t_2)}\Bigr|^2 \le C T^{\eta}
\bigl(|W|^2 L + |W|^{2 - 1/k} L^2 + |W|^{2 - 3/(4k)} T^{1/(2k)} L\bigr),$$
provided Heath-Brown's double sum bound holds.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§6, (6.2)–(6.4))][guth2024largevalues]. -/
public theorem sum_norm_sq_dirichlet_diff_le (hH : HeathBrownBound) (k : ℕ) (hk : 1 ≤ k)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (a : ℕ → ℂ) (T T₀ : ℝ) (W : Finset ℝ),
      1 ≤ T → (L : ℝ) ≤ T ^ 2 → (∀ m, ‖a m‖ ≤ 1) → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) →
      Separated W 1 →
      ∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖∑ m ∈ Icc 1 L, a m * (m : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2 ≤
        C * T ^ η * ((W.card : ℝ) ^ 2 * L + (W.card : ℝ) ^ ((2 : ℝ) - 1 / k) * (L : ℝ) ^ 2 +
          (W.card : ℝ) ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k)) * L) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨Cd, hCd⟩ :=
    ArithmeticFunction.card_finMulAntidiag_le_rpow (j + 1) (η := η / 12) (by positivity)
  obtain ⟨CH, hCH0, hCH⟩ := heathBrown_Icc_one hH (η := (j + 1 : ℕ) * η / 3) (by positivity)
  obtain ⟨CJ, hCJ0, hCJ⟩ := natLog_two_add_one_le_rpow (δ := η / 12) (by positivity)
  have hCd0 : 0 ≤ Cd := by
    have h := hCd 1 one_ne_zero
    rw [Nat.cast_one, Real.one_rpow, mul_one] at h
    exact (Nat.cast_nonneg _).trans h
  set D := CH * Cd ^ 2 * CJ ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D ^ ((1 : ℝ) / (j + 1 : ℕ)), by positivity, fun L a T T₀ W hT hL ha hW hsep => ?_⟩
  have hT0 : 0 < T := by linarith
  have hkR : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · simp only [sum_empty]
    positivity
  rcases Nat.eq_zero_or_pos L with rfl | hL1
  · simp only [Icc_eq_empty_of_lt one_pos, sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sum_const_zero]
    positivity
  set w : ℝ := (W.card : ℝ) with hw
  have hw1 : 1 ≤ w := by
    rw [hw]
    exact_mod_cast hWne.card_pos
  have hw0 : 0 < w := by linarith
  set K := L ^ (j + 1) with hK
  have hK1 : 1 ≤ K := Nat.one_le_pow _ _ hL1
  have hKR : (K : ℝ) = (L : ℝ) ^ (j + 1) := by rw [hK, Nat.cast_pow]
  -- Hölder's inequality over the pairs and the expansion of the power
  have hHolder : (∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖∑ m ∈ Icc 1 L, a m * (m : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2) ^
      (j + 1) ≤ (w * w) ^ j * ∑ t₁ ∈ W, ∑ t₂ ∈ W,
        ‖∑ n ∈ Icc 1 K, powCoeff (j + 1) L a n * (n : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2 := by
    set f : ℝ × ℝ → ℝ := fun p => ‖∑ m ∈ Icc 1 L, a m * (m : ℂ) ^ (I * (p.1 - p.2))‖ ^ 2
      with hf
    have h := pow_sum_le_card_mul_sum_pow (s := W ×ˢ W) (f := f) (fun p _ => by positivity) j
    rw [card_product, Nat.cast_mul, sum_product, sum_product] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun t₁ _ => sum_congr rfl fun t₂ _ => ?_
    simp only [hf]
    rw [← pow_mul, mul_comm 2 (j + 1), pow_mul, ← norm_pow, pow_sum_cpow_eq]
  -- Heath-Brown's bound for the expanded polynomial
  have hA : ∀ n, ‖powCoeff (j + 1) L a n‖ ≤ Cd * (K : ℝ) ^ (η / 12) := by
    intro n
    by_cases hn : n ≤ K
    · rcases Nat.eq_zero_or_pos n with rfl | hn0
      · refine (norm_powCoeff_le (j + 1) L a ha 0).trans ?_
        have h0 : Nat.finMulAntidiag (j + 1) 0 = ∅ := by
          ext f
          simp
        rw [h0, card_empty, Nat.cast_zero]
        positivity
      · refine (norm_powCoeff_le (j + 1) L a ha n).trans ((hCd n hn0.ne').trans ?_)
        have hnK : (n : ℝ) ≤ K := by exact_mod_cast hn
        gcongr
    · rw [powCoeff_eq_zero (j + 1) L a (by omega), norm_zero]
      positivity
  have hQ := hCH K (powCoeff (j + 1) L a) (Cd * (K : ℝ) ^ (η / 12)) T T₀ W hT hA hW hsep
  -- the losses are powers of `T`
  have hK' : (K : ℝ) ≤ (T ^ 2) ^ (j + 1) := by
    rw [hKR]
    exact pow_le_pow_left₀ (by positivity) hL _
  have hKpow : ((K : ℝ) ^ (η / 12)) ^ 2 ≤ T ^ ((j + 1 : ℕ) * η / 3) := by
    calc ((K : ℝ) ^ (η / 12)) ^ 2 ≤ (((T ^ 2) ^ (j + 1)) ^ (η / 12)) ^ 2 := by
          gcongr
      _ = T ^ ((j + 1 : ℕ) * η / 3) := by
          rw [← pow_mul, ← Real.rpow_natCast T (2 * (j + 1)), ← Real.rpow_mul hT0.le,
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul hT0.le]
          congr 1
          push_cast
          ring
  have hA2 : (Cd * (K : ℝ) ^ (η / 12)) ^ 2 ≤ Cd ^ 2 * T ^ ((j + 1 : ℕ) * η / 3) := by
    rw [mul_pow]
    gcongr
  have hJ2 : ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 ≤ CJ ^ 2 * T ^ ((j + 1 : ℕ) * η / 3) := by
    calc ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 ≤ (CJ * (K : ℝ) ^ (η / 12)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hCJ K hK1) 2
      _ ≤ CJ ^ 2 * T ^ ((j + 1 : ℕ) * η / 3) := by
          rw [mul_pow]
          gcongr
  -- the algebra of the exponents
  set a₁ := w ^ 2 * (L : ℝ) with ha₁
  set b₁ := w ^ ((2 : ℝ) - 1 / (j + 1 : ℕ)) * (L : ℝ) ^ 2 with hb₁
  set c₁ := w ^ ((2 : ℝ) - 3 / (4 * (j + 1 : ℕ))) * T ^ ((1 : ℝ) / (2 * (j + 1 : ℕ))) * L
    with hc₁
  have e₁ : a₁ ^ (j + 1) = (w * w) ^ j * w ^ 2 * (L : ℝ) ^ (j + 1) := by
    rw [ha₁]
    ring
  have e₂ : b₁ ^ (j + 1) = (w * w) ^ j * w * ((L : ℝ) ^ (j + 1)) ^ 2 := by
    rw [hb₁, mul_pow, ← Real.rpow_mul_natCast hw0.le,
      show ((2 : ℝ) - 1 / (j + 1 : ℕ)) * ((j + 1 : ℕ) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) by
        push_cast
        field_simp
        ring, Real.rpow_natCast]
    ring
  have e₃ : c₁ ^ (j + 1) = (w * w) ^ j * w ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) *
      (L : ℝ) ^ (j + 1) := by
    rw [hc₁, mul_pow, mul_pow, ← Real.rpow_mul_natCast hw0.le, ← Real.rpow_mul_natCast hT0.le,
      show (w * w) ^ j = w ^ ((2 * j : ℕ) : ℝ) by rw [Real.rpow_natCast]; ring,
      ← Real.rpow_add hw0]
    congr 3
    · push_cast
      field_simp
      ring
    · push_cast
      field_simp
  have hR : (w * w) ^ j * (w ^ 2 * K + w * (K : ℝ) ^ 2 +
      w ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * K) = a₁ ^ (j + 1) + b₁ ^ (j + 1) + c₁ ^ (j + 1) := by
    rw [e₁, e₂, e₃, hKR]
    ring
  have hpow : (∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖∑ m ∈ Icc 1 L, a m * (m : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2) ^
      (j + 1) ≤ (D ^ ((1 : ℝ) / (j + 1 : ℕ)) * T ^ η * (a₁ + b₁ + c₁)) ^ (j + 1) := by
    have hT3 : 0 ≤ T ^ ((j + 1 : ℕ) * η / 3) := by positivity
    calc _ ≤ (w * w) ^ j * (CH * T ^ ((j + 1 : ℕ) * η / 3) * (Cd * (K : ℝ) ^ (η / 12)) ^ 2 *
          ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 * (w ^ 2 * K + w * (K : ℝ) ^ 2 +
            w ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * K)) :=
          hHolder.trans (mul_le_mul_of_nonneg_left hQ (by positivity))
      _ ≤ (w * w) ^ j * (CH * T ^ ((j + 1 : ℕ) * η / 3) *
          (Cd ^ 2 * T ^ ((j + 1 : ℕ) * η / 3)) * (CJ ^ 2 * T ^ ((j + 1 : ℕ) * η / 3)) *
          (w ^ 2 * K + w * (K : ℝ) ^ 2 + w ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * K)) := by
          gcongr
      _ = D * (T ^ ((j + 1 : ℕ) * η / 3) * T ^ ((j + 1 : ℕ) * η / 3) *
          T ^ ((j + 1 : ℕ) * η / 3)) * ((w * w) ^ j * (w ^ 2 * K + w * (K : ℝ) ^ 2 +
            w ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * K)) := by
          rw [hD]
          ring
      _ = D * (T ^ η) ^ (j + 1) * (a₁ ^ (j + 1) + b₁ ^ (j + 1) + c₁ ^ (j + 1)) := by
          rw [hR, ← Real.rpow_add hT0, ← Real.rpow_add hT0, ← Real.rpow_mul_natCast hT0.le]
          congr 3
          ring
      _ ≤ D * (T ^ η) ^ (j + 1) * (a₁ + b₁ + c₁) ^ (j + 1) := by
          have h₁ := pow_add_pow_le (by positivity : 0 ≤ a₁) (by positivity : 0 ≤ b₁)
            (n := j + 1) (by omega)
          have h₂ := pow_add_pow_le (by positivity : 0 ≤ a₁ + b₁) (by positivity : 0 ≤ c₁)
            (n := j + 1) (by omega)
          gcongr
          linarith
      _ = (D ^ ((1 : ℝ) / (j + 1 : ℕ)) * T ^ η * (a₁ + b₁ + c₁)) ^ (j + 1) := by
          rw [mul_pow, mul_pow, one_div, Real.rpow_inv_natCast_pow hD0 (by omega)]
  exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
