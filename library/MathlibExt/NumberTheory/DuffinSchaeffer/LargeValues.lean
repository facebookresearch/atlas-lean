/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.LargeValues.Union
public import MathlibExt.NumberTheory.DuffinSchaeffer.ZeroOne

/-!
# The Duffin–Schaeffer conjecture for large values

If every value of $\psi : \mathbb{N} \to \mathbb{R}$ is $0$ or at least $1/2$ and
$\sum_q \psi(q)\varphi(q)/q$ diverges, the limsup set of $\psi$ has Lebesgue measure $1$
(D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Ann. of Math. 192
(2020), Lemma 5.2, after A. D. Pollington and R. C. Vaughan, *The $k$-dimensional Duffin and
Schaeffer conjecture*, Mathematika 37 (1990), Theorem 2).

The proof caps $\psi$ at $k(q) = \min(\psi(q), q/\varphi(q))$, which keeps the series divergent
and makes $k(q)/q \to 0$. Windows of $q$ with $\sum k(q)\varphi(q)/q \ge 1$ give unions of measure
at least an absolute constant (`LargeValues.exists_volume_biUnion_approxSet_ge`), so the limsup
set of $k$ has positive measure, hence measure $1$ by Gallagher's zero-one law
(`volume_limsupSet_eq_zero_or_one`).

## Main results

* `largeValuesStatement`: Koukoulopoulos–Maynard Lemma 5.2.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open MeasureTheory Set Filter Topology LargeValues

/-- Euler's totient function grows at least like a square root: `φ(n) ≥ √n / 256^6`. -/
private lemma sqrt_div_le_totient {n : ℕ} (hn : 1 ≤ n) : Real.sqrt n / 256 ^ 6 ≤ Nat.totient n := by
  have hn0 : n ≠ 0 := by omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := two_pow_card_primeFactors_le hn0 (X := n) (by positivity) (by nlinarith)
  have h1 : (1 : ℝ) ≤ 2 ^ n.primeFactors.card := one_le_pow₀ (by norm_num)
  rw [cast_totient_eq_mul_prod]
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **The Duffin–Schaeffer conjecture for large values** (Koukoulopoulos–Maynard Lemma 5.2, after
A. D. Pollington and R. C. Vaughan, *The $k$-dimensional Duffin and Schaeffer conjecture*,
Mathematika 37 (1990), Theorem 2). If every value of $\psi : \mathbb{N} \to \mathbb{R}$ is $0$
or at least $1/2$ and $\sum_q \psi(q)\varphi(q)/q$ diverges, then the limsup set of $\psi$ has
Lebesgue measure $1$. -/
theorem largeValuesStatement : LargeValuesStatement := by
  intro ψ hψ hdiv
  have hψ0 : ∀ q, 0 ≤ ψ q := fun q ↦ by rcases hψ q with h | h <;> linarith
  set k : ℕ → ℝ := fun q ↦ min (ψ q) (q / Nat.totient q) with hk
  have hk0 : ∀ q, 0 ≤ k q := fun q ↦ le_min (hψ0 q) (by positivity)
  have hkψ : ∀ q, k q ≤ ψ q := fun q ↦ min_le_left _ _
  have hqφ : ∀ q, 1 ≤ q → (1 : ℝ) ≤ q / Nat.totient q := by
    intro q hq
    have h1 : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
    rw [le_div_iff₀ h1, one_mul]; exact_mod_cast Nat.totient_le q
  -- `k(q)/q → 0`
  have hlim : Tendsto (fun q ↦ k q / q) atTop (𝓝 0) := by
    have ht : Tendsto (fun q : ℕ ↦ (256 : ℝ) ^ 6 / Real.sqrt q) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun q ↦ div_nonneg (hk0 q) (Nat.cast_nonneg q))
      ?_ ht
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have h1 : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq'
    calc k q / q ≤ (q / Nat.totient q) / q := by gcongr; exact min_le_right _ _
      _ = 1 / Nat.totient q := by field_simp
      _ ≤ 256 ^ 6 / Real.sqrt q := by
          rw [div_le_div_iff₀ h1 hs, one_mul]
          have := sqrt_div_le_totient hq
          rw [div_le_iff₀ (by positivity)] at this
          linarith
  -- the capped series still diverges
  set W : ℕ → ℝ := fun q ↦ k q * Nat.totient q / q with hW
  have hW0 : ∀ q, 0 ≤ W q := fun q ↦ by have := hk0 q; simp only [hW]; positivity
  have hWdiv : ¬ Summable W := by
    intro hs
    apply hdiv
    refine hs.congr_atTop ?_
    filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos),
      eventually_ge_atTop 1] with q hq hq1
    have h1 : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq1
    by_cases hc : ψ q ≤ q / Nat.totient q
    · simp only [hW, hk, min_eq_left hc]
    · exfalso
      push Not at hc
      have : W q = 1 := by
        simp only [hW, hk, min_eq_right hc.le]; field_simp
      linarith
  -- uniform lower bound on the tails
  obtain ⟨c, hc0, hc⟩ := exists_volume_biUnion_approxSet_ge
  have htail : ∀ n : ℕ, ENNReal.ofReal c ≤ volume (⋃ i ≥ n, approxSet k i) := by
    intro n
    set X0 := max n 2
    have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hW0).1 hWdiv
    obtain ⟨N, hN⟩ := (tendsto_atTop.1 ht (∑ i ∈ Finset.range X0, W i + 1)).exists
    have hX0N : X0 ≤ N := by
      by_contra h
      push Not at h
      have : ∑ i ∈ Finset.range N, W i ≤ ∑ i ∈ Finset.range X0, W i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h.le)
          fun i _ _ ↦ hW0 i
      linarith
    set F := (Finset.Ico X0 N).filter (fun q ↦ ψ q ≠ 0) with hF
    have hFcond : ∀ q ∈ F, 2 ≤ q ∧ 1 / 2 ≤ k q ∧ k q ≤ q := by
      intro q hq
      simp only [hF, Finset.mem_filter, Finset.mem_Ico] at hq
      have hq2 : 2 ≤ q := le_trans (le_max_right _ _) hq.1.1
      have hψq : 1 / 2 ≤ ψ q := (hψ q).resolve_left hq.2
      have hq1 := hqφ q (by omega)
      have h1 : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
      refine ⟨hq2, le_min hψq (by linarith), (min_le_right _ _).trans ?_⟩
      exact div_le_self (Nat.cast_nonneg _) h1
    have hFsum : 1 ≤ ∑ q ∈ F, k q * Nat.totient q / q := by
      have e : ∑ q ∈ F, k q * Nat.totient q / q = ∑ q ∈ Finset.Ico X0 N, W q := by
        rw [hF, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs with h
        · rfl
        · push Not at h
          simp [hW, hk, h, min_eq_left (show (0 : ℝ) ≤ q / Nat.totient q by positivity)]
      rw [e, Finset.sum_Ico_eq_sub _ hX0N]
      linarith
    calc ENNReal.ofReal c ≤ volume (⋃ q ∈ F, approxSet k q) := hc k F hFcond hFsum
      _ ≤ _ := by
          refine measure_mono fun x hx ↦ ?_
          simp only [mem_iUnion, exists_prop] at hx ⊢
          obtain ⟨q, hq, hx⟩ := hx
          simp only [hF, Finset.mem_filter, Finset.mem_Ico] at hq
          exact ⟨q, le_trans (le_max_left _ _) hq.1.1, hx⟩
  -- positivity of the limsup set
  have hpos : ENNReal.ofReal c ≤ volume (limsupSet k) := by
    rw [limsupSet_eq, limsup_eq_iInf_iSup_of_nat]
    have hmeas : ∀ n, NullMeasurableSet (⋃ i ≥ n, approxSet k i) volume := fun n ↦
      (MeasurableSet.biUnion (to_countable _) fun i _ ↦ measurableSet_approxSet k i)
        |>.nullMeasurableSet
    have hanti : Antitone fun n : ℕ ↦ ⋃ i ≥ n, approxSet k i := by
      intro m n hmn x hx
      simp only [mem_iUnion, exists_prop] at hx ⊢
      obtain ⟨i, hi, hx⟩ := hx
      exact ⟨i, hmn.trans hi, hx⟩
    have hfin : ∃ n, volume (⋃ i ≥ n, approxSet k i) ≠ ⊤ := ⟨0, by
      refine ne_top_of_le_ne_top (b := volume (Icc (0 : ℝ) 1)) (by simp [Real.volume_Icc]) ?_
      refine measure_mono fun x hx ↦ ?_
      simp only [mem_iUnion, exists_prop] at hx
      obtain ⟨i, -, hx⟩ := hx
      exact approxSet_subset_Icc k i hx⟩
    have hT := tendsto_measure_iInter_atTop hmeas hanti hfin
    simp only [iInf_eq_iInter, iSup_eq_iUnion] at hT ⊢
    exact ge_of_tendsto hT (Eventually.of_forall htail)
  have hk1 : volume (limsupSet k) = 1 := by
    rcases volume_limsupSet_eq_zero_or_one k hk0 hlim with h | h
    · exfalso
      rw [h] at hpos
      exact (ENNReal.ofReal_pos.2 hc0).ne' (le_antisymm hpos zero_le)
    · exact h
  refine le_antisymm ?_ ?_
  · calc volume (limsupSet ψ) ≤ volume (Icc (0 : ℝ) 1) := measure_mono (limsupSet_subset_Icc ψ)
      _ = 1 := by simp [Real.volume_Icc]
  · rw [← hk1]
    refine measure_mono fun x hx ↦ ?_
    exact Set.Infinite.mono (fun q hq ↦ approxSet_mono (hkψ q) hq) hx

end MathlibExt.NumberTheory.DuffinSchaeffer
