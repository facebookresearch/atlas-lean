/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.LSeries.WeakPNT
import MathlibExt.Analysis.SpecialFunctions.LogFactorialAsymptotics
import Mathlib.Tactic

/-!
# Factoring a factorial into large factors

Reserve one two from each of `⌊δn⌋` even factors in `1, …, n`. Exchange primes whose
logarithms differ by between `δ` and `3δ` to bring the factors closer to a common target.
For any set of indices of positive density, the primes up to `n` missing from all its
factors have bounded reciprocal sum. This follows from a second moment estimate and a
bound on how many prime factors the exchanges can remove.
The prime number theorem then gives an exchange whenever both the high and the low
sets have positive density. The reserve covers the remaining small set of deficits.
-/

namespace MathlibExt.NumberTheory.FactorialLargeFactorsErdosProblem391Wanted

@[expose] public section

/-- `t(n)`: the largest `t` such that `n! = a₁ ⋯ aₙ` with every factor `aᵢ ≥ t`. -/
noncomputable def largestLeastFactor (n : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ a : Fin n → ℕ, ∏ i, a i = Nat.factorial n ∧ ∀ i, t ≤ a i}

/-- Erdős Problem 391, first question: `t(n) / n → 1 / e`. -/
def largestLeastFactorRatioTendsto : Prop :=
  Filter.Tendsto (fun n : ℕ => (largestLeastFactor n : ℝ) / n) Filter.atTop
    (nhds (1 / Real.exp 1))

end

open Filter Finset Real
open MathlibExt.Analysis.SpecialFunctions.LogFactorialAsymptotics

noncomputable section

private def mass (s : Finset ℕ) : ℝ := ∑ p ∈ s, (1 : ℝ) / p

private def hits (s : Finset ℕ) (i : ℕ) : ℝ := ∑ p ∈ s, if p ∣ i then (1 : ℝ) else 0

private lemma mass_nonneg (s : Finset ℕ) : 0 ≤ mass s := by
  unfold mass
  positivity

-- The off-diagonal terms count multiples of products of distinct primes.
private lemma hits_second_moment {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    ∑ i ∈ Ioc 0 n, hits s i ^ 2 ≤ n * (mass s ^ 2 + mass s) := by
  simp only [hits, sq, sum_mul, mul_sum]
  rw [sum_comm]
  have h (p q : ℕ) (hp : p ∈ s) (hq : q ∈ s) :
      (∑ i ∈ Ioc 0 n, (if p ∣ i then (1 : ℝ) else 0) * (if q ∣ i then 1 else 0)) ≤
        n * (1 / (p : ℝ) * (1 / q) + if p = q then (1 : ℝ) / p else 0) := by
    by_cases he : p = q
    · subst q
      have ee (i : ℕ) : (if p ∣ i then (1 : ℝ) else 0) * (if p ∣ i then 1 else 0) =
          if p ∣ i then 1 else 0 := by split <;> simp
      simp_rw [ee]
      rw [sum_boole, Nat.Ioc_filter_dvd_card_eq_div, ite_true]
      apply (Nat.cast_div_le (α := ℝ)).trans
      rw [mul_add, mul_one_div (n : ℝ)]
      exact le_add_of_nonneg_left (by positivity)
    · have hc := (Nat.coprime_primes (hs p hp) (hs q hq)).mpr he
      have heq (i : ℕ) : (if p ∣ i then (1 : ℝ) else 0) * (if q ∣ i then 1 else 0) =
          if p * q ∣ i then 1 else 0 := by
        simp only [show p * q ∣ i ↔ p ∣ i ∧ q ∣ i from
          ⟨fun d => ⟨dvd_of_mul_right_dvd d, dvd_of_mul_left_dvd d⟩,
            fun d => hc.mul_dvd_of_dvd_of_dvd d.1 d.2⟩]
        by_cases hp' : p ∣ i <;> simp [hp']
      simp_rw [heq]
      rw [sum_boole, Nat.Ioc_filter_dvd_card_eq_div, ite_eq_right he, add_zero,
        one_div_mul_one_div, mul_one_div, ← Nat.cast_mul]
      exact Nat.cast_div_le
  calc
    _ ≤ ∑ p ∈ s, ∑ q ∈ s, n * (1 / (p : ℝ) * (1 / q) + if p = q then (1 : ℝ) / p else 0) := by
      refine sum_le_sum fun p hp => ?_
      rw [sum_comm]
      refine sum_le_sum fun q hq => ?_
      simpa only [mul_comm (if q ∣ _ then (1 : ℝ) else 0)] using h p q hp hq
    _ = _ := by
      simp only [← mul_sum, sum_add_distrib, sum_ite_eq, mass]
      simp [← sum_mul]

private lemma hits_variance {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) {n : ℕ}
    (hn : s.card ≤ n) :
    ∑ i ∈ Ioc 0 n, (mass s - hits s i) ^ 2 ≤ 3 * n * mass s := by
  have h₁ : (n : ℝ) * mass s - n ≤ ∑ i ∈ Ioc 0 n, hits s i := by
    unfold hits mass
    rw [sum_comm, mul_sum]
    have hcard : (s.card : ℝ) ≤ n := by exact_mod_cast hn
    calc
      _ ≤ (∑ p ∈ s, (n : ℝ) * (1 / p)) - ∑ _p ∈ s, (1 : ℝ) := by
        exact sub_le_sub_left (by simpa using hcard) _
      _ ≤ _ := by
        rw [← sum_sub_distrib]
        refine sum_le_sum fun p hp => ?_
        rw [sum_boole, Nat.Ioc_filter_dvd_card_eq_div, mul_one_div, sub_le_iff_le_add,
          div_le_iff₀ (by exact_mod_cast (hs p hp).pos)]
        exact_mod_cast (Nat.lt_div_mul_add (a := n) (hs p hp).pos).le.trans
          (by rw [add_mul, one_mul])
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Ioc,
    Nat.sub_zero, nsmul_eq_mul]
  nlinarith [hits_second_moment hs n, mul_le_mul_of_nonneg_left h₁ (mass_nonneg s)]

-- Every small logarithmic interval eventually has reciprocal mass ≫ 1 / log x.
private lemma prime_band {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > (0 : ℝ), ∀ᶠ t : ℝ in atTop, ∃ s : Finset ℕ,
      (∀ p ∈ s, Nat.Prime p ∧ t < log p ∧ log p ≤ t + δ) ∧ c ≤ (t + δ) * mass s := by
  have hlim : Tendsto (fun t : ℝ => (Chebyshev.theta (exp (t + δ)) -
      Chebyshev.theta (exp t)) / exp (t + δ)) atTop (nhds (1 - exp (-δ))) := by
    have h := Chebyshev.tendsto_theta_div_atTop.comp tendsto_exp_atTop
    have h₁ := h.comp (tendsto_atTop_add_const_right atTop δ tendsto_id)
    convert (h₁.sub (h.mul_const (exp (-δ)))).congr' _ using 1
    · rw [one_mul]
    · filter_upwards with t
      simp only [Function.comp_apply, id_eq, exp_add, exp_neg, sub_div]
      ring
  obtain ⟨c, hc, hc'⟩ := exists_between
    (show 0 < 1 - exp (-δ) by simpa using exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  refine ⟨c, hc, ?_⟩
  filter_upwards [hlim.eventually_const_lt hc', eventually_gt_atTop 0] with t ht ht₀
  let s := (⌊exp (t + δ)⌋₊).primesLE \ (⌊exp t⌋₊).primesLE
  have hs (p : ℕ) (hp : p ∈ s) : Nat.Prime p ∧ t < log p ∧ log p ≤ t + δ := by
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
    obtain ⟨h₃, hp'⟩ := Nat.mem_primesLE.mp h₁
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    exact ⟨hp', (lt_log_iff_exp_lt hp₀).mpr
      (lt_of_not_ge fun h => h₂ (Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hp'⟩)),
      (log_le_iff_le_exp hp₀).mpr ((Nat.le_floor_iff (exp_pos _).le).mp h₃)⟩
  refine ⟨s, hs, ?_⟩
  rw [lt_div_iff₀ (exp_pos _), Chebyshev.theta_eq_sum_primesLE,
    Chebyshev.theta_eq_sum_primesLE, ← sum_sdiff (Nat.primesLE_mono
      (Nat.floor_mono (exp_le_exp.mpr (by linarith : t ≤ t + δ)))), add_sub_cancel_right] at ht
  apply le_of_mul_le_mul_right _ (exp_pos (t + δ))
  refine ht.le.trans ?_
  unfold mass
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hpp, _, hp'⟩ := hs p hp
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  rw [mul_assoc, mul_comm (1 / (p : ℝ)), mul_one_div]
  exact hp'.trans (le_mul_of_one_le_right (by positivity)
    ((one_le_div hp₀).mpr ((log_le_iff_le_exp hp₀).mp hp')))

-- For each pair of separated bands, at least one band consists entirely of bad primes.
-- Summing over disjoint blocks gives a harmonic series, uniformly in the choice of `bad`.
private lemma missing_mass {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ bad : ℕ → Prop,
      (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → δ ≤ log p - log q →
        log p - log q ≤ 3 * δ → bad p ∨ bad q) →
      ∃ s : Finset ℕ, s.card ≤ n ∧ (∀ p ∈ s, Nat.Prime p ∧ bad p) ∧ R ≤ mass s := by
  obtain ⟨c, hc, h⟩ := prime_band hδ
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 h
  let A := max t₀ (3 * δ)
  have hA : 3 * δ ≤ A := le_max_right _ _
  have hA₀ : 0 < A := by linarith
  obtain ⟨K, hK⟩ := (tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_ge_atTop (R / (c / (2 * A))))).exists
  filter_upwards [eventually_ge_atTop ⌊exp (A * (K + 1))⌋₊] with n hn
  intro bad hb
  have aux (k : ℕ) : ∃ s : Finset ℕ,
      (∀ p ∈ s, Nat.Prime p ∧ bad p ∧ log p ≤ A * (k + 1)) ∧
      c / (2 * A) * ∑ j ∈ range k, (1 : ℝ) / (j + 1) ≤ mass s := by
    induction k with
    | zero => exact ⟨∅, by simp [mass]⟩
    | succ k ih =>
      obtain ⟨s, hs, hm⟩ := ih
      let t : ℝ := A * (k + 1)
      have htk : t₀ ≤ t := (le_max_left _ _).trans (le_mul_of_one_le_right hA₀.le
        (by simp))
      obtain ⟨u, hu, hu'⟩ := ht₀ t htk
      obtain ⟨v, hv, hv'⟩ := ht₀ (t + 2 * δ) (by linarith)
      have hblock : ∃ w : Finset ℕ,
          (∀ p ∈ w, Nat.Prime p ∧ bad p ∧ t < log p ∧ log p ≤ t + 3 * δ) ∧
          c ≤ (t + 3 * δ) * mass w := by
        by_cases hu₀ : ∀ q ∈ u, bad q
        · refine ⟨u, fun q hq => ⟨(hu q hq).1, hu₀ q hq, (hu q hq).2.1, ?_⟩,
            hu'.trans (mul_le_mul_of_nonneg_right (by linarith) (mass_nonneg _))⟩
          linarith [(hu q hq).2.2]
        push Not at hu₀
        obtain ⟨q, hq, hq'⟩ := hu₀
        refine ⟨v, fun p hp => ?_, by linarith⟩
        obtain ⟨hp₁, hp₂, hp₃⟩ := hv p hp
        obtain ⟨hq₁, hq₂, hq₃⟩ := hu q hq
        exact ⟨hp₁, (hb p q hp₁ hq₁ (by linarith) (by linarith)).resolve_right hq',
          by linarith, by linarith⟩
      obtain ⟨w, hw, hw'⟩ := hblock
      have hd : Disjoint s w := disjoint_left.mpr fun p hp hp' =>
        (hw p hp').2.2.1.not_ge (hs p hp).2.2
      refine ⟨s ∪ w, ?_, ?_⟩
      · intro p hp
        rw [Nat.cast_succ]
        rcases mem_union.mp hp with hps | hpw
        · exact ⟨(hs p hps).1, (hs p hps).2.1, by linarith [(hs p hps).2.2]⟩
        · exact ⟨(hw p hpw).1, (hw p hpw).2.1, by dsimp [t] at *; linarith [(hw p hpw).2.2.2]⟩
      · rw [sum_range_succ, mul_add, mass, sum_union hd]
        refine add_le_add hm ?_
        change c / (2 * A) * (1 / ((k : ℝ) + 1)) ≤ mass w
        rw [mul_one_div, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
        have : t + 3 * δ ≤ (k + 1 : ℝ) * (2 * A) := by
          dsimp [t]
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hA₀.le]
        exact hw'.trans (by nlinarith [mul_le_mul_of_nonneg_right this (mass_nonneg w)])
  obtain ⟨s, hs, hm⟩ := aux K
  refine ⟨s, ?_, fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩,
    (div_le_iff₀' (by positivity) |>.mp hK).trans hm⟩
  have hsub : s ⊆ Ioc 0 n := fun p hp => mem_Ioc.mpr ⟨(hs p hp).1.pos,
    (Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast (hs p hp).1.pos)).mp
      (hs p hp).2.2)).trans hn⟩
  simpa using card_le_card hsub

-- Removing a single prime costs at most one hit, no matter which set is tested.
private lemma hits_drop {x y p : ℕ} (hp : Nat.Prime p) (h : x ∣ y * p)
    {s : Finset ℕ} (hs : ∀ r ∈ s, Nat.Prime r) : hits s x ≤ hits s y + 1 := by
  have hh : hits s x ≤ hits s y + ∑ r ∈ s, if p = r then (1 : ℝ) else 0 := by
    unfold hits
    rw [← sum_add_distrib]
    refine sum_le_sum fun r hr => ?_
    by_cases hx : r ∣ x
    · rcases (hs r hr).dvd_mul.mp (hx.trans h) with hy | hrp
      · simp only [ite_eq_left hx, ite_eq_left hy]; split <;> norm_num
      · have : r = p := (Nat.prime_dvd_prime_iff_eq (hs r hr) hp).mp hrp
        subst r
        simp [hx]; split <;> norm_num
    · simp only [ite_eq_right hx]
      split_ifs <;> norm_num
  refine hh.trans (add_le_add le_rfl ?_)
  rw [sum_ite_eq]
  split <;> norm_num

private def target (n : ℕ) (δ : ℝ) := log n - 1 - 5 * δ

-- Charge the loss of a prime to a decrease in distance to the target.
private def Good (n : ℕ) (δ : ℝ) (i x : ℕ) : Prop :=
  0 < x ∧ log x ≤ log n ∧ ∀ s : Finset ℕ, (∀ r ∈ s, Nat.Prime r) →
    δ * (hits s i - hits s x) + |log x - target n δ| ≤ log n - log i + 4

private def Valid (n k : ℕ) (δ : ℝ) (a : ℕ → ℕ) : Prop :=
  (∏ i ∈ Ioc 0 n, a i) * 2 ^ k = n.factorial ∧ ∀ i ∈ Ioc 0 n, Good n δ i (a i)

private lemma initial {n k : ℕ} {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1 / 10) (hk : k ≤ n / 2) :
    ∃ a, Valid n k δ a := by
  obtain ⟨e, he, he'⟩ := exists_subset_card_eq
    (show k ≤ #{i ∈ Ioc 0 n | 2 ∣ i} by rwa [Nat.Ioc_filter_dvd_card_eq_div])
  let a := fun i : ℕ => if i ∈ e then i / 2 else i
  have hf (i : ℕ) : a i * (if i ∈ e then 2 else 1) = i := by
    dsimp [a]
    split
    · exact Nat.div_mul_cancel (mem_filter.mp (he ‹_›)).2
    · simp
  refine ⟨a, ?_, fun i hi => ?_⟩
  · have he₀ : e ⊆ Ioc 0 n := he.trans (filter_subset _ _)
    have hprod : (∏ i ∈ Ioc 0 n, if i ∈ e then 2 else 1 : ℕ) = 2 ^ k := by
      rw [prod_ite_mem, inter_eq_right.mpr he₀, prod_const, he']
    rw [← hprod, ← prod_mul_distrib]
    simp_rw [hf]
    exact prod_Ico_id_eq_factorial n
  · obtain ⟨hi₀, hi₁⟩ := mem_Ioc.mp hi
    have ha : 0 < a i := Nat.pos_of_ne_zero fun h => by
      have := hf i
      rw [h, zero_mul] at this
      exact hi₀.ne this
    have hl : log (a i) ≤ log n := log_le_log (by positivity)
      (by exact_mod_cast (Nat.le_of_dvd hi₀ ⟨_, (hf i).symm⟩).trans hi₁)
    have hi' : log i ≤ log n := log_le_log (by positivity) (by exact_mod_cast hi₁)
    have hdiv : i ∣ a i * 2 := by
      by_cases h : i ∈ e
      · exact dvd_of_eq (by simpa [h] using (hf i).symm)
      · simp [a, h]
    have hlow : log i ≤ log (a i) + log 2 := by
      rw [← log_mul (by positivity) (by positivity)]
      exact log_le_log (by positivity) (by exact_mod_cast Nat.le_of_dvd (by positivity) hdiv)
    refine ⟨ha, hl, fun s hs => ?_⟩
    have hcost := mul_le_mul_of_nonneg_left (hits_drop Nat.prime_two hdiv hs) hδ.le
    unfold target
    rw [← le_sub_iff_add_le', abs_le]
    constructor <;> linarith [log_two_lt_d9]

private lemma Good.exchange {n i x p q : ℕ} {δ : ℝ} (g : Good n δ i x) (hd : 0 < δ)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hx : p ∣ x)
    (hb : log x - (log p - log q) ≤ log n)
    (hmove : |log x - (log p - log q) - target n δ| + δ ≤ |log x - target n δ|) :
    Good n δ i (x / p * q) ∧
      |log (↑(x / p * q : ℕ)) - target n δ| + δ ≤ |log x - target n δ| := by
  have hx₀ := g.1
  have hp₀ := hp.pos
  have hq₀ := hq.pos
  have ha := Nat.div_pos (Nat.le_of_dvd hx₀ hx) hp₀
  have he : log (↑(x / p * q : ℕ)) = log x - (log p - log q) := by
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_div_charZero hx,
      log_div (by positivity) (by positivity)]
    ring
  rw [← he] at hb hmove
  refine ⟨⟨by positivity, hb, fun s hs => ?_⟩, hmove⟩
  have hdiv : x ∣ x / p * q * p := by
    rw [mul_right_comm, Nat.div_mul_cancel hx]
    exact dvd_mul_right _ _
  linarith [g.2.2 s hs, mul_le_mul_of_nonneg_left (hits_drop hp hdiv hs) hd.le]

private def cost (n : ℕ) (δ : ℝ) (a : ℕ → ℕ) : ℕ :=
  ⌊(∑ i ∈ Ioc 0 n, |log (a i) - target n δ|) / δ⌋₊

-- Minimise the discretised total distance. An exchange between a high and a low factor
-- would preserve validity and decrease the cost by at least one.
private lemma stable {n k : ℕ} {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1 / 10) (hk : k ≤ n / 2) :
    ∃ a, Valid n k δ a ∧ ∀ i ∈ Ioc 0 n, ∀ j ∈ Ioc 0 n,
      target n δ + 3 * δ < log (a i) → log (a j) < target n δ - 3 * δ →
      ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → δ ≤ log p - log q →
        log p - log q ≤ 3 * δ → p ∣ a i → ¬ q ∣ a j := by
  classical
  have hex : ∃ m, ∃ a, Valid n k δ a ∧ cost n δ a = m := by
    obtain ⟨a, ha⟩ := initial hδ hd hk
    exact ⟨_, a, ha, rfl⟩
  obtain ⟨a, ha, hmin⟩ := Nat.find_spec hex
  refine ⟨a, ha, ?_⟩
  intro i hi j hj hhi hlo p q hp hq hd₁ hd₂ hpi hqj
  have hne : j ≠ i := fun h => by subst j; linarith
  have hi' := ha.2 i hi
  have hj' := ha.2 j hj
  let x := a i / p * q
  let y := a j / q * p
  obtain ⟨hx, hx'⟩ := hi'.exchange hδ hp hq hpi (by linarith [hi'.2.1]) (by
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith)
  obtain ⟨hy, hy'⟩ := hj'.exchange hδ hq hp hqj (by linarith [hi'.2.1]) (by
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith)
  let b := Function.update (Function.update a j y) i x
  have bi : b i = x := Function.update_self ..
  have bj : b j = y := by simp [b, hne]
  have bo (l) (hli : l ≠ i) (hlj : l ≠ j) : b l = a l := by simp [b, hli, hlj]
  have hvalid : Valid n k δ b := by
    refine ⟨?_, fun l hl => ?_⟩
    · have hj₀ : j ∈ Ioc 0 n \ {i} := mem_sdiff.mpr ⟨hj, by simpa⟩
      have hxy : x * y = a i * a j := by
        dsimp [x, y]
        rw [mul_mul_mul_comm, mul_comm q p, ← mul_mul_mul_comm, Nat.div_mul_cancel hpi,
          Nat.div_mul_cancel hqj]
      rw [← ha.1, show (∏ l ∈ Ioc 0 n, b l) = ∏ l ∈ Ioc 0 n, a l from ?_]
      rw [prod_update_of_mem hi, prod_update_of_mem hj₀,
        prod_eq_mul_prod_sdiff_singleton_of_mem hi a,
        prod_eq_mul_prod_sdiff_singleton_of_mem hj₀ a, ← mul_assoc x y, hxy, mul_assoc]
    · by_cases hli : l = i
      · subst l; rw [bi]; exact hx
      by_cases hlj : l = j
      · subst l; rw [bj]; exact hy
      rw [bo l hli hlj]
      exact ha.2 l hl
  have hdec : (∑ l ∈ Ioc 0 n, |log (b l) - target n δ|) + δ ≤
      ∑ l ∈ Ioc 0 n, |log (a l) - target n δ| := by
    conv_lhs => rhs; rw [← sum_ite_eq_of_mem (Ioc 0 n) i (fun _ => δ) hi]
    rw [← sum_add_distrib]
    refine sum_le_sum fun l hl => ?_
    by_cases hli : l = i
    · subst l; rw [bi, ite_eq_left rfl]; exact hx'
    rw [ite_eq_right (Ne.symm hli), add_zero]
    by_cases hlj : l = j
    · subst l; rw [bj]; exact (le_add_of_nonneg_right hδ.le).trans hy'
    rw [bo l hli hlj]
  have hcost : cost n δ b < cost n δ a := by
    unfold cost
    apply Nat.le_floor
    rw [Nat.cast_succ, le_div_iff₀ hδ, add_mul, one_mul]
    refine (add_le_add_left ?_ _).trans hdec
    exact (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
  exact hcost.not_ge (hmin.trans_le (Nat.find_min' hex ⟨b, hvalid, rfl⟩))

-- Only a small set of indices can miss a set of primes of large reciprocal mass.
private lemma absent_bound {n k : ℕ} {δ : ℝ} {a : ℕ → ℕ} (ha : Valid n k δ a)
    (hδ : 0 < δ) (hd : δ ≤ 1 / 10) {u s : Finset ℕ} (hu : u ⊆ Ioc 0 n)
    (hs : ∀ p ∈ s, Nat.Prime p) (hsn : s.card ≤ n) (hmiss : ∀ p ∈ s, ∀ i ∈ u, ¬ p ∣ a i) :
    δ * mass s * u.card ≤ 11 * n := by
  have hbudget : δ * ∑ i ∈ u, hits s i ≤ 5 * n := by
    rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ u, (log n - log i + 4) := by
        refine sum_le_sum fun i hi => ?_
        have hz : hits s (a i) = 0 := sum_eq_zero fun p hp => ite_eq_right (hmiss p hp i hi)
        have h := (ha.2 i (hu hi)).2.2 s hs
        rw [hz, sub_zero] at h
        exact (le_add_of_nonneg_right (abs_nonneg _)).trans h
      _ ≤ ∑ i ∈ Ioc 0 n, (log n - log i + 4) := by
        refine sum_le_sum_of_subset_of_nonneg hu fun i hi _ => ?_
        obtain ⟨hi₀, hi₁⟩ := mem_Ioc.mp hi
        linarith [log_le_log (by positivity : (0 : ℝ) < i) (show (i : ℝ) ≤ n by exact_mod_cast hi₁)]
      _ ≤ _ := by
        simp only [sum_add_distrib, sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero,
          nsmul_eq_mul]
        linarith [le_sum_log_nat n]
  rcases (mass_nonneg s).eq_or_lt with h | h
  · rw [← h]; simp
  have hvar : (∑ i ∈ u, (mass s - hits s i) ^ 2) ≤ 3 * n * mass s :=
    (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)).trans (hits_variance hs hsn)
  have hsum : (u.card : ℝ) * mass s - 2 * ∑ i ∈ u, hits s i ≤ 3 * n := by
    apply le_of_mul_le_mul_right _ h
    refine le_trans ?_ hvar
    rw [sub_mul, mul_assoc, mul_assoc, sum_mul, mul_sum, ← nsmul_eq_mul, ← sum_const,
      ← sum_sub_distrib]
    exact sum_le_sum fun i hi => by nlinarith [sq_nonneg (hits s i)]
  nlinarith [mul_le_mul_of_nonneg_left hsum hδ.le,
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) n)]

private lemma many_high {n k : ℕ} {δ : ℝ} {a : ℕ → ℕ} (ha : Valid n k δ a)
    (hd : δ ≤ 1 / 10) (hk : (k : ℝ) ≤ δ * n) :
    δ * n ≤ 2 * (#{i ∈ Ioc 0 n | target n δ + 3 * δ < log (a i)} : ℝ) := by
  have hsum : (∑ i ∈ Ioc 0 n, log (a i)) + k * log 2 = log n.factorial := by
    have he : ((∏ i ∈ Ioc 0 n, (a i : ℝ)) * 2 ^ k) = n.factorial := by exact_mod_cast ha.1
    have hp (i) (hi : i ∈ Ioc 0 n) : (a i : ℝ) ≠ 0 := by exact_mod_cast (ha.2 i hi).1.ne'
    rw [← he, log_mul (prod_ne_zero_iff.mpr hp) (by positivity), log_prod hp, log_pow]
  have hh : (∑ i ∈ Ioc 0 n, log (a i)) ≤
      ∑ i ∈ Ioc 0 n, (target n δ + 3 * δ +
        2 * (if target n δ + 3 * δ < log (a i) then (1 : ℝ) else 0)) := by
    refine sum_le_sum fun i hi => ?_
    split
    · unfold target; linarith [(ha.2 i hi).2.1]
    · linarith
  rw [sum_add_distrib, ← mul_sum, sum_boole, sum_const, Nat.card_Ioc, Nat.sub_zero,
    nsmul_eq_mul, target] at hh
  unfold target
  have hf := le_sum_log_nat n
  rw [sum_log_eq_log_factorial] at hf
  linarith [mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9])
    (Nat.cast_nonneg (α := ℝ) k)]

-- A stable configuration has many high factors by the product constraint. The primes
-- missing on one side or the other have large mass, so the low side must be small.
private lemma few_low {δ η : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1 / 10) (hη : 0 < η) (he : 2 * η ≤ δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ δ * n → ∃ a, Valid n k δ a ∧
      (#{i ∈ Ioc 0 n | log (a i) < target n δ - 3 * δ} : ℝ) ≤ η * n := by
  classical
  let R := 12 / (δ * η)
  filter_upwards [missing_mass hδ (2 * R), eventually_gt_atTop 0] with n hmass hn
  intro k hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : k ≤ n / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by
    exact_mod_cast (show (k : ℝ) * 2 ≤ n by nlinarith))
  obtain ⟨a, ha, hswap⟩ := stable hδ hd hk'
  let H := {i ∈ Ioc 0 n | target n δ + 3 * δ < log (a i)}
  let L := {i ∈ Ioc 0 n | log (a i) < target n δ - 3 * δ}
  let miss := fun (u : Finset ℕ) p => ∀ i ∈ u, ¬ p ∣ a i
  obtain ⟨s, hsn, hs, hm⟩ := hmass (fun p => miss H p ∨ miss L p) (by
    intro p q hp hq hd₁ hd₂
    by_cases h : miss H p
    · exact .inl (.inl h)
    unfold miss at h
    push Not at h
    obtain ⟨i, hi, hi'⟩ := h
    obtain ⟨hi₁, hi₂⟩ := mem_filter.mp hi
    refine .inr (.inr fun j hj => ?_)
    obtain ⟨hj₁, hj₂⟩ := mem_filter.mp hj
    exact hswap i hi₁ j hj₁ hi₂ hj₂ p q hp hq hd₁ hd₂ hi')
  have small (u w : Finset ℕ) (hu : u ⊆ Ioc 0 n) (hw : w ⊆ s) (hmw : R ≤ mass w)
      (hmw' : ∀ p ∈ w, miss u p) : (u.card : ℝ) < η * n := by
    have hb := absent_bound ha hδ hd hu (fun p hp => (hs p (hw hp)).1)
      ((card_le_card hw).trans hsn) hmw'
    have hl : 12 ≤ mass w * (δ * η) := (div_le_iff₀ (by positivity)).mp hmw
    by_contra! h
    have h₁ := mul_le_mul_of_nonneg_left h (mul_nonneg hδ.le (mass_nonneg w))
    linarith [mul_le_mul_of_nonneg_right hl hn'.le]
  refine ⟨a, ha, ?_⟩
  let w := s.filter (miss H)
  have hw : w ⊆ s := filter_subset _ _
  have hm₁ : mass w < R := by
    by_contra! h
    have h₁ := small H w (filter_subset _ _) hw h (fun p hp => (mem_filter.mp hp).2)
    have h₂ : δ * n ≤ 2 * (H.card : ℝ) := many_high ha hd hk
    linarith [mul_le_mul_of_nonneg_right he hn'.le]
  have hm₂ : R ≤ mass (s \ w) := by
    have hh : mass (s \ w) + mass w = mass s := sum_sdiff hw
    linarith
  refine (small L (s \ w) (filter_subset _ _) sdiff_subset hm₂ ?_).le
  intro p hp
  obtain ⟨hp₁, hp₂⟩ := mem_sdiff.mp hp
  exact (hs p hp₁).2.resolve_left fun h => hp₂ (mem_filter.mpr ⟨hp₁, h⟩)

-- The logarithmic tail has uniformly small total weight on a sparse set of indices.
private lemma tail_bound {n : ℕ} {u : Finset ℕ} (hu : u ⊆ Ioc 0 n) (hn : 0 < n)
    {B : ℝ} (hB : 0 < B) :
    ∑ i ∈ u, (log n - log i + 5) ≤ (log B + 5) * u.card + (n / B + 1) := by
  let m := ⌈(n : ℝ) / B⌉₊
  have hm : (n : ℝ) / B ≤ m := Nat.le_ceil _
  have hm' : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hl : log n ≤ log B + log m := by
    rw [← log_mul hB.ne' hm'.ne']
    exact log_le_log (by positivity) ((div_le_iff₀' hB).mp hm)
  have hsum : ∑ i ∈ u, (log m - log i) ≤ (m : ℝ) := by
    calc
      _ ≤ ∑ i ∈ u ∩ Ioc 0 m, (log m - log i) := by
        rw [← sum_ite_mem]
        refine sum_le_sum fun i hi => ?_
        split
        · exact le_rfl
        · have hi' := (mem_Ioc.mp (hu hi)).1
          have hmi : m ≤ i := le_of_not_gt fun h => ‹i ∉ Ioc 0 m› (mem_Ioc.mpr ⟨hi', h.le⟩)
          exact sub_nonpos.mpr (log_le_log hm' (by exact_mod_cast hmi))
      _ ≤ ∑ i ∈ Ioc 0 m, (log m - log i) := by
        refine sum_le_sum_of_subset_of_nonneg inter_subset_right fun i hi _ => ?_
        obtain ⟨hi₀, hi₁⟩ := mem_Ioc.mp hi
        exact sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast hi₁))
      _ ≤ _ := by
        rw [sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
        linarith [le_sum_log_nat m]
  calc
    _ ≤ ∑ i ∈ u, (log B + 5 + (log m - log i)) := sum_le_sum fun _ _ => by linarith
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm (u.card : ℝ)]
      exact add_le_add le_rfl (hsum.trans (Nat.ceil_lt_add_one (by positivity)).le)

-- Top up each low factor with a power of two, assigning the remaining twos to index 1.
private lemma restore {n k : ℕ} {δ : ℝ} {a : ℕ → ℕ} (ha : Valid n k δ a)
    (hδ : 0 < δ) (hn : 0 < n)
    (hbudget : (∑ i ∈ Ioc 0 n with log (a i) < target n δ - 3 * δ,
      (log n - log i + 5)) ≤ k * log 2) :
    ∃ b : ℕ → ℕ, (∏ i ∈ Ioc 0 n, b i) = n.factorial ∧
      ∀ i ∈ Ioc 0 n, 0 < b i ∧ target n δ - 3 * δ ≤ log (b i) := by
  let d (i : ℕ) := target n δ - 3 * δ - log (a i)
  let r (i : ℕ) := ⌈d i / log 2⌉₊
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hr : (∑ i ∈ Ioc 0 n, r i) ≤ k := by
    suffices h : (↑(∑ i ∈ Ioc 0 n, r i) : ℝ) * log 2 ≤ k * log 2 by
      exact_mod_cast (le_of_mul_le_mul_right h h₂)
    rw [Nat.cast_sum, sum_mul]
    refine le_trans ?_ hbudget
    rw [sum_filter]
    refine sum_le_sum fun i hi => ?_
    split
    · have hd : 0 < d i := sub_pos.mpr ‹_›
      have hr₁ : (r i : ℝ) < d i / log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hr₂ := (lt_div_iff₀ h₂).mp (sub_lt_iff_lt_add.mpr hr₁)
      have hc := (ha.2 i hi).2.2 ∅ (by simp)
      simp only [hits, sum_empty, sub_zero, mul_zero, zero_add] at hc
      dsimp [d] at hr₂
      linarith [(abs_le.mp hc).1, log_two_lt_d9]
    · have hd : d i ≤ 0 := sub_nonpos.mpr (le_of_not_gt ‹_›)
      have hz : r i = 0 := Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hd h₂.le)
      simp [hz]
  let f (i : ℕ) := r i + if 1 = i then k - ∑ j ∈ Ioc 0 n, r j else 0
  have hf : (∑ i ∈ Ioc 0 n, f i) = k := by
    have h₁ : 1 ∈ Ioc 0 n := mem_Ioc.mpr ⟨Nat.zero_lt_one, hn⟩
    unfold f
    rw [sum_add_distrib, sum_ite_eq_of_mem _ _ _ h₁, Nat.add_sub_of_le hr]
  refine ⟨fun i => a i * 2 ^ f i, ?_, fun i hi => ?_⟩
  · rw [prod_mul_distrib, prod_pow_eq_pow_sum, hf]
    exact ha.1
  · have hp := (ha.2 i hi).1
    refine ⟨by positivity, ?_⟩
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      log_mul (by positivity) (by positivity), log_pow]
    have hr' : d i / log 2 ≤ (f i : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (Nat.le_add_right _ _))
    exact sub_le_iff_le_add'.mp ((div_le_iff₀ h₂).mp hr')

private lemma bdd {n : ℕ} (hn : 0 < n) : BddAbove
    {t : ℕ | ∃ a : Fin n → ℕ, ∏ i, a i = Nat.factorial n ∧ ∀ i, t ≤ a i} := by
  refine ⟨n.factorial, ?_⟩
  rintro t ⟨a, ha, ht⟩
  let i : Fin n := ⟨0, hn⟩
  refine (ht i).trans (Nat.le_of_dvd (Nat.factorial_pos _) ?_)
  rw [← ha]
  exact dvd_prod_of_mem a (mem_univ i)

private lemma lower_bound {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1 / 10) :
    ∀ᶠ n : ℕ in atTop, exp (-1 - 8 * δ) ≤ (largestLeastFactor n : ℝ) / n := by
  let B := 32 / δ
  have hB : 1 ≤ B := (one_le_div hδ).mpr (by linarith)
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hB₁ := log_nonneg hB
  let η := δ / (32 * (log B + 5))
  have hη : 0 < η := by unfold η; positivity
  have he : 2 * η ≤ δ := by
    unfold η
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  filter_upwards [few_low hδ hd hη he, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)] with n h hn hn'
  let k := ⌊δ * n⌋₊
  have hk : (k : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
  obtain ⟨a, ha, hl⟩ := h k hk
  have hbudget : (∑ i ∈ Ioc 0 n with log (a i) < target n δ - 3 * δ,
      (log n - log i + 5)) ≤ k * log 2 := by
    refine (tail_bound (filter_subset _ _) hn hB').trans ?_
    have hc : (log B + 5) * (η * n) = δ * n / 32 := by
      unfold η
      field_simp
    have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ log B + 5 by positivity)
    rw [hc] at h₁
    have h₂ : (n : ℝ) / B = δ * n / 32 := by dsimp [B]; rw [div_div_eq_mul_div]; ring
    have h₃ : 32 ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp hn'
    have h₄ : δ * n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith [mul_le_mul_of_nonneg_left (show 1 / 2 ≤ log 2 by linarith [log_two_gt_d9])
      (Nat.cast_nonneg (α := ℝ) k)]
  obtain ⟨b, hb, hb'⟩ := restore ha hδ hn hbudget
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn₀]
  have hbound : ⌈exp (-1 - 8 * δ) * n⌉₊ ≤ largestLeastFactor n := by
    refine le_csSup (bdd hn) ⟨fun i => b (i + 1), ?_, fun i => Nat.ceil_le.mpr ?_⟩
    · rw [Fin.prod_univ_eq_prod_range (fun i => b (i + 1)), range_eq_Ico,
        prod_Ico_add' b 0 n 1]
      exact hb
    · obtain ⟨hp, hl'⟩ := hb' (i + 1) (mem_Ioc.mpr ⟨Nat.succ_pos _, i.isLt⟩)
      rw [← exp_log hn₀, ← exp_add, ← le_log_iff_exp_le (by positivity)]
      unfold target at hl'
      linarith
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hbound)

private lemma upper_bound : ∀ᶠ n : ℕ in atTop,
    (largestLeastFactor n : ℝ) / n ≤ exp (log n.factorial / n - log n) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hex : ∃ a : Fin n → ℕ, ∏ i, a i = Nat.factorial n ∧ ∀ i, largestLeastFactor n ≤ a i := by
    apply Nat.sSup_mem _ (bdd hn)
    exact ⟨0, fun i => (i : ℕ) + 1, by rw [Fin.prod_univ_eq_prod_range (fun i => i + 1),
      prod_range_add_one_eq_factorial], fun _ => Nat.zero_le _⟩
  obtain ⟨a, ha, ht⟩ := hex
  rw [exp_sub, exp_log hn']
  apply div_le_div_of_nonneg_right _ hn'.le
  by_cases hz : largestLeastFactor n = 0
  · rw [hz, Nat.cast_zero]; exact (exp_pos _).le
  rw [← log_le_iff_le_exp (by positivity), le_div_iff₀ hn', mul_comm]
  have hpos (i : Fin n) : (0 : ℝ) < a i :=
    Nat.cast_pos.mpr ((Nat.pos_of_ne_zero hz).trans_le (ht i))
  rw [← ha, Nat.cast_prod, log_prod (fun i _ => (hpos i).ne')]
  have ht₀ : (0 : ℝ) < largestLeastFactor n := by positivity
  simpa using sum_le_sum (s := (univ : Finset (Fin n)))
    (fun i _ => log_le_log ht₀ (Nat.cast_le.mpr (ht i)))

/--
Resolved true: Alexeev, Conway, Rosenfeld, Sutherland, Tao, Uhr and Ventullo proved `t(n)/n → 1/e`,
as a consequence of the sharper asymptotic `t(n)/n = 1/e - c₀/log n + O((log n)^{-1-c})` with
`c₀ = 0.3044…`, which is not proved here; erdosproblems.com/391 lists the problem as proved. Source:
T. F. Bloom, Erdős Problems, Problem #391,
https://www.erdosproblems.com/391 (status PROVED (LEAN)); resolution: B. Alexeev, E. Conway, M.
Rosenfeld, A. Sutherland, T. Tao, M. Uhr and K. Ventullo, Decomposing a factorial into large
factors, arXiv:2503.20170 (2025), t(n)/n = 1/e - c₀/log n + O((log n)^{-1-c}) with c₀ = 0.3044…
(erdosproblems.com/391), https://arxiv.org/abs/2503.20170.
-/
public theorem largestLeastFactorRatioTendsto_holds : largestLeastFactorRatioTendsto := by
  unfold largestLeastFactorRatioTendsto
  rw [one_div, ← exp_neg]
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have ht : Tendsto (fun d : ℝ => exp (-1 - 8 * d)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (exp (-1))) := by
      simpa [ContinuousWithinAt] using
        (show Continuous (fun d : ℝ => exp (-1 - 8 * d)) by fun_prop).continuousWithinAt
          (x := 0) (s := Set.Ioi 0)
    have hsmall : ∀ᶠ d : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < d ∧ d < 1 / 10 :=
      Filter.Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num)))
    obtain ⟨d, hd, hd', h⟩ := ((ht.eventually_const_lt hb).and hsmall).exists
    exact (lower_bound hd' h.le).mono fun n hn => hd.trans_le hn
  · exact (upper_bound.and (tendsto_log_factorial_div_sub_log.rexp.eventually_lt_const hb)).mono
      fun n hn => hn.1.trans_lt hn.2

end

end MathlibExt.NumberTheory.FactorialLargeFactorsErdosProblem391Wanted
