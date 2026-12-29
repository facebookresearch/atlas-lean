/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClusters.AverageProgressions
public import MathlibExt.NumberTheory.PrimeClusters.PrimeClusterWeights
public import MathlibExt.NumberTheory.PrimeClusters.ProfileBounds
import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import MathlibExt.NumberTheory.PrimeCounting.MertensSecondTheorem
import Mathlib.Tactic

/-!
# Progression discrepancies at the sieve cutoff

Use the common integer interval of length `R^100` for ordinary and shifted prime sums.
The upper support of the logarithmic triangle is open, so the right endpoint adds nothing.
-/

namespace MathlibExt.NumberTheory.PrimeClusters

open Finset

open Filter MetaMathlibExt


/-- For `N > 0` and `4 * u ≤ N`, summing `primeWeight N (x + u)` over `x < N` in class `a`
modulo `q` gives `primeProgression N` in class `a + u`. -/
public lemma classSum_primeWeight {N q u : ℕ} (hn : 0 < N) (hu : 4 * u ≤ N) (a : ZMod q) :
    classSum N a (fun x ↦ primeWeight N (x + u)) = primeProgression N (a + (u : ZMod q)) := by
  let f (x : ℕ) := if a + u = (x : ZMod q) then primeWeight N x else 0
  have hz {x : ℕ} (h : x ≤ u ∨ N ≤ x) : f x = 0 := by
    have hw : primeWeight N x = 0 := by
      by_contra hw
      obtain ⟨_,hl,hh⟩ := primeWeight_support (by positivity) hw
      rw [div_lt_iff₀ (by norm_num)] at hl
      norm_cast at hl hh
      omega
    simp [f,hw]
  have h1 : ∑ x ∈ range u, f x = 0 :=
    sum_eq_zero fun x hx ↦ hz (Or.inl (mem_range.mp hx).le)
  have h2 : ∑ x ∈ range u, f (N + x) = 0 :=
    sum_eq_zero fun x _ ↦ hz (Or.inr (by omega))
  have ht : ∑ x ∈ range N, f (u + x) = ∑ x ∈ range N, f x := by
    have h := congrArg (fun n ↦ ∑ x ∈ range n, f x) (add_comm u N)
    rwa [sum_range_add, sum_range_add f N u, h1, h2, zero_add, add_zero] at h
  have h3 (x : ℕ) : (if a = (x : ZMod q) then primeWeight N (x + u) else 0) = f (u + x) := by
    simp [f, add_comm u x]
  rw [classSum, primeProgression, Nat.floor_natCast, sum_range_succ]
  simp_rw [h3,ht]
  change _ = _ + f N
  rw [hz (Or.inr le_rfl), add_zero]

private lemma sieveModuli_range {P : Finset ℕ} {W R : ℕ} (hw : 0 < W) (hr : W ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) : sieveModuli P W R ⊆ Icc 1 (R ^ 4) := by
  intro q h
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  obtain ⟨hd,hle⟩ := mem_filter.mp hd
  have hr' : 1 ≤ R := hw.trans_le hr
  exact mem_Icc.mpr ⟨mul_pos hw (prod_pos fun p h ↦ (hp p (mem_powerset.mp hd h)).pos),
    (Nat.mul_le_mul hr hle).trans (by rw [← pow_succ']; exact Nat.pow_le_pow_right hr' (by decide))⟩

private lemma sieveModuli_valid {P : Finset ℕ} {W R e : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (he : e.Prime) (hne : e ∉ P)
    (q : ℕ) (hq : q ∈ sieveModuli P W R) :
    ∃ d : ℕ, Squarefree d ∧ ¬ e ∣ d ∧ q ∣ W * d := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
  have hs := mem_powerset.mp (mem_filter.mp hd).1
  have hd' (p : ℕ) (h : p ∈ d) := hp p (hs h)
  have hf := Nat.primeFactors_prod hd'
  have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ d, p)
  rw [hf] at hsq
  refine ⟨_,hsq,?_,dvd_refl _⟩
  intro h
  have hem := Nat.mem_primeFactors.mpr ⟨he,h,hsq.ne_zero⟩
  rw [hf] at hem
  exact hne (hs hem)

private lemma pow_level (R : ℕ) : ⌊((R ^ 100 : ℕ) : ℝ) ^ (1 / 25 : ℝ)⌋₊ = R ^ 4 := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    show (↑(100:ℕ) : ℝ) * (1 / 25 : ℝ) = ↑(4:ℕ) by norm_num, Real.rpow_natCast,
    ← Nat.cast_pow, Nat.floor_natCast]

private lemma ordinary_bound (j A : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ Q : Finset ℕ, Q ⊆ Icc 1 (R ^ 4) →
      ∑ q ∈ Q, (q.divisors.card : ℝ) ^ j * 1 ≤
        ((R ^ 100 : ℕ) : ℝ) / Real.log ((R ^ 100 : ℕ) : ℝ) ^ A := by
  let B := (2 ^ j : ℕ)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (2 * B + 2 * A) one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hl.eventually_ge_atTop 100,
    h.eventually (gt_mem_nhds zero_lt_one)] with R hr hl' hh
  intro Q hQ
  change 100 ≤ Real.log R at hl'
  have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have hlog : 0 < Real.log R := by linarith
  simp only [Function.comp_apply, one_mul, add_zero] at hh
  have hpow := (div_lt_one (show 0 < (R:ℝ) by positivity)).mp hh
  have h1 : 1 + Real.log ((R ^ 4 : ℕ) : ℝ) ≤ Real.log R ^ 2 := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num; nlinarith
  have h2 : Real.log ((R ^ 100 : ℕ) : ℝ) ≤ Real.log R ^ 2 := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num; nlinarith
  have h3 : 0 < Real.log ((R ^ 100 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; positivity
  rw [le_div_iff₀ (by positivity)]
  have hs : ∑ q ∈ Q, (q.divisors.card : ℝ) ^ j * 1 ≤
      ((R ^ 4 : ℕ) : ℝ) * (1 + Real.log ((R ^ 4 : ℕ) : ℝ)) ^ B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hQ (by intros; positivity)).trans
        (DirichletPolynomial.sum_divisor_pow_div_le j _)) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun q hq ↦ ?_
    obtain ⟨hq,hq'⟩ := mem_Icc.mp (hQ hq)
    rw [mul_one, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    gcongr
  have hl0 := Real.log_natCast_nonneg (R ^ 4)
  calc
    _ ≤ ((R ^ 4 : ℕ) : ℝ) * (Real.log R ^ 2) ^ B * (Real.log R ^ 2) ^ A :=
      mul_le_mul (hs.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
    _ = (R:ℝ) ^ 4 * Real.log R ^ (2 * B + 2 * A) := by rw [pow_add, pow_mul, pow_mul,
        Nat.cast_pow, mul_assoc]
    _ ≤ (R:ℝ) ^ 4 * R := by gcongr
    _ ≤ _ := by rw [← pow_succ, Nat.cast_pow]; gcongr; norm_num

private lemma prime_factor_bound :
    ∀ᶠ R : ℕ in atTop, ∀ P : Finset ℕ, P ⊆ R.primesLE →
      Real.exp (∑ p ∈ P, 1 / (p : ℝ)) ≤ Real.log ((R ^ 100 : ℕ) : ℝ) ^ 2 := by
  have h := tendsto_sum_primesLE_one_div_sub_log_log.eventually
    (gt_mem_nhds (show meisselMertensConstant < meisselMertensConstant + 1 by linarith))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h, eventually_gt_atTop 1,
    hl.eventually_ge_atTop (Real.exp (meisselMertensConstant + 1))] with R hr hr' he
  intro P hp
  have hlog := Real.log_pos (show (1:ℝ) < R by exact_mod_cast hr')
  change Real.exp (meisselMertensConstant + 1) ≤ Real.log R at he
  calc
    _ ≤ Real.exp (meisselMertensConstant + 1 + Real.log (Real.log R)) := by
      rw [Real.exp_le_exp]
      refine le_trans (sum_le_sum_of_subset_of_nonneg hp (by intros; positivity)) ?_
      linarith
    _ ≤ Real.log R ^ 2 := by rw [Real.exp_add, Real.exp_log hlog, sq]; gcongr
    _ ≤ _ := by
      rw [Nat.cast_pow, Real.log_pow]
      gcongr
      norm_num
      linarith

private lemma absorb {L X B : ℝ} {W j : ℕ} (hW : 0 < W) (hL : 0 < L)
    (hx : 0 ≤ X) (hb : B * W ≤ L) :
    B * ((L ^ 2) ^ j * (X / L ^ (2 * j + 1))) ≤ X / W := by
  rw [pow_add, pow_mul, pow_one]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hb hx]

/-- Fix `k`, `r` and `W > 0`. For every sufficiently large `R`, one can exclude a prime
`e > W` so that for every set of primes up to `R` avoiding `e`, the discrepancy sum for
the squared profile at length `R^100` is at most `R^100/W`, both for the constant error
`1` and for `primeError (R^100)`. -/
public theorem sieve_discrepancy (k r W : ℕ) (hW : 0 < W) :
    ∀ᶠ R : ℕ in atTop, ∃ e : ℕ, e.Prime ∧ W < e ∧
      ∀ P : Finset ℕ, P ⊆ R.primesLE → e ∉ P →
      ∀ δ : ℕ → ℝ, (δ = (fun _ ↦ 1) ∨ δ = primeError (R ^ 100 : ℕ)) →
        (∑ u : Fin k → Fin r, profileWeight u) ^ 2 *
          (Real.exp (6 * (k : ℝ) * ∑ p ∈ P, 1 / (p : ℝ)) *
            ∑ q ∈ sieveModuli P W R, (q.divisors.card : ℝ) ^ (8 * k) * δ q) ≤
          ((R ^ 100 : ℕ) : ℝ) / W := by
  let B := (∑ u : Fin k → Fin r, profileWeight u) ^ 2
  let A := 2 * (6 * k) + 1
  have ht : Tendsto (fun R : ℕ ↦ ((R ^ 100 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 100 ≠ 0))
  have hl := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop W, hl.eventually_ge_atTop (B * W),
    hl.eventually_gt_atTop 0, ordinary_bound (8 * k) A, prime_factor_bound,
    ht.eventually (weighted_prime_error A (8 * k) W W hW)] with R hr hb hl ho hf he
  obtain ⟨e,hep,he,hq⟩ := he
  refine ⟨e,hep,by simpa using he,?_⟩
  intro P hP hne δ hd
  let X := ((R ^ 100 : ℕ) : ℝ)
  let L := Real.log X
  have hp (p : ℕ) (h : p ∈ P) := (Nat.mem_primesLE.mp (hP h)).2
  have hs := sieveModuli_range hW hr hp
  have hsum : (∑ q ∈ sieveModuli P W R, (q.divisors.card : ℝ) ^ (8 * k) * δ q) ≤ X / L ^ A := by
    rcases hd with rfl | rfl
    · exact ho _ hs
    exact hq _ (by rw [pow_level]; exact hs) (sieveModuli_valid hp hep hne)
  have hf' : Real.exp (6 * (k : ℝ) * ∑ p ∈ P, 1 / (p : ℝ)) ≤ (L ^ 2) ^ (6 * k : ℕ) := by
    rw [show 6 * (k:ℝ) = ↑(6 * k : ℕ) by push_cast; rfl, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (hf P hP) _
  refine le_trans ?_ (absorb (j := 6 * k) hW hl (show 0 ≤ X by positivity) hb)
  have hl' : 0 < L := hl
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right hf' (by positivity))) (sq_nonneg _)

private lemma unit_error {N u q : ℕ} (hn : 0 < N) (hu : 4 * u ≤ N) (hq : 0 < q)
    (hd : 4 * q ≤ N) (a : ZMod q) :
    |classSum N a (fun x ↦ primeWeight N (x + u)) - unitMain (triangleMass N) u q a| ≤
      primeError N q := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [classSum_primeWeight hn hu]
  have hx : (q : ℝ) ≤ N / 4 := by
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact_mod_cast hd
  by_cases h : IsUnit (a + (u : ZMod q)) <;>
    simpa [unitMain,h] using primeProgression_error (by positivity) hx (a + (u : ZMod q))

private lemma length_bound {R : ℕ} (hr : 4 ≤ R) : 4 * R ^ 4 ≤ R ^ 100 := by
  calc
    _ ≤ R * R ^ 4 := Nat.mul_le_mul_right _ hr
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by decide)

private lemma uniform_error {N q : ℕ} (hq : 0 < q) (a : ZMod q) :
    |classSum N a (fun _ ↦ 1) - N / (q : ℝ)| ≤ 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [classSum, sum_boole]
  exact residue_count N a

/-- Fix `r`, `W > 0`, a class `a` modulo `W` and `k` shifts `h i`. For every sufficiently
large `R` there is a prime `e > W` such that the following holds for every `Y` and every
set `P` of primes in `[k, R]` excluding `e`, each coprime to `W`, with the shifts pairwise
distinct modulo each member of `P`. For `N = R^100`, the weighted integer count in `a`
differs from `N/W` times the ordinary profile moment by at most `N/W`. If `4 * h i ≤ N`
and `a + h i` is a unit, the corresponding shifted prime count differs from
`(triangleMass N / φ(W))` times the moment selecting `i` by at most `N/W`. -/
public theorem cluster_counts {k W : ℕ} (r : ℕ) (hW : 0 < W) (h : Fin k → ℕ) (a : ZMod W) :
    ∀ᶠ R : ℕ in atTop, ∃ e : ℕ, e.Prime ∧ W < e ∧
      ∀ P : Finset ℕ, P ⊆ R.primesLE → e ∉ P →
      (∀ p ∈ P, W.Coprime p ∧ k ≤ p ∧ Function.Injective (fun i ↦ (h i : ZMod p))) →
      ∀ Y : ℕ, let N := R ^ 100
               let w := clusterWeight P R Y r h
               |classSum N a w - N / (W : ℝ) * profileMoment P R Y r (∅ : Finset (Fin k))| ≤
                 N / (W : ℝ) ∧
               ∀ i, 4 * h i ≤ N → IsUnit (a + (h i : ZMod W)) →
                 |classSum N a (fun x ↦ primeWeight N (x + h i) * w x) -
                   triangleMass N / W.totient * profileMoment P R Y r {i}| ≤ N / (W : ℝ) := by
  filter_upwards [eventually_ge_atTop W, eventually_ge_atTop 4, sieve_discrepancy k r W hW]
    with R hr h4 hd
  obtain ⟨e,he,hew,hd⟩ := hd
  refine ⟨e,he,hew,?_⟩
  intro P hP hn hp Y
  let N := R ^ 100
  have hR : 0 < R := by omega
  have hpr (p : ℕ) (h : p ∈ P) := (Nat.mem_primesLE.mp (hP h)).2
  have hq (q : ℕ) (h : q ∈ sieveModuli P W R) :=
    mem_Icc.mp (sieveModuli_range hW hr hpr h)
  have hcond (p : ℕ) (h' : p ∈ P) : Nat.Prime p ∧ W.Coprime p ∧ Fintype.card (Fin k) ≤ p ∧
      Function.Injective (fun i ↦ (h i : ZMod p)) :=
    ⟨hpr p h', (hp p h').1, by simpa using (hp p h').2.1, (hp p h').2.2⟩
  constructor
  · have ho := clusterWeight_transfer (R := R) h Y r N
      (fun _ ↦ 1) _ (fun _ ↦ 1) hW a hcond (respectsSlots_uniform P h N)
      (fun q h b ↦ uniform_error (hq q h).1 b)
    simp only [Fintype.card_fin, one_mul] at ho
    exact ho.trans (hd P hP hn _ (Or.inl rfl))
  intro i hi hu
  have hm := respectsSlots_unit P h (triangleMass N) i (fun p h ↦ ⟨hpr p h,(hp p h).2.2⟩)
  have ho := clusterWeight_transfer (R := R) h Y r N
      (fun x ↦ primeWeight N (x + h i)) _ (primeError N) hW a hcond hm
    (fun q h b ↦ unit_error (by positivity) hi (hq q h).1
      ((Nat.mul_le_mul_left 4 (hq q h).2).trans (length_bound h4)) b)
  simp only [Fintype.card_fin, unitMain, hu, ↓reduceIte] at ho
  exact ho.trans (hd P hP hn _ (Or.inr rfl))

end MathlibExt.NumberTheory.PrimeClusters
