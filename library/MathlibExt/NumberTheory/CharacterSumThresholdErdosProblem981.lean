/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# An eventual threshold for quadratic character sums (Erdős Problem 981)

Erdős Problem 981: let `ε > 0` and `f_ε(p)` be the smallest integer `m` such that `∑_{n ≤ N} (n/p) <
εN` for all `N ≥ m`. Prove that `∑_{p < x} f_ε(p) ∼ c_ε x / log x` for some `c_ε > 0`.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.Harmonic.Bounds
import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshUniform
import MathlibExt.NumberTheory.PrimeCounting.WeightedLargeSieve

@[expose] public section

namespace MathlibExt.NumberTheory.CharacterSumThresholdErdosProblem981Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #981, https://www.erdosproblems.com/981 (status
PROVED). UnsolvedMath record UM-30007108 (`EP-981`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`(n/p)` is the Legendre symbol, written `jacobiSym n p` (they agree for prime `p`); the sum is over
the odd primes `p < x`, and `m`, `N` are positive integers (`f_ε(p)` exists because the partial sums
are bounded by `p`). This is Erdős's eventual-time formulation, the one on the page now; an earlier
version of the page had a first-passage variant, solved separately by Tang and Zhang. `∼` is
`Asymptotics.IsEquivalent` as `x → ∞` through `ℕ`. Compared with the formal-conjectures statement
`ErdosProblems/981.lean` (`erdos_981`, equivalent: the prime `2` and the term `n = 0` change
nothing; no code imported).
-/

open Asymptotics Filter Topology

/-- `f_ε(p)`: the least `m ≥ 1` such that `∑_{n ≤ N} (n / p) < ε N` for every `N ≥ m`, where
`(n / p)` is the Legendre symbol (`jacobiSym n p` for prime `p`), and `0` if there is no such `m`.
Known, not proved here: for `ε > 0` and an odd prime `p` such an `m` exists, since the partial sums
are bounded by `p`. -/
noncomputable def characterSumThreshold (ε : ℝ) (p : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∀ N : ℕ, m ≤ N → ((∑ n ∈ Finset.Icc 1 N, jacobiSym n p : ℤ) : ℝ) < ε * N}

/-- Erdős Problem 981: for every `ε > 0` there is `c_ε > 0` with
`∑_{p < x} f_ε(p) ~ c_ε x / log x`, the sum over odd primes. -/
def characterSumThresholdAsymptotic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    (fun x : ℕ => ∑ p ∈ (Nat.primesBelow x).filter (fun p => p ≠ 2),
        (characterSumThreshold ε p : ℝ)) ~[atTop] fun x => c * x / Real.log x

-- The partial sum `∑_{n=1}^{N} (n / p)`, as a real number.
private noncomputable def psum (p N : ℕ) : ℝ :=
  ((∑ n ∈ Finset.Icc 1 N, jacobiSym n p : ℤ) : ℝ)

-- The threshold seen through the window `N ≤ L`: the least `m ≥ 1` with `psum p N < ε N` for
-- every `N` with `m ≤ N ≤ L` (so it is at most `L + 1`).
private noncomputable def windowThreshold (ε : ℝ) (L p : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∀ N : ℕ, m ≤ N → N ≤ L → psum p N < ε * N}

-- The odd primes below `x`.
private def oddPrimesBelow (x : ℕ) : Finset ℕ :=
  (Nat.primesBelow x).filter (fun p => p ≠ 2)

private lemma card_oddPrimesBelow_le (x : ℕ) : (oddPrimesBelow x).card ≤ Nat.primeCounting x := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine (Finset.card_filter_le _ _).trans (Finset.card_le_card fun p hp => ?_)
  rw [Nat.mem_primesBelow] at hp
  exact Nat.mem_primesLE.2 ⟨hp.1.le, hp.2⟩

private lemma primeCounting_le_card_oddPrimesBelow (x : ℕ) :
    Nat.primeCounting x ≤ (oddPrimesBelow x).card + 2 := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc (Nat.primesLE x).card ≤ (oddPrimesBelow x ∪ {2, x}).card := by
        refine Finset.card_le_card fun p hp => ?_
        rw [Nat.mem_primesLE] at hp
        simp only [Finset.mem_union, oddPrimesBelow, Finset.mem_filter, Nat.mem_primesBelow,
          Finset.mem_insert, Finset.mem_singleton]
        by_cases h2 : p = 2
        · exact Or.inr (Or.inl h2)
        by_cases hx : p = x
        · exact Or.inr (Or.inr hx)
        exact Or.inl ⟨⟨lt_of_le_of_ne hp.1 hx, hp.2⟩, h2⟩
    _ ≤ (oddPrimesBelow x).card + ({2, x} : Finset ℕ).card := Finset.card_union_le _ _
    _ ≤ (oddPrimesBelow x).card + 2 := by
        gcongr
        exact (Finset.card_insert_le _ _).trans (by simp)

-- A function within a bounded distance of `u` is equivalent to whatever `u` is equivalent to,
-- provided that tends to infinity.
private lemma isEquivalent_of_abs_sub_le {u w v : ℕ → ℝ} (h : u ~[atTop] v)
    (hv : Tendsto (fun x => ‖v x‖) atTop atTop) {B : ℝ} (hb : ∀ x, |w x - u x| ≤ B) :
    w ~[atTop] v := by
  have h1 : (w - u) =o[atTop] v := by
    refine IsBigO.trans_isLittleO (g := fun _ => (1 : ℝ)) ?_ ((isLittleO_one_left_iff ℝ).2 hv)
    refine IsBigO.of_bound B (Eventually.of_forall fun x => ?_)
    simpa only [Pi.sub_apply, Real.norm_eq_abs, norm_one, mul_one] using hb x
  have h2 : (w - v) = (w - u) + (u - v) := by abel
  change (w - v) =o[atTop] v
  rw [h2]
  exact h1.add h

-- The prime number theorem along `ℕ`.
private lemma primeCounting_isEquivalent :
    (fun x : ℕ => (Nat.primeCounting x : ℝ)) ~[atTop] fun x => (x : ℝ) / Real.log x := by
  have := Nat.isEquivalent_primeCounting.comp_tendsto tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, Nat.floor_natCast] using this

private lemma tendsto_div_log_atTop :
    Tendsto (fun x : ℕ => (x : ℝ) / Real.log x) atTop atTop :=
  primeCounting_isEquivalent.tendsto_atTop
    (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting)

-- The prime number theorem for the odd primes below `x`, along `ℕ`.
private lemma card_oddPrimesBelow_isEquivalent :
    (fun x : ℕ => ((oddPrimesBelow x).card : ℝ)) ~[atTop] fun x => (x : ℝ) / Real.log x := by
  refine isEquivalent_of_abs_sub_le primeCounting_isEquivalent ?_ (B := 2) fun x => ?_
  · exact tendsto_norm_atTop_atTop.comp tendsto_div_log_atTop
  · have h1 : ((oddPrimesBelow x).card : ℝ) ≤ Nat.primeCounting x := by
      exact_mod_cast card_oddPrimesBelow_le x
    have h2 : (Nat.primeCounting x : ℝ) ≤ (oddPrimesBelow x).card + 2 := by
      exact_mod_cast primeCounting_le_card_oddPrimesBelow x
    rw [abs_le]
    constructor <;> linarith

private lemma card_oddPrimesBelow_tendsto :
    Tendsto (fun x : ℕ => ((oddPrimesBelow x).card : ℝ)) atTop atTop :=
  card_oddPrimesBelow_isEquivalent.symm.tendsto_atTop tendsto_div_log_atTop

-- The odd primes below `x` in the class of `a` modulo `Q` have relative density `1 / φ(Q)`.
private lemma density_coprime {Q a : ℕ} (hQ : 0 < Q) (haQ : a < Q) (ha : a.Coprime Q) :
    Tendsto (fun x : ℕ => (((oddPrimesBelow x).filter (fun p => p % Q = a)).card : ℝ) /
      (oddPrimesBelow x).card) atTop (𝓝 (Nat.totient Q : ℝ)⁻¹) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have hφ : (0 : ℝ) < Nat.totient Q := by exact_mod_cast Nat.totient_pos.2 hQ
  have hM := (Nat.isEquivalent_card_prime_modEq ha).comp_tendsto tendsto_natCast_atTop_atTop
  simp only [Function.comp_def, Nat.floor_natCast] at hM
  have hv : Tendsto (fun x : ℕ => ‖(x : ℝ) / (Nat.totient Q * Real.log x)‖) atTop atTop := by
    refine tendsto_norm_atTop_atTop.comp ?_
    exact (tendsto_div_log_atTop.const_mul_atTop (inv_pos.2 hφ)).congr fun x => by ring
  have hnum : (fun x : ℕ => (((oddPrimesBelow x).filter (fun p => p % Q = a)).card : ℝ)) ~[atTop]
      fun x => (x : ℝ) / (Nat.totient Q * Real.log x) := by
    refine isEquivalent_of_abs_sub_le hM hv (B := 2) fun x => ?_
    have h1 : ((oddPrimesBelow x).filter (fun p => p % Q = a)).card ≤
        (Finset.filter (fun p => p.Prime ∧ p ≡ a [MOD Q]) (Finset.Ioc 0 x)).card := by
      refine Finset.card_le_card fun p hp => ?_
      simp only [Finset.mem_filter, oddPrimesBelow, Nat.mem_primesBelow] at hp
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hp.1.1.2.pos, hp.1.1.1.le⟩, hp.1.1.2, by rw [Nat.ModEq, hp.2, Nat.mod_eq_of_lt haQ]⟩
    have h2 : (Finset.filter (fun p => p.Prime ∧ p ≡ a [MOD Q]) (Finset.Ioc 0 x)).card ≤
        ((oddPrimesBelow x).filter (fun p => p % Q = a)).card + 2 := by
      calc _ ≤ ((oddPrimesBelow x).filter (fun p => p % Q = a) ∪ {2, x}).card := by
            refine Finset.card_le_card fun p hp => ?_
            simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
            simp only [Finset.mem_union, Finset.mem_filter, oddPrimesBelow, Nat.mem_primesBelow,
              Finset.mem_insert, Finset.mem_singleton]
            by_cases h2 : p = 2
            · exact Or.inr (Or.inl h2)
            by_cases hx : p = x
            · exact Or.inr (Or.inr hx)
            refine Or.inl ⟨⟨⟨lt_of_le_of_ne hp.1.2 hx, hp.2.1⟩, h2⟩, ?_⟩
            have := hp.2.2
            rwa [Nat.ModEq, Nat.mod_eq_of_lt haQ] at this
        _ ≤ ((oddPrimesBelow x).filter (fun p => p % Q = a)).card +
            ({2, x} : Finset ℕ).card := Finset.card_union_le _ _
        _ ≤ _ := by
            gcongr
            exact (Finset.card_insert_le _ _).trans (by simp)
    have h1' : (((oddPrimesBelow x).filter (fun p => p % Q = a)).card : ℝ) ≤
        (Finset.filter (fun p => p.Prime ∧ p ≡ a [MOD Q]) (Finset.Ioc 0 x)).card := by
      exact_mod_cast h1
    have h2' : ((Finset.filter (fun p => p.Prime ∧ p ≡ a [MOD Q]) (Finset.Ioc 0 x)).card : ℝ) ≤
        ((oddPrimesBelow x).filter (fun p => p % Q = a)).card + 2 := by
      exact_mod_cast h2
    rw [abs_le]
    constructor <;> linarith
  have hdiv := hnum.div card_oddPrimesBelow_isEquivalent
  refine (isEquivalent_const_iff_tendsto (inv_pos.2 hφ).ne').1 (hdiv.congr_right ?_)
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have hx0 : (0 : ℝ) < x := by positivity
  simp only [Pi.div_apply, Function.const_apply]
  field_simp

-- A class `a` modulo `Q` not coprime to `Q` holds at most `Q + 1` primes.
private lemma density_not_coprime {Q a : ℕ} (hQ : 0 < Q) (ha : ¬ a.Coprime Q) :
    Tendsto (fun x : ℕ => (((oddPrimesBelow x).filter (fun p => p % Q = a)).card : ℝ) /
      (oddPrimesBelow x).card) atTop (𝓝 0) := by
  have hle : ∀ x, ((oddPrimesBelow x).filter (fun p => p % Q = a)).card ≤ Q + 1 := by
    intro x
    calc _ ≤ (Finset.range (Q + 1)).card := by
          refine Finset.card_le_card fun p hp => ?_
          simp only [Finset.mem_filter, oddPrimesBelow, Nat.mem_primesBelow] at hp
          obtain ⟨⟨⟨-, hpp⟩, -⟩, hpa⟩ := hp
          have hdvd : p ∣ Q := by
            by_contra hnd
            apply ha
            rw [← hpa]
            have hc : p.Coprime Q := (Nat.Prime.coprime_iff_not_dvd hpp).2 hnd
            change Nat.gcd (p % Q) Q = 1
            rw [← Nat.gcd_rec, Nat.gcd_comm]
            exact hc
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hQ hdvd))
      _ = Q + 1 := Finset.card_range _
  refine squeeze_zero (fun x => by positivity) (fun x => ?_)
    ((tendsto_const_nhds (x := ((Q + 1 : ℕ) : ℝ))).div_atTop card_oddPrimesBelow_tendsto)
  gcongr
  exact_mod_cast hle x

private lemma odd_mod_four_mul {p : ℕ} (hp : Odd p) (M : ℕ) : Odd (p % (4 * M)) := by
  have h2 : 2 ∣ 4 * M := Dvd.dvd.mul_right (by norm_num) _
  rw [Nat.odd_iff, Nat.mod_mod_of_dvd p h2]
  exact Nat.odd_iff.1 hp

private lemma jacobiSym_mod_of_dvd {M n p : ℕ} (hn : n ∣ M) (hp : Odd p) :
    jacobiSym (n : ℤ) p = jacobiSym (n : ℤ) (p % (4 * M)) := by
  rw [jacobiSym.mod_right' n hp, jacobiSym.mod_right' n (odd_mod_four_mul hp M),
    Nat.mod_mod_of_dvd p (Nat.mul_dvd_mul_left 4 hn)]

private lemma psum_mod {L N p : ℕ} (hp : Odd p) (hN : N ≤ L) :
    psum p N = psum (p % (4 * L.factorial)) N := by
  have : ∑ n ∈ Finset.Icc 1 N, jacobiSym (n : ℤ) p =
      ∑ n ∈ Finset.Icc 1 N, jacobiSym (n : ℤ) (p % (4 * L.factorial)) :=
    Finset.sum_congr rfl fun n hn => by
      rw [Finset.mem_Icc] at hn
      exact jacobiSym_mod_of_dvd (Nat.dvd_factorial hn.1 (hn.2.trans hN)) hp
  simp only [psum, this]

-- For odd `p`, the window threshold depends only on `p` modulo `4 L!`.
private lemma window_mod {ε : ℝ} {L p : ℕ} (hp : Odd p) :
    windowThreshold ε L p = windowThreshold ε L (p % (4 * L.factorial)) := by
  have h : ∀ N, N ≤ L → psum p N = psum (p % (4 * L.factorial)) N :=
    fun N hN => psum_mod hp hN
  unfold windowThreshold
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun N hN hNL => by rw [← h N hNL]; exact h2 N hN hNL⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun N hN hNL => by rw [h N hNL]; exact h2 N hN hNL⟩

-- For a fixed window `L`, the window threshold has a mean value over the odd primes.
private lemma window_average_tendsto (ε : ℝ) (L : ℕ) : ∃ μ : ℝ,
    Tendsto (fun x : ℕ => (∑ p ∈ oddPrimesBelow x, (windowThreshold ε L p : ℝ)) /
      (oddPrimesBelow x).card) atTop (𝓝 μ) := by
  set Q := 4 * L.factorial with hQdef
  have hQ : 0 < Q := by positivity
  refine ⟨∑ a ∈ Finset.range Q, (windowThreshold ε L a : ℝ) *
    (if a.Coprime Q then (Nat.totient Q : ℝ)⁻¹ else 0), ?_⟩
  have hsum : ∀ x, (∑ p ∈ oddPrimesBelow x, (windowThreshold ε L p : ℝ)) /
      (oddPrimesBelow x).card = ∑ a ∈ Finset.range Q, (windowThreshold ε L a : ℝ) *
        ((((oddPrimesBelow x).filter (fun p => p % Q = a)).card : ℝ) /
          (oddPrimesBelow x).card) := by
    intro x
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => p % Q) (t := Finset.range Q)
      (fun p _ => Finset.mem_range.2 (Nat.mod_lt p hQ)), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∑ p ∈ (oddPrimesBelow x).filter (fun p => p % Q = a), (windowThreshold ε L p : ℝ) =
        ∑ p ∈ (oddPrimesBelow x).filter (fun p => p % Q = a), (windowThreshold ε L a : ℝ) :=
      Finset.sum_congr rfl fun p hp => by
        simp only [Finset.mem_filter, oddPrimesBelow, Nat.mem_primesBelow] at hp
        rw [← hp.2]
        exact_mod_cast window_mod (hp.1.1.2.odd_of_ne_two hp.1.2)
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]
  simp_rw [hsum]
  refine tendsto_finsetSum _ fun a ha => Tendsto.const_mul _ ?_
  split_ifs with hc
  · exact density_coprime hQ (Finset.mem_range.1 ha) hc
  · exact density_not_coprime hQ hc

private lemma jacobiSym_le_one (n : ℤ) (p : ℕ) : jacobiSym n p ≤ 1 := by
  rcases jacobiSym.trichotomy n p with h | h | h <;> simp [h]

-- A block of `p` consecutive values of `J(· | p)` sums to `0`.
private lemma sum_range_jacobiSym_block {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : ℕ) :
    ∑ i ∈ Finset.range p, jacobiSym ((a + i : ℕ) : ℤ) p = 0 := by
  have := Fact.mk hp
  have h1 : ∀ i : ℕ, jacobiSym ((a + i : ℕ) : ℤ) p =
      quadraticChar (ZMod p) ((a + i : ℕ) : ZMod p) := by
    intro i
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    simp [legendreSym]
  simp_rw [h1]
  rw [Finset.sum_range (fun i => quadraticChar (ZMod p) ((a + i : ℕ) : ZMod p))]
  have hbij : Function.Bijective (fun i : Fin p => ((a + i : ℕ) : ZMod p)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij => ?_, by simp [ZMod.card]⟩
    simp only [ZMod.natCast_eq_natCast_iff'] at hij
    have := Nat.ModEq.add_left_cancel' a hij
    exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this)
  rw [Fintype.sum_bijective _ hbij _ (fun x => quadraticChar (ZMod p) x) (fun _ => rfl)]
  exact quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)

private lemma sum_range_jacobiSym_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (N : ℕ) :
    ∑ n ∈ Finset.range N, jacobiSym (n : ℤ) p ≤ p := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hN : N < p
    · calc ∑ n ∈ Finset.range N, jacobiSym (n : ℤ) p ≤ ∑ n ∈ Finset.range N, (1 : ℤ) :=
            Finset.sum_le_sum fun n _ => jacobiSym_le_one _ _
        _ = N := by simp
        _ ≤ p := by exact_mod_cast hN.le
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + p := ⟨N - p, by omega⟩
      rw [Finset.sum_range_add, sum_range_jacobiSym_block hp hp2 M, add_zero]
      exact ih M (by have := hp.pos; omega)

private lemma psum_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (N : ℕ) : psum p N ≤ p := by
  have h : ∑ n ∈ Finset.Icc 1 N, jacobiSym (n : ℤ) p =
      ∑ n ∈ Finset.range (N + 1), jacobiSym (n : ℤ) p := by
    induction N with
    | zero => simp [jacobiSym.zero_left hp.one_lt]
    | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (N + 1)]
  unfold psum
  rw [h]
  exact_mod_cast sum_range_jacobiSym_le hp hp2 (N + 1)

-- For `ε > 0` and an odd prime `p`, some `m ≥ 1` has `psum p N < ε N` for every `N ≥ m`.
private lemma threshold_set_nonempty {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ N : ℕ, m ≤ N → psum p N < ε * N := by
  refine ⟨⌈(p : ℝ) / ε⌉₊ + 1, by omega, fun N hN => ?_⟩
  have h1 : (p : ℝ) / ε < N := by
    have := Nat.le_ceil ((p : ℝ) / ε)
    have : ((⌈(p : ℝ) / ε⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at this
    linarith
  have h2 : (p : ℝ) < ε * N := by rwa [div_lt_iff₀ hε, mul_comm] at h1
  exact (psum_le hp hp2 N).trans_lt h2

private lemma threshold_spec {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ characterSumThreshold ε p ∧
      ∀ N : ℕ, characterSumThreshold ε p ≤ N → psum p N < ε * N := by
  obtain ⟨m, hm⟩ := threshold_set_nonempty hε hp hp2
  exact Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ ∀ N : ℕ, m ≤ N → psum p N < ε * N}) ⟨m, hm⟩

private lemma window_spec (ε : ℝ) (L p : ℕ) :
    1 ≤ windowThreshold ε L p ∧ ∀ N : ℕ, windowThreshold ε L p ≤ N → N ≤ L → psum p N < ε * N :=
  Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ ∀ N : ℕ, m ≤ N → N ≤ L → psum p N < ε * N})
    ⟨L + 1, by omega, fun N h1 h2 => by omega⟩

private lemma window_le_threshold {ε : ℝ} (hε : 0 < ε) (L : ℕ) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : windowThreshold ε L p ≤ characterSumThreshold ε p := by
  obtain ⟨h1, h2⟩ := threshold_spec hε hp hp2
  exact Nat.sInf_le ⟨h1, fun N hN _ => h2 N hN⟩

private lemma threshold_le_window {ε : ℝ} (hε : 0 < ε) {L p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hL : characterSumThreshold ε p ≤ L + 1) :
    characterSumThreshold ε p ≤ windowThreshold ε L p := by
  obtain ⟨h1, h2⟩ := window_spec ε L p
  obtain ⟨-, h3⟩ := threshold_spec hε hp hp2
  refine Nat.sInf_le ⟨h1, fun N hN => ?_⟩
  by_cases hNL : N ≤ L
  · exact h2 N hN hNL
  · exact h3 N (by omega)

private lemma card_oddPrimesBelow_ne_zero {x : ℕ} (hx : 4 ≤ x) :
    ((oddPrimesBelow x).card : ℝ) ≠ 0 := by
  have h3 : 3 ∈ oddPrimesBelow x := by
    simp only [oddPrimesBelow, Finset.mem_filter, Nat.mem_primesBelow]
    exact ⟨⟨by omega, Nat.prime_three⟩, by decide⟩
  exact_mod_cast (Finset.card_pos.2 ⟨3, h3⟩).ne'

-- The cut between small and large thresholds: `√(log₂ x / 4)`.
private def cut (x : ℕ) : ℕ := Nat.sqrt (Nat.log 2 x / 4)

-- The unit classes `a` modulo `4 N!` whose window sum reaches `ε N`.
private noncomputable def badSet (ε : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.range (4 * N.factorial)).filter
    (fun a => a.Coprime (4 * N.factorial) ∧ ε * N ≤ psum a N)

-- The share of those classes among the unit classes.
private noncomputable def badShare (ε : ℝ) (N : ℕ) : ℝ :=
  (badSet ε N).card / (Nat.totient (4 * N.factorial) : ℝ)

private lemma div_log_le_two_card :
    ∀ᶠ x : ℕ in atTop, (x : ℝ) / Real.log x / 2 ≤ (oddPrimesBelow x).card := by
  have hz : ∀ᶠ x : ℕ in atTop, (x : ℝ) / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    have : (1 : ℝ) < x := by exact_mod_cast hx
    exact div_ne_zero (by positivity) (Real.log_pos this).ne'
  have ht := (isEquivalent_iff_tendsto_one hz).1 card_oddPrimesBelow_isEquivalent
  filter_upwards [(tendsto_order.1 ht).1 (1 / 2) (by norm_num), eventually_gt_atTop 1]
    with x hx hx1
  have hx1' : (1 : ℝ) < x := by exact_mod_cast hx1
  have hpos : 0 < (x : ℝ) / Real.log x := div_pos (by positivity) (Real.log_pos hx1')
  simp only [Pi.div_apply] at hx
  rw [lt_div_iff₀ hpos] at hx
  linarith

private lemma four_mul_factorial_le (N : ℕ) : 4 * N.factorial ≤ 2 ^ (N * N + 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : N + 1 ≤ 2 ^ (2 * N + 1) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc 4 * (N + 1).factorial = (N + 1) * (4 * N.factorial) := by
          rw [Nat.factorial_succ]; ring
      _ ≤ 2 ^ (2 * N + 1) * 2 ^ (N * N + 2) := Nat.mul_le_mul h1 ih
      _ = 2 ^ ((N + 1) * (N + 1) + 2) := by rw [← pow_add]; congr 1; ring

-- Below the cut, the modulus `4 N!` is at most `√x`.
private lemma modulus_sq_le {x N : ℕ} (hx : 256 ≤ x) (hN : N ≤ cut x) :
    (4 * N.factorial) ^ 2 ≤ x := by
  have hNN : N * N ≤ Nat.log 2 x / 4 := Nat.le_sqrt.1 hN
  have hL : 8 ≤ Nat.log 2 x := by
    have : Nat.log 2 256 ≤ Nat.log 2 x := Nat.log_mono_right hx
    have h256 : Nat.log 2 256 = 8 := by
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.log_pow (by norm_num)]
    omega
  calc (4 * N.factorial) ^ 2 ≤ (2 ^ (N * N + 2)) ^ 2 := by
        gcongr
        exact four_mul_factorial_le N
    _ = 2 ^ (2 * (N * N) + 4) := by rw [← pow_mul]; congr 1; ring
    _ ≤ 2 ^ Nat.log 2 x := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ x := Nat.pow_log_le_self 2 (by omega)

-- If `f(p) ≥ 2`, the window sum at `f(p) - 1` reaches `ε (f(p) - 1)`.
private lemma threshold_witness {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h2 : 2 ≤ characterSumThreshold ε p) :
    ε * ((characterSumThreshold ε p - 1 : ℕ) : ℝ) ≤ psum p (characterSumThreshold ε p - 1) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨-, hspec⟩ := threshold_spec hε hp hp2
  have hmem : characterSumThreshold ε p - 1 ∈
      {m : ℕ | 1 ≤ m ∧ ∀ N : ℕ, m ≤ N → psum p N < ε * N} := by
    refine ⟨by omega, fun N hN => ?_⟩
    rcases Nat.eq_or_lt_of_le hN with h | h
    · rw [← h]
      exact hlt
    · exact hspec N (by omega)
  have h := Nat.sInf_le hmem
  change characterSumThreshold ε p ≤ characterSumThreshold ε p - 1 at h
  omega

private lemma small_sum_le {ε : ℝ} (hε : 0 < ε) (L B x : ℕ) :
    ∑ p ∈ (oddPrimesBelow x).filter (fun p => L + 1 < characterSumThreshold ε p ∧
        characterSumThreshold ε p ≤ B), (characterSumThreshold ε p : ℝ) ≤
      ∑ N ∈ Finset.Icc (L + 1) B, ((N : ℝ) + 1) *
        ((oddPrimesBelow x).filter (fun p => ε * N ≤ psum p N)).card := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => characterSumThreshold ε p - 1)
    (t := Finset.Icc (L + 1) B) (fun p hp => by
      simp only [Finset.mem_filter] at hp
      simp only [Finset.mem_Icc]
      omega)]
  refine Finset.sum_le_sum fun N _ => ?_
  have hterm : ∀ p ∈ ((oddPrimesBelow x).filter (fun p => L + 1 < characterSumThreshold ε p ∧
      characterSumThreshold ε p ≤ B)).filter (fun p => characterSumThreshold ε p - 1 = N),
      (characterSumThreshold ε p : ℝ) = (N : ℝ) + 1 := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    have : characterSumThreshold ε p = N + 1 := by omega
    rw [this]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  gcongr
  intro p hp
  simp only [Finset.mem_filter, oddPrimesBelow, Nat.mem_primesBelow] at hp ⊢
  refine ⟨hp.1.1, ?_⟩
  have h := threshold_witness hε hp.1.1.1.2 hp.1.1.2 (by omega)
  rwa [hp.2] at h

-- Brun–Titchmarsh bound for the primes whose window sum at `N ≤ cut x` reaches `ε N`.
private lemma count_le (ε : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ N : ℕ,
    1 ≤ N → N ≤ cut x →
    (((oddPrimesBelow x).filter (fun p => ε * N ≤ psum p N)).card : ℝ) ≤
      C * badShare ε N * (oddPrimesBelow x).card + N := by
  obtain ⟨ξ, hξ, hBT⟩ :=
    MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshUniformWanted.brun_titchmarsh_uniform
      (1 / 2) (by norm_num) (by norm_num)
  refine ⟨4 * ξ, by positivity, ?_⟩
  filter_upwards [div_log_le_two_card, eventually_ge_atTop 256] with x hx2 hx N hN1 hN
  set Q := 4 * N.factorial with hQ
  have hQpos : 0 < Q := by positivity
  have hQsq : Q ^ 2 ≤ x := modulus_sq_le hx hN
  have hx0 : (0 : ℝ) < x := by
    have : (256 : ℝ) ≤ x := by exact_mod_cast hx
    linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by
    have : (256 : ℝ) ≤ x := by exact_mod_cast hx
    linarith)
  have hQsqrt : (Q : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) hx0.le]
    exact_mod_cast hQsq
  have hφ : (0 : ℝ) < Nat.totient Q := by exact_mod_cast Nat.totient_pos.2 hQpos
  -- each bad class holds few primes
  have hclass : ∀ a ∈ badSet ε N, (((oddPrimesBelow x).filter (fun p => p % Q = a)).card : ℝ) ≤
      2 * ξ * x / (Nat.totient Q * Real.log x) := by
    intro a ha
    have haQ : a < Q := by
      simp only [badSet, Finset.mem_filter, Finset.mem_range] at ha
      exact ha.1
    have h1 : ((oddPrimesBelow x).filter (fun p => p % Q = a)).card ≤
        Nat.primeCountingMod x Q a := by
      refine Finset.card_le_card fun p hp => ?_
      simp only [Finset.mem_filter, oddPrimesBelow, Nat.mem_primesBelow] at hp
      simp only [Finset.mem_filter, Nat.mem_primesLE]
      exact ⟨⟨hp.1.1.1.le, hp.1.1.2⟩, by rw [Nat.ModEq, hp.2, Nat.mod_eq_of_lt haQ]⟩
    have h2 := hBT x Q a (by omega) hQpos (by
      change (Q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 2)
      rw [← Real.sqrt_eq_rpow]
      exact hQsqrt)
    have hlogQ : Real.log x / 2 ≤ Real.log ((x : ℝ) / Q) := by
      have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQpos
      have : Real.sqrt x ≤ (x : ℝ) / Q := by
        rw [le_div_iff₀ hQ0]
        calc Real.sqrt x * Q ≤ Real.sqrt x * Real.sqrt x := by gcongr
          _ = x := Real.mul_self_sqrt hx0.le
      calc Real.log x / 2 = Real.log (Real.sqrt x) := by
            rw [Real.log_sqrt hx0.le]
        _ ≤ Real.log ((x : ℝ) / Q) := Real.log_le_log (Real.sqrt_pos.2 hx0) this
    calc (((oddPrimesBelow x).filter (fun p => p % Q = a)).card : ℝ)
        ≤ Nat.primeCountingMod x Q a := by exact_mod_cast h1
      _ ≤ ξ * x / (Nat.totient Q * Real.log ((x : ℝ) / Q)) := h2.le
      _ ≤ ξ * x / (Nat.totient Q * (Real.log x / 2)) := by
          gcongr
      _ = 2 * ξ * x / (Nat.totient Q * Real.log x) := by
          field_simp
  -- split the primes
  have hsplit : (oddPrimesBelow x).filter (fun p => ε * N ≤ psum p N) ⊆
      (oddPrimesBelow x).filter (fun p => p % Q ∈ badSet ε N) ∪ Finset.Icc 1 N := by
    intro p hp
    simp only [Finset.mem_filter, oddPrimesBelow, Nat.mem_primesBelow] at hp
    obtain ⟨⟨⟨hpx, hpp⟩, hp2⟩, hps⟩ := hp
    have hodd : Odd p := hpp.odd_of_ne_two hp2
    by_cases hc : (p % Q).Coprime Q
    · refine Finset.mem_union_left _ ?_
      simp only [Finset.mem_filter, oddPrimesBelow, Nat.mem_primesBelow, badSet,
        Finset.mem_range]
      refine ⟨⟨⟨hpx, hpp⟩, hp2⟩, Nat.mod_lt p hQpos, hc, ?_⟩
      rwa [← psum_mod hodd le_rfl]
    · refine Finset.mem_union_right _ ?_
      have hdvd : p ∣ Q := by
        by_contra hnd
        apply hc
        have hcp : p.Coprime Q := (Nat.Prime.coprime_iff_not_dvd hpp).2 hnd
        change Nat.gcd (p % Q) Q = 1
        rw [← Nat.gcd_rec, Nat.gcd_comm]
        exact hcp
      have hdvd' : p ∣ N.factorial := by
        have h4 : Nat.Coprime p 4 := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
          exact Nat.Coprime.pow_right 2 ((Nat.coprime_primes hpp Nat.prime_two).2 hp2)
        exact h4.dvd_of_dvd_mul_left hdvd
      have := (Nat.Prime.dvd_factorial hpp).1 hdvd'
      simp only [Finset.mem_Icc]
      exact ⟨hpp.one_lt.le, this⟩
  have hcard1 : (((oddPrimesBelow x).filter (fun p => p % Q ∈ badSet ε N)).card : ℝ) =
      ∑ a ∈ badSet ε N, (((oddPrimesBelow x).filter (fun p => p % Q = a)).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p % Q) (t := badSet ε N)
      (s := (oddPrimesBelow x).filter (fun p => p % Q ∈ badSet ε N))
      (fun p hp => (Finset.mem_filter.1 hp).2)]
    push_cast
    refine Finset.sum_congr rfl fun a ha => ?_
    congr 2
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2 ▸ ha⟩, h2⟩
  calc (((oddPrimesBelow x).filter (fun p => ε * N ≤ psum p N)).card : ℝ)
      ≤ (((oddPrimesBelow x).filter (fun p => p % Q ∈ badSet ε N) ∪ Finset.Icc 1 N).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsplit
    _ ≤ (((oddPrimesBelow x).filter (fun p => p % Q ∈ badSet ε N)).card : ℝ) +
        (Finset.Icc 1 N).card := by exact_mod_cast Finset.card_union_le _ _
    _ ≤ ∑ a ∈ badSet ε N, 2 * ξ * x / (Nat.totient Q * Real.log x) + N := by
        rw [hcard1, Nat.card_Icc, Nat.add_sub_cancel]
        gcongr with a ha
        exact hclass a ha
    _ = 2 * ξ * badShare ε N * (x / Real.log x) + N := by
        rw [Finset.sum_const, nsmul_eq_mul, badShare, ← hQ]
        field_simp
    _ ≤ 2 * ξ * badShare ε N * (2 * (oddPrimesBelow x).card) + N := by
        have : 0 ≤ badShare ε N := by unfold badShare; positivity
        gcongr
        linarith
    _ = 4 * ξ * badShare ε N * (oddPrimesBelow x).card + N := by ring

-- The unit classes modulo `4 N!`.
private def unitClasses (N : ℕ) : Finset ℕ :=
  (Finset.range (4 * N.factorial)).filter (fun a => a.Coprime (4 * N.factorial))

private lemma prime_dvd_modulus {N p : ℕ} (hp : p.Prime) (hpN : p ≤ N) :
    p ∣ 4 * N.factorial :=
  Dvd.dvd.mul_left ((Nat.Prime.dvd_factorial hp).2 hpN) 4

-- For a prime `q ≤ N`: a unit `a₀` modulo `4 N!` with `a₀ % 4 = 1`, `J(q | a₀) = -1` and
-- `J(p | a₀) = 1` for every other prime `p ≤ N`.
private lemma exists_unit_signs {N q : ℕ} (hq : q.Prime) (hqN : q ≤ N) :
    ∃ a₀ ∈ unitClasses N, a₀ % 4 = 1 ∧
      ∀ p, p.Prime → p ≤ N → jacobiSym p a₀ = if p = q then -1 else 1 := by
  set Q := 4 * N.factorial with hQdef
  have hQ0 : Q ≠ 0 := by positivity
  have hN2 : 2 ≤ N := hq.two_le.trans hqN
  have h8 : 2 ^ 3 ∣ Q := by
    obtain ⟨c, hc⟩ : 2 ∣ N.factorial := Nat.dvd_factorial (by norm_num) hN2
    exact ⟨c, by rw [hQdef, hc]; ring⟩
  have hM : q ^ Q.factorization q * (Q / q ^ Q.factorization q) = Q :=
    Nat.ordProj_mul_ordCompl_eq_self Q q
  have hcop : (q ^ Q.factorization q).Coprime (Q / q ^ Q.factorization q) :=
    (Nat.coprime_ordCompl hq hQ0).pow_left _
  have hM₁Q : q ^ Q.factorization q ∣ Q := ⟨_, hM.symm⟩
  have hM₂Q : Q / q ^ Q.factorization q ∣ Q :=
    ⟨q ^ Q.factorization q, by rw [mul_comm]; exact hM.symm⟩
  have he1 : 1 ≤ Q.factorization q :=
    (hq.dvd_iff_one_le_factorization hQ0).1 (prime_dvd_modulus hq hqN)
  have hqM₁ : q ∣ q ^ Q.factorization q := dvd_pow_self q (by omega)
  -- the residue at `q`
  obtain ⟨t, ht2, htq⟩ : ∃ t : ℕ, (q = 2 → t = 5) ∧ (q ≠ 2 → jacobiSym t q = -1) := by
    by_cases hq2 : q = 2
    · exact ⟨5, fun _ => rfl, fun h => absurd hq2 h⟩
    · have := Fact.mk hq
      obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod q)
        (by rwa [ZMod.ringChar_zmod_n])
      refine ⟨u.val, fun h => absurd h hq2, fun _ => ?_⟩
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff']
      simpa using hu
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop t 1
  set a₀ := k % Q with ha₀
  have ha1 : a₀ ≡ t [MOD q ^ Q.factorization q] := ((Nat.mod_modEq k Q).of_dvd hM₁Q).trans hk1
  have ha2 : a₀ ≡ 1 [MOD Q / q ^ Q.factorization q] :=
    ((Nat.mod_modEq k Q).of_dvd hM₂Q).trans hk2
  -- `a₀` modulo `8`
  have h8mod : a₀ % 8 = if q = 2 then 5 else 1 := by
    by_cases hq2 : q = 2
    · have h3 : 3 ≤ Q.factorization q := by
        rw [hq2]
        exact (Nat.prime_two.pow_dvd_iff_le_factorization hQ0).1 h8
      have h8M : 8 ∣ q ^ Q.factorization q := by
        rw [hq2, show (8 : ℕ) = 2 ^ 3 by norm_num]
        exact pow_dvd_pow 2 (hq2 ▸ h3)
      have := ha1.of_dvd h8M
      rw [ht2 hq2] at this
      rw [ite_eq_left hq2]
      exact this
    · have hc8 : Nat.Coprime (2 ^ 3) (q ^ Q.factorization q) :=
        Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2))
      have h8M : 2 ^ 3 ∣ Q / q ^ Q.factorization q := by
        rw [← hM] at h8
        exact hc8.dvd_of_dvd_mul_left h8
      have := ha2.of_dvd h8M
      rw [ite_eq_right hq2]
      exact this
  have ha4 : a₀ % 4 = 1 := by
    have : a₀ % 4 = a₀ % 8 % 4 := (Nat.mod_mod_of_dvd a₀ (by norm_num : 4 ∣ 8)).symm
    rw [this, h8mod]
    split_ifs <;> norm_num
  have hodd : Odd a₀ := Nat.odd_iff.2 (by omega)
  -- primes other than `q` dividing `Q` divide the cofactor
  have hother : ∀ p, p.Prime → p ∣ Q → p ≠ q → p ∣ Q / q ^ Q.factorization q := by
    intro p hp hpQ hpq
    have hc : Nat.Coprime p (q ^ Q.factorization q) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hq).2 hpq)
    rw [← hM] at hpQ
    exact hc.dvd_of_dvd_mul_left hpQ
  have hcopQ : a₀.Coprime Q := by
    refine Nat.coprime_of_dvd fun p hp hpa hpQ => ?_
    have hpa0 : a₀ % p = 0 := Nat.mod_eq_zero_of_dvd hpa
    by_cases hpq : p = q
    · subst hpq
      have hmod : a₀ % p = t % p := ha1.of_dvd hqM₁
      have ht0 : t % p = 0 := by rw [← hmod, hpa0]
      by_cases hq2 : p = 2
      · rw [ht2 hq2, hq2] at ht0
        norm_num at ht0
      · have h := htq hq2
        rw [jacobiSym.mod_left, show ((t : ℤ) % (p : ℤ)) = 0 by exact_mod_cast ht0,
          jacobiSym.zero_left hp.one_lt] at h
        norm_num at h
    · have hmod : a₀ % p = 1 % p := ha2.of_dvd (hother p hp hpQ hpq)
      rw [hpa0, Nat.mod_eq_of_lt hp.one_lt] at hmod
      omega
  refine ⟨a₀, ?_, ha4, fun p hp hpN => ?_⟩
  · simp only [unitClasses, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt k (by positivity), hcopQ⟩
  by_cases hp2 : p = 2
  · subst hp2
    have h := jacobiSym.at_two hodd
    rw [ZMod.χ₈_nat_mod_eight, h8mod] at h
    push_cast at h ⊢
    rw [h]
    by_cases hq2 : q = 2
    · rw [ite_eq_left hq2, ite_eq_left hq2.symm]
      decide
    · rw [ite_eq_right hq2, ite_eq_right (Ne.symm hq2)]
      decide
  · have hrec : jacobiSym p a₀ = jacobiSym a₀ p :=
      (jacobiSym.quadratic_reciprocity_one_mod_four ha4 (hp.odd_of_ne_two hp2)).symm
    rw [hrec]
    by_cases hpq : p = q
    · subst hpq
      rw [ite_eq_left rfl, ← htq hp2]
      apply jacobiSym.mod_left'
      have hmod : a₀ % p = t % p := ha1.of_dvd hqM₁
      exact_mod_cast hmod
    · rw [ite_eq_right hpq]
      have hmod : a₀ % p = 1 % p := ha2.of_dvd (hother p hp (prime_dvd_modulus hp hpN) hpq)
      rw [jacobiSym.mod_left' (a₂ := 1) (by exact_mod_cast hmod), jacobiSym.one_left]

private lemma jacobiSym_eq_neg_one_pow {N q a₀ : ℕ}
    (hval : ∀ p, p.Prime → p ≤ N → jacobiSym p a₀ = if p = q then -1 else 1) (n : ℕ) :
    n ≠ 0 → (∀ p, p.Prime → p ∣ n → p ≤ N) → jacobiSym n a₀ = (-1) ^ (n.factorization q) := by
  induction n using Nat.recOnMul with
  | zero => exact fun h => absurd rfl h
  | one => exact fun _ _ => by simp
  | prime p hp =>
    intro _ hdiv
    rw [hval p hp (hdiv p hp dvd_rfl), hp.factorization, Finsupp.single_apply]
    by_cases hpq : p = q
    · rw [ite_eq_left hpq, ite_eq_left hpq, pow_one]
    · rw [ite_eq_right hpq, ite_eq_right hpq, pow_zero]
  | mul a b iha ihb =>
    intro hab hdiv
    have ha : a ≠ 0 := left_ne_zero_of_mul hab
    have hb : b ≠ 0 := right_ne_zero_of_mul hab
    rw [Nat.cast_mul, jacobiSym.mul_left, Nat.factorization_mul ha hb, Finsupp.add_apply,
      pow_add, iha ha fun p hp h => hdiv p hp (dvd_mul_of_dvd_left h b),
      ihb hb fun p hp h => hdiv p hp (dvd_mul_of_dvd_right h a)]

-- A non-square `m ≥ 1` whose prime factors are at most `N` has `J(m | a₀) = -1` at some unit
-- class `a₀` modulo `4 N!`.
private lemma exists_unit_jacobiSym_eq_neg_one {N m : ℕ} (hm0 : m ≠ 0)
    (hmN : ∀ p, p.Prime → p ∣ m → p ≤ N) (hsq : ¬ IsSquare m) :
    ∃ a₀ ∈ unitClasses N, jacobiSym m a₀ = -1 := by
  rw [Nat.isSquare_iff_even_factorization] at hsq
  push Not at hsq
  obtain ⟨q, hq, hodd⟩ := hsq
  have hqm : q ∣ m := by
    rw [hq.dvd_iff_one_le_factorization hm0]
    have := Nat.odd_iff.1 hodd
    omega
  obtain ⟨a₀, ha₀, -, hval⟩ := exists_unit_signs hq (hmN q hq hqm)
  refine ⟨a₀, ha₀, ?_⟩
  rw [jacobiSym_eq_neg_one_pow hval m hm0 hmN]
  exact hodd.neg_one_pow

private lemma prod_jacobiSym_eq {k : ℕ} (x : Fin k → ℕ) (b : ℕ) :
    ∏ i, jacobiSym (x i) b = jacobiSym (∏ i, x i : ℕ) b := by
  let χ : ℤ →* ℤ :=
    { toFun := fun a => jacobiSym a b
      map_one' := jacobiSym.one_left b
      map_mul' := fun u v => jacobiSym.mul_left u v b }
  have := map_prod χ (fun i => (x i : ℤ)) Finset.univ
  push_cast
  exact this.symm

private lemma prod_le_pow_of_mem {k N : ℕ} {x : Fin k → ℕ}
    (hx : x ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 N)) :
    1 ≤ ∏ i, x i ∧ ∏ i, x i ≤ N ^ k := by
  rw [Fintype.mem_piFinset] at hx
  constructor
  · have : ∏ i, x i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => by have := (Finset.mem_Icc.1 (hx i)).1; omega
    omega
  · calc ∏ i, x i ≤ N ^ (Finset.univ : Finset (Fin k)).card :=
          Finset.prod_le_pow_card _ _ _ fun i _ => (Finset.mem_Icc.1 (hx i)).2
      _ = N ^ k := by simp

private lemma odd_of_unit {a M : ℕ} (ha : a.Coprime (4 * M)) : Odd a := by
  by_contra h
  rw [Nat.not_odd_iff_even] at h
  have h2 : 2 ∣ Nat.gcd a (4 * M) := Nat.dvd_gcd (even_iff_two_dvd.1 h) ⟨2 * M, by ring⟩
  rw [ha] at h2
  norm_num at h2

-- Orthogonality over any collection of odd classes stable under multiplication by units.
private lemma sum_jacobi_product_zero {M k : ℕ} (hM : 0 < M) (x : Fin k → ℕ)
    (hx : ∀ i, x i ∣ M) (hsq : ¬ IsSquare (∏ i, x i)) (S : Finset ℕ)
    (hS : ∀ a ∈ S, a < 4 * M ∧ Odd a)
    (hstable : ∀ b : ℕ, b.Coprime (4 * M) → ∀ a ∈ S, b * a % (4 * M) ∈ S) :
    ∑ a ∈ S, jacobiSym (∏ i, x i : ℕ) a = 0 := by
  have hm0 : ∏ i, x i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => ne_zero_of_dvd_ne_zero hM.ne' (hx i)
  have hmM : ∀ p, p.Prime → p ∣ ∏ i, x i → p ≤ M := by
    intro p hp hdvd
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    exact Nat.le_of_dvd hM (hi.trans (hx i))
  obtain ⟨b, hb, hneg⟩ := exists_unit_jacobiSym_eq_neg_one hm0 hmM hsq
  have hbc : b.Coprime (4 * M) := Nat.Coprime.of_dvd_right
    (Nat.mul_dvd_mul_left 4 (Nat.dvd_factorial hM le_rfl)) (Finset.mem_filter.1 hb).2
  let σ := fun a => b * a % (4 * M)
  have hσinj : Set.InjOn σ S := by
    intro a ha c hc hac
    have h : b * a ≡ b * c [MOD 4 * M] := hac
    have := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hbc) h
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (hS a ha).1, Nat.mod_eq_of_lt (hS c hc).1] at this
  have hσsurj : Set.SurjOn σ S S :=
    Finset.surjOn_of_injOn_of_card_le σ (fun a ha => hstable b hbc a ha) hσinj le_rfl
  have hF : ∀ a ∈ S, jacobiSym (∏ i, x i : ℕ) (σ a) = -jacobiSym (∏ i, x i : ℕ) a := by
    intro a ha
    have hb' := odd_of_unit hbc
    have ha' := (hS a ha).2
    have hprod : ∀ i, jacobiSym (x i) (σ a) = jacobiSym (x i) (b * a) :=
      fun i => (jacobiSym_mod_of_dvd (hx i) (hb'.mul ha')).symm
    have hbn : b ≠ 0 := by have := Nat.odd_iff.1 hb'; omega
    have han : a ≠ 0 := by have := Nat.odd_iff.1 ha'; omega
    rw [← prod_jacobiSym_eq x (σ a), Finset.prod_congr rfl (fun i _ => hprod i),
      prod_jacobiSym_eq, jacobiSym.mul_right' _ hbn han, hneg, neg_one_mul]
  have hsum : ∑ a ∈ S, jacobiSym (∏ i, x i : ℕ) (σ a) = ∑ a ∈ S, jacobiSym (∏ i, x i : ℕ) a :=
    Finset.sum_nbij σ (hstable b hbc) hσinj hσsurj (fun _ _ => rfl)
  rw [Finset.sum_congr rfl hF, Finset.sum_neg_distrib] at hsum
  linarith

private lemma sum_unitClasses_prod_eq_zero {N : ℕ} (x : Fin 10 → ℕ)
    (hx : ∀ i, x i ∈ Finset.Icc 1 N) (hsq : ¬ IsSquare (∏ i, x i)) :
    ∑ a ∈ unitClasses N, ∏ i, jacobiSym (x i) a = 0 := by
  simp_rw [prod_jacobiSym_eq]
  refine sum_jacobi_product_zero (Nat.factorial_pos N) x (fun i =>
    Nat.dvd_factorial (Finset.mem_Icc.1 (hx i)).1 (Finset.mem_Icc.1 (hx i)).2) hsq _ ?_ ?_
  · intro a ha
    simp only [unitClasses, Finset.mem_filter, Finset.mem_range] at ha
    exact ⟨ha.1, odd_of_unit ha.2⟩
  · intro b hb a ha
    simp only [unitClasses, Finset.mem_filter, Finset.mem_range] at ha ⊢
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    change Nat.gcd _ _ = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact Nat.Coprime.mul_left hb ha.2

-- The tuples in `[1, N]^10` with square product.
private def squareTuples (N : ℕ) : Finset (Fin 10 → ℕ) :=
  (Fintype.piFinset (fun _ : Fin 10 => Finset.Icc 1 N)).filter (fun x => IsSquare (∏ i, x i))

-- Expand the tenth moment over a set of denominators with cancellation for non-squares.
private lemma tenth_moment_le (N : ℕ) (S : Finset ℕ) {D : ℤ} (hD : 0 ≤ D)
    (hns : ∀ x ∈ Fintype.piFinset (fun _ : Fin 10 => Finset.Icc 1 N),
      ¬IsSquare (∏ i, x i) → ∑ a ∈ S, jacobiSym (∏ i, x i : ℕ) a ≤ D) :
    ∑ a ∈ S, psum a N ^ 10 ≤ (squareTuples N).card * (S.card : ℝ) + (N : ℝ) ^ 10 * D := by
  let X := Fintype.piFinset (fun _ : Fin 10 => Finset.Icc 1 N)
  have hexp (a : ℕ) : (∑ n ∈ Finset.Icc 1 N, jacobiSym n a) ^ 10 =
      ∑ x ∈ X, jacobiSym (∏ i, x i : ℕ) a := by
    simp only [X, ← prod_jacobiSym_eq]
    rw [← Finset.prod_univ_sum (fun _ : Fin 10 => Finset.Icc 1 N)
      (fun _ n => jacobiSym (n : ℤ) a)]
    simp
  have h : ∑ a ∈ S, (∑ n ∈ Finset.Icc 1 N, jacobiSym n a) ^ 10 ≤
      (squareTuples N).card * (S.card : ℤ) + (N : ℤ) ^ 10 * D := by
    simp_rw [hexp]
    rw [Finset.sum_comm,
      ← Finset.sum_filter_add_sum_filter_not _ (fun x => IsSquare (∏ i, x i))]
    refine add_le_add ?_ ?_
    · calc _ ≤ ∑ _x ∈ squareTuples N, (S.card : ℤ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            calc ∑ a ∈ S, jacobiSym (∏ i, x i : ℕ) a ≤ ∑ _a ∈ S, (1 : ℤ) :=
                  Finset.sum_le_sum fun a _ => jacobiSym_le_one _ _
              _ = S.card := by simp
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    · calc _ ≤ ∑ _x ∈ X.filter (fun x => ¬IsSquare (∏ i, x i)), D := by
            refine Finset.sum_le_sum fun x hx => ?_
            exact hns x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
        _ ≤ ∑ _x ∈ X, D := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => hD)
        _ = _ := by simp [X]
  unfold psum
  exact_mod_cast h

-- Counting the tuples with square product through the square root of the product.
private lemma card_squareTuples_le_sum (N : ℕ) :
    (squareTuples N).card ≤ ∑ k ∈ Finset.Icc 1 (N ^ 5), (k ^ 2).divisors.card ^ 10 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => Nat.sqrt (∏ i, x i))
    (t := Finset.Icc 1 (N ^ 5)) (s := squareTuples N) ?maps]
  · refine Finset.sum_le_sum fun k _ => ?_
    have hprodk : ∀ x ∈ (squareTuples N).filter (fun x => Nat.sqrt (∏ i, x i) = k),
        ∏ i, x i = k ^ 2 := by
      intro x hx
      simp only [squareTuples, Finset.mem_filter] at hx
      obtain ⟨⟨-, r, hr⟩, hk⟩ := hx
      rw [hr, Nat.sqrt_eq] at hk
      rw [hr, hk, sq]
    have hpos : ∀ x ∈ (squareTuples N).filter (fun x => Nat.sqrt (∏ i, x i) = k),
        ∀ i, x i ≠ 0 := by
      intro x hx i
      simp only [squareTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hx
      have := (hx.1.1 i).1
      omega
    calc _ ≤ (Fintype.piFinset (fun _ : Fin 10 => (k ^ 2).divisors)).card := by
          refine Finset.card_le_card fun x hx => ?_
          simp only [Fintype.mem_piFinset, Nat.mem_divisors]
          intro j
          rw [← hprodk x hx]
          exact ⟨Finset.dvd_prod_of_mem _ (Finset.mem_univ _),
            Finset.prod_ne_zero_iff.2 fun i _ => hpos x hx i⟩
      _ = (k ^ 2).divisors.card ^ 10 := by simp
  · intro x hx
    simp only [Finset.mem_coe, squareTuples, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_Icc] at hx
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have h1 : 1 ≤ ∏ i, x i := by
      have : ∏ i, x i ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => by have := (hx.1 i).1; omega
      omega
    have h2 : ∏ i, x i ≤ (N ^ 5) ^ 2 := by
      calc ∏ i, x i ≤ N ^ (Finset.univ : Finset (Fin 10)).card :=
            Finset.prod_le_pow_card _ _ _ fun i _ => (hx.1 i).2
        _ = (N ^ 5) ^ 2 := by simp [← pow_mul]
    exact ⟨Nat.le_sqrt.2 (by simpa using h1),
      (Nat.sqrt_le_sqrt h2).trans (Nat.sqrt_eq' _).le⟩

private noncomputable def logWeight (N : ℕ) : ℝ :=
  (1 + Real.log ((N : ℝ) ^ 5)) ^ (2 ^ 20 : ℕ)

private lemma one_le_logWeight (N : ℕ) : 1 ≤ logWeight N := by
  unfold logWeight
  apply one_le_pow₀
  rw [Real.log_pow]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))

private lemma card_squareTuples_le (N : ℕ) :
    ((squareTuples N).card : ℝ) ≤ (N : ℝ) ^ 5 * logWeight N := by
  have h1 : ((squareTuples N).card : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 (N ^ 5), ((k.divisors.card : ℝ) ^ 20) := by
    have := card_squareTuples_le_sum N
    calc ((squareTuples N).card : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 (N ^ 5), (((k ^ 2).divisors.card : ℕ) : ℝ) ^ 10 := by
          exact_mod_cast this
      _ ≤ _ := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hd : (k ^ 2).divisors.card ≤ k.divisors.card * k.divisors.card := by
            rw [sq]
            exact MetaMathlibExt.DirichletPolynomial.card_divisors_mul_le k k
          have hd' : (((k ^ 2).divisors.card : ℕ) : ℝ) ≤ (k.divisors.card : ℝ) ^ 2 := by
            calc (((k ^ 2).divisors.card : ℕ) : ℝ) ≤ (k.divisors.card : ℝ) * k.divisors.card := by
                  exact_mod_cast hd
              _ = _ := (sq _).symm
          calc (((k ^ 2).divisors.card : ℕ) : ℝ) ^ 10 ≤ ((k.divisors.card : ℝ) ^ 2) ^ 10 := by
                gcongr
            _ = (k.divisors.card : ℝ) ^ 20 := by rw [← pow_mul]
  have h2 : ∑ k ∈ Finset.Icc 1 (N ^ 5), ((k.divisors.card : ℝ) ^ 20) ≤
      ((N ^ 5 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 (N ^ 5), (k.divisors.card : ℝ) ^ 20 / k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 := (Finset.mem_Icc.1 hk)
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1.1
    have hkM : (k : ℝ) ≤ ((N ^ 5 : ℕ) : ℝ) := by exact_mod_cast hk1.2
    rw [mul_div_assoc']
    rw [le_div_iff₀ hkpos]
    have : (0 : ℝ) ≤ (k.divisors.card : ℝ) ^ 20 := by positivity
    nlinarith
  have h3 := MetaMathlibExt.DirichletPolynomial.sum_divisor_pow_div_le 20 (N ^ 5)
  calc ((squareTuples N).card : ℝ) ≤ ((N ^ 5 : ℕ) : ℝ) *
        ∑ k ∈ Finset.Icc 1 (N ^ 5), (k.divisors.card : ℝ) ^ 20 / k := h1.trans h2
    _ ≤ ((N ^ 5 : ℕ) : ℝ) * (1 + Real.log ((N ^ 5 : ℕ) : ℝ)) ^ (2 ^ 20) := by gcongr
    _ = _ := by rw [Nat.cast_pow]; rfl

-- Markov's inequality with the tenth moment.
private lemma badShare_le {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) :
    badShare ε N ≤ (squareTuples N).card / (ε * N) ^ 10 := by
  have hφ : (0 : ℝ) < Nat.totient (4 * N.factorial) := by
    exact_mod_cast Nat.totient_pos.2 (by positivity)
  have hU : (unitClasses N).card = Nat.totient (4 * N.factorial) := by
    rw [Nat.totient_eq_card_coprime, unitClasses]
    congr 1
    exact Finset.filter_congr fun a _ => Nat.coprime_comm
  have hεN : 0 < ε * N := mul_pos hε (by exact_mod_cast hN)
  have hsub : badSet ε N ⊆ unitClasses N := by
    intro a ha
    simp only [badSet, unitClasses, Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.1⟩
  have hmarkov : ((badSet ε N).card : ℝ) * (ε * N) ^ 10 ≤
      ∑ a ∈ unitClasses N, psum a N ^ 10 := by
    calc ((badSet ε N).card : ℝ) * (ε * N) ^ 10 = (badSet ε N).card • (ε * N) ^ 10 := by
          rw [nsmul_eq_mul]
      _ ≤ ∑ a ∈ badSet ε N, psum a N ^ 10 := by
          refine Finset.card_nsmul_le_sum _ _ _ fun a ha => ?_
          simp only [badSet, Finset.mem_filter] at ha
          exact pow_le_pow_left₀ hεN.le ha.2.2 10
      _ ≤ ∑ a ∈ unitClasses N, psum a N ^ 10 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => by positivity
  have hmoment : ∑ a ∈ unitClasses N, psum a N ^ 10 ≤
      ((squareTuples N).card : ℝ) * Nat.totient (4 * N.factorial) := by
    have h := tenth_moment_le N (unitClasses N) (D := 0) le_rfl (by
      intro x hx hs
      simp_rw [← prod_jacobiSym_eq]
      exact (sum_unitClasses_prod_eq_zero x (Fintype.mem_piFinset.1 hx) hs).le)
    simpa only [hU, Int.cast_zero, mul_zero, add_zero] using h
  rw [badShare, div_le_div_iff₀ hφ (by positivity)]
  nlinarith

-- Use a single majorant for the small and intermediate ranges.
private noncomputable def majorant (N : ℕ) : ℝ :=
  logWeight N / (N : ℝ) ^ 3

private lemma majorant_nonneg (N : ℕ) : 0 ≤ majorant N :=
  div_nonneg (zero_le_one.trans (one_le_logWeight N)) (by positivity)

private lemma summable_majorant :
    Summable (fun N : ℕ => ((N : ℝ) + 1) * majorant N) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 2 ^ 20 := ⟨_, rfl⟩
  have hlog : ∀ᶠ N : ℕ in atTop, Real.log N ^ k ≤ Real.sqrt N := by
    have h := ((isLittleO_log_rpow_rpow_atTop (k : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto tendsto_natCast_atTop_atTop).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h] with N hN
    simp only [Function.comp_apply, Real.rpow_natCast, one_mul] at hN
    rw [← Real.sqrt_eq_rpow] at hN
    have hl0 := Real.log_natCast_nonneg N
    rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hN
  refine summable_of_isBigO_nat (g := fun N : ℕ => ((N : ℝ) ^ (3 / 2 : ℝ))⁻¹)
    (Real.summable_nat_rpow_inv.2 (by norm_num)) ?_
  refine IsBigO.of_bound (2 * 6 ^ k) ?_
  filter_upwards [hlog, eventually_ge_atTop 3] with N hlogN hN3
  have hN : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < N := by linarith only [hN]
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hN
  have hA : logWeight N ≤ 6 ^ k * Real.sqrt N := by
    unfold logWeight
    rw [Real.log_pow, ← hk]
    calc _ ≤ (6 * Real.log N) ^ k := by
          have h0 := Real.log_natCast_nonneg N
          refine pow_le_pow_left₀ (by positivity) ?_ k
          push_cast
          linarith only [hlog1]
      _ = 6 ^ k * Real.log N ^ k := by rw [mul_pow]
      _ ≤ 6 ^ k * Real.sqrt N := by gcongr
  have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) = N * Real.sqrt N := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hNpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have h0 := majorant_nonneg N
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hN32]
  have hsqrt0 : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hW : 0 ≤ logWeight N := zero_le_one.trans (one_le_logWeight N)
  generalize (6 : ℝ) ^ k = C at hA ⊢
  calc ((N : ℝ) + 1) * majorant N
      ≤ (2 * N) * (C * Real.sqrt N / (N : ℝ) ^ 3) := by
        unfold majorant
        gcongr
        linarith only [hN]
    _ = 2 * C * (N * Real.sqrt N)⁻¹ := by
        field_simp
        rw [Real.sq_sqrt hNpos.le, mul_comm C]

-- The contribution of a non-square product over all odd denominators.
private lemma nonsquare_sum_le {m : ℕ} (hm : 0 < m) (hs : ¬ IsSquare m) (x : ℕ) :
    ∑ a ∈ (Finset.range x).filter Odd, jacobiSym m a ≤ (4 : ℤ) * m := by
  have hzero : ∑ a ∈ (Finset.range (4 * m)).filter Odd, jacobiSym m a = 0 := by
    have h := sum_jacobi_product_zero hm (fun _ : Fin 1 => m) (fun _ => dvd_rfl)
      (by simpa using hs) ((Finset.range (4 * m)).filter Odd)
      (fun a ha => by simpa only [Finset.mem_filter, Finset.mem_range] using ha)
      (fun b hb a ha => Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ (by positivity)),
        odd_mod_four_mul ((odd_of_unit hb).mul (Finset.mem_filter.1 ha).2) m⟩)
    simpa using h
  have hperiod (i : ℕ) : (if Odd (4 * m + i) then jacobiSym m (4 * m + i) else 0) =
      if Odd i then jacobiSym m i else 0 := by
    have hodd : Odd (4 * m + i) ↔ Odd i := by simp only [Nat.odd_iff]; omega
    simp only [hodd]
    split_ifs with hi
    · rw [jacobiSym.mod_right' m (hodd.mpr hi), jacobiSym.mod_right' m hi, Nat.add_mod_left]
    · rfl
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases hx : x < 4 * m
    · calc _ ≤ ∑ _a ∈ (Finset.range x).filter Odd, (1 : ℤ) :=
            Finset.sum_le_sum fun _ _ => jacobiSym_le_one _ _
        _ = ((Finset.range x).filter Odd).card := by simp
        _ ≤ (4 : ℤ) * m := by
            exact_mod_cast (Finset.card_filter_le _ _).trans ((Finset.card_range x).le.trans hx.le)
    · obtain ⟨y, rfl⟩ : ∃ y, x = 4 * m + y := ⟨x - 4 * m, by omega⟩
      rw [Finset.sum_filter, Finset.sum_range_add, ← Finset.sum_filter, hzero, zero_add,
        Finset.sum_congr rfl (fun i _ => hperiod i), ← Finset.sum_filter]
      exact ih y (by omega)

private lemma odd_moment_le (x N : ℕ) :
    ∑ a ∈ (Finset.range x).filter Odd, psum a N ^ 10 ≤
      ((squareTuples N).card : ℝ) * x + 4 * (N : ℝ) ^ 20 := by
  have h := tenth_moment_le N ((Finset.range x).filter Odd)
    (D := 4 * (N : ℤ) ^ 10) (by positivity) (by
      intro y hy hs
      obtain ⟨hlo, hhi⟩ := prod_le_pow_of_mem hy
      refine (nonsquare_sum_le hlo hs x).trans ?_
      exact_mod_cast Nat.mul_le_mul_left 4 hhi)
  have hcard : ((Finset.range x).filter Odd).card ≤ x :=
    (Finset.card_filter_le _ _).trans (Finset.card_range x).le
  push_cast at h
  refine h.trans (add_le_add (by gcongr) (le_of_eq ?_))
  ring

private noncomputable def pivot (x : ℕ) := ⌊(x : ℝ) ^ (1 / 16 : ℝ)⌋₊

private lemma le_card_of_cut_lt {x N : ℕ} (hx : 1 < x) (hN : cut x < N)
    (hcard : (x : ℝ) / Real.log x / 2 ≤ (oddPrimesBelow x).card) :
    (x : ℝ) ≤ 8 * (N : ℝ) ^ 2 * (oddPrimesBelow x).card := by
  have h1 : (1 : ℝ) < x := by exact_mod_cast hx
  have hlog : 0 < Real.log x := Real.log_pos h1
  have hcut : Nat.log 2 x / 4 < N ^ 2 := Nat.sqrt_lt'.1 hN
  have hp : (x : ℝ) ≤ 2 ^ (4 * N ^ 2 : ℕ) := by
    exact_mod_cast (Nat.lt_pow_of_log_lt (by decide : 1 < 2)
      (by omega : Nat.log 2 x < 4 * N ^ 2)).le
  have hl : Real.log x ≤ 4 * (N : ℝ) ^ 2 := by
    calc Real.log x ≤ Real.log (2 ^ (4 * N ^ 2 : ℕ)) := Real.log_le_log (by linarith) hp
      _ = 4 * (N : ℝ) ^ 2 * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  calc (x : ℝ) = 2 * Real.log x * (x / Real.log x / 2) := by field_simp
    _ ≤ 2 * (4 * (N : ℝ) ^ 2) * (oddPrimesBelow x).card := by gcongr
    _ = _ := by ring

private lemma odd_moment_le_of_le_pivot {x N : ℕ} (hN : 1 ≤ N) (hp : N ≤ pivot x) :
    ∑ a ∈ (Finset.range x).filter Odd, psum a N ^ 10 ≤ 5 * ((N : ℝ) ^ 5 * logWeight N) * x := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h16 : (N : ℝ) ^ 16 ≤ x := by
    have h : (N : ℝ) ≤ (x : ℝ) ^ (1 / 16 : ℝ) :=
      (Nat.cast_le.2 hp).trans (Nat.floor_le (by positivity))
    calc (N : ℝ) ^ 16 ≤ ((x : ℝ) ^ (1 / 16 : ℝ)) ^ 16 := by gcongr
      _ = (x : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have h15 : (N : ℝ) ^ 15 ≤ x := (pow_le_pow_right₀ h1 (by decide : 15 ≤ 16)).trans h16
  have hW : (N : ℝ) ^ 5 ≤ (N : ℝ) ^ 5 * logWeight N :=
    le_mul_of_one_le_right (by positivity) (one_le_logWeight N)
  have h20 : (N : ℝ) ^ 20 ≤ (N : ℝ) ^ 5 * logWeight N * x := by
    calc (N : ℝ) ^ 20 = (N : ℝ) ^ 5 * (N : ℝ) ^ 15 := by ring
      _ ≤ _ := mul_le_mul hW h15 (by positivity) (le_trans (by positivity) hW)
  refine (odd_moment_le x N).trans ?_
  calc _ ≤ ((N : ℝ) ^ 5 * logWeight N) * x + 4 * ((N : ℝ) ^ 5 * logWeight N * x) := by
          gcongr
          exact card_squareTuples_le N
    _ = _ := by ring

private lemma count_mid {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x : ℕ in atTop, ∀ N : ℕ,
    cut x < N → N ≤ pivot x →
    (((oddPrimesBelow x).filter (fun p => ε * N ≤ psum p N)).card : ℝ) ≤
      40 / ε ^ 10 * majorant N * (oddPrimesBelow x).card := by
  filter_upwards [div_log_le_two_card, eventually_gt_atTop 1] with x hcard hx N hN hp
  have h1 : 1 ≤ N := by omega
  have hpos : (0 : ℝ) < N := by exact_mod_cast h1
  have hW : 0 ≤ logWeight N := zero_le_one.trans (one_le_logWeight N)
  let S := (oddPrimesBelow x).filter (fun p => ε * N ≤ psum p N)
  have hsub : S ⊆ (Finset.range x).filter Odd := by
    intro p hp'
    simp only [S, Finset.mem_filter, oddPrimesBelow, Nat.mem_primesBelow, Finset.mem_range] at hp' ⊢
    exact ⟨hp'.1.1.1, hp'.1.1.2.odd_of_ne_two hp'.1.2⟩
  refine le_of_mul_le_mul_right ?_ (show 0 < (ε * N) ^ 10 by positivity)
  calc (S.card : ℝ) * (ε * N) ^ 10 = S.card • (ε * N) ^ 10 := by rw [nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, psum p N ^ 10 := Finset.card_nsmul_le_sum _ _ _ fun p hp' =>
        pow_le_pow_left₀ (by positivity) (Finset.mem_filter.1 hp').2 _
    _ ≤ ∑ a ∈ (Finset.range x).filter Odd, psum a N ^ 10 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 5 * ((N : ℝ) ^ 5 * logWeight N) * x := odd_moment_le_of_le_pivot h1 hp
    _ ≤ 5 * ((N : ℝ) ^ 5 * logWeight N) * (8 * (N : ℝ) ^ 2 * (oddPrimesBelow x).card) :=
        mul_le_mul_of_nonneg_left (le_card_of_cut_lt hx hN hcard) (by positivity)
    _ = _ := by unfold majorant; field_simp; ring

private lemma count_below {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ N : ℕ,
    1 ≤ N → N ≤ pivot x →
    (((oddPrimesBelow x).filter (fun p => ε * N ≤ psum p N)).card : ℝ) ≤
      C * majorant N * (oddPrimesBelow x).card + N := by
  obtain ⟨K, hK, hcount⟩ := count_le ε
  refine ⟨max (K / ε ^ 10) (40 / ε ^ 10), by positivity, ?_⟩
  filter_upwards [hcount, count_mid hε] with x hs hm N hN hp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hW : 0 ≤ logWeight N := zero_le_one.trans (one_le_logWeight N)
  have hM := majorant_nonneg N
  rcases le_or_gt N (cut x) with h | h
  · have hb : K * badShare ε N ≤ K / ε ^ 10 * majorant N := by
      calc K * badShare ε N ≤ K * ((squareTuples N).card / (ε * N) ^ 10) :=
            mul_le_mul_of_nonneg_left (badShare_le hε hN) hK.le
        _ ≤ K * ((N : ℝ) ^ 7 * logWeight N / (ε * N) ^ 10) := by
            have ht := (card_squareTuples_le N).trans
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by decide : 5 ≤ 7)) hW)
            gcongr
        _ = _ := by unfold majorant; field_simp
    refine (hs N hN h).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right
      (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)) (Nat.cast_nonneg _)) le_rfl
  · refine (hm N h hp).trans ?_
    exact le_add_of_le_of_nonneg (by gcongr; exact le_max_right _ _) (Nat.cast_nonneg _)


private lemma sqrt_mul_log_pow_le {K : ℝ} (hK : 0 < K) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, K * Real.sqrt x * Real.log x ^ c ≤ η * (oddPrimesBelow x).card := by
  have h := ((isLittleO_log_rpow_rpow_atTop ((c + 1 : ℕ) : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto tendsto_natCast_atTop_atTop).bound
    (show 0 < η / (2 * K) by positivity)
  filter_upwards [h, div_log_le_two_card, eventually_ge_atTop 3] with x hx hcard hx3
  have hx3' : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hx3'
  have hlogpos : 0 < Real.log x := by linarith
  simp only [Function.comp_apply, Real.rpow_natCast] at hx
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hx
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  calc K * Real.sqrt x * Real.log x ^ c
      = K * Real.sqrt x * Real.log x ^ (c + 1) / Real.log x := by
        rw [pow_succ]
        field_simp
    _ ≤ K * Real.sqrt x * (η / (2 * K) * Real.sqrt x) / Real.log x := by gcongr
    _ = η / 2 * (x / Real.log x) := by
        have : K * Real.sqrt x * (η / (2 * K) * Real.sqrt x) =
            η / 2 * (Real.sqrt x * Real.sqrt x) := by
          field_simp
        rw [this, hsq]
        ring
    _ ≤ η * (oddPrimesBelow x).card := by nlinarith

private lemma pivot_cube_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, ((pivot x : ℝ) + 1) ^ 3 ≤ η * (oddPrimesBelow x).card := by
  filter_upwards [sqrt_mul_log_pow_le (by norm_num : (0 : ℝ) < 8) 0 hη,
    eventually_ge_atTop 1] with x hx hx1
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hr := Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 16)
  have hf : (pivot x : ℝ) ≤ (x : ℝ) ^ (1 / 16 : ℝ) := Nat.floor_le (by positivity)
  rw [pow_zero, mul_one] at hx
  refine le_trans ?_ hx
  calc ((pivot x : ℝ) + 1) ^ 3 ≤ (2 * (x : ℝ) ^ (1 / 16 : ℝ)) ^ 3 := by gcongr; linarith
    _ = 8 * (x : ℝ) ^ (3 / 16 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((x : ℝ) ^ (1 / 16 : ℝ)),
          ← Real.rpow_mul (Nat.cast_nonneg x)]
        norm_num
    _ ≤ _ := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
          (by norm_num)

-- Thresholds past a large fixed `L` and up to `pivot x` carry a uniformly small share.
private lemma small_range_bound {ε : ℝ} (hε : 0 < ε) {η : ℝ} (hη : 0 < η) : ∃ L : ℕ,
    ∀ᶠ x : ℕ in atTop,
      ∑ p ∈ (oddPrimesBelow x).filter (fun p => L + 1 < characterSumThreshold ε p ∧
          characterSumThreshold ε p ≤ pivot x),
        (characterSumThreshold ε p : ℝ) ≤ η * (oddPrimesBelow x).card := by
  obtain ⟨C, hC, hcount⟩ := count_below hε
  obtain ⟨s, hs⟩ := summable_majorant.vanishing
    (Metric.ball_mem_nhds (0 : ℝ) (show 0 < η / (2 * C) by positivity))
  refine ⟨s.sup id, ?_⟩
  filter_upwards [hcount, pivot_cube_le (half_pos hη)] with x hx hcube
  set L := s.sup id
  have htail : ∑ N ∈ Finset.Icc (L + 1) (pivot x), ((N : ℝ) + 1) * majorant N ≤
      η / (2 * C) := by
    have hdisj : Disjoint (Finset.Icc (L + 1) (pivot x)) s := by
      rw [Finset.disjoint_left]
      intro N hN hNs
      have := Finset.le_sup (f := id) hNs
      simp only [Finset.mem_Icc, id] at hN this
      omega
    have h := hs _ hdisj
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  have h2 : ∑ N ∈ Finset.Icc (L + 1) (pivot x), ((N : ℝ) + 1) * N ≤ ((pivot x : ℝ) + 1) ^ 3 := by
    calc _ ≤ ∑ N ∈ Finset.Icc (L + 1) (pivot x), ((pivot x : ℝ) + 1) ^ 2 :=
          Finset.sum_le_sum fun N hN => by
            simp only [Finset.mem_Icc] at hN
            have : (N : ℝ) ≤ pivot x := by exact_mod_cast hN.2
            nlinarith
      _ = (Finset.Icc (L + 1) (pivot x)).card * ((pivot x : ℝ) + 1) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((pivot x : ℝ) + 1) * ((pivot x : ℝ) + 1) ^ 2 := by
          gcongr
          have : (Finset.Icc (L + 1) (pivot x)).card ≤ pivot x + 1 := by simp; omega
          exact_mod_cast this
      _ = _ := by ring
  have hcard : (0 : ℝ) ≤ (oddPrimesBelow x).card := Nat.cast_nonneg _
  calc _ ≤ ∑ N ∈ Finset.Icc (L + 1) (pivot x), ((N : ℝ) + 1) *
        ((oddPrimesBelow x).filter (fun p => ε * N ≤ psum p N)).card := small_sum_le hε L _ x
    _ ≤ ∑ N ∈ Finset.Icc (L + 1) (pivot x), ((N : ℝ) + 1) *
        (C * majorant N * (oddPrimesBelow x).card + N) := by
        gcongr with N hN
        simp only [Finset.mem_Icc] at hN
        exact hx N (by omega) hN.2
    _ = C * (oddPrimesBelow x).card *
          ∑ N ∈ Finset.Icc (L + 1) (pivot x), ((N : ℝ) + 1) * majorant N +
        ∑ N ∈ Finset.Icc (L + 1) (pivot x), ((N : ℝ) + 1) * N := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun N _ => by ring
    _ ≤ C * (oddPrimesBelow x).card * (η / (2 * C)) + ((pivot x : ℝ) + 1) ^ 3 := by
        gcongr
    _ ≤ η * (oddPrimesBelow x).card := by
        have : C * (oddPrimesBelow x).card * (η / (2 * C)) = η / 2 * (oddPrimesBelow x).card := by
          field_simp
        linarith

-- The quadratic character modulo `p`, with complex values.
private noncomputable def qchar (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

private lemma qchar_natCast (p : ℕ) [Fact p.Prime] (n : ℕ) :
    qchar p n = (jacobiSym n p : ℂ) := by
  simp only [qchar, MulChar.ringHomComp_apply, eq_intCast]
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  simp [legendreSym]

private lemma qchar_ne_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : qchar p ≠ 1 := by
  rw [qchar, MulChar.ringHomComp_ne_one_iff Int.cast_injective]
  exact quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n])

-- `χ(n) τ = ∑_a χ(a) ψ(a n)` for the quadratic character `χ` and its Gauss sum `τ`.
private lemma qchar_mul_gaussSum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (n : ZMod p) :
    qchar p n * gaussSum (qchar p) ZMod.stdAddChar =
      ∑ a : ZMod p, qchar p a * ZMod.stdAddChar (a * n) := by
  by_cases hn : n = 0
  · subst hn
    simp only [MulChar.map_zero, zero_mul, mul_zero, AddChar.map_zero_eq_one, mul_one]
    exact (MulChar.sum_eq_zero_of_ne_one (qchar_ne_one p hp2)).symm
  · obtain ⟨u, rfl⟩ := Ne.isUnit hn
    have h := gaussSum_mulShift (qchar p) ZMod.stdAddChar u
    have hinv : qchar p u * qchar p ↑u⁻¹ = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hsq : qchar p u * qchar p u = 1 := by
      rcases (quadraticChar_isQuadratic (ZMod p)) u with h0 | h0 | h0
      · exfalso
        simp only [qchar, MulChar.ringHomComp_apply, h0, map_zero, zero_mul] at hinv
        exact zero_ne_one hinv
      · simp [qchar, MulChar.ringHomComp_apply, h0]
      · simp [qchar, MulChar.ringHomComp_apply, h0]
    rw [← h, ← mul_assoc, hsq, one_mul, gaussSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [AddChar.mulShift_apply, mul_comm (u : ZMod p) a]

private lemma norm_gaussSum_qchar (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ‖gaussSum (qchar p) ZMod.stdAddChar‖ = Real.sqrt p := by
  have h := gaussSum_sq (qchar_ne_one p hp2) ((quadraticChar_isQuadratic (ZMod p)).comp _)
    (ZMod.isPrimitive_stdAddChar p)
  have hm : ‖qchar p (-1)‖ = 1 := by
    rcases (quadraticChar_isQuadratic (ZMod p)) (-1) with h0 | h0 | h0
    · exfalso
      have : quadraticChar (ZMod p) (-1) ≠ 0 :=
        quadraticChar_eq_zero_iff.not.2 (neg_ne_zero.2 one_ne_zero)
      exact this h0
    · simp [qchar, MulChar.ringHomComp_apply, h0]
    · simp [qchar, MulChar.ringHomComp_apply, h0]
  have h2 : ‖gaussSum (qchar p) ZMod.stdAddChar‖ ^ 2 = p := by
    rw [← norm_pow, h, norm_mul, hm, one_mul, ZMod.card, Complex.norm_natCast]
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_sum_Icc_pow_le {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, z ^ n‖ ≤ 2 / ‖1 - z‖ := by
  have h : ∑ n ∈ Finset.Icc 1 N, z ^ n = z * ∑ i ∈ Finset.range N, z ^ i := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, mul_add, pow_succ']
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  rw [h, geom_sum_eq hz1 N, norm_mul, hz, one_mul, norm_div, norm_sub_rev z 1]
  have h1 : ‖z ^ N - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by
    rw [norm_pow, hz, one_pow, norm_one]
    norm_num)
  gcongr

-- `‖1 - ψ(j)‖ ≥ 4 j (p - j) / p²` for `1 ≤ j < p`.
private lemma norm_one_sub_stdAddChar_ge (p : ℕ) [Fact p.Prime] {j : ℕ} (hj1 : 1 ≤ j)
    (hjp : j < p) :
    4 * j * (p - j) / (p : ℝ) ^ 2 ≤ ‖1 - ZMod.stdAddChar (j : ZMod p)‖ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hval : ZMod.stdAddChar (j : ZMod p) =
      Complex.exp (Complex.I * (2 * Real.pi * j / p : ℝ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    congr 1
    push_cast
    ring
  rw [hval, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  set t : ℝ := j / p with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hp0]; exact_mod_cast hjp.le
  have harg : 2 * Real.pi * j / p / 2 = Real.pi * t := by rw [ht]; ring
  rw [harg]
  have hsin : 2 * t * (1 - t) ≤ Real.sin (Real.pi * t) := by
    rcases le_total t (1 / 2) with h | h
    · have := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith [Real.pi_pos])
      have h2 : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
      nlinarith
    · have := Real.mul_le_sin (x := Real.pi * (1 - t)) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
      have h2 : 2 / Real.pi * (Real.pi * (1 - t)) = 2 * (1 - t) := by field_simp
      have h3 : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
        rw [mul_sub, mul_one, Real.sin_pi_sub]
      nlinarith
  have hsin0 : 0 ≤ Real.sin (Real.pi * t) := le_trans (by nlinarith) hsin
  rw [abs_of_nonneg (by positivity)]
  have : 4 * j * (p - j) / (p : ℝ) ^ 2 = 2 * (2 * t * (1 - t)) := by
    rw [ht]; field_simp; ring
  rw [this]
  linarith

-- **Pólya–Vinogradov** for the Legendre symbol: `|∑_{n ≤ N} (n / p)| ≤ √p (1 + log p)`.
private lemma abs_psum_le (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (N : ℕ) :
    |psum p N| ≤ Real.sqrt p * (1 + Real.log p) := by
  have := Fact.mk hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hS : ((psum p N : ℝ) : ℂ) = ∑ n ∈ Finset.Icc 1 N, qchar p n := by
    simp only [psum, qchar_natCast]
    push_cast
    rfl
  have hexp : gaussSum (qchar p) ZMod.stdAddChar * ((psum p N : ℝ) : ℂ) =
      ∑ a : ZMod p, qchar p a * ∑ n ∈ Finset.Icc 1 N, ZMod.stdAddChar a ^ n := by
    rw [hS, Finset.mul_sum]
    simp_rw [mul_comm (gaussSum (qchar p) ZMod.stdAddChar), qchar_mul_gaussSum p hp2,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm (n : ZMod p) a]
  -- reindex the sum over `ZMod p` by `0 ≤ j < p`
  have hre : ∀ F : ZMod p → ℝ, ∑ a : ZMod p, F a = ∑ j ∈ Finset.range p, F (j : ZMod p) := by
    intro F
    refine (Finset.sum_nbij' (fun j : ℕ => (j : ZMod p)) (fun a => a.val)
      (fun _ _ => Finset.mem_univ _) (fun a _ => Finset.mem_range.2 (ZMod.val_lt a))
      (fun j hj => ?_) (fun a _ => ZMod.natCast_zmod_val a)
      (fun _ _ => rfl)).symm
    exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hj)
  have hterm : ∀ j ∈ Finset.Ico 1 p,
      ‖qchar p j * ∑ n ∈ Finset.Icc 1 N, ZMod.stdAddChar (j : ZMod p) ^ n‖ ≤
        (p : ℝ) / 2 * (1 / j + 1 / (p - j)) := by
    intro j hj
    obtain ⟨hj1, hjp⟩ := Finset.mem_Ico.1 hj
    have hj0 : (j : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
    have hnorm : ‖ZMod.stdAddChar (j : ZMod p)‖ = 1 := by
      rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    have hne : ZMod.stdAddChar (j : ZMod p) ≠ 1 := by
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one, ZMod.injective_stdAddChar.ne_iff]
      exact hj0
    have hχ : ‖qchar p j‖ ≤ 1 := by
      rw [qchar_natCast]
      rcases jacobiSym.trichotomy (j : ℤ) p with h | h | h <;> simp [h]
    have hlow := norm_one_sub_stdAddChar_ge p hj1 hjp
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjpR : (j : ℝ) < p := by exact_mod_cast hjp
    have hpos : 0 < 4 * j * (p - j) / (p : ℝ) ^ 2 := by
      apply div_pos _ (by positivity)
      nlinarith
    calc ‖qchar p j * ∑ n ∈ Finset.Icc 1 N, ZMod.stdAddChar (j : ZMod p) ^ n‖
        ≤ 1 * (2 / ‖1 - ZMod.stdAddChar (j : ZMod p)‖) := by
          rw [norm_mul]
          exact mul_le_mul hχ (norm_sum_Icc_pow_le hnorm hne N) (norm_nonneg _) zero_le_one
      _ ≤ 2 / (4 * j * (p - j) / (p : ℝ) ^ 2) := by
          rw [one_mul]
          exact div_le_div_of_nonneg_left (by norm_num) hpos hlow
      _ = (p : ℝ) / 2 * (1 / j + 1 / (p - j)) := by
          have h1 : (j : ℝ) ≠ 0 := by linarith
          have h2 : (p : ℝ) - j ≠ 0 := by linarith
          field_simp
          ring
  have hsumj : ∑ j ∈ Finset.Ico 1 p, (p : ℝ) / 2 * (1 / j + 1 / (p - j)) ≤
      p * (1 + Real.log p) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hrefl : ∑ j ∈ Finset.Ico 1 p, (1 : ℝ) / ((p : ℝ) - j) =
        ∑ j ∈ Finset.Ico 1 p, (1 : ℝ) / j := by
      have := Finset.sum_Ico_reflect (fun i : ℕ => (1 : ℝ) / i) 1 (m := p) (n := p) (by omega)
      simp only [Nat.add_sub_cancel] at this
      rw [show p + 1 - p = 1 by omega] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Nat.cast_sub (Finset.mem_Ico.1 hj).2.le]
    rw [hrefl]
    have hH : ∑ j ∈ Finset.Ico 1 p, (1 : ℝ) / j ≤ 1 + Real.log p := by
      have h1 := harmonic_le_one_add_log (p - 1)
      rw [harmonic_eq_sum_Icc] at h1
      push_cast at h1
      have h2 : Finset.Ico 1 p = Finset.Icc 1 (p - 1) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_Icc]
        omega
      rw [h2]
      simp only [one_div]
      refine h1.trans ?_
      gcongr
      · have : 2 ≤ p := hp.two_le
        have : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p - 1)
        linarith
      · exact_mod_cast Nat.sub_le p 1
    nlinarith
  have hbound : ‖gaussSum (qchar p) ZMod.stdAddChar * ((psum p N : ℝ) : ℂ)‖ ≤
      p * (1 + Real.log p) := by
    rw [hexp]
    refine (norm_sum_le _ _).trans ?_
    rw [hre (fun a => ‖qchar p a * ∑ n ∈ Finset.Icc 1 N, ZMod.stdAddChar a ^ n‖),
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp only [Nat.cast_zero, MulChar.map_zero, zero_mul, norm_zero, zero_add]
    exact (Finset.sum_le_sum hterm).trans hsumj
  rw [norm_mul, norm_gaussSum_qchar p hp2, Complex.norm_real, Real.norm_eq_abs] at hbound
  have hsqrt : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  have h3 : Real.sqrt p * |psum p N| ≤ Real.sqrt p * (Real.sqrt p * (1 + Real.log p)) := by
    calc Real.sqrt p * |psum p N| ≤ p * (1 + Real.log p) := hbound
      _ = _ := by rw [← mul_assoc, Real.mul_self_sqrt hp0.le]
  exact le_of_mul_le_mul_left h3 hsqrt

private lemma sum_zmod_eq_sum_range {A : Type*} [AddCommMonoid A] (p : ℕ) [NeZero p]
    (F : ZMod p → A) : ∑ a : ZMod p, F a = ∑ j ∈ Finset.range p, F (j : ZMod p) := by
  refine (Finset.sum_nbij' (fun j : ℕ => (j : ZMod p)) (fun a => a.val)
    (fun _ _ => Finset.mem_univ _) (fun a _ => Finset.mem_range.2 (ZMod.val_lt a))
    (fun j hj => ?_) (fun a _ => ZMod.natCast_zmod_val a) (fun _ _ => rfl)).symm
  exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hj)

-- The pairs `(p, b)` with `p ≤ Q` an odd prime and `1 ≤ b < p`.
private def fareyPts (Q : ℕ) : Finset (ℕ × ℕ) :=
  (((Finset.range (Q + 1)).filter (fun p => p.Prime ∧ p ≠ 2)) ×ˢ Finset.range (Q + 1)).filter
    (fun r => 1 ≤ r.2 ∧ r.2 < r.1)

-- The points `b / p` are `1 / Q²`-separated on the circle.
private lemma fareyPts_sep {Q : ℕ} {r s : ℕ × ℕ} (hr : r ∈ fareyPts Q) (hs : s ∈ fareyPts Q)
    (hrs : r ≠ s) :
    1 / (Q : ℝ) ^ 2 ≤ ‖(((r.2 : ℝ) / r.1 - (s.2 : ℝ) / s.1 : ℝ) : AddCircle (1 : ℝ))‖ := by
  simp only [fareyPts, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hr hs
  obtain ⟨⟨⟨hpQ, hp, -⟩, -⟩, hb1, hbp⟩ := hr
  obtain ⟨⟨⟨hqQ, hq, -⟩, -⟩, hc1, hcq⟩ := hs
  rw [UnitAddCircle.norm_eq]
  set k := round ((r.2 : ℝ) / r.1 - (s.2 : ℝ) / s.1) with hk
  have hp0 : (0 : ℝ) < r.1 := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < s.1 := by exact_mod_cast hq.pos
  have hint : ((r.2 : ℤ) * s.1 - s.2 * r.1 - k * r.1 * s.1) ≠ 0 := by
    intro h
    by_cases hpq : r.1 = s.1
    · apply hrs
      have h' : ((r.2 : ℤ) - s.2 - k * r.1) * r.1 = 0 := by rw [← hpq] at h; linear_combination h
      have hr1 : (r.1 : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have h2 : (r.2 : ℤ) - s.2 = k * r.1 := by
        have := (mul_eq_zero.1 h').resolve_right hr1
        linarith
      have hk0 : k = 0 := by
        by_contra hk0
        have h3 : (r.1 : ℤ) ≤ |(r.2 : ℤ) - s.2| := by
          rw [h2, abs_mul]
          have : 1 ≤ |k| := Int.one_le_abs hk0
          have : (0 : ℤ) ≤ r.1 := by positivity
          rw [abs_of_nonneg this]
          nlinarith
        have h4 : |(r.2 : ℤ) - s.2| < r.1 := by
          rw [abs_lt]
          constructor <;> omega
        linarith
      rw [hk0, zero_mul, sub_eq_zero] at h2
      exact Prod.ext hpq (by exact_mod_cast h2)
    · have hdvd : (r.1 : ℤ) ∣ (r.2 : ℤ) * s.1 :=
        ⟨s.2 + k * s.1, by linear_combination h⟩
      have hpr : Prime (r.1 : ℤ) := Nat.prime_iff_prime_int.1 hp
      rcases hpr.dvd_or_dvd hdvd with h1 | h1
      · have : r.1 ∣ r.2 := by exact_mod_cast h1
        exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
      · have : r.1 ∣ s.1 := by exact_mod_cast h1
        exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 this)
  have hident : (r.2 : ℝ) / r.1 - (s.2 : ℝ) / s.1 - k =
      (((r.2 : ℤ) * s.1 - s.2 * r.1 - k * r.1 * s.1 : ℤ) : ℝ) / (r.1 * s.1) := by
    push_cast
    field_simp
  have h1 : (1 : ℝ) ≤ |(((r.2 : ℤ) * s.1 - s.2 * r.1 - k * r.1 * s.1 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hint
  have hQ : (r.1 : ℝ) * s.1 ≤ (Q : ℝ) ^ 2 := by
    have : (r.1 : ℝ) ≤ Q := by exact_mod_cast (by omega : r.1 ≤ Q)
    have : (s.1 : ℝ) ≤ Q := by exact_mod_cast (by omega : s.1 ≤ Q)
    nlinarith
  rw [hident, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r.1 * s.1)]
  calc 1 / (Q : ℝ) ^ 2 ≤ 1 / (r.1 * s.1) := one_div_le_one_div_of_le (by positivity) hQ
    _ ≤ _ := div_le_div_of_nonneg_right h1 (by positivity)

-- The additive exponential sum `∑_{m < M} a_m e(m t)`.
private noncomputable def expSum (M : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.range M, a m * Complex.exp (((2 * Real.pi * (m * t) : ℝ) : ℂ) * Complex.I)

-- For an odd prime `p`: `‖∑ a_m (m / p)‖² ≤ ∑_{1 ≤ b < p} ‖S(b / p)‖²`.
private lemma norm_sq_char_sum_le (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (M : ℕ) (a : ℕ → ℂ) :
    ‖∑ m ∈ Finset.range M, a m * (jacobiSym m p : ℂ)‖ ^ 2 ≤
      ∑ b ∈ Finset.Ico 1 p, ‖expSum M a ((b : ℝ) / p)‖ ^ 2 := by
  have := Fact.mk hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hψ : ∀ b m : ℕ, ZMod.stdAddChar ((b : ZMod p) * (m : ZMod p)) =
      Complex.exp (((2 * Real.pi * (m * ((b : ℝ) / p)) : ℝ) : ℂ) * Complex.I) := by
    intro b m
    rw [← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    congr 1
    push_cast
    ring
  have hexp : gaussSum (qchar p) ZMod.stdAddChar *
      ∑ m ∈ Finset.range M, a m * (jacobiSym m p : ℂ) =
      ∑ b ∈ Finset.Ico 1 p, qchar p b * expSum M a ((b : ℝ) / p) := by
    have h1 : gaussSum (qchar p) ZMod.stdAddChar *
        ∑ m ∈ Finset.range M, a m * (jacobiSym m p : ℂ) =
        ∑ c : ZMod p, qchar p c *
          ∑ m ∈ Finset.range M, a m * ZMod.stdAddChar (c * (m : ZMod p)) := by
      calc gaussSum (qchar p) ZMod.stdAddChar * ∑ m ∈ Finset.range M, a m * (jacobiSym m p : ℂ)
          = ∑ m ∈ Finset.range M, a m * (qchar p m * gaussSum (qchar p) ZMod.stdAddChar) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [qchar_natCast]
            ring
        _ = ∑ m ∈ Finset.range M, a m *
              ∑ c : ZMod p, qchar p c * ZMod.stdAddChar (c * (m : ZMod p)) := by
            simp_rw [qchar_mul_gaussSum p hp2]
        _ = _ := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ => by ring
    rw [h1, sum_zmod_eq_sum_range p, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp only [Nat.cast_zero, MulChar.map_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [expSum, hψ]
  have hnorm : ‖gaussSum (qchar p) ZMod.stdAddChar‖ *
      ‖∑ m ∈ Finset.range M, a m * (jacobiSym m p : ℂ)‖ ≤
      ∑ b ∈ Finset.Ico 1 p, ‖expSum M a ((b : ℝ) / p)‖ := by
    rw [← norm_mul, hexp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_mul]
    have hχ : ‖qchar p b‖ ≤ 1 := by
      rw [qchar_natCast]
      rcases jacobiSym.trichotomy (b : ℤ) p with h | h | h <;> simp [h]
    calc ‖qchar p b‖ * ‖expSum M a ((b : ℝ) / p)‖ ≤ 1 * ‖expSum M a ((b : ℝ) / p)‖ := by
          gcongr
      _ = _ := one_mul _
  rw [norm_gaussSum_qchar p hp2] at hnorm
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ico 1 p)
    (f := fun b : ℕ => ‖expSum M a ((b : ℝ) / p)‖)
  rw [Nat.card_Ico] at hcs
  have h2 : (p : ℝ) * ‖∑ m ∈ Finset.range M, a m * (jacobiSym m p : ℂ)‖ ^ 2 ≤
      (p : ℝ) * ∑ b ∈ Finset.Ico 1 p, ‖expSum M a ((b : ℝ) / p)‖ ^ 2 := by
    have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
    calc (p : ℝ) * ‖∑ m ∈ Finset.range M, a m * (jacobiSym m p : ℂ)‖ ^ 2
        = (Real.sqrt p * ‖∑ m ∈ Finset.range M, a m * (jacobiSym m p : ℂ)‖) ^ 2 := by
          rw [mul_pow, hsq]
      _ ≤ (∑ b ∈ Finset.Ico 1 p, ‖expSum M a ((b : ℝ) / p)‖) ^ 2 := by
          gcongr
      _ ≤ ((p - 1 : ℕ) : ℝ) * ∑ b ∈ Finset.Ico 1 p, ‖expSum M a ((b : ℝ) / p)‖ ^ 2 := hcs
      _ ≤ (p : ℝ) * ∑ b ∈ Finset.Ico 1 p, ‖expSum M a ((b : ℝ) / p)‖ ^ 2 := by
          gcongr
          exact_mod_cast Nat.sub_le p 1
  exact le_of_mul_le_mul_left h2 hp0

-- The large sieve for the quadratic characters modulo the odd primes `p ≤ Q`.
private lemma quadratic_large_sieve (Q M : ℕ) (hQ : 1 ≤ Q) (a : ℕ → ℂ) :
    ∑ p ∈ (Finset.range (Q + 1)).filter (fun p => p.Prime ∧ p ≠ 2),
      ‖∑ m ∈ Finset.range M, a m * (jacobiSym m p : ℂ)‖ ^ 2 ≤
    (M + 3 / 2 * (Q : ℝ) ^ 2) * ∑ m ∈ Finset.range M, ‖a m‖ ^ 2 := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hLS := MathlibExt.NumberTheory.PrimeCounting.weightedLargeSieve (ι := fareyPts Q) M
    (fun r => (r.1.2 : ℝ) / r.1.1) (fun _ => 1 / (Q : ℝ) ^ 2) a (fun _ => by positivity)
    (fun r s hrs => fareyPts_sep r.2 s.2 (fun h => hrs (Subtype.ext h)))
  have hconst : ((M : ℝ) + 3 / (2 * (1 / (Q : ℝ) ^ 2))) = M + 3 / 2 * (Q : ℝ) ^ 2 := by
    field_simp
  simp only [hconst] at hLS
  rw [← Finset.mul_sum] at hLS
  have hpos : (0 : ℝ) < M + 3 / 2 * (Q : ℝ) ^ 2 := by positivity
  rw [inv_mul_le_iff₀ hpos] at hLS
  have hfarey : ∑ r ∈ fareyPts Q, ‖expSum M a ((r.2 : ℝ) / r.1)‖ ^ 2 ≤
      (M + 3 / 2 * (Q : ℝ) ^ 2) * ∑ m ∈ Finset.range M, ‖a m‖ ^ 2 := by
    rw [← Finset.sum_coe_sort (fareyPts Q)]
    exact hLS
  refine le_trans ?_ hfarey
  calc _ ≤ ∑ p ∈ (Finset.range (Q + 1)).filter (fun p => p.Prime ∧ p ≠ 2),
        ∑ b ∈ Finset.Ico 1 p, ‖expSum M a ((b : ℝ) / p)‖ ^ 2 :=
        Finset.sum_le_sum fun p hp => by
          simp only [Finset.mem_filter] at hp
          exact norm_sq_char_sum_le p hp.2.1 hp.2.2 M a
    _ = ∑ r ∈ fareyPts Q, ‖expSum M a ((r.2 : ℝ) / r.1)‖ ^ 2 := by
        symm
        rw [fareyPts, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext b
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hp ⊢
        omega

private lemma card_divisors_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, f i).divisors.card ≤ ∏ i ∈ s, (f i).divisors.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (MetaMathlibExt.DirichletPolynomial.card_divisors_mul_le _ _).trans
      (Nat.mul_le_mul_left _ ih)

-- The number of ways to write `m` as a product of `k` numbers in `[1, N]`.
private def repCount (k N m : ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 N)).filter (fun x => ∏ i, x i = m)).card

private lemma sum_repCount_mul_jacobiSym (k N p : ℕ) :
    ∑ m ∈ Finset.range (N ^ k + 1), (repCount k N m : ℂ) * (jacobiSym m p : ℂ) =
      ((psum p N : ℝ) : ℂ) ^ k := by
  have hR : ((psum p N : ℝ) : ℂ) ^ k = ∑ x ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 N),
      (jacobiSym (∏ i, x i : ℕ) p : ℂ) := by
    have h1 : ((psum p N : ℝ) : ℂ) = ∑ n ∈ Finset.Icc 1 N, (jacobiSym n p : ℂ) := by
      simp [psum]
    rw [h1, show (∑ n ∈ Finset.Icc 1 N, (jacobiSym n p : ℂ)) ^ k =
      ∏ _i : Fin k, ∑ n ∈ Finset.Icc 1 N, (jacobiSym n p : ℂ) by simp,
      Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← prod_jacobiSym_eq x p]
    push_cast
    rfl
  rw [hR, ← Finset.sum_fiberwise_of_maps_to (g := fun x => ∏ i, x i)
    (t := Finset.range (N ^ k + 1))
    (fun x hx => Finset.mem_range.2 (Nat.lt_succ_of_le (prod_le_pow_of_mem hx).2))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
    nsmul_eq_mul, repCount]

private lemma sum_repCount_sq_le (k N : ℕ) :
    ∑ m ∈ Finset.range (N ^ k + 1), ((repCount k N m : ℕ) : ℝ) ^ 2 ≤
      ((N : ℝ) * (1 + Real.log N) ^ (2 ^ k)) ^ k := by
  set X := Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 N)
  -- `r(m) ≤ d(m)^k` for `m = ∏ x_i`
  have hr : ∀ x ∈ X, repCount k N (∏ i, x i) ≤ (∏ i, x i).divisors.card ^ k := by
    intro x hx
    have hm0 : ∏ i, x i ≠ 0 := by have := (prod_le_pow_of_mem hx).1; omega
    calc repCount k N (∏ i, x i)
        ≤ (Fintype.piFinset (fun _ : Fin k => (∏ i, x i).divisors)).card := by
          refine Finset.card_le_card fun y hy => ?_
          simp only [Finset.mem_filter] at hy
          simp only [Fintype.mem_piFinset, Nat.mem_divisors]
          intro j
          refine ⟨?_, hm0⟩
          rw [← hy.2]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
      _ = (∏ i, x i).divisors.card ^ k := by simp
  have hsq : ∑ m ∈ Finset.range (N ^ k + 1), ((repCount k N m : ℕ) : ℝ) ^ 2 =
      ∑ x ∈ X, ((repCount k N (∏ i, x i) : ℕ) : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := X) (g := fun x => ∏ i, x i)
      (t := Finset.range (N ^ k + 1))
      (fun x hx => Finset.mem_range.2 (Nat.lt_succ_of_le (prod_le_pow_of_mem hx).2))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
      nsmul_eq_mul, sq]
    rfl
  rw [hsq]
  calc ∑ x ∈ X, ((repCount k N (∏ i, x i) : ℕ) : ℝ)
      ≤ ∑ x ∈ X, ∏ i, ((x i).divisors.card : ℝ) ^ k := by
        refine Finset.sum_le_sum fun x hx => ?_
        have h1 := hr x hx
        have h2 := card_divisors_prod_le Finset.univ x
        have h3 : repCount k N (∏ i, x i) ≤ (∏ i, (x i).divisors.card) ^ k :=
          h1.trans (Nat.pow_le_pow_left h2 k)
        calc ((repCount k N (∏ i, x i) : ℕ) : ℝ)
            ≤ ((∏ i, (x i).divisors.card : ℕ) : ℝ) ^ k := by exact_mod_cast h3
          _ = ∏ i, ((x i).divisors.card : ℝ) ^ k := by
              push_cast
              rw [Finset.prod_pow]
    _ = (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ k) ^ k := by
        rw [show (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ k) ^ k =
          ∏ _i : Fin k, ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ k by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
          Finset.prod_univ_sum]
    _ ≤ ((N : ℝ) * (1 + Real.log N) ^ (2 ^ k)) ^ k := by
        refine pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => by positivity) ?_ k
        calc ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ k
            ≤ ∑ n ∈ Finset.Icc 1 N, (N : ℝ) * ((n.divisors.card : ℝ) ^ k / n) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn1 := Finset.mem_Icc.1 hn
              have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1.1
              have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn1.2
              rw [mul_div_assoc', le_div_iff₀ hnpos]
              have : (0 : ℝ) ≤ (n.divisors.card : ℝ) ^ k := by positivity
              nlinarith
          _ = (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ k / n := by
              rw [Finset.mul_sum]
          _ ≤ (N : ℝ) * (1 + Real.log N) ^ (2 ^ k) :=
              mul_le_mul_of_nonneg_left
                (MetaMathlibExt.DirichletPolynomial.sum_divisor_pow_div_le k N) (Nat.cast_nonneg _)

-- Linnik's power trick: few odd primes `p ≤ Q` have `ε N ≤ ∑_{n ≤ N} (n / p)`.
private lemma linnik_count (k N Q : ℕ) (hN : 1 ≤ N) (hQ : 1 ≤ Q) {ε : ℝ} (hε : 0 < ε) :
    ((((Finset.range (Q + 1)).filter (fun p => p.Prime ∧ p ≠ 2)).filter
        (fun p => ε * N ≤ psum p N)).card : ℝ) * (ε * N) ^ (2 * k) ≤
      ((N : ℝ) ^ k + 1 + 3 / 2 * (Q : ℝ) ^ 2) *
        ((N : ℝ) * (1 + Real.log N) ^ (2 ^ k)) ^ k := by
  have hεN : 0 < ε * N := mul_pos hε (by exact_mod_cast hN)
  have hLS := quadratic_large_sieve Q (N ^ k + 1) hQ (fun m => (repCount k N m : ℂ))
  simp only [sum_repCount_mul_jacobiSym] at hLS
  have h1 : ((((Finset.range (Q + 1)).filter (fun p => p.Prime ∧ p ≠ 2)).filter
        (fun p => ε * N ≤ psum p N)).card : ℝ) * (ε * N) ^ (2 * k) ≤
      ∑ p ∈ (Finset.range (Q + 1)).filter (fun p => p.Prime ∧ p ≠ 2),
        ‖((psum p N : ℝ) : ℂ) ^ k‖ ^ 2 := by
    calc _ = (((Finset.range (Q + 1)).filter (fun p => p.Prime ∧ p ≠ 2)).filter
          (fun p => ε * N ≤ psum p N)).card • (ε * N) ^ (2 * k) := by rw [nsmul_eq_mul]
      _ ≤ ∑ p ∈ ((Finset.range (Q + 1)).filter (fun p => p.Prime ∧ p ≠ 2)).filter
          (fun p => ε * N ≤ psum p N), ‖((psum p N : ℝ) : ℂ) ^ k‖ ^ 2 := by
          refine Finset.card_nsmul_le_sum _ _ _ fun p hp => ?_
          have hps := (Finset.mem_filter.1 hp).2
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul,
            abs_of_pos (hεN.trans_le hps), mul_comm k 2]
          exact pow_le_pow_left₀ hεN.le hps _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
  have h2 : ∑ m ∈ Finset.range (N ^ k + 1), ‖((repCount k N m : ℕ) : ℂ)‖ ^ 2 ≤
      ((N : ℝ) * (1 + Real.log N) ^ (2 ^ k)) ^ k := by
    simp only [Complex.norm_natCast]
    exact sum_repCount_sq_le k N
  have hc : ((N ^ k + 1 : ℕ) : ℝ) = (N : ℝ) ^ k + 1 := by push_cast; ring
  rw [hc] at hLS
  calc _ ≤ _ := h1
    _ ≤ _ := hLS
    _ ≤ _ := by gcongr

-- From Pólya–Vinogradov: `f(p) ≤ √p (1 + log p) / ε + 1`.
private lemma threshold_le_pv {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (characterSumThreshold ε p : ℝ) ≤ Real.sqrt p * (1 + Real.log p) / ε + 1 := by
  set c := Real.sqrt p * (1 + Real.log p) / ε with hc
  have hmem : ⌊c⌋₊ + 1 ∈ {m : ℕ | 1 ≤ m ∧ ∀ N : ℕ, m ≤ N → psum p N < ε * N} := by
    refine ⟨by omega, fun N hN => ?_⟩
    have h1 : c < N := by
      have := Nat.lt_floor_add_one c
      have : ((⌊c⌋₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
      push_cast at this
      linarith
    have h2 : Real.sqrt p * (1 + Real.log p) < ε * N := by
      rw [hc, div_lt_iff₀ hε] at h1
      linarith
    exact (le_abs_self _).trans_lt ((abs_psum_le p hp hp2 N).trans_lt h2)
  have h := Nat.sInf_le hmem
  change characterSumThreshold ε p ≤ ⌊c⌋₊ + 1 at h
  have hc0 : 0 ≤ c := by positivity
  calc (characterSumThreshold ε p : ℝ) ≤ ((⌊c⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ c + 1 := by push_cast; linarith [Nat.floor_le hc0]

private lemma abs_psum_add_sub_le (p N d : ℕ) : |psum p (N + d) - psum p N| ≤ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : psum p (N + (d + 1)) = psum p (N + d) + (jacobiSym (N + d + 1 : ℕ) p : ℝ) := by
      simp only [psum]
      rw [← add_assoc, Finset.sum_Icc_succ_top (by omega)]
      push_cast
      ring
    have hj : |(jacobiSym (N + d + 1 : ℕ) p : ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy ((N + d + 1 : ℕ) : ℤ) p with h | h | h <;> rw [h] <;> simp
    rw [h]
    calc |psum p (N + d) + (jacobiSym (N + d + 1 : ℕ) p : ℝ) - psum p N|
        ≤ |psum p (N + d) - psum p N| + |(jacobiSym (N + d + 1 : ℕ) p : ℝ)| := by
          rw [add_sub_right_comm]
          exact abs_add_le _ _
      _ ≤ d + 1 := by linarith
      _ = ((d + 1 : ℕ) : ℝ) := by push_cast; ring

-- A large threshold forces a long window of biased sums: with `ε' = min ε 1` and
-- `N₀ = f(p) - 1`, `f(p) ≤ (4 / ε') #{N₀ / 2 ≤ N ≤ N₀ : ε' N / 2 ≤ psum p N}`.
private lemma threshold_le_window_card {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h2 : 2 ≤ characterSumThreshold ε p) :
    (characterSumThreshold ε p : ℝ) ≤ 4 / min ε 1 *
      ((Finset.Icc ((characterSumThreshold ε p - 1) / 2) (characterSumThreshold ε p - 1)).filter
        (fun N => min ε 1 / 2 * N ≤ psum p N)).card := by
  set N₀ := characterSumThreshold ε p - 1 with hN₀
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have hN₀1 : 1 ≤ N₀ := by omega
  have hwit := threshold_witness hε hp hp2 h2
  rw [← hN₀] at hwit
  have hwit' : e * N₀ ≤ psum p N₀ :=
    le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) hwit
  set L := ⌊e * N₀ / 2⌋₊ with hL
  have hL0 : 0 ≤ e * N₀ / 2 := by positivity
  have hLle : (L : ℝ) ≤ e * N₀ / 2 := Nat.floor_le hL0
  have hLlt : e * N₀ / 2 < L + 1 := Nat.lt_floor_add_one _
  have hLN : L ≤ N₀ - N₀ / 2 := by
    have : (L : ℝ) ≤ N₀ / 2 := hLle.trans (by
      have : e * N₀ ≤ N₀ := by nlinarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
      linarith)
    have h' : (2 * L : ℕ) ≤ N₀ := by
      have : ((2 * L : ℕ) : ℝ) ≤ N₀ := by push_cast; linarith
      exact_mod_cast this
    omega
  have hsub : Finset.Icc (N₀ - L) N₀ ⊆ (Finset.Icc (N₀ / 2) N₀).filter
      (fun N => e / 2 * N ≤ psum p N) := by
    intro N hN
    rw [Finset.mem_Icc] at hN
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, hN.2⟩, ?_⟩
    obtain ⟨d, hd⟩ : ∃ d, N₀ = N + d := ⟨N₀ - N, by omega⟩
    have habs := abs_psum_add_sub_le p N d
    rw [← hd] at habs
    have hdL : (d : ℝ) ≤ L := by exact_mod_cast (by omega : d ≤ L)
    have hNN₀ : (N : ℝ) ≤ N₀ := by exact_mod_cast hN.2
    have := (abs_le.1 habs).2
    have := mul_le_mul_of_nonneg_left hNN₀ he0.le
    linarith
  have hcard : ((L + 1 : ℕ) : ℝ) ≤ (((Finset.Icc (N₀ / 2) N₀).filter
      (fun N => e / 2 * N ≤ psum p N)).card : ℝ) := by
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc, show N₀ + 1 - (N₀ - L) = L + 1 by omega] at this
    exact_mod_cast this
  have hf : (characterSumThreshold ε p : ℝ) = N₀ + 1 := by
    rw [hN₀]
    have : characterSumThreshold ε p - 1 + 1 = characterSumThreshold ε p := by omega
    exact_mod_cast this.symm
  rw [hf]
  push_cast at hcard
  have hN₀R : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀1
  rw [div_mul_eq_mul_div, le_div_iff₀ he0]
  nlinarith

-- For `x ^ (1 / 16) / 4 ≤ N ≤ x³`, few odd primes `p ≤ x` have `e N / 2 ≤ psum p N`.
private lemma count_high {e : ℝ} (he : 0 < e) {x N : ℕ} (hx : 3 ≤ x)
    (hN1 : (x : ℝ) ^ (1 / 16 : ℝ) / 4 ≤ N) (hNx : (N : ℝ) ≤ (x : ℝ) ^ 3) :
    ((((Finset.range (x + 1)).filter (fun p => p.Prime ∧ p ≠ 2)).filter
        (fun p => e / 2 * N ≤ psum p N)).card : ℝ) ≤
      (2 + 3 / 2 * 4 ^ 32) / (e / 2) ^ 64 * (4 * Real.log x) ^ (2 ^ 37) := by
  have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hx3
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN1
  have hN1' : 1 ≤ N := by
    have : 0 < N := by exact_mod_cast hNpos
    omega
  have hN32 : (x : ℝ) ^ 2 ≤ 4 ^ 32 * (N : ℝ) ^ 32 := by
    have h16 : ((x : ℝ) ^ (1 / 16 : ℝ)) ^ 32 = (x : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    calc (x : ℝ) ^ 2 = 4 ^ 32 * ((x : ℝ) ^ (1 / 16 : ℝ) / 4) ^ 32 := by
          rw [div_pow, h16]
          ring
      _ ≤ 4 ^ 32 * (N : ℝ) ^ 32 := by gcongr
  have hlogN : 1 + Real.log N ≤ 4 * Real.log x := by
    have : Real.log N ≤ 3 * Real.log x := by
      calc Real.log N ≤ Real.log ((x : ℝ) ^ 3) := Real.log_le_log hNpos hNx
        _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
    linarith
  have hlogN0 : 0 ≤ 1 + Real.log N := by have := Real.log_natCast_nonneg N; linarith
  have hA : (N : ℝ) ^ 32 + 1 + 3 / 2 * (x : ℝ) ^ 2 ≤ (2 + 3 / 2 * 4 ^ 32) * (N : ℝ) ^ 32 := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ 32 := one_le_pow₀ (by exact_mod_cast hN1')
    nlinarith only [hN32, this]
  have hB : ((N : ℝ) * (1 + Real.log N) ^ (2 ^ 32)) ^ 32 =
      (N : ℝ) ^ 32 * (1 + Real.log N) ^ (2 ^ 37) := by
    rw [mul_pow, ← pow_mul, show 2 ^ 32 * 32 = 2 ^ 37 by norm_num]
  have hL := linnik_count 32 N x hN1' (by omega) (ε := e / 2) (by positivity)
  rw [hB] at hL
  have hpow : (1 + Real.log N) ^ (2 ^ 37) ≤ (4 * Real.log x) ^ (2 ^ 37) :=
    pow_le_pow_left₀ hlogN0 hlogN _
  have hT0 : 0 ≤ (1 + Real.log N) ^ (2 ^ 37) := pow_nonneg hlogN0 _
  generalize (1 + Real.log N) ^ (2 ^ 37) = T at hL hpow hT0
  generalize (4 * Real.log x) ^ (2 ^ 37) = T' at hpow ⊢
  set c := ((((Finset.range (x + 1)).filter (fun p => p.Prime ∧ p ≠ 2)).filter
        (fun p => e / 2 * N ≤ psum p N)).card : ℝ) with hc
  have hN64 : (0 : ℝ) < (N : ℝ) ^ 64 := by positivity
  have he64 : (0 : ℝ) < (e / 2) ^ 64 := by positivity
  have key : (c * (e / 2) ^ 64) * (N : ℝ) ^ 64 ≤
      ((2 + 3 / 2 * 4 ^ 32) * T) * (N : ℝ) ^ 64 := by
    calc (c * (e / 2) ^ 64) * (N : ℝ) ^ 64 = c * (e / 2 * N) ^ (2 * 32) := by ring
      _ ≤ ((N : ℝ) ^ 32 + 1 + 3 / 2 * (x : ℝ) ^ 2) * ((N : ℝ) ^ 32 * T) := hL
      _ ≤ ((2 + 3 / 2 * 4 ^ 32) * (N : ℝ) ^ 32) * ((N : ℝ) ^ 32 * T) :=
          mul_le_mul_of_nonneg_right hA (by positivity)
      _ = ((2 + 3 / 2 * 4 ^ 32) * T) * (N : ℝ) ^ 64 := by ring
  have key2 := le_of_mul_le_mul_right key hN64
  have key3 : (2 + 3 / 2 * 4 ^ 32) * T ≤ (2 + 3 / 2 * 4 ^ 32 : ℝ) * T' :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ he64]
  linarith only [key2, key3]

-- The thresholds beyond `x ^ (1 / 16)` sum to `O(√x (log x) ^ (2 ^ 37 + 1))`.
private lemma high_sum_le {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop,
    ∑ p ∈ (oddPrimesBelow x).filter
        (fun p => (x : ℝ) ^ (1 / 16 : ℝ) < characterSumThreshold ε p),
      (characterSumThreshold ε p : ℝ) ≤ K * Real.sqrt x * Real.log x ^ (2 ^ 37 + 1) := by
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  set K₁ : ℝ := (2 + 3 / 2 * 4 ^ 32) / (e / 2) ^ 64 with hK₁def
  have hK₁ : 0 < K₁ := by positivity
  obtain ⟨C4, hC4, hC4eq⟩ : ∃ C4 : ℝ, 0 < C4 ∧
      ∀ y : ℝ, (4 * y) ^ (2 ^ 37) = C4 * y ^ (2 ^ 37) :=
    ⟨4 ^ (2 ^ 37), by positivity, fun y => mul_pow 4 y _⟩
  refine ⟨4 / e * (2 / ε + 2) * (K₁ * C4), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 4294967296, eventually_ge_atTop (⌈2 / ε⌉₊ + 2)]
    with x hx hxε
  have hxR : (4294967296 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 4294967296)).trans hxR
  have hinvε : 1 / ε ≤ (x : ℝ) / 2 := by
    have h1 : ((⌈2 / ε⌉₊ + 2 : ℕ) : ℝ) ≤ x := by exact_mod_cast hxε
    have h2 := Nat.le_ceil (2 / ε)
    push_cast at h1
    have h3 : 2 / ε = 2 * (1 / ε) := by ring
    linarith
  set X₀ := (x : ℝ) ^ (1 / 16 : ℝ) with hX₀
  have hX₀4 : 4 ≤ X₀ := by
    have h : (4294967296 : ℝ) ^ (1 / 16 : ℝ) = 4 := by
      rw [show (4294967296 : ℝ) = 4 ^ (16 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h]
    exact Real.rpow_le_rpow (by norm_num) hxR (by norm_num)
  set Yr := Real.sqrt x * (1 + Real.log x) / ε + 1 with hYr
  set A := ⌊X₀⌋₊ / 2 with hA
  set B := ⌊Yr⌋₊ with hB
  have hAX : X₀ / 4 ≤ (A : ℝ) := by
    have h1 : X₀ < ⌊X₀⌋₊ + 1 := Nat.lt_floor_add_one X₀
    have h2 : ⌊X₀⌋₊ ≤ 2 * A + 1 := by omega
    have h3 : (⌊X₀⌋₊ : ℝ) ≤ 2 * A + 1 := by exact_mod_cast h2
    linarith
  have hs1 : 1 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    linarith
  have hsqrt : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hlogx : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have hY0 : 0 ≤ Yr := by positivity
  have hYx : Yr ≤ (x : ℝ) ^ 3 := by
    have h1 : Real.sqrt x * (1 + Real.log x) ≤ x * x :=
      mul_le_mul hsqrt (by linarith) (by linarith) hx0.le
    have h2 : Real.sqrt x * (1 + Real.log x) / ε ≤ x * x * (x / 2) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul h1 hinvε (by positivity) (by positivity)
    have h3 : (2 : ℝ) ≤ x * x * (x / 2) := by nlinarith
    calc Yr = Real.sqrt x * (1 + Real.log x) / ε + 1 := rfl
      _ ≤ x * x * (x / 2) + x * x * (x / 2) := by linarith
      _ = (x : ℝ) ^ 3 := by ring
  set S := (oddPrimesBelow x).filter (fun p => X₀ < characterSumThreshold ε p) with hS
  set Px := (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p ≠ 2) with hPx
  have hSP : S ⊆ Px := by
    intro p hp
    simp only [hS, hPx, Finset.mem_filter, oddPrimesBelow, Nat.mem_primesBelow,
      Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.1.1.2, hp.1.2⟩
  have hclaim1 : ∀ p ∈ S, (characterSumThreshold ε p : ℝ) ≤ 4 / e *
      (((Finset.Icc A B).filter (fun N => e / 2 * N ≤ psum p N)).card : ℝ) := by
    intro p hp
    simp only [hS, Finset.mem_filter, oddPrimesBelow, Nat.mem_primesBelow] at hp
    obtain ⟨⟨⟨hpx, hpp⟩, hp2⟩, hpX⟩ := hp
    have hf2 : 2 ≤ characterSumThreshold ε p := by
      have : (2 : ℝ) < characterSumThreshold ε p := by linarith
      exact_mod_cast this.le
    have hfl : ⌊X₀⌋₊ < characterSumThreshold ε p := (Nat.floor_lt (by positivity)).2 hpX
    have hfY : (characterSumThreshold ε p : ℝ) ≤ Yr := by
      have h := threshold_le_pv hε hpp hp2
      have hpx' : (p : ℝ) ≤ x := by exact_mod_cast hpx.le
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
      have hlp : 0 ≤ Real.log p := Real.log_nonneg hp1
      have hlpx : Real.log p ≤ Real.log x := Real.log_le_log (by linarith) hpx'
      have hmono : Real.sqrt p * (1 + Real.log p) ≤ Real.sqrt x * (1 + Real.log x) :=
        mul_le_mul (Real.sqrt_le_sqrt hpx') (by linarith) (by linarith) (Real.sqrt_nonneg _)
      calc (characterSumThreshold ε p : ℝ) ≤ Real.sqrt p * (1 + Real.log p) / ε + 1 := h
        _ ≤ Yr := by
          rw [hYr]
          gcongr
    have hfB : characterSumThreshold ε p ≤ B := Nat.le_floor hfY
    refine (threshold_le_window_card hε hpp hp2 hf2).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : (Finset.Icc ((characterSumThreshold ε p - 1) / 2)
        (characterSumThreshold ε p - 1)).filter (fun N => min ε 1 / 2 * N ≤ psum p N) ⊆
        (Finset.Icc A B).filter (fun N => e / 2 * N ≤ psum p N) := by
      intro N hN
      simp only [Finset.mem_filter, Finset.mem_Icc] at hN ⊢
      refine ⟨⟨?_, ?_⟩, hN.2⟩
      · rw [hA]
        omega
      · omega
    exact_mod_cast Finset.card_le_card hsub
  have hdc : ∑ p ∈ S, (((Finset.Icc A B).filter (fun N => e / 2 * N ≤ psum p N)).card : ℝ) ≤
      ∑ N ∈ Finset.Icc A B, ((Px.filter (fun p => e / 2 * N ≤ psum p N)).card : ℝ) := by
    have h1 : ∑ p ∈ S, (((Finset.Icc A B).filter (fun N => e / 2 * N ≤ psum p N)).card : ℝ) =
        ∑ N ∈ Finset.Icc A B, ((S.filter (fun p => e / 2 * N ≤ psum p N)).card : ℝ) := by
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    rw [h1]
    refine Finset.sum_le_sum fun N _ => ?_
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hSP)
  have hL0 : 0 ≤ Real.log x ^ (2 ^ 37) := pow_nonneg (by linarith) _
  have hcount : ∀ N ∈ Finset.Icc A B, ((Px.filter (fun p => e / 2 * N ≤ psum p N)).card : ℝ) ≤
      K₁ * (C4 * Real.log x ^ (2 ^ 37)) := by
    intro N hN
    rw [Finset.mem_Icc] at hN
    have hN1 : X₀ / 4 ≤ N := hAX.trans (by exact_mod_cast hN.1)
    have hNx : (N : ℝ) ≤ (x : ℝ) ^ 3 := by
      have : (N : ℝ) ≤ Yr := (Nat.cast_le.2 hN.2).trans (Nat.floor_le hY0)
      linarith
    have h := count_high he0 (x := x) (N := N) (by omega) hN1 hNx
    rw [hC4eq] at h
    exact h
  have hcardIcc : ((Finset.Icc A B).card : ℝ) ≤ (2 / ε + 2) * (Real.sqrt x * Real.log x) := by
    have h1 : ((Finset.Icc A B).card : ℝ) ≤ B + 1 := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : B + 1 - A ≤ B + 1)
    have h2 : (B : ℝ) ≤ Yr := Nat.floor_le hY0
    have h3 : 1 ≤ Real.sqrt x * Real.log x := by nlinarith only [hs1, hlog1]
    have h4 : Real.sqrt x * (1 + Real.log x) ≤ 2 * (Real.sqrt x * Real.log x) := by
      nlinarith only [hs1, hlog1]
    have h5 : Real.sqrt x * (1 + Real.log x) / ε ≤ 2 * (Real.sqrt x * Real.log x) / ε :=
      div_le_div_of_nonneg_right h4 hε.le
    calc ((Finset.Icc A B).card : ℝ) ≤ Yr + 1 := by linarith
      _ = Real.sqrt x * (1 + Real.log x) / ε + 2 := by rw [hYr]; ring
      _ ≤ 2 * (Real.sqrt x * Real.log x) / ε + 2 * (Real.sqrt x * Real.log x) := by linarith
      _ = (2 / ε + 2) * (Real.sqrt x * Real.log x) := by ring
  rw [pow_succ]
  generalize Real.log x ^ (2 ^ 37) = L at hL0 hcount ⊢
  have hK1C4L : 0 ≤ K₁ * (C4 * L) := by positivity
  calc ∑ p ∈ S, (characterSumThreshold ε p : ℝ)
      ≤ ∑ p ∈ S, 4 / e *
          (((Finset.Icc A B).filter (fun N => e / 2 * N ≤ psum p N)).card : ℝ) :=
        Finset.sum_le_sum hclaim1
    _ = 4 / e * ∑ p ∈ S,
          (((Finset.Icc A B).filter (fun N => e / 2 * N ≤ psum p N)).card : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ 4 / e * ∑ N ∈ Finset.Icc A B, ((Px.filter (fun p => e / 2 * N ≤ psum p N)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hdc (by positivity)
    _ ≤ 4 / e * ∑ N ∈ Finset.Icc A B, K₁ * (C4 * L) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcount) (by positivity)
    _ = 4 / e * (((Finset.Icc A B).card : ℝ) * (K₁ * (C4 * L))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 / e * (((2 / ε + 2) * (Real.sqrt x * Real.log x)) * (K₁ * (C4 * L))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardIcc hK1C4L) (by positivity)
    _ = 4 / e * (2 / ε + 2) * (K₁ * C4) * Real.sqrt x * (L * Real.log x) := by ring

-- Thresholds beyond `x ^ (1 / 16)` carry a vanishing share.
private lemma high_range_bound {ε : ℝ} (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop,
      ∑ p ∈ (oddPrimesBelow x).filter
          (fun p => pivot x < characterSumThreshold ε p),
        (characterSumThreshold ε p : ℝ) ≤ η * (oddPrimesBelow x).card := by
  obtain ⟨K, hK, hsum⟩ := high_sum_le hε
  filter_upwards [hsum, sqrt_mul_log_pow_le hK (2 ^ 37 + 1) hη] with x h1 h2
  simpa only [pivot, Nat.floor_lt (show 0 ≤ (x : ℝ) ^ (1 / 16 : ℝ) by positivity)] using
    h1.trans h2

-- The large thresholds carry a uniformly small share of the sum.
private lemma tail_bound {ε : ℝ} (hε : 0 < ε) {η : ℝ} (hη : 0 < η) : ∃ L : ℕ,
    ∀ᶠ x : ℕ in atTop,
      ∑ p ∈ (oddPrimesBelow x).filter (fun p => L + 1 < characterSumThreshold ε p),
        (characterSumThreshold ε p : ℝ) ≤ η * (oddPrimesBelow x).card := by
  obtain ⟨L, hL⟩ := small_range_bound hε (half_pos hη)
  refine ⟨L, ?_⟩
  filter_upwards [hL, high_range_bound hε (half_pos hη)] with x h1 h2
  refine le_trans ?_ (le_of_le_of_eq (add_le_add h1 h2) (by ring))
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have h0 : (0 : ℝ) ≤ characterSumThreshold ε p := Nat.cast_nonneg _
  split_ifs <;> first | omega | linarith

-- The mean value of the threshold over the odd primes.
private lemma average_tendsto {ε : ℝ} (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun x : ℕ => (∑ p ∈ oddPrimesBelow x, (characterSumThreshold ε p : ℝ)) /
      (oddPrimesBelow x).card) atTop (𝓝 c) := by
  choose μ hμ using fun L => window_average_tendsto ε L
  have hcard : ∀ᶠ x : ℕ in atTop, (0 : ℝ) < (oddPrimesBelow x).card := by
    filter_upwards [eventually_ge_atTop 4] with x hx
    exact lt_of_le_of_ne (Nat.cast_nonneg _) (card_oddPrimesBelow_ne_zero hx).symm
  have hlow : ∀ L x, (∑ p ∈ oddPrimesBelow x, (windowThreshold ε L p : ℝ)) /
      (oddPrimesBelow x).card ≤
      (∑ p ∈ oddPrimesBelow x, (characterSumThreshold ε p : ℝ)) / (oddPrimesBelow x).card := by
    intro L x
    gcongr with p hp
    simp only [oddPrimesBelow, Finset.mem_filter, Nat.mem_primesBelow] at hp
    exact_mod_cast window_le_threshold hε L hp.1.2 hp.2
  have hup : ∀ η > 0, ∃ L : ℕ, ∀ᶠ x : ℕ in atTop,
      (∑ p ∈ oddPrimesBelow x, (characterSumThreshold ε p : ℝ)) / (oddPrimesBelow x).card ≤
      (∑ p ∈ oddPrimesBelow x, (windowThreshold ε L p : ℝ)) / (oddPrimesBelow x).card + η := by
    intro η hη
    obtain ⟨L, hL⟩ := tail_bound hε hη
    refine ⟨L, ?_⟩
    filter_upwards [hL, hcard] with x hx hc
    have hsum : ∑ p ∈ oddPrimesBelow x, (characterSumThreshold ε p : ℝ) ≤
        ∑ p ∈ oddPrimesBelow x, (windowThreshold ε L p : ℝ) + η * (oddPrimesBelow x).card := by
      refine le_trans ?_ (add_le_add_right hx _)
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      simp only [oddPrimesBelow, Finset.mem_filter, Nat.mem_primesBelow] at hp
      split_ifs with h
      · have : (0 : ℝ) ≤ windowThreshold ε L p := Nat.cast_nonneg _
        linarith
      · have h' : (characterSumThreshold ε p : ℝ) ≤ windowThreshold ε L p := by
          exact_mod_cast threshold_le_window hε hp.1.2 hp.2 (by omega)
        linarith
    calc (∑ p ∈ oddPrimesBelow x, (characterSumThreshold ε p : ℝ)) / (oddPrimesBelow x).card
        ≤ (∑ p ∈ oddPrimesBelow x, (windowThreshold ε L p : ℝ) +
            η * (oddPrimesBelow x).card) / (oddPrimesBelow x).card := by gcongr
      _ = _ := by rw [add_div, mul_div_assoc, div_self hc.ne', mul_one]
  obtain ⟨L0, hL0⟩ := hup 1 one_pos
  have hbdd : ∀ L, μ L ≤ μ L0 + 1 := by
    intro L
    refine le_of_tendsto_of_tendsto (hμ L) ((hμ L0).add_const 1) ?_
    filter_upwards [hL0] with x hx
    exact (hlow L x).trans hx
  have hbddA : BddAbove (Set.range μ) := ⟨μ L0 + 1, by rintro _ ⟨L, rfl⟩; exact hbdd L⟩
  have hμc : ∀ L, μ L ≤ ⨆ L, μ L := fun L => le_ciSup hbddA L
  have hμ1 : 1 ≤ μ 0 := by
    refine ge_of_tendsto (hμ 0) ?_
    filter_upwards [hcard] with x hc
    rw [le_div_iff₀ hc, one_mul]
    calc ((oddPrimesBelow x).card : ℝ) = ∑ p ∈ oddPrimesBelow x, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun p _ => by exact_mod_cast (window_spec ε 0 p).1
  refine ⟨⨆ L, μ L, by linarith [hμc 0], ?_⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨L, hL⟩ := exists_lt_of_lt_ciSup ha
    filter_upwards [(tendsto_order.1 (hμ L)).1 a hL] with x hx
    exact hx.trans_le (hlow L x)
  · intro b hb
    obtain ⟨L, hL⟩ := hup ((b - ⨆ L, μ L) / 2) (by linarith)
    filter_upwards [hL, (tendsto_order.1 (hμ L)).2 ((⨆ L, μ L) + (b - ⨆ L, μ L) / 2)
      (by linarith [hμc L])] with x hx hx'
    linarith

/--
**Average eventual threshold of quadratic character sums.**
For every real $\varepsilon > 0$ there is $c > 0$ such that
$\sum_{p} f_\varepsilon(p) \sim c\, x/\log x$ as $x \to \infty$, the sum over the odd primes
$p < x$; here for a real $\varepsilon > 0$ and a prime $p$, $f_\varepsilon(p)$ is the least integer
$m \ge 1$ such that $\sum_{n=1}^{N} \left(\frac{n}{p}\right) < \varepsilon N$ for every $N \ge m$,
where $\left(\frac{n}{p}\right)$ is the Legendre symbol ($0$ if no such $m$ exists).

It asserts the proposition [Erdős Problem 981 (eventual threshold of quadratic character
sums)](character-sum-threshold-asymptotic.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #981, https://www.erdosproblems.com/981 (page read 11
  December 2026, in a stored copy of 29 November 2026; records: "This was proved by Elliott
  [El69].").
- P. D. T. A. Elliott, A conjecture of Erdős concerning character sums, Indag. Math. (1969),
  164–171.
-/
public theorem characterSumThresholdAsymptotic_holds : characterSumThresholdAsymptotic := by
  intro ε hε
  obtain ⟨c, hc, hlim⟩ := average_tendsto hε
  refine ⟨c, hc, ?_⟩
  have h1 : (fun x : ℕ => (∑ p ∈ oddPrimesBelow x, (characterSumThreshold ε p : ℝ)) /
      (oddPrimesBelow x).card) ~[atTop] fun _ => c :=
    (isEquivalent_const_iff_tendsto hc.ne').2 hlim
  refine ((h1.mul card_oddPrimesBelow_isEquivalent).congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 4] with x hx
    have h := card_oddPrimesBelow_ne_zero hx
    simp only [Pi.mul_apply, oddPrimesBelow] at h ⊢
    field_simp
  · exact Eventually.of_forall fun x => by simp only [Pi.mul_apply, mul_div_assoc]

end MathlibExt.NumberTheory.CharacterSumThresholdErdosProblem981Wanted
