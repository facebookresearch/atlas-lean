/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.MillerRabin
public import CSLibExt.Crypto.PublicKey.RSA
public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Interval.Finset.Nat

import CSLibExt.Algorithms.Lean.NumberTheory.MillerRabinErrorBound

/-!
# Bounded random prime generation

Fix `n₀ ≥ 3` and assume that for each `m ≥ n₀` at least a `1/(3m)` fraction of the `m`-bit
integers are prime. For `n ≥ n₀`, we bound the error, failure probability and cost of one bounded
Miller–Rabin run and the probability of equal factors when pairing two independent runs.

## References

* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography* (§§9.2.1–9.2.2)][katz2020modern]
* [D. E. Knuth, *The Art of Computer Programming, Volume 2: Seminumerical Algorithms*
  (ch. 4, Factoring into Primes)][knuth1997seminumerical]
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RandomPrimeGeneration

open MillerRabin
open scoped ENNReal

@[expose] public section

/-- The integers with exactly `n` binary digits. -/
def bitInterval (n : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ (n - 1)) (2 ^ n)

/-- For `n ≥ 2`, this bijective parametrization samples all odd `n`-bit integers uniformly. -/
noncomputable def candidate (n : ℕ) : PMF ℕ := by
  letI : NeZero (2 ^ (n - 2)) := ⟨by positivity⟩
  exact (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ (n - 2)))).map
    (fun i => 2 ^ (n - 1) + 2 * i.val + 1)

/-- Independent uniform bases in `1, …, p - 1`; the unused case `p ≤ 1` is totalized. -/
noncomputable def bases (n p : ℕ) : PMF (List ℕ) := by
  classical
  exact if h : 1 < p then
    letI : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt h⟩
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin (p - 1))).map
      (fun a => List.ofFn (fun i => (a i).val + 1))
  else PMF.pure []

/-- Stop at the first passing candidate, with at most `k` trials.
The charge counts Miller–Rabin modular multiplications and `n + 1` sampling primitives
per trial. Comparisons, decomposition and control flow are excluded from this charge. -/
noncomputable def generate (n : ℕ) : ℕ → PMF (TimeM ℕ (Option ℕ))
  | 0 => PMF.pure ⟨none, 0⟩
  | k + 1 => (candidate n).bind fun p => (bases n p).bind fun a =>
      let test := millerRabin p a
      let cost := test.time + n + 1
      if test.ret then PMF.pure ⟨some p, cost⟩
      else (generate n k).map fun r => ⟨r.ret, cost + r.time⟩

/-- Two independent bounded runs, retaining raw factors even if they coincide or are composite.
One further multiplication is charged when both runs return a factor. -/
noncomputable def rsaFactors (n : ℕ) : PMF (TimeM ℕ (Option (ℕ × ℕ))) :=
  (generate n (3 * n ^ 2)).bind fun r =>
    (generate n (3 * n ^ 2)).map fun s =>
      match r.ret, s.ret with
      | some p, some q => ⟨some (p, q), r.time + s.time + 1⟩
      | _, _ => ⟨none, r.time + s.time⟩

/-- The raw modulus, without treating probable prime factors as certified RSA keys. -/
noncomputable def rsaModulus (n : ℕ) : PMF (Option ℕ) :=
  (rsaFactors n).map fun r => r.ret.map fun pq => pq.1 * pq.2

/-- A quadratic price per counted primitive, plus a quartic overhead allowance per trial. -/
def schoolbookCharge (n trials time : ℕ) : ℕ :=
  (n + 1) ^ 2 * (time + trials * (n + 1) ^ 2)

end

-- Bound a conditional event by a constant allowance plus a charge on an outer event.
private theorem bind_event_le {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (s : Set α) (t : Set β) (b c : ℝ≥0∞)
    (h : ∀ x ∈ μ.support, (f x).toOuterMeasure t ≤ s.indicator (fun _ => b) x + c) :
    (μ.bind f).toOuterMeasure t ≤ μ.toOuterMeasure s * b + c := by
  classical
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  conv_rhs => rhs; rw [← one_mul c, ← μ.tsum_coe, ← ENNReal.tsum_mul_right]
  rw [← tsum_add]
  apply tsum_le_tsum
  intro x
  by_cases hx : x ∈ μ.support
  · have hh := mul_le_mul_right (h x hx) (μ x)
    by_cases hs : x ∈ s <;> simpa [hs, Set.indicator, add_mul, mul_comm] using hh
  · simp [(μ.apply_eq_zero_iff x).2 hx, Set.indicator]

open Cslib.Probability.PMF (uniformOfFintype)

private theorem uniform_map_event {α β : Type*} [Fintype α] [Nonempty α]
    (f : α → β) (P : β → Prop) [DecidablePred (fun i => P (f i))] :
    ((uniformOfFintype α).map f).toOuterMeasure {x | P x} =
      ((Finset.univ.filter fun i => P (f i)).card : ℝ≥0∞) / Fintype.card α := by
  rw [PMF.toOuterMeasure_map_apply]
  have hs : f ⁻¹' {x | P x} = ↑(Finset.univ.filter fun i => P (f i)) := by ext; simp
  rw [hs, PMF.toOuterMeasure_apply_finset]
  simp [div_eq_mul_inv, nsmul_eq_mul]

private abbrev oddAt (n : ℕ) (i : Fin (2 ^ (n - 2))) := 2 ^ (n - 1) + 2 * i.val + 1

private theorem endpoints {n : ℕ} (hn : 3 ≤ n) :
    2 ^ (n - 1) = 2 * 2 ^ (n - 2) ∧ 2 ^ n = 2 * 2 ^ (n - 1) ∧ 2 < 2 ^ (n - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  · conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  · exact lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))

private theorem candidate_spec {n p : ℕ} (hn : 3 ≤ n) (hp : p ∈ (candidate n).support) :
    p ∈ bitInterval n ∧ p % 2 = 1 := by
  rw [candidate, PMF.mem_support_map_iff] at hp
  obtain ⟨i, _, rfl⟩ := hp
  obtain ⟨h₁, h₂, _⟩ := endpoints hn
  simp only [bitInterval, Finset.mem_Ico]
  have := i.isLt
  omega

private theorem candidate_atom (n p : ℕ) :
    (candidate n).toOuterMeasure {q | q = p} ≤ (2 : ℝ≥0∞)⁻¹ ^ (n - 2) := by
  let hsize : NeZero (2 ^ (n - 2)) := ⟨by positivity⟩
  rw [candidate, uniform_map_event]
  have hcard : (Finset.univ.filter fun i : Fin (2 ^ (n - 2)) => oddAt n i = p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, oddAt] at hi hj
    exact Fin.ext (by omega)
  calc _ ≤ 1 / (Fintype.card (Fin (2 ^ (n - 2))) : ℝ≥0∞) := by gcongr; exact_mod_cast hcard
       _ = _ := by simp [ENNReal.inv_pow]

-- Every prime in the bit interval is odd and hence has an index in the sampler.
private theorem prime_count_le {n : ℕ} (hn : 3 ≤ n) :
    ((bitInterval n).filter Nat.Prime).card ≤
      (Finset.univ.filter fun i => (oddAt n i).Prime).card := by
  obtain ⟨h₁, h₂, h₃⟩ := endpoints hn
  apply le_trans _ (Finset.card_image_le (f := oddAt n))
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hmem, hprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hmem
  have hodd := Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))
  let i : Fin (2 ^ (n - 2)) := ⟨(p - 2 ^ (n - 1)) / 2, by omega⟩
  have hi : oddAt n i = p := by dsimp [oddAt, i]; omega
  exact Finset.mem_image.mpr ⟨i, by simp [hi, hprime], hi⟩

private theorem candidate_composite {n : ℕ} (hn : 3 ≤ n)
    (hd : (1 : ℝ) / (3 * n) ≤ ((bitInterval n).filter Nat.Prime).card /
      ((bitInterval n).card : ℝ)) :
    (candidate n).toOuterMeasure {p | ¬ p.Prime} ≤ ENNReal.ofReal (1 - 1 / (3 * n)) := by
  let M := 2 ^ (n - 2)
  have hM : 0 < M := by dsimp [M]; positivity
  let hsize : NeZero M := ⟨hM.ne'⟩
  let good := Finset.univ.filter fun i => (oddAt n i).Prime
  let bad := Finset.univ.filter fun i => ¬ (oddAt n i).Prime
  have hsum : good.card + bad.card = M := by
    simpa [good, bad, M] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => (oddAt n i).Prime)
  have hI : (bitInterval n).card = 2 * M := by
    obtain ⟨h₁, h₂, _⟩ := endpoints hn
    simp only [bitInterval, Nat.card_Ico]
    dsimp [M]; omega
  have hd' : 1 / (3 * (n : ℝ)) ≤ (good.card : ℝ) / M := by
    rw [hI] at hd
    apply hd.trans
    gcongr
    · exact_mod_cast prime_count_le hn
    · exact_mod_cast (show M ≤ 2 * M by omega)
  have hprob : (bad.card : ℝ) / M ≤ 1 - 1 / (3 * n) := by
    have ht : (good.card : ℝ) / M + bad.card / M = 1 := by
      rw [← add_div, ← Nat.cast_add, hsum, div_self (by positivity)]
    linarith
  rw [candidate, uniform_map_event]
  have he := ENNReal.ofReal_le_ofReal hprob
  rw [ENNReal.ofReal_div_of_pos (show (0 : ℝ) < M by positivity)] at he
  simpa [M, bad, oddAt] using he

private theorem bases_spec {n p : ℕ} (hp : 1 < p) {a : List ℕ} (ha : a ∈ (bases n p).support) :
    a.length = n ∧ ∀ b ∈ a, 0 < b ∧ b < p := by
  rw [bases, dite_eq_left hp, PMF.mem_support_map_iff] at ha
  obtain ⟨f, _, rfl⟩ := ha
  refine ⟨List.length_ofFn, ?_⟩
  intro b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  have := (f i).isLt
  omega

private theorem bases_pass_le (n : ℕ) {p : ℕ} (hp : 1 < p) (ho : p % 2 = 1) (hc : ¬ p.Prime) :
    (bases n p).toOuterMeasure {a | (millerRabin p a).ret = true} ≤ (4 : ℝ≥0∞)⁻¹ ^ n := by
  let hsize : NeZero (p - 1) := ⟨by omega⟩
  let shift (f : Fin n → Fin (p - 1)) (i : Fin n) := (f i).val + 1
  let A := Finset.univ.filter fun f => (millerRabin p (List.ofFn (shift f))).ret = true
  have hcard : A.card ≤ ((p - 1) / 4) ^ n := by
    refine le_trans (Finset.card_le_card_of_injOn shift ?_ ?_)
      (card_millerRabin_errors_le_quarter hp ho hc n)
    · intro f hf
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,
        (Finset.mem_filter.mp hf).2⟩
      have := (f i).isLt
      simp only [shift, Finset.mem_Ioo]; omega
    · intro f _ g _ he
      funext i
      exact Fin.ext (Nat.add_right_cancel (congrFun he i))
  have hmul : A.card * 4 ^ n ≤ (p - 1) ^ n := calc
    _ ≤ ((p - 1) / 4) ^ n * 4 ^ n := Nat.mul_le_mul_right _ hcard
    _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have hpos : 0 < p - 1 := by omega
  have hr : (A.card : ℝ) / (p - 1 : ℕ) ^ n ≤ (4 : ℝ)⁻¹ ^ n := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hmul
  have he := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)] at he
  rw [bases, dite_eq_left hp, uniform_map_event]
  simpa [A, shift, Fintype.card_fun] using he

-- Keep the candidate and its independently sampled base list together for a single trial.
private noncomputable def draw (n : ℕ) : PMF (ℕ × List ℕ) :=
  (candidate n).bind fun p => (bases n p).map (p, ·)

private def passes (x : ℕ × List ℕ) := (millerRabin x.1 x.2).ret = true

private theorem draw_fst (n : ℕ) (P : ℕ → Prop) :
    (draw n).toOuterMeasure {x | P x.1} = (candidate n).toOuterMeasure {p | P p} := by
  change (draw n).toOuterMeasure (Prod.fst ⁻¹' _) = _
  rw [← PMF.toOuterMeasure_map_apply, draw, PMF.map_bind]
  simp only [PMF.map_comp]
  change ((candidate n).bind fun p => (bases n p).map (Function.const _ p)).toOuterMeasure _ = _
  simp only [PMF.map_const, PMF.bind_pure]

private theorem draw_composite_pass {n : ℕ} (hn : 3 ≤ n) :
    (draw n).toOuterMeasure {x | passes x ∧ ¬ x.1.Prime} ≤ (4 : ℝ≥0∞)⁻¹ ^ n := by
  unfold draw
  apply le_trans (bind_event_le _ _ ∅ _ 0 ((4 : ℝ≥0∞)⁻¹ ^ n) ?_) (by simp)
  intro p hp
  rw [PMF.toOuterMeasure_map_apply]
  simp only [Set.indicator_empty, zero_add]
  by_cases hc : p.Prime
  · simp [Set.preimage, hc]
  · obtain ⟨hmem, ho⟩ := candidate_spec hn hp
    have hl := (Finset.mem_Ico.mp hmem).1
    have h₃ := (endpoints hn).2.2
    simpa [Set.preimage, hc, passes] using bases_pass_le n (p := p) (by omega) ho hc

private theorem draw_reject_le (n : ℕ) : (draw n).toOuterMeasure {x | ¬ passes x} ≤
    (candidate n).toOuterMeasure {p | ¬ p.Prime} := by
  rw [← draw_fst]
  apply PMF.toOuterMeasure_mono
  rintro ⟨p, a⟩ ⟨hfail, hs⟩ hprime
  rw [draw, PMF.mem_support_bind_iff] at hs
  obtain ⟨q, _, ha⟩ := hs
  rw [PMF.mem_support_map_iff] at ha
  obtain ⟨bs, hb, he⟩ := ha
  cases he
  exact hfail (millerRabin_of_prime hprime _ (bases_spec hprime.one_lt hb).2)

private abbrev stepCost (n : ℕ) (x : ℕ × List ℕ) := (millerRabin x.1 x.2).time + n + 1

open scoped Classical in
private theorem generate_succ (n k : ℕ) : generate n (k + 1) = (draw n).bind fun x =>
    if passes x then PMF.pure ⟨some x.1, stepCost n x⟩
    else (generate n k).map fun r => ⟨r.ret, stepCost n x + r.time⟩ := by
  simp only [draw, PMF.bind_bind, PMF.bind_map, Function.comp_def, generate, passes, stepCost]
  congr 1; funext p; congr 1; funext a
  split <;> simp_all

private abbrev hit (P : ℕ → Prop) : Set (TimeM ℕ (Option ℕ)) :=
  {r | ∃ p, r.ret = some p ∧ P p}

-- A union bound for any property of the first accepted candidate.
private theorem generate_hit_le (n k : ℕ) (P : ℕ → Prop) (b : ℝ≥0∞)
    (hb : (draw n).toOuterMeasure {x | passes x ∧ P x.1} ≤ b) :
    (generate n k).toOuterMeasure (hit P) ≤ k * b := by
  classical
  induction k with
  | zero => simp [generate, hit, PMF.toOuterMeasure_pure_apply]
  | succ k ih =>
    rw [generate_succ]
    refine (bind_event_le _ _ {x | passes x ∧ P x.1} _ 1 (k * b) ?_).trans ?_
    · intro x _
      by_cases h : passes x
      · by_cases hp : P x.1 <;> simp [h, hp, hit, PMF.toOuterMeasure_pure_apply, Set.indicator]
      · simpa [h, hit, PMF.toOuterMeasure_map_apply, Set.preimage] using ih
    · simpa [Nat.cast_succ, add_mul, add_comm] using add_le_add_right hb (k * b)

-- Failure requires a rejected draw and failure of the independent remaining run.
private theorem generate_none_le (n k : ℕ) (q : ℝ≥0∞)
    (hq : (draw n).toOuterMeasure {x | ¬ passes x} ≤ q) :
    (generate n k).toOuterMeasure {r | r.ret = none} ≤ q ^ k := by
  induction k with
  | zero => simp [generate, PMF.toOuterMeasure_pure_apply]
  | succ k ih =>
    rw [generate_succ]
    refine (bind_event_le _ _ {x | ¬ passes x} _ (q ^ k) 0 ?_).trans ?_
    · intro x _
      by_cases h : passes x
      · simp [h, Set.indicator, PMF.toOuterMeasure_pure_apply]
      · simpa [h, Set.indicator, PMF.toOuterMeasure_map_apply, Set.preimage] using ih
    · simpa [pow_succ', mul_comm] using mul_le_mul_left hq (q ^ k)

private theorem generate_atom (n k p : ℕ) : (generate n k).toOuterMeasure {r | r.ret = some p} ≤
    k * (2 : ℝ≥0∞)⁻¹ ^ (n - 2) := by
  have h := generate_hit_le n k (· = p) _ <|
    ((draw n).toOuterMeasure.mono (fun _ hx => hx.2 : {x | passes x ∧ x.1 = p} ⊆ _)).trans
      ((draw_fst n (· = p)).le.trans (candidate_atom n p))
  simpa [hit] using h

private theorem witness_time {n p : ℕ} (hp : 1 < p) (hlt : p < 2 ^ n) (a : ℕ) :
    (witness a p).time ≤ 3 * n := by
  obtain ⟨he, ho⟩ := twoAdicSplit_spec (p - 1) (by omega)
  let t := (twoAdicSplit (p - 1)).1
  let u := (twoAdicSplit (p - 1)).2
  change p - 1 = 2 ^ t * u at he
  have hu : 0 < u := by dsimp [u]; omega
  have hpow := Nat.le_mul_of_pos_right (2 ^ t) hu
  have ht : t < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hub := Nat.le_mul_of_pos_left u (by positivity : 0 < 2 ^ t)
  have hlog : u.log2 < n := (Nat.log2_lt hu.ne').mpr (by omega)
  have hexp := (ModularExponentiation.modularExponentiation_time_bounds a u p hu).2
  have hw := witness_time_le a p
  change (witness a p).time ≤ (ModularExponentiation.modularExponentiation a u p).time + t at hw
  omega

private theorem list_time {n p : ℕ} (hp : 1 < p) (hlt : p < 2 ^ n) (a : List ℕ) :
    (millerRabin p a).time ≤ a.length * (3 * n) := by
  induction a with
  | nil => simp [millerRabin]
  | cons b bs ih =>
    have hw := witness_time hp hlt b
    rw [List.length_cons, Nat.succ_mul]
    simp only [millerRabin, TimeM.time_bind]
    split
    · simp only [TimeM.time_pure]; omega
    · omega

private theorem draw_spec {n : ℕ} (hn : 3 ≤ n) {x : ℕ × List ℕ} (hx : x ∈ (draw n).support) :
    (x.1 ∈ bitInterval n ∧ x.1 % 2 = 1) ∧ stepCost n x ≤ 4 * n ^ 2 := by
  rw [draw, PMF.mem_support_bind_iff] at hx
  obtain ⟨p, hp, ha⟩ := hx
  rw [PMF.mem_support_map_iff] at ha
  obtain ⟨a, ha, rfl⟩ := ha
  have hs := candidate_spec hn hp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hs.1
  have h₃ := (endpoints hn).2.2
  have hp' : 1 < p := by omega
  have ht := list_time hp' hhi a
  rw [(bases_spec hp' ha).1] at ht
  refine ⟨hs, ?_⟩
  change (millerRabin p a).time + n + 1 ≤ _
  nlinarith [Nat.mul_self_le_mul_self hn]

private theorem generate_spec {n : ℕ} (hn : 3 ≤ n) (k : ℕ) {r : TimeM ℕ (Option ℕ)}
    (hr : r ∈ (generate n k).support) : r.time ≤ k * (4 * n ^ 2) ∧
      ∀ p, r.ret = some p → p ∈ bitInterval n ∧ p % 2 = 1 := by
  induction k generalizing r with
  | zero =>
    simp only [generate, PMF.mem_support_pure_iff] at hr
    simp [hr]
  | succ k ih =>
    rw [generate_succ, PMF.mem_support_bind_iff] at hr
    obtain ⟨x, hx, hr⟩ := hr
    obtain ⟨hs, ht⟩ := draw_spec hn hx
    split at hr
    · rw [PMF.mem_support_pure_iff] at hr
      subst r
      refine ⟨?_, fun p he => ?_⟩
      · rw [Nat.succ_mul]
        exact ht.trans (Nat.le_add_left _ _)
      · cases he; exact hs
    · rw [PMF.mem_support_map_iff] at hr
      obtain ⟨s, hmem, rfl⟩ := hr
      obtain ⟨ht', hs'⟩ := ih hmem
      exact ⟨by simpa [Nat.succ_mul, add_comm] using Nat.add_le_add ht ht', hs'⟩

private abbrev Run := TimeM ℕ (Option ℕ)
private abbrev FactorRun := TimeM ℕ (Option (ℕ × ℕ))

private def pairRuns (r s : Run) : FactorRun :=
  match r.ret, s.ret with
  | some p, some q => ⟨some (p, q), r.time + s.time + 1⟩
  | _, _ => ⟨none, r.time + s.time⟩

private noncomputable abbrev runLaw (n : ℕ) := generate n (3 * n ^ 2)

-- Either run can contribute the bad event; conditioning on the first leaves the second unchanged.
private theorem rsa_union_le (n : ℕ) (S : Set Run) (T : Set FactorRun)
    (h : ∀ r s, pairRuns r s ∈ T → r ∈ S ∨ s ∈ S) :
    (rsaFactors n).toOuterMeasure T ≤ 2 * (runLaw n).toOuterMeasure S := by
  change ((runLaw n).bind fun r => (runLaw n).map (pairRuns r)).toOuterMeasure T ≤ _
  refine (bind_event_le _ _ S _ 1 ((runLaw n).toOuterMeasure S) ?_).trans_eq (by simp [two_mul])
  intro r _
  by_cases hr : r ∈ S
  · rw [Set.indicator_of_mem hr]
    exact (((runLaw n).map (pairRuns r)).toOuterMeasure.mono (Set.subset_univ T) |>.trans_eq
      ((((runLaw n).map (pairRuns r)).toOuterMeasure_apply_eq_one_iff _).2
        (Set.subset_univ _))).trans (le_self_add ..)
  · rw [Set.indicator_of_notMem hr, zero_add, PMF.toOuterMeasure_map_apply]
    exact (runLaw n).toOuterMeasure.mono fun s hs => (h r s hs).resolve_left hr

private abbrev badFactor : Set FactorRun :=
  {r | ∃ p q, r.ret = some (p, q) ∧ (¬ p.Prime ∨ ¬ q.Prime)}

private abbrev collision : Set FactorRun := {r | ∃ p, r.ret = some (p, p)}

private theorem pair_bad_le (n : ℕ) : (rsaFactors n).toOuterMeasure badFactor ≤
    2 * (runLaw n).toOuterMeasure (hit (fun p => ¬ p.Prime)) := by
  apply rsa_union_le
  rintro r s ⟨p, q, he, hc⟩
  cases hr : r.ret <;> cases hs : s.ret <;>
    simp only [pairRuns, hr, hs, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases hc with hc | hc
  · exact Or.inl ⟨_, hr, hc⟩
  · exact Or.inr ⟨_, hs, hc⟩

private theorem pair_none_le (n : ℕ) : (rsaFactors n).toOuterMeasure {r | r.ret = none} ≤
    2 * (runLaw n).toOuterMeasure {r | r.ret = none} := by
  apply rsa_union_le
  intro r s
  cases hr : r.ret <;> cases hs : s.ret <;> simp [pairRuns, hr, hs]

private theorem pair_collision_le {n : ℕ} (hn : 3 ≤ n) : (rsaFactors n).toOuterMeasure collision ≤
    (9 : ℝ≥0∞) * n ^ 4 / 2 ^ (n - 2) := by
  let k := 3 * n ^ 2
  let b := (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n - 2)
  change ((runLaw n).bind fun r => (runLaw n).map (pairRuns r)).toOuterMeasure collision ≤ _
  have hb : (k : ℝ≥0∞) ≤ 9 * (n : ℝ≥0∞) ^ 4 := by
    have hpow := Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 4)
    exact_mod_cast (show k ≤ 9 * n ^ 4 by dsimp [k]; omega)
  refine (bind_event_le _ _ ∅ _ 0 b ?_).trans ?_
  · intro r _
    simp only [PMF.toOuterMeasure_map_apply, Set.indicator_empty, zero_add]
    cases hr : r.ret with
    | none => simp [Set.preimage, pairRuns, hr, collision, b]
    | some p =>
      refine ((runLaw n).toOuterMeasure.mono (s₂ := {s | s.ret = some p}) ?_).trans
        (generate_atom n k p)
      rintro s ⟨q, he⟩
      cases hs : s.ret <;> simp_all [pairRuns]
  · simpa [b, div_eq_mul_inv, ENNReal.inv_pow] using
      mul_le_mul_left hb ((2 : ℝ≥0∞)⁻¹ ^ (n - 2))

private theorem uncertified_subset : {r : FactorRun | ∃ p q, r.ret = some (p, q) ∧
    ¬ ∃ key : Cslib.Crypto.PublicKey.RSA.Key, key.p = p ∧ key.q = q ∧ key.n = p * q} ⊆
    badFactor ∪ collision := by
  rintro r ⟨p, q, he, hn⟩
  by_cases hc : ¬ p.Prime ∨ ¬ q.Prime
  · exact Or.inl ⟨p, q, he, hc⟩
  push Not at hc
  by_cases hpq : p = q
  · exact Or.inr ⟨p, hpq ▸ he⟩
  · exact (hn ⟨Cslib.Crypto.PublicKey.RSA.Key.ofTotient p q 1 1 hc.1 hc.2 hpq (by rfl),
      rfl, rfl, rfl⟩).elim

private theorem run_failure {n : ℕ} (hn : 3 ≤ n)
    (hd : (1 : ℝ) / (3 * n) ≤ ((bitInterval n).filter Nat.Prime).card /
      ((bitInterval n).card : ℝ)) :
    (runLaw n).toOuterMeasure {r | r.ret = none} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  let k := 3 * n ^ 2
  have hk : (k : ℝ) = 3 * (n : ℝ) ^ 2 := by simp [k]
  have hnk : (n : ℝ) ≤ k := by rw [hk]; nlinarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr : (n : ℝ) / k = 1 / (3 * n) := by rw [hk]; field_simp
  have hq := (draw_reject_le n).trans (candidate_composite hn hd)
  apply (generate_none_le n k _ hq).trans
  have h := Real.one_sub_div_pow_le_exp_neg hnk
  rw [hr] at h
  have hpos : 0 ≤ 1 - 1 / (3 * (n : ℝ)) := by
    apply sub_nonneg.mpr
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast (show 1 ≤ 3 * n by omega)
  simpa only [ENNReal.ofReal_pow hpos] using ENNReal.ofReal_le_ofReal h

private theorem run_time {n : ℕ} (hn : 3 ≤ n) {r : Run} (hr : r ∈ (runLaw n).support) :
    r.time ≤ 12 * n ^ 4 ∧ schoolbookCharge n (3 * n ^ 2) r.time ≤ 15 * (n + 1) ^ 6 := by
  have ht := (generate_spec hn _ hr).1
  have h : r.time ≤ 12 * n ^ 4 := ht.trans_eq (by ring)
  refine ⟨h, ?_⟩
  calc schoolbookCharge n (3 * n ^ 2) r.time ≤ schoolbookCharge n (3 * n ^ 2) (12 * n ^ 4) := by
         unfold schoolbookCharge; gcongr
       _ ≤ _ := by unfold schoolbookCharge; ring_nf; omega

private theorem pair_time {n : ℕ} (hn : 3 ≤ n) {x : FactorRun} (hx : x ∈ (rsaFactors n).support) :
    x.time ≤ 24 * n ^ 4 + 1 ∧ schoolbookCharge n (6 * n ^ 2) x.time ≤ 31 * (n + 1) ^ 6 := by
  change x ∈ ((runLaw n).bind fun r => (runLaw n).map (pairRuns r)).support at hx
  rw [PMF.mem_support_bind_iff] at hx
  obtain ⟨r, hr, hx⟩ := hx
  rw [PMF.mem_support_map_iff] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  have hr' := (run_time hn hr).1
  have hs' := (run_time hn hs).1
  have h : (pairRuns r s).time ≤ 24 * n ^ 4 + 1 := by
    unfold pairRuns
    split <;> dsimp only <;> omega
  refine ⟨h, ?_⟩
  calc _ ≤ schoolbookCharge n (6 * n ^ 2) (24 * n ^ 4 + 1) := by
         unfold schoolbookCharge; gcongr
       _ ≤ _ := by unfold schoolbookCharge; ring_nf; omega

/-- **Random prime generation with Miller–Rabin.** Fix `n₀ ≥ 3`. Assume that for every
`m ≥ n₀`, at least a `1/(3m)` fraction of the `m`-bit integers are prime. For every `n ≥ n₀`,
the following guarantees hold. On unary input `1ⁿ`, draw at most `3n²`
independent uniform odd `n`-bit candidates, test each with `n` independent uniform bases in
`1, …, p - 1`, and return the first passing candidate. Composite output has probability at
most `3n² 4⁻ⁿ ≤ 3n² 2⁻ⁿ`, and failure has probability at most `exp (-n)`. Every prime in these
intervals is odd, so restricting to odd candidates preserves the density lower bound.

The operation charge is polynomial in the unary input length. The quadratic schoolbook
price and quartic per-trial overhead allowance give a polynomial bit-work charge;
uniform sampling is a primitive in this cost model. These are explicit cost models, not
verified physical timings.

Two independent runs give raw RSA factors with composite-factor probability at most
`6n² 4⁻ⁿ` and missing-output probability at most `2 exp (-n)`. Equal factors are not resampled:
a union bound over the two candidate lists bounds collision probability by
`9n⁴ / 2^(n-2)`. Thus failure to obtain factors of a certified `RSA.Key` additionally includes
this collision term, separately from missing output. Distinct prime outputs support
`RSA.Key.ofTotient` for any exponents
satisfying its totient condition; the modulus is their product. The two-run charge remains
polynomial. No probabilistic witness-count estimate is assumed as a hypothesis.

Sources: J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed., CRC Press,
2020; D. E. Knuth, *The Art of Computer Programming*, vol. 2, *Seminumerical Algorithms*,
3rd ed., Addison-Wesley, 1997. -/
public theorem randomPrimeGeneration_guarantees (n₀ : ℕ) (hthreshold : 3 ≤ n₀)
    (hdensity : ∀ n, n₀ ≤ n →
      (1 : ℝ) / (3 * n) ≤
        ((bitInterval n).filter Nat.Prime).card / ((bitInterval n).card : ℝ)) :
    ∀ n, n₀ ≤ n →
      let μ := generate n (3 * n ^ 2)
      let ρ := rsaFactors n
      let ε := (3 : ℝ≥0∞) * n ^ 2 * ((4 : ℝ≥0∞)⁻¹) ^ n
      let δ := ENNReal.ofReal (Real.exp (-(n : ℝ)))
      let κ := (9 : ℝ≥0∞) * n ^ 4 / (2 : ℝ≥0∞) ^ (n - 2)
      μ.toOuterMeasure {r | ∃ p, r.ret = some p ∧ ¬ p.Prime} ≤ ε ∧
      ε ≤ (3 : ℝ≥0∞) * n ^ 2 * ((2 : ℝ≥0∞)⁻¹) ^ n ∧
      μ.toOuterMeasure {r | r.ret = none} ≤ δ ∧
      (∀ r ∈ μ.support, r.time ≤ 12 * n ^ 4 ∧
        schoolbookCharge n (3 * n ^ 2) r.time ≤ 15 * (n + 1) ^ 6) ∧
      (∀ r ∈ μ.support, ∀ p, r.ret = some p →
        p ∈ bitInterval n ∧ p % 2 = 1) ∧
      ρ.toOuterMeasure {r | ∃ p q, r.ret = some (p, q) ∧
        (¬ p.Prime ∨ ¬ q.Prime)} ≤ 2 * ε ∧
      ρ.toOuterMeasure {r | r.ret = none} ≤ 2 * δ ∧
      ρ.toOuterMeasure {r | ∃ p, r.ret = some (p, p)} ≤ κ ∧
      ρ.toOuterMeasure {r | ∃ p q, r.ret = some (p, q) ∧
        ¬ ∃ key : Cslib.Crypto.PublicKey.RSA.Key,
          key.p = p ∧ key.q = q ∧ key.n = p * q} ≤ 2 * ε + κ ∧
      (∀ r ∈ ρ.support, r.time ≤ 24 * n ^ 4 + 1 ∧
        schoolbookCharge n (6 * n ^ 2) r.time ≤ 31 * (n + 1) ^ 6) ∧
      (∀ r ∈ ρ.support, ∀ p q, r.ret = some (p, q) →
        ∀ e d, ∀ hp : p.Prime, ∀ hq : q.Prime, ∀ hpq : p ≠ q,
        ∀ hed : e * d ≡ 1 [MOD Nat.totient (p * q)],
        let key := Cslib.Crypto.PublicKey.RSA.Key.ofTotient p q e d hp hq hpq hed
        key.p = p ∧ key.q = q ∧ key.n = p * q) ∧
      (rsaModulus n).toOuterMeasure {m | m = none} ≤ 2 * δ := by
  intro n hn μ ρ ε δ κ
  have hn₃ := hthreshold.trans hn
  have hb : μ.toOuterMeasure (hit (fun p => ¬ p.Prime)) ≤ ε := by
    calc _ ≤ ((3 * n ^ 2 : ℕ) : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ ^ n :=
           generate_hit_le n (3 * n ^ 2) (fun p => ¬ p.Prime) _ (draw_composite_pass hn₃)
         _ = ε := by dsimp [ε]; congr 1; norm_cast
  have hf : μ.toOuterMeasure {r | r.ret = none} ≤ δ := run_failure hn₃ (hdensity n hn)
  have hbad : ρ.toOuterMeasure badFactor ≤ 2 * ε :=
    (pair_bad_le n).trans (mul_le_mul_right hb 2)
  have hnone : ρ.toOuterMeasure {r | r.ret = none} ≤ 2 * δ :=
    (pair_none_le n).trans (mul_le_mul_right hf 2)
  have hcollision : ρ.toOuterMeasure collision ≤ κ := pair_collision_le hn₃
  refine ⟨hb, ?_, hf, fun r hr => run_time hn₃ hr, fun r hr => (generate_spec hn₃ _ hr).2,
    hbad, hnone, hcollision, ?_, fun r hr => pair_time hn₃ hr, ?_, ?_⟩
  · dsimp [ε]; gcongr; norm_num
  · exact (ρ.toOuterMeasure.mono uncertified_subset).trans <|
      (MeasureTheory.measure_union_le _ _).trans (add_le_add hbad hcollision)
  · exact fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩
  · rw [rsaModulus, PMF.toOuterMeasure_map_apply]
    exact ((rsaFactors n).toOuterMeasure.mono fun r hr => Option.map_eq_none_iff.mp hr).trans hnone

end Cslib.Algorithms.Lean.RandomPrimeGeneration
