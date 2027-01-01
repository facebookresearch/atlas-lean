/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1102.lean` (google-deepmind/formal-conjectures, commit
377a340f681ca2d40c040537af58e5e8200741b1):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1102
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Basic
public import MathlibExt.NumberTheory.ErdosProblem1102PropertyQDensity
public import MathlibExt.NumberTheory.ErdosProblem1102SlowSquarefreeTranslates
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Topology.Order.LiminfLimsup

open Filter
open scoped Topology

namespace MathlibExt.NumberTheory.ErdosProblem1102Wanted

@[expose] public section

/-! Source record `FC-ErdosProblem1102`, ported from FormalConjectures
`ErdosProblems/1102.lean` (`def HasPropertyP`, `HasPropertyQ`, `theorem
erdos_1102.density_zero_of_P`, `exists_sequence_with_P`, `upper_density_Q`,
`lower_density_Q_exists`) and checked against erdosproblems.com/1102. The
four growth-rate claims are separate targets (all proved by van
Doorn and Tao [vDTa25]). Status: resolved true as formalized (whether
`2^n ± 1` or `n! ± 1` have property `P` remains open and is not
formalized). -/

/-- Property-Q sequences of squarefree numbers exist with density
exactly `6 / π ^ 2`. -/
def sharpDensityQ : Prop :=
  ∃ A : ℕ → ℕ, StrictMono A ∧
    (∀ j, Squarefree (A j)) ∧
    HasPropertyQ (Set.range A) ∧
    Tendsto (fun j : ℕ ↦ (j / A j : ℝ)) atTop (𝓝 (6 / Real.pi ^ 2))

end

attribute [local instance] Classical.propDecidable

/-! ### Elementary counting and sieve lemmas -/

private theorem tendsto_prime_square_product :
    Tendsto (fun s : Finset Nat.Primes ↦ ∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2)) atTop
      (𝓝 (6 / Real.pi ^ 2)) := by
  have hz := riemannZeta_eulerProduct_hasProd (s := (2 : ℂ)) (by norm_num)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [riemannZeta_two] at hz
  have hinv := hz.inv₀ (div_ne_zero (pow_ne_zero _ hpi) (by norm_num))
  have hcomplex : Tendsto (fun s : Finset Nat.Primes ↦ ∏ p ∈ s, (1 - 1 / (p : ℂ) ^ 2)) atTop
      (𝓝 (6 / (Real.pi : ℂ) ^ 2)) := by
    simpa only [HasProd, SummationFilter.unconditional_filter, Complex.cpow_neg,
      Complex.cpow_two, one_div, inv_inv, inv_div] using hinv
  have hcast : Tendsto (fun s : Finset Nat.Primes ↦
      (algebraMap ℝ ℂ) (∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2))) atTop
      (𝓝 ((algebraMap ℝ ℂ) (6 / Real.pi ^ 2))) := by
    simp only [map_prod, map_sub, map_div₀, map_one, map_pow, map_natCast, map_ofNat]
    simpa only [Complex.coe_algebraMap] using hcomplex
  simpa only [Function.comp_def, Complex.coe_algebraMap, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp hcast

private theorem sum_inv_sq_Ioc_le (B U : ℕ) (hB : 1 ≤ B) :
    ∑ d ∈ Finset.Ioc B U, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (B : ℝ) := by
  simp only [one_div]
  by_cases hBU : B ≤ U
  · exact (sum_Ioc_inv_sq_le_sub (by omega) hBU).trans (sub_le_self _ (by positivity))
  · simp [Finset.Ioc_eq_empty_of_le (le_of_not_ge hBU)]

private theorem sum_inv_two_pow_half_le (r₀ R : ℕ) :
    ∑ r ∈ Finset.Icc r₀ R, (1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) ≤
      4 / ((2 ^ (r₀ / 2) : ℕ) : ℝ) := by
  have hmaps : ∀ r ∈ Finset.Icc r₀ R, r / 2 ∈ Finset.Icc (r₀ / 2) (R / 2) := by
    intro r hr
    simp only [Finset.mem_Icc] at hr ⊢
    exact ⟨Nat.div_le_div_right hr.1, Nat.div_le_div_right hr.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    ∑ j ∈ Finset.Icc (r₀ / 2) (R / 2),
        ∑ r ∈ (Finset.Icc r₀ R).filter (fun r ↦ r / 2 = j),
          (1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ)
      ≤ ∑ j ∈ Finset.Icc (r₀ / 2) (R / 2), 2 * ((1 : ℝ) / (2 : ℝ) ^ j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hfiber_sub :
            (Finset.Icc r₀ R).filter (fun r ↦ r / 2 = j) ⊆ {2 * j, 2 * j + 1} := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_Icc] at hr
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have hcard : ((Finset.Icc r₀ R).filter (fun r ↦ r / 2 = j)).card ≤ 2 :=
          (Finset.card_le_card hfiber_sub).trans (by
            rw [Finset.card_pair (by omega)])
        have heq : ∑ r ∈ (Finset.Icc r₀ R).filter (fun r ↦ r / 2 = j),
              (1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) =
            (((Finset.Icc r₀ R).filter (fun r ↦ r / 2 = j)).card : ℝ) *
              ((1 : ℝ) / (2 : ℝ) ^ j) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [(Finset.mem_filter.mp hr).2]
          push_cast
          rfl
        rw [heq]
        gcongr
        exact_mod_cast hcard
    _ = 2 * ∑ j ∈ Finset.Ico (r₀ / 2) (R / 2 + 1), (1 / 2 : ℝ) ^ j := by
        simp only [Finset.mul_sum, one_div_pow, Finset.Ico_add_one_right_eq_Icc]
    _ ≤ 2 * ((1 / 2 : ℝ) ^ (r₀ / 2) / (1 - 1 / 2)) := by
        gcongr
        exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 4 / ((2 ^ (r₀ / 2) : ℕ) : ℝ) := by
        push_cast
        rw [one_div_pow]
        ring

/-- A set of naturals in an interval of length `x`, all congruent modulo `d`, has at most
`x / d + 1` elements. -/
private theorem card_le_div_add_one {s : Finset ℕ} {T x d : ℕ} (hs : s ⊆ Finset.Ico T (T + x))
    (hmod : ∀ a ∈ s, ∀ b ∈ s, a ≡ b [MOD d]) : s.card ≤ x / d + 1 := by
  have hT (a : ℕ) (ha : a ∈ s) : T ≤ a ∧ a < T + x := Finset.mem_Ico.1 (hs ha)
  have hmaps : Set.MapsTo (fun a ↦ (a - T) / d) s (Finset.range (x / d + 1)) := by
    intro a ha
    have := hT a ha
    exact Finset.mem_coe.2 (Finset.mem_range.2
      (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
  have hinj : Set.InjOn (fun a ↦ (a - T) / d) s := by
    intro a ha b hb hq
    have h : a - T ≡ b - T [MOD d] := Nat.ModEq.add_right_cancel' T (by
      simpa only [Nat.sub_add_cancel (hT a ha).1, Nat.sub_add_cancel (hT b hb).1] using
        hmod a ha b hb)
    have hab : a - T = b - T := by
      rw [← Nat.div_add_mod (a - T) d, ← Nat.div_add_mod (b - T) d, h, show _ / d = _ from hq]
    have := hT a ha
    have := hT b hb
    omega
  simpa using Finset.card_le_card_of_injOn _ hmaps hinj

private theorem card_range_dvd_add (n x d : ℕ) :
    ((Finset.range x).filter (fun a ↦ d ∣ n + a)).card ≤ x / d + 1 := by
  refine card_le_div_add_one (T := 0) (fun a ha ↦ ?_) fun a ha b hb ↦ ?_
  · simpa using (Finset.mem_filter.1 ha).1
  · exact Nat.ModEq.add_left_cancel' n ((Nat.modEq_zero_iff_dvd.2 (Finset.mem_filter.1 ha).2).trans
      (Nat.modEq_zero_iff_dvd.2 (Finset.mem_filter.1 hb).2).symm)

private theorem card_Ico_dvd_mul_add (a M T d : ℕ) (hcop : d.Coprime M) :
    ((Finset.Ico T (2 * T)).filter (fun t ↦ d ∣ t * M + a)).card ≤ T / d + 1 := by
  refine card_le_div_add_one (T := T) (two_mul T ▸ Finset.filter_subset _ _) fun t ht u hu ↦ ?_
  exact Nat.ModEq.cancel_right_of_coprime hcop (Nat.ModEq.add_right_cancel' a
    ((Nat.modEq_zero_iff_dvd.2 (Finset.mem_filter.1 ht).2).trans
      (Nat.modEq_zero_iff_dvd.2 (Finset.mem_filter.1 hu).2).symm))

/-- Double counting: the pairs related by `r` can be counted along either coordinate. -/
private theorem sum_card_filter_comm (A B : Finset ℕ) (r : ℕ → ℕ → Prop)
    [∀ t, DecidablePred (r t)] :
    ∑ t ∈ A, ((B.filter (r t)).card : ℝ) =
      ∑ a ∈ B, ((A.filter (fun t ↦ r t a)).card : ℝ) := by
  exact_mod_cast Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

private theorem card_le_of_subset_union₃ {s A B C : Finset ℕ} (h : s ⊆ A ∪ B ∪ C) :
    (s.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) := by
  exact_mod_cast (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

private theorem count_div_le_one (S : Set ℕ) (x : ℕ) :
    (((Finset.range x).filter (fun a ↦ a ∈ S)).card : ℝ) / (x : ℝ) ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp))
    (Nat.cast_nonneg x)

private theorem two_pow_clog_lt {m : ℕ} (hm : 0 < m) : 2 ^ Nat.clog 2 m < 2 * m := by
  obtain rfl | hm1 := Nat.eq_or_lt_of_le hm
  · simp
  · have h := Nat.pow_pred_clog_lt_self 2 hm1
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two hm1), pow_succ']
    omega

private theorem tendsto_natSqrt_div :
    Tendsto (fun x : ℕ ↦ (Nat.sqrt x : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ by positivity) (fun x ↦ ?_)
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  exact (div_le_div_of_nonneg_right Real.nat_sqrt_le_real_sqrt (Nat.cast_nonneg x)).trans_eq
    Real.sqrt_div_self

/-- A non-squarefree number not divisible by the square of a prime up to `P` is divisible by
the square of a prime above `P`. -/
private theorem exists_prime_sq_dvd {P m : ℕ} (hm : ¬ Squarefree m)
    (hP : ∀ p, p ≤ P → p.Prime → ¬ p ^ 2 ∣ m) : ∃ p, P < p ∧ p.Prime ∧ p ^ 2 ∣ m := by
  rw [Nat.squarefree_iff_prime_squarefree] at hm
  push Not at hm
  obtain ⟨p, hp, hdvd⟩ := hm
  rw [← pow_two] at hdvd
  exact ⟨p, not_le.1 fun hle ↦ hP p hle hp hdvd, hp, hdvd⟩

/-- If `N` is divisible by the squares of all primes up to `P` and `a` is squarefree, then a
non-squarefree `N + a` is divisible by the square of a prime above `P`. -/
private theorem exists_prime_sq_dvd_add {P N a : ℕ} (hN : ∀ p, p ≤ P → p.Prime → p ^ 2 ∣ N)
    (ha : Squarefree a) (hNa : ¬ Squarefree (N + a)) :
    ∃ p, P < p ∧ p.Prime ∧ p ^ 2 ∣ N + a :=
  exists_prime_sq_dvd hNa fun p hle hp h ↦ Nat.squarefree_iff_prime_squarefree.1 ha p hp
    (pow_two p ▸ (Nat.dvd_add_right (hN p hle hp)).1 h)

/-- Assume `1 ≤ B`. If each `Q d` with `d > B` holds for at most `x / d ^ 2 + 1` elements of `A`,
then at most `x / B + U` elements of `A` satisfy `Q d` for some `d` in `(B, U]`. -/
private theorem card_filter_exists_le {A : Finset ℕ} {x B U : ℕ} {Q : ℕ → ℕ → Prop}
    [∀ d, DecidablePred (Q d)] (hB : 1 ≤ B)
    (hQ : ∀ d, B < d → (A.filter (Q d)).card ≤ x / d ^ 2 + 1) :
    ((A.filter (fun a ↦ ∃ d, B < d ∧ d ≤ U ∧ Q d a)).card : ℝ) ≤
      (x : ℝ) / (B : ℝ) + (U : ℝ) := by
  have hsub : A.filter (fun a ↦ ∃ d, B < d ∧ d ≤ U ∧ Q d a) ⊆
      (Finset.Ioc B U).biUnion (fun d ↦ A.filter (Q d)) := by
    intro a ha
    obtain ⟨haA, d, hBd, hdU, hd⟩ := Finset.mem_filter.1 ha
    exact Finset.mem_biUnion.2 ⟨d, Finset.mem_Ioc.2 ⟨hBd, hdU⟩, Finset.mem_filter.2 ⟨haA, hd⟩⟩
  have hcard : (A.filter (fun a ↦ ∃ d, B < d ∧ d ≤ U ∧ Q d a)).card ≤
      ∑ d ∈ Finset.Ioc B U, (x / d ^ 2 + 1) :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun d hd ↦ hQ d (Finset.mem_Ioc.1 hd).1))
  calc
    _ ≤ ∑ d ∈ Finset.Ioc B U, ((x / d ^ 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ d ∈ Finset.Ioc B U, ((x : ℝ) * (1 / (d : ℝ) ^ 2) + 1) := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rw [mul_one_div]
        exact_mod_cast add_le_add_left (Nat.cast_div_le (α := ℝ) (m := x) (n := d ^ 2)) 1
    _ = (x : ℝ) * (∑ d ∈ Finset.Ioc B U, (1 : ℝ) / (d : ℝ) ^ 2) +
          ((U - B : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_one, Nat.card_Ioc]
    _ ≤ (x : ℝ) * (1 / (B : ℝ)) + (U : ℝ) := by
        gcongr
        · exact sum_inv_sq_Ioc_le B U hB
        · exact Nat.sub_le U B
    _ = (x : ℝ) / (B : ℝ) + (U : ℝ) := by rw [mul_one_div]

private theorem card_range_large_sq_le (n x B U : ℕ) (hB : 1 ≤ B) :
    (((Finset.range x).filter
        (fun a ↦ ∃ d, B < d ∧ d ≤ U ∧ d ^ 2 ∣ n + a)).card : ℝ) ≤
      (x : ℝ) / (B : ℝ) + (U : ℝ) :=
  card_filter_exists_le hB fun d _ ↦ card_range_dvd_add n x (d ^ 2)

private theorem card_range_prime_sq_tail_le (n x B : ℕ) (hB : 1 ≤ B) :
    (((Finset.range x).filter
        (fun a ↦ 0 < n + a ∧ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ n + a)).card : ℝ) ≤
      (x : ℝ) / (B : ℝ) + (Nat.sqrt (n + x) : ℝ) := by
  have hsub : (Finset.range x).filter
        (fun a ↦ 0 < n + a ∧ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ n + a) ⊆
      (Finset.range x).filter
        (fun a ↦ ∃ d, B < d ∧ d ≤ Nat.sqrt (n + x) ∧ d ^ 2 ∣ n + a) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    rcases ha.2.2 with ⟨p, hBp, _, hdvd⟩
    refine ⟨ha.1, p, hBp, ?_, hdvd⟩
    rw [Nat.le_sqrt]
    have hle : p ^ 2 ≤ n + a := Nat.le_of_dvd ha.2.1 hdvd
    nlinarith
  calc
    _ ≤ (((Finset.range x).filter
          (fun a ↦ ∃ d, B < d ∧ d ≤ Nat.sqrt (n + x) ∧ d ^ 2 ∣ n + a)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (x : ℝ) / (B : ℝ) + (Nat.sqrt (n + x) : ℝ) :=
        card_range_large_sq_le n x B (Nat.sqrt (n + x)) hB

private theorem card_Ico_prime_sq_tail_le (a P M T B U : ℕ)
    (hB : 1 ≤ B) (hPB : P ≤ B) (hTM : 0 < T * M)
    (hU : 2 * T * M + a ≤ U ^ 2)
    (hM_cop : ∀ p, P < p → p.Prime → (p ^ 2).Coprime M) :
    (((Finset.Ico T (2 * T)).filter
        (fun t ↦ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ t * M + a)).card : ℝ) ≤
      (T : ℝ) / (B : ℝ) + (U : ℝ) := by
  have hsub : (Finset.Ico T (2 * T)).filter
        (fun t ↦ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ t * M + a) ⊆
      (Finset.Ico T (2 * T)).filter
        (fun t ↦ ∃ p, B < p ∧ p ≤ U ∧ p.Prime ∧ p ^ 2 ∣ t * M + a) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢
    rcases ht.2 with ⟨p, hBp, hp, hdvd⟩
    have hpos : 0 < t * M + a := by
      have : T * M ≤ t * M := Nat.mul_le_mul_right M ht.1.1
      omega
    have hp2 : p ^ 2 ≤ U ^ 2 := by
      have h1 : p ^ 2 ≤ t * M + a := Nat.le_of_dvd hpos hdvd
      have h2 : t * M ≤ 2 * T * M := Nat.mul_le_mul_right M ht.1.2.le
      omega
    exact ⟨ht.1, p, hBp, by nlinarith, hp, hdvd⟩
  refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans
    (card_filter_exists_le hB fun p hBp ↦ ?_)
  by_cases hp : p.Prime
  · simpa only [hp, true_and] using
      card_Ico_dvd_mul_add a M T (p ^ 2) (hM_cop p (hPB.trans_lt hBp) hp)
  · simp [hp]

/-! ### Lower bound on the count of squarefree integers -/

private theorem card_coprime_prime_sq_ge (s : Finset Nat.Primes) (x : ℕ) :
    (x / (∏ p ∈ s, (p : ℕ) ^ 2)) * (∏ p ∈ s, ((p : ℕ) ^ 2 - 1)) ≤
      ((Finset.range x).filter (fun a ↦ ∀ p ∈ s, ¬ (p : ℕ) ^ 2 ∣ a)).card := by
  classical
  let q (p : Nat.Primes) : ℕ := (p : ℕ) ^ 2
  let M : ℕ := ∏ p ∈ s, q p
  have hM : 0 < M := Finset.prod_pos fun p _ ↦ pow_pos p.prop.pos _
  let (p : Nat.Primes) : NeZero (q p) := ⟨pow_ne_zero _ p.prop.ne_zero⟩
  let φ : Fin M → (∀ p : s, ZMod (q p.1)) := fun r p ↦ (r.1 : ZMod (q p.1))
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ hEq
    have hcop : s.toList.Pairwise (fun p t ↦ (q p).Coprime (q t)) :=
      s.nodup_toList.imp (fun {p t} hpt ↦ Nat.coprime_pow_primes _ _ p.prop t.prop
        (Nat.Primes.coe_nat_injective.ne hpt))
    have hmod : r₁.1 ≡ r₂.1 [MOD M] := by
      have hmod' : r₁.1 ≡ r₂.1 [MOD (s.toList.map q).prod] := by
        apply (Nat.modEq_list_map_prod_iff hcop).2
        intro p hp
        have heq : (r₁.1 : ZMod (q p)) = (r₂.1 : ZMod (q p)) :=
          congrFun hEq ⟨p, Finset.mem_toList.mp hp⟩
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
      rwa [s.prod_map_toList q] at hmod'
    apply Fin.ext
    have h1 : r₁.1 % M = r₁.1 := Nat.mod_eq_of_lt r₁.2
    have h2 : r₂.1 % M = r₂.1 := Nat.mod_eq_of_lt r₂.2
    rw [← h1, ← h2]
    exact hmod
  have hcard_eq : Fintype.card (Fin M) = Fintype.card (∀ p : s, ZMod (q p.1)) := by
    simp only [Fintype.card_fin, Fintype.card_pi, ZMod.card]
    exact (Finset.prod_coe_sort s q).symm
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ_inj, hcard_eq⟩
  let e := Equiv.ofBijective φ hφ_bij
  let R (p : s) := {z : ZMod (q p.1) // z ≠ 0}
  let ψ : Fin (x / M) × (∀ p : s, R p) →
      {a // a ∈ (Finset.range x).filter (fun a ↦ ∀ p ∈ s, ¬ q p ∣ a)} :=
    fun ⟨b, u⟩ ↦
      let r : Fin M := e.symm (fun p ↦ (u p).1)
      ⟨b.1 * M + r.1, by
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · have h1 : (b.1 + 1) * M ≤ (x / M) * M := Nat.mul_le_mul_right M b.2
          have h2 : (x / M) * M ≤ x := Nat.div_mul_le_self x M
          have h3 : b.1 * M + r.1 < (b.1 + 1) * M := by nlinarith [r.2]
          omega
        · intro p hp hdvd
          have hdivM : q p ∣ M := Finset.dvd_prod_of_mem q hp
          have hdivr : q p ∣ r.1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hdivM b.1)).mp hdvd
          have hz : (r.1 : ZMod (q p)) = 0 := (ZMod.natCast_eq_zero_iff r.1 (q p)).mpr hdivr
          have happly : φ r ⟨p, hp⟩ = (u ⟨p, hp⟩).1 :=
            congrFun (e.apply_symm_apply (fun p' ↦ (u p').1)) ⟨p, hp⟩
          exact (u ⟨p, hp⟩).2 (happly.symm.trans hz)⟩
  have hψ_inj : Function.Injective ψ := by
    intro ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ hEq
    have hval : b₁.1 * M + (e.symm (fun p ↦ (u₁ p).1)).1 =
        b₂.1 * M + (e.symm (fun p ↦ (u₂ p).1)).1 := congrArg Subtype.val hEq
    have hr₁ : (e.symm (fun p ↦ (u₁ p).1)).1 < M := (e.symm _).2
    have hr₂ : (e.symm (fun p ↦ (u₂ p).1)).1 < M := (e.symm _).2
    have hb : b₁.1 = b₂.1 := by
      have h1 : (b₁.1 * M + (e.symm (fun p ↦ (u₁ p).1)).1) / M = b₁.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hr₁, zero_add]
      have h2 : (b₂.1 * M + (e.symm (fun p ↦ (u₂ p).1)).1) / M = b₂.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hr₂, zero_add]
      rw [← h1, hval, h2]
    have hr : e.symm (fun p ↦ (u₁ p).1) = e.symm (fun p ↦ (u₂ p).1) :=
      Fin.ext (by nlinarith)
    have hu : (fun p ↦ (u₁ p).1) = (fun p ↦ (u₂ p).1) := e.symm.injective hr
    exact Prod.ext (Fin.ext hb) (funext fun p ↦ Subtype.ext (congrFun hu p))
  have hle := Fintype.card_le_of_injective ψ hψ_inj
  have hcardR (p : s) : Fintype.card (R p) = q p.1 - 1 := by
    change Fintype.card {z : ZMod (q p.1) // ¬ z = 0} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, hcardR,
    Fintype.card_coe] at hle
  rw [Finset.prod_coe_sort s (fun p ↦ q p - 1)] at hle
  exact hle

private def primesUpTo (B : ℕ) : Finset Nat.Primes :=
  (Finset.range (B + 1)).subtype Nat.Prime

private theorem mem_primesUpTo {B : ℕ} {p : Nat.Primes} :
    p ∈ primesUpTo B ↔ (p : ℕ) ≤ B := by
  have h : (p : ℕ) ∈ Finset.range (B + 1) ↔ (p : ℕ) ≤ B := by
    rw [Finset.mem_range]
    omega
  exact (Finset.mem_subtype (s := Finset.range (B + 1)) (p := Nat.Prime) (a := p)).trans h

private theorem card_squarefree_ge (B x : ℕ) (hB : 1 ≤ B) :
    (((x / (∏ p ∈ primesUpTo B, (p : ℕ) ^ 2)) *
        (∏ p ∈ primesUpTo B, ((p : ℕ) ^ 2 - 1)) : ℕ) : ℝ) -
      (x : ℝ) / (B : ℝ) - (Nat.sqrt x : ℝ) - 1 ≤
      (((Finset.range x).filter Squarefree).card : ℝ) := by
  let s := primesUpTo B
  have hsub : (Finset.range x).filter (fun a ↦ ∀ p ∈ s, ¬ (p : ℕ) ^ 2 ∣ a) ⊆
      ((Finset.range x).filter Squarefree) ∪
      ((Finset.range x).filter
        (fun a ↦ 0 < 0 + a ∧ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ 0 + a)) ∪
      {0} := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    by_cases ha0 : a = 0
    · exact Or.inr ha0
    · by_cases hsq : Squarefree a
      · exact Or.inl (Or.inl ⟨ha.1, hsq⟩)
      · refine Or.inl (Or.inr ⟨ha.1, by omega, ?_⟩)
        rw [zero_add]
        exact exists_prime_sq_dvd hsq fun p hle hp ↦ ha.2 ⟨p, hp⟩ (mem_primesUpTo.mpr hle)
  have h1 :
      (((x / (∏ p ∈ s, (p : ℕ) ^ 2)) * (∏ p ∈ s, ((p : ℕ) ^ 2 - 1)) : ℕ) : ℝ) ≤
      (((Finset.range x).filter (fun a ↦ ∀ p ∈ s, ¬ (p : ℕ) ^ 2 ∣ a)).card : ℝ) := by
    exact_mod_cast card_coprime_prime_sq_ge s x
  have h2 := card_le_of_subset_union₃ hsub
  have h3 := card_range_prime_sq_tail_le 0 x B hB
  simp only [zero_add, Finset.card_singleton, Nat.cast_one] at h2 h3
  linarith

/-! ### Recursive construction of `(n_k, S_k)` -/

private structure Stage (k : ℕ) where
  n : ℕ
  S : Finset ℕ
  P : ℕ
  hn_lower : (64 * (k + 2)) ^ 2 ≤ n
  hS_lt : ∀ a ∈ S, a < n
  hS_sq : ∀ a ∈ S, Squarefree a
  hS_shift : ∀ a ∈ S, Squarefree (n + a)
  hP_ge : 4 * (k + 1) ≤ P
  hP_dvd : ∀ p, p ≤ P → p.Prime → p ^ 2 ∣ n

/-- The step from one stage to the next: `n` grows by a factor of at least `k + 2`, the
squarefree `a` in the gap whose shift is squarefree are added, and few `a` in each dyadic range
have a shift divisible by the square of a large prime. -/
private structure Stage.IsNext {k : ℕ} (s : Stage k) (s' : Stage (k + 1)) : Prop where
  le_n : (k + 2) * s.n ≤ s'.n
  S_eq : s'.S = s.S ∪ ((Finset.Ico s.n s'.n).filter
    (fun a ↦ Squarefree a ∧ Squarefree (s'.n + a)))
  bad_le : ∀ r ∈ Finset.Icc (Nat.clog 2 s.n) (Nat.clog 2 s'.n),
    (((Finset.range (2 ^ r)).filter
      (fun a ↦ ∃ p, max s'.P (2 ^ (r / 2)) < p ∧ p.Prime ∧ p ^ 2 ∣ s'.n + a)).card : ℝ) ≤
      (2 ^ r : ℝ) / (2 * (k + 2 : ℝ))

private theorem sum_dyad_inner_le (P M T U r R : ℕ)
    (hP1 : 1 ≤ P) (hTM_pos : 0 < T * M) (hr : r ≤ R)
    (h2R_lt : 2 ^ R < 4 * T * M) (hU_sq : 6 * T * M ≤ U ^ 2)
    (hM_cop : ∀ p, P < p → p.Prime → (p ^ 2).Coprime M) :
    ∑ t ∈ Finset.Ico T (2 * T),
        (((Finset.range (2 ^ r)).filter
          (fun a ↦ ∃ p, max P (2 ^ (r / 2)) < p ∧ p.Prime ∧
            p ^ 2 ∣ t * M + a)).card : ℝ) /
          ((2 ^ r : ℕ) : ℝ) ≤
      ((1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) + (U : ℝ) / (T : ℝ)) * (T : ℝ) := by
  have hT_pos : 0 < T := Nat.pos_of_mul_pos_right hTM_pos
  rw [← Finset.sum_div, sum_card_filter_comm]
  have hterm : ∀ a ∈ Finset.range (2 ^ r),
      (((Finset.Ico T (2 * T)).filter
        (fun t ↦ ∃ p, max P (2 ^ (r / 2)) < p ∧ p.Prime ∧
          p ^ 2 ∣ t * M + a)).card : ℝ) ≤
        (T : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) + (U : ℝ) := by
    intro a ha
    simp only [Finset.mem_range] at ha
    have h2r_le : 2 ^ r ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hr
    have hUa : 2 * T * M + a ≤ U ^ 2 := by nlinarith
    have h1 := card_Ico_prime_sq_tail_le a P M T (max P (2 ^ (r / 2))) U
      (hP1.trans (le_max_left _ _)) (le_max_left _ _) hTM_pos hUa hM_cop
    have hmax : ((2 ^ (r / 2) : ℕ) : ℝ) ≤ ((max P (2 ^ (r / 2)) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right P (2 ^ (r / 2))
    have hdiv : (T : ℝ) / ((max P (2 ^ (r / 2)) : ℕ) : ℝ) ≤
        (T : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hmax
    linarith
  calc
    _ ≤ ((Finset.range (2 ^ r)).card • ((T : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) + (U : ℝ))) /
          ((2 ^ r : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_card_nsmul _ _ _ hterm) (by positivity)
    _ = ((1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) + (U : ℝ) / (T : ℝ)) * (T : ℝ) := by
        rw [Finset.card_range, nsmul_eq_mul]
        field_simp

private theorem sum_f₁_le (S : Finset ℕ) (P M T U n : ℕ)
    (hP1 : 1 ≤ P) (hP_card : 4 * S.card < P) (hTM_pos : 0 < T * M)
    (hTM_ge : n ≤ T * M) (hU_sq : 6 * T * M ≤ U ^ 2)
    (hS_lt : ∀ a ∈ S, a < n) (hS_sq : ∀ a ∈ S, Squarefree a)
    (hM_dvd : ∀ p, p ≤ P → p.Prime → p ^ 2 ∣ M)
    (hM_cop : ∀ p, P < p → p.Prime → (p ^ 2).Coprime M)
    (hU_bd : (S.card : ℝ) * ((U : ℝ) / (T : ℝ)) ≤ 1 / 8) :
    ∑ t ∈ Finset.Ico T (2 * T),
        ((S.filter (fun a ↦ ¬ Squarefree (t * M + a))).card : ℝ) ≤
      (3 / 8 : ℝ) * (T : ℝ) := by
  have hT_pos : 0 < T := Nat.pos_of_mul_pos_right hTM_pos
  rw [sum_card_filter_comm]
  have hterm : ∀ a ∈ S,
      (((Finset.Ico T (2 * T)).filter (fun t ↦ ¬ Squarefree (t * M + a))).card : ℝ) ≤
        (T : ℝ) / (P : ℝ) + (U : ℝ) := by
    intro a ha
    have hsub : (Finset.Ico T (2 * T)).filter (fun t ↦ ¬ Squarefree (t * M + a)) ⊆
        (Finset.Ico T (2 * T)).filter
          (fun t ↦ ∃ p, P < p ∧ p.Prime ∧ p ^ 2 ∣ t * M + a) :=
      Finset.monotone_filter_right _ fun t _ ↦ exists_prime_sq_dvd_add
        (fun p hp hpr ↦ dvd_mul_of_dvd_right (hM_dvd p hp hpr) t) (hS_sq a ha)
    have ha_lt : a < T * M := (hS_lt a ha).trans_le hTM_ge
    have hUa : 2 * T * M + a ≤ U ^ 2 := by nlinarith
    calc
      _ ≤ (((Finset.Ico T (2 * T)).filter
            (fun t ↦ ∃ p, P < p ∧ p.Prime ∧ p ^ 2 ∣ t * M + a)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (T : ℝ) / (P : ℝ) + (U : ℝ) :=
          card_Ico_prime_sq_tail_le a P M T P U hP1 le_rfl hTM_pos hUa hM_cop
  have hP_bd : (S.card : ℝ) / (P : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : (4 * S.card : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_card.le
    linarith
  calc
    _ ≤ S.card • ((T : ℝ) / (P : ℝ) + (U : ℝ)) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ = ((S.card : ℝ) / (P : ℝ) + (S.card : ℝ) * ((U : ℝ) / (T : ℝ))) * (T : ℝ) := by
        rw [nsmul_eq_mul]
        field_simp
    _ ≤ (1 / 4 + 1 / 8 : ℝ) * (T : ℝ) := by gcongr
    _ = (3 / 8 : ℝ) * (T : ℝ) := by ring

private theorem exists_next_stage {k : ℕ} (st : Stage k) :
    ∃ st' : Stage (k + 1), st.IsNext st' := by
  let P : ℕ := max (4 * st.S.card + 1) (4 * (k + 2))
  have hP1 : 1 ≤ P := by omega
  have hP_card : 4 * st.S.card < P := by omega
  have hP_k : 4 * (k + 2) ≤ P := le_max_right _ _
  let M : ℕ := ∏ p ∈ (Finset.range (P + 1)).filter Nat.Prime, p ^ 2
  have hM_pos : 0 < M := Finset.prod_pos fun p hp ↦ pow_pos (Finset.mem_filter.mp hp).2.pos _
  have hM_dvd : ∀ p, p ≤ P → p.Prime → p ^ 2 ∣ M := by
    intro p hp hpr
    exact Finset.dvd_prod_of_mem (fun q ↦ q ^ 2)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩)
  have hM_cop : ∀ p, P < p → p.Prime → (p ^ 2).Coprime M := by
    intro p hPp hpr
    refine Nat.Coprime.prod_right fun q hq ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    exact Nat.coprime_pow_primes 2 2 hpr hq.2 (by omega)
  let m₀ : ℕ := Nat.clog 2 (2 * M) + 1
  have hm₀ : 2 * M ≤ 2 ^ m₀ := Nat.le_pow_clog (by norm_num) (2 * M) |>.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  let C : ℕ := Nat.sqrt (6 * M) + 1
  have hC_sq : 6 * M ≤ C ^ 2 := by
    have hlt := Nat.lt_succ_sqrt (6 * M)
    dsimp [C]
    nlinarith
  have hv_ex : ∃ v : ℕ, (k + 2) * st.n ≤ v ∧ (64 * (k + 3)) ^ 2 ≤ v ∧
      8 * st.S.card * C ≤ v ∧ 8 * (k + 2) * (m₀ + 5) * C ≤ v :=
    ⟨(k + 2) * st.n + (64 * (k + 3)) ^ 2 + 8 * st.S.card * C +
      8 * (k + 2) * (m₀ + 5) * C + 1, by omega, by omega, by omega, by omega⟩
  obtain ⟨v, hv_n, hv_lb, hv_card, hv_err⟩ := hv_ex
  let T : ℕ := 16 ^ v
  have hT_eq : T = (4 ^ v) ^ 2 := by
    dsimp [T]
    rw [← pow_mul, show 16 = 4 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have hT_pow2 : T = 2 ^ (4 * v) := by
    dsimp [T]
    rw [show 16 = 2 ^ 4 by norm_num, ← pow_mul]
  have hT_pos : 0 < T := by positivity
  have hTM_pos : 0 < T * M := Nat.mul_pos hT_pos hM_pos
  have hv_le_pow2 : v < 2 ^ v := Nat.lt_two_pow_self
  have h4v_ge : 2 ^ v ≤ 4 ^ v := Nat.pow_le_pow_left (by norm_num) v
  have hv_le_TM : v ≤ T * M :=
    (Nat.lt_pow_self (by norm_num)).le.trans (Nat.le_mul_of_pos_right T hM_pos)
  have hT_ge_n : (k + 2) * st.n ≤ T * M := hv_n.trans hv_le_TM
  have hT_ge_lb : (64 * (k + 3)) ^ 2 ≤ T * M := hv_lb.trans hv_le_TM
  let r₀ : ℕ := Nat.clog 2 st.n
  let R : ℕ := Nat.clog 2 (2 * T * M)
  have hR_le : R ≤ 4 * v + m₀ := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    calc
      2 * T * M = T * (2 * M) := by ring
      _ ≤ 2 ^ (4 * v) * 2 ^ m₀ := by rw [← hT_pow2]; exact Nat.mul_le_mul_left T hm₀
      _ = 2 ^ (4 * v + m₀) := (pow_add 2 (4 * v) m₀).symm
  have h2R_lt : 2 ^ R < 4 * T * M := by
    have h := two_pow_clog_lt (show 0 < 2 * T * M by nlinarith)
    linarith
  let U : ℕ := C * 4 ^ v
  have hU_sq : 6 * T * M ≤ U ^ 2 := by
    dsimp [U]
    rw [mul_pow, ← hT_eq]
    calc 6 * T * M = (6 * M) * T := by ring
    _ ≤ C ^ 2 * T := Nat.mul_le_mul_right T hC_sq
  have hU_div : (U : ℝ) / (T : ℝ) = (C : ℝ) / (4 ^ v : ℝ) := by
    dsimp [U]
    rw [hT_eq]
    push_cast
    have h4ne : ((4 : ℝ) ^ v) ≠ 0 := by positivity
    field_simp
  -- Objective function g(t) on t ∈ [T, 2T)
  let f₁ (t : ℕ) : ℕ := (st.S.filter (fun a ↦ ¬ Squarefree (t * M + a))).card
  let bad (t r : ℕ) : ℕ := ((Finset.range (2 ^ r)).filter
    (fun a ↦ ∃ p, max P (2 ^ (r / 2)) < p ∧ p.Prime ∧ p ^ 2 ∣ t * M + a)).card
  let g (t : ℕ) : ℝ := (f₁ t : ℝ) +
    2 * (k + 2 : ℝ) * ∑ r ∈ Finset.Icc r₀ R, (bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ)
  -- Bound the sum of f₁(t) over t ∈ [T, 2T)
  have hsum_f₁ :
      ∑ t ∈ Finset.Ico T (2 * T), (f₁ t : ℝ) ≤ (3 / 8 : ℝ) * (T : ℝ) := by
    have hU_bd : (st.S.card : ℝ) * ((U : ℝ) / (T : ℝ)) ≤ 1 / 8 := by
      rw [hU_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have h1 : (8 * st.S.card * C : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_card
      have h2 : (v : ℝ) ≤ (4 ^ v : ℝ) := by exact_mod_cast hv_le_pow2.le.trans h4v_ge
      linarith
    exact sum_f₁_le st.S P M T U st.n hP1 hP_card hTM_pos
      ((Nat.le_mul_of_pos_left st.n (by omega : 0 < k + 2)).trans hT_ge_n)
      hU_sq st.hS_lt st.hS_sq hM_dvd hM_cop hU_bd
  -- Bound the sum of the dyadic term over t ∈ [T, 2T)
  have hsum_dyad : 2 * (k + 2 : ℝ) *
      ∑ t ∈ Finset.Ico T (2 * T),
        ∑ r ∈ Finset.Icc r₀ R, (bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (T : ℝ) := by
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ Finset.Icc r₀ R,
        ∑ t ∈ Finset.Ico T (2 * T), (bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ) ≤
          ((1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) + (U : ℝ) / (T : ℝ)) * (T : ℝ) :=
      fun r hr ↦
      sum_dyad_inner_le P M T U r R hP1 hTM_pos (Finset.mem_Icc.mp hr).2 h2R_lt hU_sq hM_cop
    have hj₀ : 32 * (k + 2) ≤ 2 ^ (r₀ / 2) := by
      have h1 : st.n ≤ 2 ^ r₀ := Nat.le_pow_clog (by norm_num) st.n
      have h2 : 2 ^ r₀ ≤ 2 * (2 ^ (r₀ / 2)) ^ 2 := by
        have hr : r₀ ≤ 2 * (r₀ / 2) + 1 := by omega
        calc 2 ^ r₀ ≤ 2 ^ (2 * (r₀ / 2) + 1) := Nat.pow_le_pow_right (by norm_num) hr
        _ = 2 * (2 ^ (r₀ / 2)) ^ 2 := by
            rw [pow_succ, mul_comm _ 2, mul_comm 2 (r₀ / 2), pow_mul]
      have h3 : (64 * (k + 2)) ^ 2 ≤ (2 * 2 ^ (r₀ / 2)) ^ 2 := by
        have hlow := st.hn_lower
        have h4 : 2 * (2 ^ (r₀ / 2)) ^ 2 ≤ (2 * 2 ^ (r₀ / 2)) ^ 2 := by
          rw [mul_pow]; linarith [Nat.zero_le ((2 ^ (r₀ / 2)) ^ 2)]
        exact hlow.trans (h1.trans (h2.trans h4))
      have hle : 64 * (k + 2) ≤ 2 * 2 ^ (r₀ / 2) := by
        by_contra hlt
        push Not at hlt
        have : (2 * 2 ^ (r₀ / 2)) ^ 2 < (64 * (k + 2)) ^ 2 :=
          Nat.pow_lt_pow_left hlt (by norm_num)
        omega
      omega
    have hgeom : ∑ r ∈ Finset.Icc r₀ R, (1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) ≤
        1 / (8 * (k + 2 : ℝ)) := by
      calc
        _ ≤ 4 / ((2 ^ (r₀ / 2) : ℕ) : ℝ) := sum_inv_two_pow_half_le r₀ R
        _ ≤ 4 / (32 * (k + 2 : ℝ)) := by
            gcongr
            exact_mod_cast hj₀
        _ = 1 / (8 * (k + 2 : ℝ)) := by
            have hkpos : (k + 2 : ℝ) ≠ 0 := by positivity
            field_simp
            ring
    have herr : ((Finset.Icc r₀ R).card : ℝ) * ((U : ℝ) / (T : ℝ)) ≤
        1 / (8 * (k + 2 : ℝ)) := by
      rw [hU_div]
      have hcardR : (Finset.Icc r₀ R).card ≤ 4 * v + m₀ + 1 := by
        rw [Nat.card_Icc]; omega
      have hcardR' :
          ((Finset.Icc r₀ R).card : ℝ) ≤ ((m₀ + 5 : ℕ) : ℝ) * (2 ^ v : ℝ) := by
        have h1 : 4 * v + m₀ + 1 ≤ (m₀ + 5) * 2 ^ v := by
          have hv1 : 1 ≤ 2 ^ v := Nat.one_le_two_pow
          nlinarith [hv_le_pow2]
        exact_mod_cast hcardR.trans h1
      have h4split : (4 ^ v : ℝ) = (2 ^ v : ℝ) * (2 ^ v : ℝ) := by
        rw [← mul_pow]; norm_num
      have h2v_ge : (8 * (k + 2) * (m₀ + 5) * C : ℝ) ≤ (2 ^ v : ℝ) := by
        exact_mod_cast hv_err.trans hv_le_pow2.le
      calc
        ((Finset.Icc r₀ R).card : ℝ) * ((C : ℝ) / (4 ^ v : ℝ))
          ≤ (((m₀ + 5 : ℕ) : ℝ) * (2 ^ v : ℝ)) *
              ((C : ℝ) / ((2 ^ v : ℝ) * (2 ^ v : ℝ))) := by
            rw [← h4split]; gcongr
        _ = (((m₀ + 5 : ℕ) : ℝ) * (C : ℝ)) / (2 ^ v : ℝ) := by
            have h2ne : (2 ^ v : ℝ) ≠ 0 := by positivity
            field_simp
        _ ≤ 1 / (8 * (k + 2 : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast at h2v_ge ⊢
            linarith
    calc
      2 * (k + 2 : ℝ) *
          ∑ r ∈ Finset.Icc r₀ R,
            ∑ t ∈ Finset.Ico T (2 * T), (bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ)
        ≤ 2 * (k + 2 : ℝ) *
            ∑ r ∈ Finset.Icc r₀ R,
              ((1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) + (U : ℝ) / (T : ℝ)) * (T : ℝ) := by
          gcongr
          exact hinner _ ‹_›
      _ = 2 * (k + 2 : ℝ) *
            (∑ r ∈ Finset.Icc r₀ R, (1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) +
              ((Finset.Icc r₀ R).card : ℝ) * ((U : ℝ) / (T : ℝ))) * (T : ℝ) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ 2 * (k + 2 : ℝ) *
            (1 / (8 * (k + 2 : ℝ)) + 1 / (8 * (k + 2 : ℝ))) * (T : ℝ) := by
          gcongr
      _ = (1 / 2 : ℝ) * (T : ℝ) := by
          have hkpos : (k + 2 : ℝ) ≠ 0 := by positivity
          field_simp
          ring
  -- Average of g(t) is < 1, so some t ∈ [T, 2T) has g(t) < 1
  have hsum_g :
      ∑ t ∈ Finset.Ico T (2 * T), g t < ∑ _t ∈ Finset.Ico T (2 * T), (1 : ℝ) := by
    have hcardT : ((Finset.Ico T (2 * T)).card : ℝ) = (T : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast (show 2 * T - T = T by omega)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcardT]
    have hsplit : ∑ t ∈ Finset.Ico T (2 * T), g t =
        (∑ t ∈ Finset.Ico T (2 * T), (f₁ t : ℝ)) +
        2 * (k + 2 : ℝ) * ∑ t ∈ Finset.Ico T (2 * T),
          ∑ r ∈ Finset.Icc r₀ R, (bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ) := by
      simp only [g, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsplit]
    have hTpos' : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
    linarith
  obtain ⟨t, ht, hgt⟩ := Finset.exists_lt_of_sum_lt hsum_g
  simp only [Finset.mem_Ico] at ht
  have hf₁_zero : f₁ t = 0 := by
    have hdyad_nn : (0 : ℝ) ≤ 2 * (k + 2 : ℝ) *
        ∑ r ∈ Finset.Icc r₀ R, (bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hlt1 : (f₁ t : ℝ) < 1 := by dsimp [g] at hgt; linarith
    exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hlt1)
  have hshift_old : ∀ a ∈ st.S, Squarefree (t * M + a) := by
    intro a ha
    by_contra hnsq
    have hmem : a ∈ st.S.filter (fun a ↦ ¬ Squarefree (t * M + a)) :=
      Finset.mem_filter.mpr ⟨ha, hnsq⟩
    have hpos : 0 < f₁ t := Finset.card_pos.mpr ⟨a, hmem⟩
    omega
  let n' : ℕ := t * M
  let S' : Finset ℕ := st.S ∪ ((Finset.Ico st.n n').filter
    (fun a ↦ Squarefree a ∧ Squarefree (n' + a)))
  have hn'_ge_TM : T * M ≤ n' := Nat.mul_le_mul_right M ht.1
  have hn'_lt_2TM : n' < 2 * T * M := Nat.mul_lt_mul_of_pos_right ht.2 hM_pos
  have hn'_ge_kn : (k + 2) * st.n ≤ n' := hT_ge_n.trans hn'_ge_TM
  have hn'_ge_n : st.n ≤ n' :=
    (Nat.le_mul_of_pos_left st.n (by omega : 0 < k + 2)).trans hn'_ge_kn
  refine ⟨⟨n', S', P, hT_ge_lb.trans hn'_ge_TM, ?_, ?_, ?_, hP_k, ?_⟩, hn'_ge_kn, rfl, ?_⟩
  · intro a ha
    simp only [S', Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at ha
    rcases ha with ha | ⟨⟨_, hlt⟩, _⟩
    · exact (st.hS_lt a ha).trans_le hn'_ge_n
    · exact hlt
  · intro a ha
    simp only [S', Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at ha
    rcases ha with ha | ⟨_, hsq, _⟩
    · exact st.hS_sq a ha
    · exact hsq
  · intro a ha
    simp only [S', Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at ha
    rcases ha with ha | ⟨_, _, hsh⟩
    · exact hshift_old a ha
    · exact hsh
  · intro p hp hpr
    exact dvd_mul_of_dvd_right (hM_dvd p hp hpr) t
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    have hrR : r ∈ Finset.Icc r₀ R :=
      Finset.mem_Icc.mpr ⟨hr.1, hr.2.trans (Nat.clog_mono_right 2 hn'_lt_2TM.le)⟩
    have hsingle : (bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ) ≤
        ∑ r' ∈ Finset.Icc r₀ R, (bad t r' : ℝ) / ((2 ^ r' : ℕ) : ℝ) :=
      Finset.single_le_sum (f := fun r' ↦ (bad t r' : ℝ) / ((2 ^ r' : ℕ) : ℝ))
        (fun _ _ ↦ by positivity) hrR
    have hmul : 2 * (k + 2 : ℝ) * ((bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ)) ≤ 1 := by
      have hf₁_nn : (0 : ℝ) ≤ (f₁ t : ℝ) := Nat.cast_nonneg (f₁ t)
      have h1 : 2 * (k + 2 : ℝ) * ((bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ)) ≤
          2 * (k + 2 : ℝ) *
            ∑ r' ∈ Finset.Icc r₀ R, (bad t r' : ℝ) / ((2 ^ r' : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsingle (by positivity)
      have hgt' : (f₁ t : ℝ) +
          2 * (k + 2 : ℝ) *
            ∑ r' ∈ Finset.Icc r₀ R, (bad t r' : ℝ) / ((2 ^ r' : ℕ) : ℝ) < 1 := hgt
      linarith
    have h2pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
    have hkpos : (0 : ℝ) < 2 * (k + 2 : ℝ) := by positivity
    have hbad : (bad t r : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) / (2 * (k + 2 : ℝ)) := by
      rw [le_div_iff₀ hkpos]
      have h1 : (2 * (k + 2 : ℝ) * (bad t r : ℝ)) / ((2 ^ r : ℕ) : ℝ) ≤ 1 := by
        rwa [mul_div_assoc]
      have h2 : 2 * (k + 2 : ℝ) * (bad t r : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
        simpa using (div_le_iff₀ h2pos).1 h1
      linarith
    exact hbad.trans_eq (by push_cast; rfl)

private structure Chain where
  st : ∀ k : ℕ, Stage k
  next : ∀ k : ℕ, (st k).IsNext (st (k + 1))

private noncomputable def buildChain : Chain := by
  let st₀ : Stage 0 :=
    { n := 2 ^ 16 * 9
      S := ∅
      P := 4
      hn_lower := by norm_num
      hS_lt := by simp
      hS_sq := by simp
      hS_shift := by simp
      hP_ge := by norm_num
      hP_dvd := fun p hp hpr ↦ by
        have hcases : p = 2 ∨ p = 3 := by
          have := hpr.two_le
          have h4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hpr (by decide)
          omega
        rcases hcases with rfl | rfl
        · exact ⟨2 ^ 14 * 9, by norm_num⟩
        · exact ⟨2 ^ 16, by norm_num⟩ }
  exact
    { st := Nat.rec st₀ (fun _ s ↦ (exists_next_stage s).choose)
      next := fun k ↦ (exists_next_stage _).choose_spec }

/-! ### Properties of the constructed set `S = ⋃ k, S_k` -/

private theorem chain_n_pos (ch : Chain) (k : ℕ) : 0 < (ch.st k).n := by
  have h := (ch.st k).hn_lower
  exact lt_of_lt_of_le (by positivity) h

private theorem chain_n_strictMono (ch : Chain) : StrictMono (fun k ↦ (ch.st k).n) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h1 := (ch.next k).le_n
  have h2 := chain_n_pos ch k
  nlinarith

private theorem chain_S_mono (ch : Chain) {j k : ℕ} (hjk : j ≤ k) :
    (ch.st j).S ⊆ (ch.st k).S := by
  induction k, hjk using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ m _ ih =>
    rw [(ch.next m).S_eq]
    exact ih.trans Finset.subset_union_left

private theorem chain_mem_iff (ch : Chain) (k a : ℕ) (ha : a < (ch.st k).n) :
    a ∈ (⋃ m, ((ch.st m).S : Set ℕ)) ↔ a ∈ (ch.st k).S := by
  simp only [Set.mem_iUnion, Finset.mem_coe]
  constructor
  · rintro ⟨m, hm⟩
    rcases le_total m k with hmk | hkm
    · exact chain_S_mono ch hmk hm
    · induction m, hkm using Nat.le_induction with
      | base => exact hm
      | succ j hkj ih =>
        rw [(ch.next j).S_eq, Finset.mem_union] at hm
        rcases hm with hj | hnew
        · exact ih hj
        · simp only [Finset.mem_filter, Finset.mem_Ico] at hnew
          have hle : (ch.st k).n ≤ (ch.st j).n := (chain_n_strictMono ch).monotone hkj
          omega
  · intro hk
    exact ⟨k, hk⟩

private theorem chain_deleted_interval_le (ch : Chain) (j x : ℕ)
    (hx_lo : (ch.st j).n ≤ x) (hx_hi : x ≤ (ch.st (j + 1)).n) :
    (((Finset.Ico (ch.st j).n x).filter
        (fun a ↦ Squarefree a ∧ a ∉ (⋃ m, ((ch.st m).S : Set ℕ)))).card : ℝ) ≤
      (x : ℝ) / (4 * (j + 2 : ℝ)) + (Nat.sqrt (2 * x) : ℝ) + (x : ℝ) / (j + 2 : ℝ) := by
  let r : ℕ := Nat.clog 2 x
  have hx_pos : 0 < x := (chain_n_pos ch j).trans_le hx_lo
  have h2r_ge : x ≤ 2 ^ r := Nat.le_pow_clog (by norm_num) x
  have h2r_lt : 2 ^ r < 2 * x := two_pow_clog_lt hx_pos
  have hr_mem : r ∈ Finset.Icc (Nat.clog 2 (ch.st j).n) (Nat.clog 2 (ch.st (j + 1)).n) :=
    Finset.mem_Icc.mpr ⟨Nat.clog_mono_right 2 hx_lo, Nat.clog_mono_right 2 hx_hi⟩
  let P := (ch.st (j + 1)).P
  let n' := (ch.st (j + 1)).n
  let B := max P (2 ^ (r / 2))
  have hP_ge : 4 * (j + 2) ≤ P := (ch.st (j + 1)).hP_ge
  have hP1 : 1 ≤ P := by omega
  have hsub : (Finset.Ico (ch.st j).n x).filter
        (fun a ↦ Squarefree a ∧ a ∉ (⋃ m, ((ch.st m).S : Set ℕ))) ⊆
      ((Finset.range x).filter
        (fun a ↦ ∃ d, P < d ∧ d ≤ 2 ^ (r / 2) ∧ d ^ 2 ∣ n' + a)) ∪
      ((Finset.range (2 ^ r)).filter
        (fun a ↦ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ n' + a)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha
    have ha_lt_n' : a < n' := ha.1.2.trans_le hx_hi
    have hnotS' : a ∉ (ch.st (j + 1)).S := by
      rw [← chain_mem_iff ch (j + 1) a ha_lt_n']
      exact ha.2.2
    have hnsq : ¬ Squarefree (n' + a) := by
      intro hsq'
      apply hnotS'
      rw [(ch.next j).S_eq, Finset.mem_union]
      exact Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨ha.1.1, ha_lt_n'⟩, ha.2.1, hsq'⟩)
    obtain ⟨p, hPp, hp, hp2⟩ := exists_prime_sq_dvd_add (ch.st (j + 1)).hP_dvd ha.2.1 hnsq
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    by_cases hpB : B < p
    · exact Or.inr ⟨ha.1.2.trans_le h2r_ge, p, hpB, hp, hp2⟩
    · refine Or.inl ⟨ha.1.2, p, hPp, ?_, hp2⟩
      dsimp [B] at hpB
      omega
  have h1 : (((Finset.Ico (ch.st j).n x).filter
        (fun a ↦ Squarefree a ∧ a ∉ (⋃ m, ((ch.st m).S : Set ℕ)))).card : ℝ) ≤
      (((Finset.range x).filter
        (fun a ↦ ∃ d, P < d ∧ d ≤ 2 ^ (r / 2) ∧ d ^ 2 ∣ n' + a)).card : ℝ) +
      (((Finset.range (2 ^ r)).filter
        (fun a ↦ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ n' + a)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := card_range_large_sq_le n' x P (2 ^ (r / 2)) hP1
  have h3 := (ch.next j).bad_le r hr_mem
  have hsqrt : 2 ^ (r / 2) ≤ Nat.sqrt (2 * x) := by
    rw [Nat.le_sqrt]
    have hsq : 2 ^ (r / 2) * 2 ^ (r / 2) ≤ 2 ^ r := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hdivP : (x : ℝ) / (P : ℝ) ≤ (x : ℝ) / (4 * (j + 2 : ℝ)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast hP_ge
  have hdiv2r : (2 ^ r : ℝ) / (2 * (j + 2 : ℝ)) ≤ (x : ℝ) / (j + 2 : ℝ) := by
    have h2r_le' : (2 ^ r : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast h2r_lt.le
    calc
      (2 ^ r : ℝ) / (2 * (j + 2 : ℝ)) ≤ (2 * (x : ℝ)) / (2 * (j + 2 : ℝ)) := by gcongr
      _ = (x : ℝ) / (j + 2 : ℝ) := by field_simp
  have hsqrt' : ((2 ^ (r / 2) : ℕ) : ℝ) ≤ (Nat.sqrt (2 * x) : ℝ) := by exact_mod_cast hsqrt
  linarith

private theorem chain_deleted_tendsto_zero (ch : Chain) :
    Tendsto (fun x : ℕ ↦
      (((Finset.range x).filter
        (fun a ↦ Squarefree a ∧
          a ∉ (⋃ m, ((ch.st m).S : Set ℕ)))).card : ℝ) / (x : ℝ))
      atTop (𝓝 0) := by
  let S : Set ℕ := ⋃ m, ((ch.st m).S : Set ℕ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (10 / ε)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1
    (tendsto_natSqrt_div.eventually (gt_mem_nhds (show 0 < ε / 8 by positivity)))
  refine ⟨max (ch.st (K + 1)).n (max X₀ 1), fun x hx ↦ ?_⟩
  have hx_K : (ch.st (K + 1)).n ≤ x := (le_max_left _ _).trans hx
  have hx_X0 : X₀ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_pos : 0 < x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  -- Find the unique k ≥ K + 1 with n_k ≤ x < n_{k+1}
  have hex : ∃ m, x < (ch.st m).n := by
    obtain ⟨m, hm⟩ := (chain_n_strictMono ch).tendsto_atTop.eventually (eventually_gt_atTop x)
      |>.exists
    exact ⟨m, hm⟩
  let m₀ := Nat.find hex
  have hm₀_gt : x < (ch.st m₀).n := Nat.find_spec hex
  have hm₀_ge : K + 2 ≤ m₀ := by
    by_contra hlt
    push Not at hlt
    have hle : (ch.st m₀).n ≤ (ch.st (K + 1)).n :=
      (chain_n_strictMono ch).monotone (by omega)
    omega
  let k : ℕ := m₀ - 1
  have hk_ge : K + 1 ≤ k := by omega
  have hk_lo : (ch.st k).n ≤ x := by
    have hnot : ¬ x < (ch.st k).n := Nat.find_min hex (by omega)
    omega
  have hk_hi : x < (ch.st (k + 1)).n := by
    have : k + 1 = m₀ := by omega
    rwa [this]
  -- Split [0, x) into [0, n_{k-1}), [n_{k-1}, n_k), [n_k, x)
  have hsub : (Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S) ⊆
      Finset.range (ch.st (k - 1)).n ∪
      (Finset.Ico (ch.st (k - 1)).n (ch.st k).n).filter (fun a ↦ Squarefree a ∧ a ∉ S) ∪
      (Finset.Ico (ch.st k).n x).filter (fun a ↦ Squarefree a ∧ a ∉ S) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
    by_cases h1 : a < (ch.st (k - 1)).n
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : a < (ch.st k).n
      · exact Or.inl (Or.inr ⟨⟨by omega, h2⟩, ha.2⟩)
      · exact Or.inr ⟨⟨by omega, ha.1⟩, ha.2⟩
  have hcard : (((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) ≤
      ((ch.st (k - 1)).n : ℝ) +
      (((Finset.Ico (ch.st (k - 1)).n (ch.st k).n).filter
        (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) +
      (((Finset.Ico (ch.st k).n x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) := by
    simpa only [Finset.card_range] using card_le_of_subset_union₃ hsub
  have hk1 : (k - 1) + 1 = k := by omega
  have hpiece1 : ((ch.st (k - 1)).n : ℝ) ≤ (x : ℝ) / (k + 1 : ℝ) := by
    have hstep := (ch.next (k - 1)).le_n
    rw [hk1] at hstep
    have h1 : (k + 1) * (ch.st (k - 1)).n ≤ x := by
      have : (k - 1) + 2 = k + 1 := by omega
      rw [this] at hstep
      exact hstep.trans hk_lo
    rw [le_div_iff₀ (by positivity)]
    have h1' : ((k + 1 : ℝ) * ((ch.st (k - 1)).n : ℝ)) ≤ (x : ℝ) := by exact_mod_cast h1
    linarith
  -- Each of the two intervals has few deleted elements
  have hpiece (j y : ℕ) (hj : k ≤ j + 1) (hlo : (ch.st j).n ≤ y)
      (hhi : y ≤ (ch.st (j + 1)).n) (hyx : y ≤ x) :
      (((Finset.Ico (ch.st j).n y).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) ≤
        2 * ((x : ℝ) / (k + 1 : ℝ)) + (Nat.sqrt (2 * x) : ℝ) := by
    have hkj : (k + 1 : ℝ) ≤ j + 2 := by exact_mod_cast (show k + 1 ≤ j + 2 by omega)
    have hkj' : (k + 1 : ℝ) ≤ 4 * (j + 2 : ℝ) := by linarith
    calc
      _ ≤ (y : ℝ) / (4 * (j + 2 : ℝ)) + (Nat.sqrt (2 * y) : ℝ) + (y : ℝ) / (j + 2 : ℝ) :=
        chain_deleted_interval_le ch j y hlo hhi
      _ ≤ (x : ℝ) / (k + 1 : ℝ) + (Nat.sqrt (2 * x) : ℝ) + (x : ℝ) / (k + 1 : ℝ) := by
        gcongr
      _ = _ := by ring
  have hpiece2 := hpiece (k - 1) (ch.st k).n (by omega)
    ((chain_n_strictMono ch).monotone (by omega)) (by rw [hk1]) hk_lo
  have hpiece3 := hpiece k x (by omega) hk_lo hk_hi.le le_rfl
  have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
  have hterm1 : (x : ℝ) / (k + 1 : ℝ) < ε / 10 * (x : ℝ) := by
    have hk' : (K : ℝ) < (k + 1 : ℝ) := by exact_mod_cast (show K < k + 1 by omega)
    have h1 : 10 < (k + 1 : ℝ) * ε := (div_lt_iff₀ hε).1 (hK.trans hk')
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hterm2 : (Nat.sqrt (2 * x) : ℝ) < ε / 8 * (2 * x : ℝ) := by
    have h := (div_lt_iff₀ (by positivity)).1 (hX₀ (2 * x) (by omega))
    exact_mod_cast h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hx']
  linarith

private theorem chain_liminf_ge (ch : Chain) :
    6 / Real.pi ^ 2 ≤
      liminf (fun x : ℕ ↦
        (((Finset.range x).filter
          (fun a ↦ a ∈ (⋃ m, ((ch.st m).S : Set ℕ)))).card : ℝ) / (x : ℝ)) atTop := by
  classical
  let S : Set ℕ := ⋃ m, ((ch.st m).S : Set ℕ)
  let f : ℕ → ℝ :=
    fun x ↦ (((Finset.range x).filter (fun a ↦ a ∈ S)).card : ℝ) / (x : ℝ)
  have hf_cobdd : IsCoboundedUnder (· ≥ ·) atTop f :=
    isCoboundedUnder_ge_of_le atTop (count_div_le_one S)
  -- First show that for every B ≥ 1, the liminf is ≥ (∏_{p ≤ B} (1 - 1/p^2)) - 1/B
  have hforB : ∀ B : ℕ, 1 ≤ B →
      (∏ p ∈ primesUpTo B, (1 - 1 / (p : ℝ) ^ 2)) - 1 / (B : ℝ) ≤ liminf f atTop := by
    intro B hB
    let s := primesUpTo B
    let M : ℕ := ∏ p ∈ s, (p : ℕ) ^ 2
    let C : ℕ := ∏ p ∈ s, ((p : ℕ) ^ 2 - 1)
    have hM : 0 < M := Finset.prod_pos fun p _ ↦ pow_pos p.prop.pos _
    have hCM : (C : ℝ) / (M : ℝ) = ∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2) := by
      dsimp [C, M]
      simp only [Nat.cast_prod, Nat.cast_pow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hp₁ : 1 ≤ (p : ℕ) ^ 2 := Nat.succ_le_of_lt (pow_pos p.prop.pos _)
      have hp₀ : ((p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
      rw [Nat.cast_sub hp₁, Nat.cast_pow, Nat.cast_one, sub_div, div_self (pow_ne_zero _ hp₀)]
    let del : ℕ → ℝ := fun x ↦
      (((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) / (x : ℝ)
    let g : ℕ → ℝ := fun x ↦
      (C : ℝ) / (M : ℝ) - 1 / (B : ℝ) - del x -
      ((C : ℝ) + (Nat.sqrt x : ℝ) + 1) / (x : ℝ)
    have hg_tendsto : Tendsto g atTop (𝓝 ((C : ℝ) / (M : ℝ) - 1 / (B : ℝ))) := by
      have hdel := chain_deleted_tendsto_zero ch
      have hsqrt_zero : Tendsto (fun x : ℕ ↦ ((C : ℝ) + (Nat.sqrt x : ℝ) + 1) / (x : ℝ))
          atTop (𝓝 0) := by
        simpa only [add_right_comm (C : ℝ) _ 1, add_div _ _ (_ : ℝ), add_zero] using
          (tendsto_const_div_atTop_nhds_zero_nat ((C : ℝ) + 1)).add tendsto_natSqrt_div
      simpa only [sub_zero] using
        ((tendsto_const_nhds.sub hdel).sub hsqrt_zero)
    have hle_ev : ∀ᶠ x : ℕ in atTop, g x ≤ f x := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
      have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
      have hsq_split : ((Finset.range x).filter Squarefree).card ≤
          ((Finset.range x).filter (fun a ↦ a ∈ S)).card +
          ((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card := by
        have hsub : (Finset.range x).filter Squarefree ⊆
            ((Finset.range x).filter (fun a ↦ a ∈ S)) ∪
            ((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)) := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_range] at ha
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
          by_cases haS : a ∈ S
          · exact Or.inl ⟨ha.1, haS⟩
          · exact Or.inr ⟨ha.1, ha.2, haS⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hsq_ge := card_squarefree_ge B x hB
      have hquot : (x : ℝ) / (M : ℝ) - 1 ≤ ((x / M : ℕ) : ℝ) := by
        rw [← Nat.floor_div_eq_div (K := ℝ)]
        exact (Nat.sub_one_lt_floor _).le
      have hmul : ((x : ℝ) / (M : ℝ) - 1) * (C : ℝ) ≤ ((x / M : ℕ) : ℝ) * (C : ℝ) :=
        mul_le_mul_of_nonneg_right hquot (by positivity)
      have hsq_split' : (((Finset.range x).filter Squarefree).card : ℝ) ≤
          (((Finset.range x).filter (fun a ↦ a ∈ S)).card : ℝ) +
          (((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) := by
        exact_mod_cast hsq_split
      have hcomb : (x : ℝ) * ((C : ℝ) / (M : ℝ)) - (C : ℝ) - (x : ℝ) / (B : ℝ) -
          (Nat.sqrt x : ℝ) - 1 ≤
          (((Finset.range x).filter (fun a ↦ a ∈ S)).card : ℝ) +
          (((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) := by
        have hmul_eq : ((x : ℝ) / (M : ℝ) - 1) * (C : ℝ) =
            (x : ℝ) * ((C : ℝ) / (M : ℝ)) - (C : ℝ) := by
          ring
        have hcast_eq : (((x / M) * C : ℕ) : ℝ) = ((x / M : ℕ) : ℝ) * (C : ℝ) := by
          push_cast; rfl
        linarith
      dsimp [g, f, del]
      rw [le_div_iff₀ hx']
      have hsimp : ((C : ℝ) / (M : ℝ) - 1 / (B : ℝ) -
            (((Finset.range x).filter
              (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) / (x : ℝ) -
            ((C : ℝ) + (Nat.sqrt x : ℝ) + 1) / (x : ℝ)) * (x : ℝ) =
          (x : ℝ) * ((C : ℝ) / (M : ℝ)) - (C : ℝ) - (x : ℝ) / (B : ℝ) -
            (Nat.sqrt x : ℝ) - 1 -
            (((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) := by
        field_simp
        ring
      linarith
    rw [← hCM, ← hg_tendsto.liminf_eq]
    exact liminf_le_liminf hle_ev hg_tendsto.isBoundedUnder_ge hf_cobdd
  -- Let B → ∞ using tendsto_prime_square_product
  have hprimes_tendsto : Tendsto primesUpTo atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨(s.image (fun p : Nat.Primes ↦ (p : ℕ))).sup id, fun B hB p hp ↦ ?_⟩
    rw [mem_primesUpTo]
    exact (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hp)).trans hB
  have hlim :
      Tendsto (fun B : ℕ ↦ (∏ p ∈ primesUpTo B, (1 - 1 / (p : ℝ) ^ 2)) - 1 / (B : ℝ))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
    simpa only [Function.comp_def, sub_zero] using
      (tendsto_prime_square_product.comp hprimes_tendsto).sub
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, fun B hB ↦ hforB B hB⟩)

/-! ### Main theorem -/

/-- **Squarefree sequences with property Q and density `6 / π ^ 2`.** There is a strictly
increasing sequence `A : ℕ → ℕ` of squarefree numbers whose range has property Q
(`HasPropertyQ`) and for which `j / A j` tends to `6 / π ^ 2`.

Source: W. van Doorn and T. Tao, *Growth rates of sequences governed by the squarefree
properties of its translates*, arXiv:2512.01087v2 (2025, preprint), Theorem 3; Erdős Problem
1102, <https://www.erdosproblems.com/1102>. -/
public theorem sharpDensityQ_holds : sharpDensityQ := by
  classical
  let ch := buildChain
  let S : Set ℕ := ⋃ m, ((ch.st m).S : Set ℕ)
  have hliminf := chain_liminf_ge ch
  have hS_inf : S.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    have hcard_le : ∀ x : ℕ, ((Finset.range x).filter (fun a ↦ a ∈ S)).card ≤ M + 1 := by
      intro x
      have hsub : (Finset.range x).filter (fun a ↦ a ∈ S) ⊆ Finset.range (M + 1) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
        exact Nat.lt_succ_of_le (hM ha.2)
      exact (Finset.card_le_card hsub).trans (by simp)
    have hzero : Tendsto (fun x : ℕ ↦
        (((Finset.range x).filter (fun a ↦ a ∈ S)).card : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ by positivity) (fun x ↦ ?_)
        (tendsto_const_div_atTop_nhds_zero_nat ((M + 1 : ℕ) : ℝ))
      by_cases hx : x = 0
      · simp [hx]
      · exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le x) (by positivity)
    rw [hzero.liminf_eq] at hliminf
    have hpos : (0 : ℝ) < 6 / Real.pi ^ 2 := by positivity
    linarith
  let A : ℕ → ℕ := Nat.nth (· ∈ S)
  have hA_mono : StrictMono A := Nat.nth_strictMono hS_inf
  have hA_mem : ∀ j, A j ∈ S := fun j ↦ Nat.nth_mem_of_infinite hS_inf j
  have hA_range : Set.range A = S := Nat.range_nth_of_infinite hS_inf
  have hA_sq : ∀ j, Squarefree (A j) := by
    intro j
    rcases Set.mem_iUnion.mp (hA_mem j) with ⟨m, hm⟩
    exact (ch.st m).hS_sq (A j) hm
  have hQ : HasPropertyQ (Set.range A) := by
    rw [hA_range]
    refine Set.Infinite.mono (s := Set.range (fun k : ℕ ↦ (ch.st k).n)) ?_
      (Set.infinite_range_of_injective (chain_n_strictMono ch).injective)
    rintro _ ⟨k, rfl⟩ a ha hlt
    have hk : a ∈ (ch.st k).S := (chain_mem_iff ch k a hlt).mp ha
    exact (ch.st k).hS_shift a hk
  refine ⟨A, hA_mono, hA_sq, hQ, ?_⟩
  have hlimsup : limsup (fun j : ℕ ↦ (j / A j : ℝ)) atTop ≤ 6 / Real.pi ^ 2 :=
    upperDensityQ_holds A hA_mono hQ
  have hratio_eq : ∀ j : ℕ, (j / A j : ℝ) =
      (((Finset.range (A j)).filter (fun a ↦ a ∈ S)).card : ℝ) / (A j : ℝ) := by
    intro j
    have hcnt : ((Finset.range (A j)).filter (fun a ↦ a ∈ S)).card = j := by
      rw [← Nat.count_eq_card_filter_range]
      exact Nat.count_nth_of_infinite hS_inf j
    rw [hcnt]
  have hliminf_A : 6 / Real.pi ^ 2 ≤ liminf (fun j : ℕ ↦ (j / A j : ℝ)) atTop := by
    have hcomp : (fun j : ℕ ↦ (j / A j : ℝ)) =
        (fun x : ℕ ↦
          (((Finset.range x).filter (fun a ↦ a ∈ S)).card : ℝ) / (x : ℝ)) ∘ A := by
      ext j; exact hratio_eq j
    rw [hcomp]
    have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop
        (fun x : ℕ ↦ (((Finset.range x).filter (fun a ↦ a ∈ S)).card : ℝ) / (x : ℝ)) :=
      isBoundedUnder_of ⟨0, fun _ ↦ by positivity⟩
    have hcobdd_ge : IsCoboundedUnder (· ≥ ·) (map A atTop)
        (fun x : ℕ ↦ (((Finset.range x).filter (fun a ↦ a ∈ S)).card : ℝ) / (x : ℝ)) :=
      isCoboundedUnder_ge_of_le (map A atTop) (count_div_le_one S)
    exact hliminf.trans (hA_mono.tendsto_atTop.liminf_le_liminf_comp hcobdd_ge hbdd_ge)
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (fun j : ℕ ↦ (j / A j : ℝ)) :=
    isBoundedUnder_of ⟨1, fun j ↦ (hratio_eq j).trans_le (count_div_le_one S _)⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun j : ℕ ↦ (j / A j : ℝ)) :=
    isBoundedUnder_of ⟨0, fun _ ↦ by positivity⟩
  exact tendsto_of_le_liminf_of_limsup_le hliminf_A hlimsup hbdd_le hbdd_ge

end MathlibExt.NumberTheory.ErdosProblem1102Wanted
