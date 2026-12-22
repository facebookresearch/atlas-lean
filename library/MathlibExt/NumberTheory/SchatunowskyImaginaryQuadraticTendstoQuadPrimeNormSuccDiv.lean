/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Data.Nat.Nth
public import MathlibExt.NumberTheory.Schatunowsky
public import MathlibExt.NumberTheory.SchatunowskyGaussian
public import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadratic
public import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadraticExistsQuadPrimeNormPowLtQuadPrimorialNorm

import MathlibExt.NumberTheory.DirichletCharacter.QuadraticDirichletCharacter
import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
import MathlibExt.NumberTheory.PrimeNumberTheoremAP
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Consecutive prime ideal norms in imaginary quadratic fields

`MetaMathlibExt.tendsto_quadPrimeNorm_succ_div` gives the limiting ratio both with
multiplicities and with repeated norms removed.
-/

open NumberField

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Filter
open MathlibExt.NumberTheory.PrimeNumberTheoremAPWanted

/-- Compare the progression counts at x and at the integer part of c x. -/
private lemma nearby_prime (q : ℕ) (hq : 2 ≤ q) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ x : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ x < p ∧ (p : ℝ) ≤ c * x := by
  let s := fun x : ℕ => (Finset.range (x + 1)).filter fun p => p.Prime ∧ p ≡ 1 [MOD q]
  let y := fun x : ℕ => ⌊c * x⌋₊
  have hc0 := zero_lt_one.trans hc
  have hx : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hy : Tendsto y atTop atTop :=
    tendsto_nat_floor_atTop.comp (hx.const_mul_atTop hc0)
  have hratio : Tendsto (fun x : ℕ => (y x : ℝ) / x) atTop (nhds c) :=
    (tendsto_nat_floor_mul_div_atTop hc0.le).comp hx
  have hlog : Tendsto (fun x : ℕ => Real.log (y x) / Real.log x) atTop (nhds 1) := by
    have h := ((hratio.log hc0.ne').div_atTop (Real.tendsto_log_atTop.comp hx)).add_const 1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1, hy.eventually (eventually_gt_atTop 0)] with x hx' hy'
    have hx1 : (1 : ℝ) < x := by exact_mod_cast hx'
    have hx0 := zero_lt_one.trans hx1
    have hy0 : (0 : ℝ) < y x := by exact_mod_cast hy'
    have hl := Real.log_pos hx1
    change Real.log ((y x : ℝ) / x) / Real.log x + 1 = _
    rw [Real.log_div hy0.ne' hx0.ne', sub_div, div_self hl.ne', sub_add_cancel]
  have hcount : Tendsto (fun x => ((s x).card : ℝ) * Real.log x / x) atTop
      (nhds (1 / (q.totient : ℝ))) :=
    prime_number_theorem_arithmetic_progression q 1 hq (Nat.coprime_one_left _)
  have ht : 0 < q.totient := Nat.totient_pos.mpr (by omega)
  have hlt := (hcount.mul hlog).eventually_lt ((hcount.comp hy).mul hratio)
    (mul_lt_mul_of_pos_left hc (by positivity))
  filter_upwards [hlt, eventually_gt_atTop 1, hy.eventually (eventually_gt_atTop 1)]
    with x h hx' hy'
  have hx1 : (1 : ℝ) < x := by exact_mod_cast hx'
  have hy1 : (1 : ℝ) < y x := by exact_mod_cast hy'
  have hx0 := zero_lt_one.trans hx1
  have hy0 := zero_lt_one.trans hy1
  have hl := Real.log_pos hx1
  have hl' := Real.log_pos hy1
  change ((s x).card : ℝ) * Real.log x / x * (Real.log (y x) / Real.log x) <
    ((s (y x)).card : ℝ) * Real.log (y x) / y x * ((y x : ℝ) / x) at h
  field_simp at h
  have hcard : (s x).card < (s (y x)).card := by exact_mod_cast h
  obtain ⟨p, hp, hpx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hr, hprime, hmod⟩ := Finset.mem_filter.mp hp
  refine ⟨p, hprime, hmod, ?_, ?_⟩
  · exact lt_of_not_ge fun he => hpx (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le he), hprime, hmod⟩)
  · exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).trans
      (Nat.floor_le (by positivity))

variable {K : Type*} [Field K] [NumberField K]

/-- In the identity residue class the quadratic character is trivial, so the prime splits. -/
private lemma nearby_norm (hK : Module.finrank ℚ K = 2) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ x : ℕ in atTop, ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧
      x < Ideal.absNorm P ∧ (Ideal.absNorm P : ℝ) ≤ c * x := by
  have hd := abs_discr_gt_two (K := K) (by omega)
  rw [← Int.natCast_natAbs] at hd
  have hq : 2 ≤ (discr K).natAbs := by omega
  obtain ⟨χ, hχ, -⟩ := quadraticDirichletCharacter (discr K) (isFundamentalDiscriminant_discr hK)
  filter_upwards [nearby_prime _ hq hc] with x hx
  obtain ⟨p, hp, hmod, hxp, hpc⟩ := hx
  have hs : kroneckerSym (discr K) p = 1 := by
    rw [← hχ, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod, Nat.cast_one, map_one]
  obtain ⟨P, _, _, hP, _, _, he, _⟩ := (primeDecomposition_kroneckerSym_discr hK hp).2.1 hs
  refine ⟨P, hP, ?_, he.symm ▸ hxp, ?_⟩
  · rw [ne_eq, ← Ideal.absNorm_eq_zero_iff, he]
    exact hp.ne_zero
  · rwa [he]

/-- A nondecreasing enumeration cannot skip a larger prime norm. -/
private lemma ratio_limit (hK : Module.finrank ℚ K = 2) (u : ℕ → ℕ)
    (hu : Tendsto u atTop atTop) (hm : Monotone u)
    (hnext : ∀ n (P : Ideal (𝓞 K)), P.IsPrime → P ≠ ⊥ → u n < Ideal.absNorm P →
      u (n + 1) ≤ Ideal.absNorm P) :
    Tendsto (fun n => (u (n + 1) : ℝ) / u n) atTop (nhds 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
    exact ha.trans_le ((one_le_div (Nat.cast_pos.mpr hn)).mpr
      (Nat.cast_le.mpr (hm (Nat.le_succ n))))
  · intro b hb
    obtain ⟨c, hc, hcb⟩ := exists_between hb
    filter_upwards [hu.eventually (eventually_gt_atTop 0), hu.eventually (nearby_norm hK hc)]
      with n hn hex
    obtain ⟨P, hp, hne, hlt, hle⟩ := hex
    exact lt_of_le_of_lt ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
      ((Nat.cast_le.mpr (hnext n P hp hne hlt)).trans hle)) hcb

private def primesUpTo (K : Type*) [Field K] [NumberField K] (x : ℕ) : Set (Ideal (𝓞 K)) :=
  {P | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ x}

private lemma finite_primesUpTo (x : ℕ) : (primesUpTo K x).Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_le x).subset fun _ h => h.2.2

private lemma counted_limit (hK : Module.finrank ℚ K = 2) :
    let r := fun n : ℕ => sInf {x | n + 1 ≤ (primesUpTo K x).ncard}
    Tendsto (fun n => (r (n + 1) : ℝ) / r n) atTop (nhds 1) := by
  intro r
  have mono : Monotone (primesUpTo K) := fun _ _ h _ hp => ⟨hp.1, hp.2.1, hp.2.2.trans h⟩
  have step (x : ℕ) (P : Ideal (𝓞 K)) (hp : P.IsPrime) (hne : P ≠ ⊥)
      (h : x < Ideal.absNorm P) :
      (primesUpTo K x).ncard < (primesUpTo K (Ideal.absNorm P)).ncard :=
    Set.ncard_lt_ncard ⟨mono h.le, fun hs => h.not_ge
      (hs (show P ∈ primesUpTo K (Ideal.absNorm P) from ⟨hp, hne, le_rfl⟩)).2.2⟩
      (finite_primesUpTo _)
  have unbounded (m : ℕ) : ∃ x, m ≤ (primesUpTo K x).ncard := by
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy, P, hp, hne, hlt, -⟩ :=
        ((eventually_ge_atTop x).and (nearby_norm hK (by norm_num : (1 : ℝ) < 2))).exists
      exact ⟨_, Nat.succ_le_of_lt (hx.trans_lt (step x P hp hne (hy.trans_lt hlt)))⟩
  have spec (n : ℕ) : n + 1 ≤ (primesUpTo K (r n)).ncard :=
    Nat.sInf_mem (s := {x | n + 1 ≤ (primesUpTo K x).ncard}) (unbounded _)
  have least (n x : ℕ) (h : n + 1 ≤ (primesUpTo K x).ncard) : r n ≤ x :=
    Nat.sInf_le (s := {x | n + 1 ≤ (primesUpTo K x).ncard}) h
  refine ratio_limit hK r ?_ ?_ ?_
  · refine tendsto_atTop.2 fun x => ?_
    filter_upwards [eventually_ge_atTop (primesUpTo K x).ncard] with n hn
    by_contra! h
    exact (Nat.not_succ_le_self n) ((spec n).trans
      ((Set.ncard_le_ncard (mono h.le) (finite_primesUpTo _)).trans hn))
  · exact fun i j hij => least i _ ((Nat.succ_le_succ hij).trans (spec j))
  · exact fun n P hp hne h => least _ _ (Nat.succ_le_of_lt
      ((spec n).trans_lt (step _ P hp hne h)))

end Helpers

/-- **Ratios of consecutive prime ideal norms in an imaginary quadratic field tend to $1$.** Let
$K$ be an imaginary quadratic field, that is, a totally complex number field of degree $2$ over
$\mathbb{Q}$, with ring of integers $\mathcal{O}_K$. For $m \ge 1$ let $r_m$ be the least natural
number $x$ such that at least $m$ nonzero prime ideals of $\mathcal{O}_K$ have absolute norm at
most $x$; this is the $m$-th smallest norm of a nonzero prime ideal, counted with multiplicity.
Let $N(\pi_m)$ be the $m$-th smallest element of the set of absolute norms of nonzero prime
ideals of $\mathcal{O}_K$. Then the real quotients satisfy $r_{m+1}/r_m \to 1$ and
$N(\pi_{m+1})/N(\pi_m) \to 1$ as $m \to \infty$.

The sequence $r_m$ is the paper's $N(\rho_m)$, where $\rho_m$ runs over all primes up to units
(Definition 1). The statement holds for every imaginary quadratic field: the norms do not need
the paper's class-number-one assumption.

Source: Hirofumi Nakai, Ken Sasaki and Konoka Yoshida, *Schatunowsky-type Theorems for Imaginary
Quadratic Integer Rings of Class Number One*, INTEGERS 26 (2026), Article A110, Lemma 1
(`integers-2026-A110-lem-1`). -/
public theorem tendsto_quadPrimeNorm_succ_div {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] :
    Filter.Tendsto (fun n : ℕ =>
        ((sInf {x : ℕ | n + 2 ≤
            Nat.card {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ x}} : ℕ) : ℝ) /
          ((sInf {x : ℕ | n + 1 ≤
            Nat.card {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ x}} : ℕ) : ℝ))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun n : ℕ => (quadPrimeNorm K (n + 2) : ℝ) / quadPrimeNorm K (n + 1))
        Filter.atTop (nhds 1)
    := by
  refine ⟨counted_limit hK, ?_⟩
  have hi := infinite_setOfPred_exists_isPrime_ne_bot_absNorm_eq (K := K)
  have hm : StrictMono (fun n => quadPrimeNorm K (n + 1)) := by
    simp only [quadPrimeNorm_succ_eq_nth]
    exact Nat.nth_strictMono hi
  refine ratio_limit hK (fun i => quadPrimeNorm K (i + 1)) hm.tendsto_atTop hm.monotone ?_
  intro n P hp hne h
  simp only [quadPrimeNorm_succ_eq_nth] at h ⊢
  exact (Nat.nth_add_one_le_iff hi ⟨P, hp, hne, rfl⟩).mpr h

end

end MetaMathlibExt
