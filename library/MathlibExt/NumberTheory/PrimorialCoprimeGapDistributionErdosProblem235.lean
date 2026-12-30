/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Totient
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.SumPrimeReciprocals
import MathlibExt.NumberTheory.DuffinSchaeffer.Arithmetic
import MathlibExt.NumberTheory.DuffinSchaeffer.CRTCount

/-!
# Gaps between reduced residues of primorials (Erdős Problem 235)

Let `N_k = 2 · 3 ⋯ p_k` and `a₁ < ⋯ < a_φ(N_k)` the integers below `N_k` coprime to `N_k`.

## Main results

* `tendsto_gapProportion`: for every `c ≥ 0` the proportion
  `#{2 ≤ i ≤ φ(N_k) : aᵢ - aᵢ₋₁ ≤ c N_k / φ(N_k)} / φ(N_k)` tends to `1 - exp (-c)` as `k → ∞`.
* `primorialCoprimeGapDistributionContinuous_holds`: the statement of Erdős Problem 235, that these
  proportions converge to a continuous function of `c`.

Source: T. F. Bloom, Erdős Problems, Problem #235, https://www.erdosproblems.com/235 (status
PROVED). UnsolvedMath record UM-30006785 (`EP-235`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`N_k` is the product of the first `k` primes (`N₀ = 1` has no gaps); continuity is on `[0, ∞)`.
Compared with the formal-conjectures statement `ErdosProblems/235.lean` (there indexed by the
product of the first `k + 1` primes, equivalent; no code imported).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimorialCoprimeGapDistributionErdosProblem235Wanted

open Filter Topology

/-- `N_k = p₁ p₂ ⋯ p_k`, the product of the first `k` primes. -/
noncomputable def firstPrimesProduct (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- The integers `1 ≤ a < N` coprime to `N`, in increasing order: `a₁ < ⋯ < a_φ(N)`. -/
def coprimeResidues (N : ℕ) : List ℕ :=
  ((Finset.Ico 1 N).filter (fun a => Nat.Coprime a N)).sort (· ≤ ·)

/-- The consecutive gaps `aᵢ - aᵢ₋₁`, `2 ≤ i ≤ φ(N)`, of the integers below `N` coprime to `N`. -/
def coprimeGaps (N : ℕ) : List ℕ :=
  List.zipWith (fun a b => b - a) (coprimeResidues N) (coprimeResidues N).tail

/-- The proportion `#{2 ≤ i ≤ φ(N_k) : aᵢ - aᵢ₋₁ ≤ c N_k / φ(N_k)} / φ(N_k)`. -/
noncomputable def gapProportion (k : ℕ) (c : ℝ) : ℝ :=
  (((coprimeGaps (firstPrimesProduct k)).filter (fun g => decide ((g : ℝ) ≤
      c * firstPrimesProduct k / Nat.totient (firstPrimesProduct k)))).length : ℝ) /
    Nat.totient (firstPrimesProduct k)

/-- Erdős Problem 235: for every `c ≥ 0` the proportion of gaps `aᵢ - aᵢ₋₁ ≤ c N_k / φ(N_k)`
between consecutive integers below `N_k = p₁ ⋯ p_k` coprime to `N_k` converges as `k → ∞`, and the
limit is a continuous function of `c`. -/
def primorialCoprimeGapDistributionContinuous : Prop :=
  ∃ F : ℝ → ℝ, ContinuousOn F (Set.Ici 0) ∧
    ∀ c : ℝ, 0 ≤ c → Tendsto (fun k => gapProportion k c) atTop (𝓝 (F c))

section Helpers

open Finset

/-! ### Residues avoiding finitely many shifts -/

/-- The number of residues `b` modulo `p` such that `p` divides no `b + s`, `s ∈ S`. -/
private def residueCount (p : ℕ) (S : Finset ℕ) : ℕ := #{b ∈ range p | ∀ s ∈ S, ¬ p ∣ b + s}

/-- The number of `b < N` such that every `b + s`, `s ∈ S`, is coprime to `N`. -/
private def shiftCount (N : ℕ) (S : Finset ℕ) : ℕ := #{b ∈ range N | ∀ s ∈ S, (b + s).Coprime N}

/-- By the Chinese remainder theorem, `shiftCount` is a product over the primes dividing `N`. -/
private lemma shiftCount_eq_prod {N : ℕ} (hN : N ≠ 0) (S : Finset ℕ) :
    shiftCount N S = (N / ∏ p ∈ N.primeFactors, p) * ∏ p ∈ N.primeFactors, residueCount p S := by
  have hcop (a : ℕ) : a.Coprime N ↔ ∀ p ∈ N.primeFactors, ¬ p ∣ a := by
    rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd]
    simp only [Nat.mem_primeFactors]
    push Not
    exact exists_congr fun p => by tauto
  unfold shiftCount residueCount
  rw [← DuffinSchaeffer.card_filter_range_forall_primeFactors N (fun p b => ∀ s ∈ S, ¬ p ∣ b + s)]
  · congr 1
    refine filter_congr fun b _ => ?_
    simp only [hcop]
    exact ⟨fun h p hp s hs => h s hs p hp, fun h s hs p hp => h p hp s hs⟩
  · intro p _ b
    refine forall₂_congr fun s _ => ?_
    rw [((Nat.mod_modEq b p).add_right s).dvd_iff dvd_rfl]

private lemma residueCount_insert_le (p t : ℕ) (S : Finset ℕ) :
    residueCount p (insert t S) ≤ residueCount p S :=
  card_le_card <| monotone_filter_right _ fun _ _ h s hs => h s (mem_insert_of_mem hs)

private lemma shiftCount_insert_le (N t : ℕ) (S : Finset ℕ) :
    shiftCount N (insert t S) ≤ shiftCount N S :=
  card_le_card <| monotone_filter_right _ fun _ _ h s hs => h s (mem_insert_of_mem hs)

/-- A further shift excludes at most one more residue modulo `p`. -/
private lemma residueCount_le_insert_add_one (p t : ℕ) (S : Finset ℕ) :
    residueCount p S ≤ residueCount p (insert t S) + 1 := by
  have h1 : #{b ∈ range p | p ∣ b + t} ≤ 1 := by
    refine card_le_one.2 fun b hb b' hb' => ?_
    simp only [mem_filter, mem_range] at hb hb'
    refine Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' t ?_) hb.1 hb'.1
    exact (Nat.modEq_zero_iff_dvd.2 hb.2).trans (Nat.modEq_zero_iff_dvd.2 hb'.2).symm
  refine (card_le_card fun b hb => ?_).trans ((card_union_le _ _).trans (add_le_add_right h1 _))
  simp only [mem_filter, mem_union, forall_mem_insert] at hb ⊢
  tauto

/-- A further shift in a new class modulo `p` excludes one more residue. -/
private lemma residueCount_insert_add_one_le {p : ℕ} (hp : 0 < p) {t : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, ¬ s ≡ t [MOD p]) : residueCount p (insert t S) + 1 ≤ residueCount p S := by
  have hdvd : p ∣ (p - t % p) % p + t := by
    rw [← Nat.modEq_zero_iff_dvd]
    calc (p - t % p) % p + t ≡ (p - t % p) + t % p [MOD p] :=
          (Nat.mod_modEq _ _).add (Nat.mod_modEq _ _).symm
      _ = p := Nat.sub_add_cancel (Nat.mod_lt _ hp).le
      _ ≡ 0 [MOD p] := by simp [Nat.ModEq]
  have hmem : (p - t % p) % p ∈ ({b ∈ range p | ∀ s ∈ S, ¬ p ∣ b + s} : Finset ℕ) :=
    mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ hp), fun s hs hd => hS s hs <|
      Nat.ModEq.add_left_cancel' ((p - t % p) % p) <|
        (Nat.modEq_zero_iff_dvd.2 hd).trans (Nat.modEq_zero_iff_dvd.2 hdvd).symm⟩
  refine card_lt_card ⟨monotone_filter_right _ fun _ _ h s hs => h s (mem_insert_of_mem hs), ?_⟩
  exact fun h => (mem_filter.1 (h hmem)).2 t (mem_insert_self _ _) hdvd

private lemma residueCount_le (p : ℕ) (S : Finset ℕ) : residueCount p S ≤ p :=
  (card_filter_le _ _).trans_eq (card_range p)

private lemma le_residueCount_add_card (p : ℕ) (S : Finset ℕ) : p ≤ residueCount p S + #S := by
  induction S using Finset.induction_on with
  | empty => simp [residueCount]
  | insert t S ht ih =>
    rw [card_insert_of_notMem ht]
    have := residueCount_le_insert_add_one p t S
    omega

private lemma one_sub_inv_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rwa [sub_pos, div_lt_one (by linarith)]

private lemma one_le_inv_one_sub {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ :=
  (one_le_inv₀ (one_sub_inv_pos hp)).2 (by simp)

/-- A further shift, for one prime: upper bound. -/
private lemma residueCount_insert_le_mul {p : ℕ} (hp : p.Prime) (t : ℕ) (S : Finset ℕ) :
    (residueCount p (insert t S) : ℝ) ≤ residueCount p S * ((1 - 1 / (p : ℝ)) *
      ∏ s ∈ S, if s ≡ t [MOD p] then (1 - 1 / (p : ℝ))⁻¹ else 1) := by
  have hx0 := one_sub_inv_pos hp
  have hx1 := one_le_inv_one_sub hp
  by_cases h : ∃ s ∈ S, s ≡ t [MOD p]
  · obtain ⟨s, hs, hst⟩ := h
    have h1 : (1 - 1 / (p : ℝ))⁻¹ ≤
        ∏ s ∈ S, if s ≡ t [MOD p] then (1 - 1 / (p : ℝ))⁻¹ else 1 := by
      rw [← mul_prod_erase S _ hs, ite_eq_left hst]
      refine le_mul_of_one_le_right (by positivity) (one_le_prod₀ fun i _ => ?_)
      split_ifs <;> linarith
    calc (residueCount p (insert t S) : ℝ) ≤ residueCount p S := by
          exact_mod_cast residueCount_insert_le p t S
      _ = residueCount p S * ((1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹) := by
          rw [mul_inv_cancel₀ hx0.ne', mul_one]
      _ ≤ _ := by gcongr
  · push Not at h
    rw [prod_eq_one fun s hs => ite_eq_right (h s hs), mul_one, mul_sub, mul_one, mul_one_div]
    have h1 : (residueCount p (insert t S) : ℝ) + 1 ≤ residueCount p S := by
      exact_mod_cast residueCount_insert_add_one_le hp.pos h
    have h2 : (residueCount p S : ℝ) / p ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast residueCount_le p S) (Nat.cast_nonneg p)
    linarith

/-- A further shift, for one prime: lower bound. -/
private lemma mul_le_residueCount_insert {p : ℕ} (hp : p.Prime) (t : ℕ) {S : Finset ℕ}
    (hS : 2 * #S ≤ p) :
    residueCount p S * ((1 - 1 / (p : ℝ)) * (1 - 4 * #S / (p : ℝ) ^ 2)) ≤
      residueCount p (insert t S) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq : 2 * (#S : ℝ) ≤ p := by exact_mod_cast hS
  have h1 : (residueCount p S : ℝ) ≤ residueCount p (insert t S) + 1 := by
    exact_mod_cast residueCount_le_insert_add_one p t S
  have h2 : (p : ℝ) ≤ residueCount p S + #S := by exact_mod_cast le_residueCount_add_card p S
  have h0 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / p := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxp : (p : ℝ) * x = 1 := by rw [hx]; field_simp
  have hx2 : x ≤ 1 / 2 := by nlinarith
  have hqx : 2 * (#S : ℝ) * x ≤ 1 := by nlinarith
  rw [← hx, show 4 * (#S : ℝ) / (p : ℝ) ^ 2 = 4 * #S * x ^ 2 by rw [hx]; ring]
  have h3 : 1 ≤ ((p : ℝ) - #S) * (x + 2 * #S * x ^ 2) := by
    have h4 : ((p : ℝ) - #S) * (x + 2 * #S * x ^ 2) = 1 + #S * x * (1 - 2 * #S * x) := by
      linear_combination (1 + 2 * #S * x) * hxp
    have := mul_nonneg (mul_nonneg h0 hx0.le) (sub_nonneg.2 hqx)
    linarith
  have h4 : ((p : ℝ) - #S) * (x + 2 * #S * x ^ 2) ≤
      residueCount p S * (x + 4 * #S * x ^ 2 * (1 - x)) := by
    refine mul_le_mul (by linarith) ?_ (by positivity) (Nat.cast_nonneg _)
    nlinarith [mul_nonneg h0 (sq_nonneg x)]
  linarith [show (residueCount p S : ℝ) * ((1 - x) * (1 - 4 * #S * x ^ 2)) =
    residueCount p S - residueCount p S * (x + 4 * #S * x ^ 2 * (1 - x)) by ring]

/-- `∏_{p ∈ P} (1 - 1 / p)`, the proportion of integers divisible by no prime `p ∈ P`. -/
private noncomputable def density (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ))

private lemma density_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : 0 < density P :=
  prod_pos fun p hp => one_sub_inv_pos (hP p hp)

private lemma totient_div_self {N : ℕ} (hN : N ≠ 0) :
    (Nat.totient N : ℝ) / N = density N.primeFactors := by
  rw [DuffinSchaeffer.cast_totient_eq_mul_prod, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hN),
    density]

/-- The correction for two shifts `s, t`: a factor `(1 - 1 / p)⁻¹` for each prime `p ∈ P` dividing
their difference. -/
private noncomputable def pairWeight (P : Finset ℕ) (s t : ℕ) : ℝ :=
  ∏ p ∈ P, if s ≡ t [MOD p] then (1 - 1 / (p : ℝ))⁻¹ else 1

private lemma one_le_pairWeight {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (s t : ℕ) :
    1 ≤ pairWeight P s t := by
  refine one_le_prod₀ fun p hp => ?_
  have := one_le_inv_one_sub (hP p hp)
  split_ifs <;> linarith

/-- A further shift, for several primes: upper bound. -/
private lemma prod_residueCount_insert_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (t : ℕ)
    (S : Finset ℕ) :
    ∏ p ∈ P, (residueCount p (insert t S) : ℝ) ≤
      (∏ p ∈ P, (residueCount p S : ℝ)) * (density P * ∏ s ∈ S, pairWeight P s t) := by
  unfold pairWeight density
  rw [Finset.prod_comm, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hp =>
    residueCount_insert_le_mul (hP p hp) t S

/-- A further shift, for several primes: lower bound. -/
private lemma le_prod_residueCount_insert {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (t : ℕ)
    {S : Finset ℕ} (hS : ∀ p ∈ P, 2 * #S ≤ p) :
    (∏ p ∈ P, (residueCount p S : ℝ)) * (density P * (1 - ∑ p ∈ P, 4 * #S / (p : ℝ) ^ 2)) ≤
      ∏ p ∈ P, (residueCount p (insert t S) : ℝ) := by
  have h1 : ∀ p ∈ P, 4 * #S / (p : ℝ) ^ 2 ≤ 1 := fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    have h3 : 2 * (#S : ℝ) ≤ p := by exact_mod_cast hS p hp
    rw [div_le_one (by positivity)]
    nlinarith
  have h2 : 1 - ∑ p ∈ P, 4 * #S / (p : ℝ) ^ 2 ≤ ∏ p ∈ P, (1 - 4 * #S / (p : ℝ) ^ 2) := by
    rw [prod_one_sub_ordered]
    refine sub_le_sub_left (sum_le_sum fun p _ => mul_le_of_le_one_right (by positivity) ?_) 1
    exact prod_le_one₀ (fun i hi => sub_nonneg.2 (h1 i (mem_filter.1 hi).1))
      fun i _ => sub_le_self _ (by positivity)
  calc _ ≤ (∏ p ∈ P, (residueCount p S : ℝ)) *
        (density P * ∏ p ∈ P, (1 - 4 * #S / (p : ℝ) ^ 2)) := by
        have := (density_pos hP).le
        gcongr
    _ ≤ _ := by
        rw [density, ← prod_mul_distrib, ← prod_mul_distrib]
        exact prod_le_prod₀ (fun p hp => mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (one_sub_inv_pos (hP p hp)).le (sub_nonneg.2 (h1 p hp))))
          fun p hp => mul_le_residueCount_insert (hP p hp) t (hS p hp)

/-! ### The corrections are close to one on average -/

/-- At most `2 h / d` of the `t ∈ [1, h]` other than `s` are congruent to `s` modulo `d`. -/
private lemma card_modEq_le {d : ℕ} (hd : 0 < d) {s h : ℕ} (hs : s ≤ h) :
    (#{t ∈ (Icc 1 h).erase s | s ≡ t [MOD d]} : ℝ) ≤ 2 * h / d := by
  have hsub : ({t ∈ (Icc 1 h).erase s | s ≡ t [MOD d]} : Finset ℕ) ⊆
      (Icc 1 (h / d)).image (fun j => s + d * j) ∪ (Icc 1 (h / d)).image (fun j => s - d * j) := by
    intro t ht
    simp only [mem_filter, mem_erase, mem_Icc] at ht
    obtain ⟨⟨hne, h1, h2⟩, hmod⟩ := ht
    simp only [mem_union, mem_image, mem_Icc, Nat.le_div_iff_mul_le hd, mul_comm _ d]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hlt.le).1 hmod.symm
      refine Or.inr ⟨j, ⟨Nat.pos_of_ne_zero ?_, by omega⟩, by omega⟩
      rintro rfl
      omega
    · obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hgt.le).1 hmod
      refine Or.inl ⟨j, ⟨Nat.pos_of_ne_zero ?_, by omega⟩, by omega⟩
      rintro rfl
      omega
  have hcard : #{t ∈ (Icc 1 h).erase s | s ≡ t [MOD d]} ≤ 2 * (h / d) := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    have h1 := card_image_le (s := Icc 1 (h / d)) (f := fun j => s + d * j)
    have h2 := card_image_le (s := Icc 1 (h / d)) (f := fun j => s - d * j)
    rw [Nat.card_Icc] at h1 h2
    omega
  calc (#{t ∈ (Icc 1 h).erase s | s ≡ t [MOD d]} : ℝ) ≤ 2 * ((h / d : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ ≤ 2 * (h / d) := by gcongr; exact Nat.cast_div_le
    _ = 2 * h / d := by ring

/-- Products over the primes dividing `t - s`, summed over the `t ∈ [1, h]` other than `s`. -/
private lemma sum_prod_sub_one_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {u : ℕ → ℝ}
    (hu : ∀ p ∈ P, 0 ≤ u p) {s h : ℕ} (hs : s ≤ h) :
    ∑ t ∈ (Icc 1 h).erase s, (∏ p ∈ P, (1 + if s ≡ t [MOD p] then u p else 0) - 1) ≤
      2 * h * (∏ p ∈ P, (1 + u p / p) - 1) := by
  have key : ∀ f : ℕ → ℝ, ∏ p ∈ P, (1 + f p) - 1 =
      ∑ D ∈ P.powerset.erase ∅, ∏ p ∈ D, f p := fun f => by
    rw [prod_one_add, sum_erase_eq_sub (empty_mem_powerset P), prod_empty]
  simp only [key]
  rw [Finset.sum_comm, mul_sum]
  refine sum_le_sum fun D hD => ?_
  have hDP := mem_powerset.1 (mem_of_mem_erase hD)
  have hmod : ∀ t, (∀ p ∈ D, s ≡ t [MOD p]) → s ≡ t [MOD ∏ p ∈ D, p] := fun t ht => by
    rw [Nat.modEq_iff_dvd, Nat.cast_prod]
    refine prod_dvd_of_coprime (fun p hp q hq hpq => ?_) fun p hp => Nat.modEq_iff_dvd.1 (ht p hp)
    exact Nat.isCoprime_iff_coprime.2
      ((Nat.coprime_primes (hP p (hDP hp)) (hP q (hDP hq))).2 hpq)
  have hu' : 0 ≤ ∏ p ∈ D, u p := prod_nonneg fun p hp => hu p (hDP hp)
  simp only [prod_ite_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, prod_div_distrib]
  calc (#{t ∈ (Icc 1 h).erase s | ∀ p ∈ D, s ≡ t [MOD p]} : ℝ) * ∏ p ∈ D, u p
      ≤ #{t ∈ (Icc 1 h).erase s | s ≡ t [MOD ∏ p ∈ D, p]} * ∏ p ∈ D, u p := by
        gcongr with t _
        exact hmod t
    _ ≤ (2 * h / (∏ p ∈ D, p : ℕ)) * ∏ p ∈ D, u p := by
        gcongr
        exact card_modEq_le (prod_pos fun p hp => (hP p (hDP hp)).pos) hs
    _ = _ := by push_cast; ring

/-- A bound for the average of `pairWeight P s t ^ q - 1` over `t`. -/
private noncomputable def meanError (P : Finset ℕ) (q : ℕ) : ℝ :=
  ∏ p ∈ P, (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ q - 1) / p) - 1

/-- The corrections for a further shift `t ∈ [1, h]` exceed `1` by little on average. -/
private lemma sum_prod_pairWeight_sub_one_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {S : Finset ℕ}
    {h : ℕ} (hS : ∀ s ∈ S, s ≤ h) :
    ∑ t ∈ Icc 1 h \ S, (∏ s ∈ S, pairWeight P s t - 1) ≤ 2 * #S * h * meanError P #S := by
  have hw : ∀ s t, 0 ≤ pairWeight P s t ^ #S - 1 := fun s t =>
    sub_nonneg.2 (one_le_pow₀ (one_le_pairWeight hP s t))
  -- A product of `#S` factors is at most the `#S`-th power of the largest one.
  have h1 : ∀ t, ∏ s ∈ S, pairWeight P s t - 1 ≤ ∑ s ∈ S, (pairWeight P s t ^ #S - 1) := by
    intro t
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨s₀, hs₀, hmax⟩ := exists_max_image S (fun s => pairWeight P s t) hne
    calc ∏ s ∈ S, pairWeight P s t - 1 ≤ ∏ _s ∈ S, pairWeight P s₀ t - 1 := by
          gcongr with s hs
          · exact fun s _ => zero_le_one.trans (one_le_pairWeight hP s t)
          · exact hmax s hs
      _ = pairWeight P s₀ t ^ #S - 1 := by rw [prod_const]
      _ ≤ _ := single_le_sum (f := fun s => pairWeight P s t ^ #S - 1) (fun s _ => hw s t) hs₀
  have h2 : ∀ s t, pairWeight P s t ^ #S - 1 = ∏ p ∈ P, (1 + if s ≡ t [MOD p] then
      (1 - 1 / (p : ℝ))⁻¹ ^ #S - 1 else 0) - 1 := fun s t => by
    rw [pairWeight, ← prod_pow]
    congr 1
    exact prod_congr rfl fun p _ => by split_ifs <;> simp
  calc ∑ t ∈ Icc 1 h \ S, (∏ s ∈ S, pairWeight P s t - 1)
      ≤ ∑ t ∈ Icc 1 h \ S, ∑ s ∈ S, (pairWeight P s t ^ #S - 1) := sum_le_sum fun t _ => h1 t
    _ = ∑ s ∈ S, ∑ t ∈ Icc 1 h \ S, (pairWeight P s t ^ #S - 1) := Finset.sum_comm
    _ ≤ ∑ _s ∈ S, 2 * h * meanError P #S := by
        refine sum_le_sum fun s hs => (sum_le_sum_of_subset_of_nonneg (t := (Icc 1 h).erase s)
          (fun t ht => ?_) fun t _ _ => hw s t).trans ?_
        · rw [Finset.mem_sdiff] at ht
          exact mem_erase.2 ⟨fun h => ht.2 (h ▸ hs), ht.1⟩
        · simp only [h2]
          exact sum_prod_sub_one_le hP
            (fun p hp => sub_nonneg.2 (one_le_pow₀ (one_le_inv_one_sub (hP p hp)))) (hS s hs)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-! ### Choosing the threshold between small and large primes -/

/-- `∏_{p ≤ m} (1 - 1 / p) ≥ 1 / (2 √m)`, the product over the primes, for odd `m = 2 j + 1`. -/
private lemma one_le_mul_density_primesBelow_sq (j : ℕ) :
    1 ≤ 4 * (2 * j + 1) * density (Nat.primesBelow (2 * j + 2)) ^ 2 := by
  induction j with
  | zero =>
    have : Nat.primesBelow (2 * 0 + 2) = ∅ := by decide
    rw [this, density]
    norm_num
  | succ j ih =>
    rcases j with _ | j
    · have : Nat.primesBelow (2 * (0 + 1) + 2) = {2, 3} := by decide
      rw [this, density]
      norm_num
    · have h1 : ¬ (2 * (j + 1) + 2).Prime := by
        rw [show 2 * (j + 1) + 2 = 2 * (j + 2) by ring]
        exact Nat.not_prime_mul (by norm_num) (by omega)
      rw [show 2 * (j + 1 + 1) + 2 = 2 * (j + 1) + 2 + 1 + 1 by ring, Nat.primesBelow_succ,
        Nat.primesBelow_succ, ite_eq_right h1]
      push_cast at ih ⊢
      split_ifs
      · rw [density, prod_insert (by simp [Nat.mem_primesBelow]), ← density]
        push_cast
        refine ih.trans ?_
        rw [mul_pow, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        field_simp
        nlinarith
      · nlinarith [sq_nonneg (density (Nat.primesBelow (2 * (j + 1) + 2)))]

private lemma inv_one_sub_pow_sub_one_le {p : ℕ} (hp : p.Prime) (q : ℕ) :
    (1 - 1 / (p : ℝ))⁻¹ ^ q - 1 ≤ 2 ^ (q + 1) / p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (0 : ℝ) < p - 1 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / (p - 1) := ⟨_, rfl⟩
  have h1 : (1 - 1 / (p : ℝ))⁻¹ = 1 + x := by rw [hx]; field_simp; ring
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one h0]; linarith
  have hx2 : x ≤ 2 / p := by rw [hx, div_le_div_iff₀ h0 (by linarith)]; linarith
  have h2 : (1 + x) ^ q ≤ 1 + (2 ^ q - 1) * x := by
    induction q with
    | zero => simp
    | succ q ih =>
      have h3 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
      have h4 : (2 ^ q - 1) * x * x ≤ (2 ^ q - 1) * x :=
        mul_le_of_le_one_right (mul_nonneg (by linarith) hx0) hx1
      rw [pow_succ, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 + x)]
  rw [h1]
  calc (1 + x) ^ q - 1 ≤ 2 ^ q * x := by linarith
    _ ≤ 2 ^ q * (2 / p) := by gcongr
    _ = 2 ^ (q + 1) / p := by ring

private lemma sum_inv_sq_le {z : ℕ} (hz : 0 < z) {P : Finset ℕ} (hP : ∀ p ∈ P, z ≤ p) :
    ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 2 / z := by
  calc ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ p ∈ Ioo (z - 1) (P.sup id + 1), ((p : ℝ) ^ 2)⁻¹ := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => mem_Ioo.2 ⟨?_, ?_⟩) fun _ _ _ => by
          positivity
        · have := hP p hp
          omega
        · exact Nat.lt_succ_of_le (le_sup (f := id) hp)
    _ ≤ 2 / ((z - 1 : ℕ) + 1) := sum_Ioo_inv_sq_le _ _
    _ = 2 / z := by rw [Nat.cast_pred hz]; ring_nf

private lemma meanError_le {z : ℕ} (hz : 0 < z) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hPz : ∀ p ∈ P, z ≤ p) {q : ℕ} (hqz : (2 : ℝ) ^ (q + 2) ≤ z) :
    meanError P q ≤ 2 ^ (q + 3) / z := by
  have hz0 : (0 : ℝ) < z := Nat.cast_pos.2 hz
  have h1 : |(2 : ℝ) ^ (q + 2) / z| = 2 ^ (q + 2) / z := abs_of_nonneg (by positivity)
  have h2 := Real.abs_exp_sub_one_le (h1.trans_le ((div_le_one hz0).2 hqz))
  calc meanError P q ≤ ∏ p ∈ P, Real.exp (2 ^ (q + 1) * ((p : ℝ) ^ 2)⁻¹) - 1 := by
        unfold meanError
        gcongr with p hp
        · exact fun p hp => add_nonneg zero_le_one (div_nonneg (sub_nonneg.2
            (one_le_pow₀ (one_le_inv_one_sub (hP p hp)))) (Nat.cast_nonneg _))
        · calc 1 + ((1 - 1 / (p : ℝ))⁻¹ ^ q - 1) / p ≤ 1 + 2 ^ (q + 1) / p / p := by
                gcongr
                exact inv_one_sub_pow_sub_one_le (hP p hp) q
            _ = 2 ^ (q + 1) * ((p : ℝ) ^ 2)⁻¹ + 1 := by ring
            _ ≤ _ := Real.add_one_le_exp _
    _ ≤ Real.exp (2 ^ (q + 2) / z) - 1 := by
        rw [← Real.exp_sum, ← mul_sum]
        gcongr
        calc (2 : ℝ) ^ (q + 1) * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 2 ^ (q + 1) * (2 / z) := by
              gcongr
              exact sum_inv_sq_le hz hPz
          _ = _ := by ring
    _ ≤ 2 * (2 ^ (q + 2) / z) := (le_abs_self _).trans (h2.trans_eq (by rw [h1]))
    _ = _ := by ring

/-- A threshold `z` such that the primes above it contribute little, even compared with the density
of the primes below it. -/
private lemma exists_threshold (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℕ, 2 * q ≤ z ∧ ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, z ≤ p) →
      meanError P q ≤ ε * density (Nat.primesBelow z) ∧ ∑ p ∈ P, 4 * q / (p : ℝ) ^ 2 ≤ ε := by
  obtain ⟨j, hj⟩ := exists_nat_ge
    (2 * q + 2 ^ (q + 2) + 8 * q / ε + 4 * (2 ^ (q + 3)) ^ 2 / ε ^ 2 : ℝ)
  have hρ := one_le_mul_density_primesBelow_sq j
  have hρ0 := density_pos fun p (hp : p ∈ Nat.primesBelow (2 * j + 2)) =>
    Nat.prime_of_mem_primesBelow hp
  obtain ⟨z, hz⟩ : ∃ z, z = 2 * j + 2 := ⟨_, rfl⟩
  have hzR : (z : ℝ) = 2 * j + 2 := by rw [hz]; push_cast; ring
  rw [← hz] at hρ hρ0
  have hz0 : (0 : ℝ) < z := by rw [hzR]; positivity
  have h1 : (0 : ℝ) ≤ 2 ^ (q + 2) := by positivity
  have h2 : (0 : ℝ) ≤ 8 * q / ε := by positivity
  have h3 : (0 : ℝ) ≤ 4 * (2 ^ (q + 3)) ^ 2 / ε ^ 2 := by positivity
  have h4 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h5 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  refine ⟨z, ?_, fun P hP hPz => ⟨(meanError_le (by omega) hP hPz (by linarith)).trans ?_, ?_⟩⟩
  · have : (2 * q : ℝ) ≤ z := by linarith
    exact_mod_cast this
  · generalize density (Nat.primesBelow z) = ρ at *
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    have h6 : 4 * (2 ^ (q + 3)) ^ 2 ≤ ε ^ 2 * z := by
      have : 4 * (2 ^ (q + 3)) ^ 2 / ε ^ 2 ≤ (z : ℝ) := by linarith
      rwa [div_le_iff₀ (by positivity), mul_comm (z : ℝ)] at this
    have h7 : 1 ≤ 4 * z * ρ ^ 2 := by nlinarith [sq_nonneg ρ]
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ ε ^ 2 * z)]
  · calc ∑ p ∈ P, 4 * q / (p : ℝ) ^ 2 = 4 * q * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by
          rw [mul_sum]
          rfl
      _ ≤ 4 * q * (2 / z) := by gcongr; exact sum_inv_sq_le (by omega) hPz
      _ = 8 * q / z := by ring
      _ ≤ ε := by
          rw [div_le_iff₀ hz0, mul_comm ε, ← div_le_iff₀ hε]
          linarith

/-! ### A further shift, on average -/

private lemma mul_totient_le_card (A k m : ℕ) :
    m * Nat.totient A ≤ #{x ∈ Ico k (k + m * A) | A.Coprime x} := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Ico_union_Ico_eq_Ico (b := k + m * A) (by omega) (by rw [add_mul]; omega), filter_union,
      card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
      show k + (m + 1) * A = k + m * A + A by ring, Nat.filter_coprime_Ico_eq_totient, add_mul,
      one_mul]
    exact add_le_add_left ih _

/-- Among `h` consecutive integers, `h φ(A) / A + O(A)` are coprime to `A`. -/
private lemma abs_card_coprime_sub_le {A : ℕ} (hA : A ≠ 0) (b h : ℕ) :
    |(#{t ∈ Icc 1 h | (b + t).Coprime A} : ℝ) - h * (Nat.totient A / A)| ≤ A := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast Nat.pos_of_ne_zero hA
  have hcard : #{t ∈ Icc 1 h | (b + t).Coprime A} =
      #{x ∈ Ico (b + 1) (b + 1 + h) | A.Coprime x} := by
    have : Ico (b + 1) (b + 1 + h) = (Icc 1 h).map (addLeftEmbedding b) := by
      rw [map_add_left_Icc]
      ext x
      simp only [mem_Ico, mem_Icc]
      omega
    rw [this, filter_map, card_map]
    simp only [Function.comp_def, addLeftEmbedding_apply, Nat.coprime_comm]
  have hle : (Nat.totient A : ℝ) ≤ A := by exact_mod_cast Nat.totient_le A
  have hφ : (0 : ℝ) ≤ Nat.totient A := Nat.cast_nonneg _
  have hdiv : (h : ℝ) / A - 1 < (h / A : ℕ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact Nat.sub_one_lt_floor _
  have hdiv' : ((h / A : ℕ) : ℝ) ≤ h / A := Nat.cast_div_le
  have h1 : ((h / A : ℕ) : ℝ) * Nat.totient A ≤ #{x ∈ Ico (b + 1) (b + 1 + h) | A.Coprime x} := by
    have := Nat.div_mul_le_self h A
    exact_mod_cast (mul_totient_le_card A (b + 1) (h / A)).trans
      (card_le_card (filter_subset_filter _ (Ico_subset_Ico_right (by omega))))
  have h2 : (#{x ∈ Ico (b + 1) (b + 1 + h) | A.Coprime x} : ℝ) ≤
      Nat.totient A * ((h / A : ℕ) + 1) := by
    exact_mod_cast Nat.Ico_filter_coprime_le (b + 1) h hA
  rw [hcard, show (h : ℝ) * (Nat.totient A / A) = Nat.totient A * (h / A) by ring, abs_le]
  constructor <;> nlinarith

/-- Summing over a further shift `t ∈ [1, h]` multiplies `shiftCount A S` by `h φ(A) / A + O(A)`. -/
private lemma abs_sum_shiftCount_insert_sub_le {A : ℕ} (hA : A ≠ 0) (h : ℕ) (S : Finset ℕ) :
    |∑ t ∈ Icc 1 h, (shiftCount A (insert t S) : ℝ) -
      shiftCount A S * (h * (Nat.totient A / A))| ≤ shiftCount A S * A := by
  have h1 : ∑ t ∈ Icc 1 h, (shiftCount A (insert t S) : ℝ) =
      ∑ b ∈ range A with ∀ s ∈ S, (b + s).Coprime A,
        (#{t ∈ Icc 1 h | (b + t).Coprime A} : ℝ) := by
    simp only [shiftCount, card_filter, forall_mem_insert]
    push_cast
    rw [Finset.sum_comm, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : ∀ s ∈ S, (b + s).Coprime A
    · simp [eq_true hb]
    · simp [eq_false hb]
  have h2 : (shiftCount A S : ℝ) * (h * (Nat.totient A / A)) =
      ∑ b ∈ range A with ∀ s ∈ S, (b + s).Coprime A, (h : ℝ) * (Nat.totient A / A) := by
    rw [sum_const, nsmul_eq_mul, shiftCount]
  rw [h1, h2, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_card_nsmul _ _ _ fun b _ => abs_card_coprime_sub_le hA b h).trans_eq
    (nsmul_eq_mul _ _)

/-- A further shift, on average, for a modulus split into a part `A` and the primes in `L`. -/
private lemma sum_mul_prod_insert_bounds {A : ℕ} (hA : A ≠ 0) {L : Finset ℕ}
    (hL : ∀ p ∈ L, p.Prime) {S : Finset ℕ} {h : ℕ} (hS : ∀ s ∈ S, s ≤ h)
    (hLS : ∀ p ∈ L, 2 * #S ≤ p) {ε E : ℝ} (hε : ε ≤ 1)
    (hLε : ∑ p ∈ L, 4 * #S / (p : ℝ) ^ 2 ≤ ε) (hLE : meanError L #S ≤ E) :
    (shiftCount A S * ∏ p ∈ L, (residueCount p S : ℝ)) *
        (density L * ((1 - ε) * (h * (Nat.totient A / A) - A - #S))) ≤
      ∑ t ∈ Icc 1 h \ S, (shiftCount A (insert t S) : ℝ) *
        ∏ p ∈ L, (residueCount p (insert t S) : ℝ) ∧
    ∑ t ∈ Icc 1 h \ S, (shiftCount A (insert t S) : ℝ) *
        ∏ p ∈ L, (residueCount p (insert t S) : ℝ) ≤
      (shiftCount A S * ∏ p ∈ L, (residueCount p S : ℝ)) *
        (density L * (h * (Nat.totient A / A) + A + 2 * #S * h * E)) := by
  obtain ⟨hs1, hs2⟩ := abs_le.1 (abs_sum_shiftCount_insert_sub_le hA h S)
  have hup := fun t => prod_residueCount_insert_le hL t S
  have hlow := fun t => le_prod_residueCount_insert hL t hLS
  have hW := (sum_prod_pairWeight_sub_one_le hL hS).trans
    (mul_le_mul_of_nonneg_left hLE (by positivity))
  have hW1 : ∀ t, 1 ≤ ∏ s ∈ S, pairWeight L s t := fun t =>
    one_le_prod₀ fun s _ => one_le_pairWeight hL s t
  have haQ : ∀ t, (shiftCount A (insert t S) : ℝ) ≤ shiftCount A S := fun t => by
    exact_mod_cast shiftCount_insert_le A t S
  have ha0 : ∀ t, (0 : ℝ) ≤ shiftCount A (insert t S) := fun t => Nat.cast_nonneg _
  have hQ : (0 : ℝ) ≤ shiftCount A S := Nat.cast_nonneg _
  have hl := (density_pos hL).le
  have hR : (0 : ℝ) ≤ ∏ p ∈ L, (residueCount p S : ℝ) := prod_nonneg fun p _ => Nat.cast_nonneg _
  have hX1 : ∑ t ∈ Icc 1 h \ S, (shiftCount A (insert t S) : ℝ) ≤
      ∑ t ∈ Icc 1 h, (shiftCount A (insert t S) : ℝ) :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun t _ _ => ha0 t
  have hX2 : ∑ t ∈ Icc 1 h, (shiftCount A (insert t S) : ℝ) ≤
      ∑ t ∈ Icc 1 h \ S, (shiftCount A (insert t S) : ℝ) + #S * shiftCount A S := by
    calc _ ≤ ∑ t ∈ Icc 1 h \ S ∪ S, (shiftCount A (insert t S) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg
            (by rw [sdiff_union_self_eq_union]; exact subset_union_left) fun t _ _ => ha0 t
      _ = _ := by
          rw [sum_union sdiff_disjoint,
            sum_congr (s₁ := S) rfl fun t ht => by rw [insert_eq_of_mem ht], sum_const,
            nsmul_eq_mul]
  generalize density L = l at *
  generalize ∏ p ∈ L, (residueCount p S : ℝ) = R at *
  constructor
  · calc _ = R * (l * (1 - ε)) * (shiftCount A S * (h * (Nat.totient A / A) - A - #S)) := by ring
      _ ≤ R * (l * (1 - ε)) * ∑ t ∈ Icc 1 h \ S, (shiftCount A (insert t S) : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hR (mul_nonneg hl (by linarith)))
      _ = ∑ t ∈ Icc 1 h \ S, (shiftCount A (insert t S) : ℝ) * (R * (l * (1 - ε))) := by
          rw [mul_comm, sum_mul]
      _ ≤ _ := by
          refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (le_trans ?_ (hlow t)) (ha0 t)
          gcongr
  · calc _ ≤ ∑ t ∈ Icc 1 h \ S, (shiftCount A (insert t S) : ℝ) *
          (R * (l * ∏ s ∈ S, pairWeight L s t)) := by
          gcongr with t _
          exact hup t
      _ ≤ ∑ t ∈ Icc 1 h \ S, R * l * (shiftCount A (insert t S) +
          shiftCount A S * (∏ s ∈ S, pairWeight L s t - 1)) := by
          refine sum_le_sum fun t _ => ?_
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (haQ t)
            (sub_nonneg.2 (hW1 t))) (mul_nonneg hR hl)
          linarith
      _ = R * l * (∑ t ∈ Icc 1 h \ S, (shiftCount A (insert t S) : ℝ) +
          shiftCount A S * ∑ t ∈ Icc 1 h \ S, (∏ s ∈ S, pairWeight L s t - 1)) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
      _ ≤ R * l * (shiftCount A S * (h * (Nat.totient A / A) + A) +
          shiftCount A S * (2 * #S * h * E)) := by
          have := mul_le_mul_of_nonneg_left hW hQ
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hR hl)
      _ = _ := by ring

/-- A further shift, on average, with the prime factors of `N` split at a threshold `z`. -/
private lemma sum_shiftCount_insert_bounds {N h z : ℕ} (hN : N ≠ 0) {S : Finset ℕ}
    (hS : ∀ s ∈ S, s ≤ h) {ε : ℝ} (hε : ε ≤ 1) (hSz : 2 * #S ≤ z)
    (hz : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, z ≤ p) →
      meanError P #S ≤ ε * density (Nat.primesBelow z) ∧ ∑ p ∈ P, 4 * #S / (p : ℝ) ^ 2 ≤ ε) :
    shiftCount N S * ((1 - ε) * (h * (Nat.totient N / N) - Nat.totient N / N *
        (((∏ p ∈ Nat.primesBelow z, p : ℕ) + #S) / density (Nat.primesBelow z)))) ≤
      ∑ t ∈ Icc 1 h \ S, (shiftCount N (insert t S) : ℝ) ∧
    ∑ t ∈ Icc 1 h \ S, (shiftCount N (insert t S) : ℝ) ≤
      shiftCount N S * (h * (Nat.totient N / N) + Nat.totient N / N *
        ((∏ p ∈ Nat.primesBelow z, p : ℕ) / density (Nat.primesBelow z)) +
          2 * #S * ε * (h * (Nat.totient N / N))) := by
  obtain ⟨P, hP⟩ : ∃ P, P = {p ∈ N.primeFactors | p < z} := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = {p ∈ N.primeFactors | ¬ p < z} := ⟨_, rfl⟩
  have hmP : ∀ p, p ∈ P ↔ p ∈ N.primeFactors ∧ p < z := fun p => by rw [hP, mem_filter]
  have hmL : ∀ p, p ∈ L ↔ p ∈ N.primeFactors ∧ z ≤ p := fun p => by rw [hL, mem_filter, not_lt]
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors ((hmP p).1 hp).1
  have hLp : ∀ p ∈ L, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors ((hmL p).1 hp).1
  have hLz : ∀ p ∈ L, z ≤ p := fun p hp => ((hmL p).1 hp).2
  have hPz : P ⊆ Nat.primesBelow z := fun p hp =>
    Nat.mem_primesBelow.2 ⟨((hmP p).1 hp).2, hPp p hp⟩
  have hA0 : ∏ p ∈ P, p ≠ 0 := prod_ne_zero_iff.2 fun p hp => (hPp p hp).ne_zero
  have hsplit : ∀ T, (shiftCount N T : ℝ) = (N / ∏ p ∈ N.primeFactors, p : ℕ) *
      (shiftCount (∏ p ∈ P, p) T * ∏ p ∈ L, (residueCount p T : ℝ)) := fun T => by
    rw [shiftCount_eq_prod hN, shiftCount_eq_prod hA0, Nat.primeFactors_prod hPp,
      Nat.div_self (Nat.pos_of_ne_zero hA0), one_mul, ← Nat.cast_prod, ← Nat.cast_mul,
      ← Nat.cast_mul, hP, hL, prod_filter_mul_prod_filter_not]
  have hρ : (Nat.totient N : ℝ) / N = density P * density L := by
    rw [totient_div_self hN, hP, hL, density, density, density, prod_filter_mul_prod_filter_not]
  have hAB : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ (∏ p ∈ Nat.primesBelow z, p : ℕ) := by
    exact_mod_cast prod_le_prod_of_subset_of_one_le hPz fun p hp _ =>
      (Nat.prime_of_mem_primesBelow hp).one_le
  have hζ0 : 0 < density (Nat.primesBelow z) :=
    density_pos fun p hp => Nat.prime_of_mem_primesBelow hp
  have hζ : density (Nat.primesBelow z) ≤ density P :=
    prod_le_prod_of_subset_of_le_one₀ hPz
      (fun p hp => (one_sub_inv_pos (Nat.prime_of_mem_primesBelow hp)).le)
      fun p _ _ => sub_le_self _ (by positivity)
  obtain ⟨hz1, hz2⟩ := hz L hLp hLz
  obtain ⟨hlow, hup⟩ := sum_mul_prod_insert_bounds hA0 hLp hS
    (fun p hp => hSz.trans (hLz p hp)) hε hz2 hz1
  rw [totient_div_self hA0, Nat.primeFactors_prod hPp] at hlow hup
  have hF : (0 : ℝ) ≤ shiftCount (∏ p ∈ P, p) S * ∏ p ∈ L, (residueCount p S : ℝ) := by
    positivity
  have hC : (0 : ℝ) ≤ (N / ∏ p ∈ N.primeFactors, p : ℕ) := Nat.cast_nonneg _
  have hε0 : 0 ≤ ε := (sum_nonneg fun p _ => by positivity).trans hz2
  have hl0 := density_pos hLp
  simp only [hsplit, ← mul_sum, hρ]
  generalize density L = l at *
  generalize density P = α at *
  generalize density (Nat.primesBelow z) = ζ at *
  have hl1 : l * ζ ≤ α * l := by rw [mul_comm α]; gcongr
  have hl2 : ∀ x y : ℝ, 0 ≤ x → x ≤ y → l * x ≤ α * l * (y / ζ) := fun x y hx hxy => by
    have h1 : l ≤ α * l / ζ := (le_div_iff₀ hζ0).2 hl1
    calc l * x ≤ α * l / ζ * y := mul_le_mul h1 hxy hx (hl0.le.trans h1)
      _ = α * l * (y / ζ) := by ring
  constructor
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left ?_ hF) hlow) hC
    have h1 := hl2 _ _ (by positivity) (add_le_add_left hAB (#S : ℝ))
    have h2 : 0 ≤ 1 - ε := by linarith
    calc _ ≤ (1 - ε) * (h * (α * l) - l * ((∏ p ∈ P, p : ℕ) + #S)) := by gcongr
      _ = _ := by ring
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hup.trans (mul_le_mul_of_nonneg_left ?_ hF)) hC
    have h1 := hl2 _ _ (by positivity) hAB
    have h2 : 2 * #S * h * ε * (l * ζ) ≤ 2 * #S * h * ε * (α * l) := by gcongr
    linarith

/-- If `φ(N) / N → 0` and `h φ(N) / N → c`, then summing over a further shift `t ∈ [1, h]`
multiplies `shiftCount N S` by `c + o(1)`, uniformly in the sets `S ⊆ [0, h]` of `q` shifts. -/
private lemma eventually_abs_sum_shiftCount_insert_sub_le {ι : Type*} {l : Filter ι} {N h : ι → ℕ}
    (hN : ∀ i, N i ≠ 0) (hρ : Tendsto (fun i => (Nat.totient (N i) : ℝ) / N i) l (𝓝 0)) {c : ℝ}
    (hc : Tendsto (fun i => h i * ((Nat.totient (N i) : ℝ) / N i)) l (𝓝 c)) (q : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ S : Finset ℕ, #S = q → (∀ s ∈ S, s ≤ h i) →
      |∑ t ∈ Icc 1 (h i) \ S, (shiftCount (N i) (insert t S) : ℝ) - c * shiftCount (N i) S| ≤
        δ * shiftCount (N i) S := by
  obtain ⟨ε, hε0, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * ((2 * q + 1) * (|c| + 1)) ≤ δ := by
    refine ⟨min 1 (δ / ((2 * q + 1) * (|c| + 1))), by positivity, min_le_left _ _, ?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  obtain ⟨z, hqz, hz⟩ := exists_threshold q hε0
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hc1 : ε * |c| < δ := by nlinarith [abs_nonneg c, mul_nonneg hq (abs_nonneg c)]
  have hc2 : 2 * q * ε * |c| < δ := by nlinarith [abs_nonneg c, mul_nonneg hq (abs_nonneg c)]
  have hlow := ((hc.sub (hρ.mul_const (((∏ p ∈ Nat.primesBelow z, p : ℕ) + q) /
    density (Nat.primesBelow z)))).const_mul (1 - ε)).eventually_const_lt
      (show c - δ < _ by nlinarith [le_abs_self c])
  have hup := ((hc.add (hρ.mul_const ((∏ p ∈ Nat.primesBelow z, p : ℕ) /
    density (Nat.primesBelow z)))).add (hc.const_mul (2 * q * ε))).eventually_lt_const
      (show _ < c + δ by
        have : 2 * q * ε * c ≤ 2 * q * ε * |c| := by gcongr; exact le_abs_self c
        linarith)
  filter_upwards [hlow, hup] with i hi1 hi2 S hS hSh
  subst hS
  obtain ⟨h1, h2⟩ := sum_shiftCount_insert_bounds (hN i) hSh hε1 hqz hz
  have h3 := mul_le_mul_of_nonneg_left hi1.le (Nat.cast_nonneg (α := ℝ) (shiftCount (N i) S))
  have h4 := mul_le_mul_of_nonneg_left hi2.le (Nat.cast_nonneg (α := ℝ) (shiftCount (N i) S))
  rw [abs_le]
  constructor <;> linarith

/-! ### Binomial moments -/

private lemma choose_card_filter (I : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    (#{t ∈ I | P t}).choose r = #{T ∈ powersetCard r I | ∀ t ∈ T, P t} := by
  rw [← card_powersetCard]
  congr 1
  ext T
  simp only [mem_powersetCard, mem_filter, subset_iff]
  exact ⟨fun ⟨h, hr⟩ => ⟨⟨fun t ht => (h ht).1, hr⟩, fun t ht => (h ht).2⟩,
    fun ⟨⟨h, hr⟩, hP⟩ => ⟨fun t ht => ⟨h ht, hP t ht⟩, hr⟩⟩

private lemma choose_succ_card_filter_mul (I : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) :
    (#{t ∈ I | P t}).choose (r + 1) * (r + 1) =
      ∑ T ∈ powersetCard r I with ∀ t ∈ T, P t, #{t ∈ I \ T | P t} := by
  rw [Nat.choose_succ_right_eq, choose_card_filter, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨hT, hP⟩ := mem_filter.1 hT
  obtain ⟨hTI, rfl⟩ := mem_powersetCard.1 hT
  rw [← card_sdiff_of_subset fun t ht => mem_filter.2 ⟨hTI ht, hP t ht⟩]
  congr 1
  ext t
  simp only [Finset.mem_sdiff, mem_filter]
  tauto

/-- The sum over the residues `b` coprime to `N` of the binomial coefficients `C(n, r)`, where `n`
is the number of `t ∈ [1, h]` with `b + t` coprime to `N`. -/
private def binomialMoment (N h r : ℕ) : ℕ :=
  ∑ b ∈ range N with b.Coprime N, (#{t ∈ Icc 1 h | (b + t).Coprime N}).choose r

private lemma binomialMoment_eq_sum (N h r : ℕ) :
    binomialMoment N h r = ∑ T ∈ powersetCard r (Icc 1 h), shiftCount N (insert 0 T) := by
  simp only [binomialMoment, choose_card_filter, shiftCount, forall_mem_insert, add_zero]
  simp only [card_filter, ite_and]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun T _ => sum_filter _ _

private lemma binomialMoment_succ_mul (N h r : ℕ) :
    binomialMoment N h (r + 1) * (r + 1) = ∑ T ∈ powersetCard r (Icc 1 h),
      ∑ t ∈ Icc 1 h \ insert 0 T, shiftCount N (insert t (insert 0 T)) := by
  have h0 : ∀ T : Finset ℕ, Icc 1 h \ insert 0 T = Icc 1 h \ T :=
    fun T => sdiff_insert_of_notMem (by simp) T
  rw [binomialMoment, sum_mul]
  simp only [choose_succ_card_filter_mul, h0]
  rw [sum_filter]
  simp only [sum_filter, card_filter, shiftCount, forall_mem_insert, add_zero]
  simp_rw [Finset.sum_comm (s := Icc 1 h \ _) (t := range N)]
  rw [Finset.sum_comm (t := range N)]
  refine sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · refine sum_congr rfl fun T _ => ?_
    split_ifs with hT
    · simp [eq_true hb, eq_true hT]
    · simp [eq_false hT]
  · simp [eq_false hb]

/-- If `φ(N) / N → 0` and `h φ(N) / N → c`, the binomial moments, divided by `φ(N)`, tend to those
of the Poisson law of mean `c`. -/
private lemma tendsto_binomialMoment {ι : Type*} {l : Filter ι} {N h : ι → ℕ}
    (hN : ∀ i, N i ≠ 0) (hρ : Tendsto (fun i => (Nat.totient (N i) : ℝ) / N i) l (𝓝 0)) {c : ℝ}
    (hc : Tendsto (fun i => h i * ((Nat.totient (N i) : ℝ) / N i)) l (𝓝 c)) (r : ℕ) :
    Tendsto (fun i => (binomialMoment (N i) (h i) r : ℝ) / Nat.totient (N i)) l
      (𝓝 (c ^ r / r.factorial)) := by
  induction r with
  | zero =>
    refine tendsto_const_nhds.congr fun i => ?_
    have h1 : (Nat.totient (N i) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero (hN i))).ne'
    have h2 : binomialMoment (N i) (h i) 0 = Nat.totient (N i) := by
      simp [binomialMoment, Nat.totient, Nat.coprime_comm]
    rw [h2, div_self h1]
    simp
  | succ r ih =>
    have h1 : (fun i => (binomialMoment (N i) (h i) (r + 1) : ℝ) / Nat.totient (N i) * (r + 1) -
        c * ((binomialMoment (N i) (h i) r : ℝ) / Nat.totient (N i))) =o[l]
          fun i => (binomialMoment (N i) (h i) r : ℝ) / Nat.totient (N i) := by
      refine Asymptotics.isLittleO_iff.2 fun δ hδ => ?_
      filter_upwards [eventually_abs_sum_shiftCount_insert_sub_le hN hρ hc (r + 1) hδ] with i hi
      have h2 : |(binomialMoment (N i) (h i) (r + 1) : ℝ) * (r + 1) -
          c * binomialMoment (N i) (h i) r| ≤ δ * binomialMoment (N i) (h i) r := by
        rw [binomialMoment_eq_sum _ _ r, ← Nat.cast_add_one, ← Nat.cast_mul,
          binomialMoment_succ_mul]
        push_cast
        rw [mul_sum, ← sum_sub_distrib, mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T hT => hi _ ?_ ?_)
        · obtain ⟨hTI, rfl⟩ := mem_powersetCard.1 hT
          exact card_insert_of_notMem fun h => by simpa using hTI h
        · intro s hs
          rcases mem_insert.1 hs with rfl | hs
          · exact Nat.zero_le _
          · exact (mem_Icc.1 ((mem_powersetCard.1 hT).1 hs)).2
      have h3 : (0 : ℝ) ≤ Nat.totient (N i) := Nat.cast_nonneg _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := (_ : ℝ) / _) (by positivity)]
      calc _ = |(binomialMoment (N i) (h i) (r + 1) : ℝ) * (r + 1) -
            c * binomialMoment (N i) (h i) r| / Nat.totient (N i) := by
            rw [← abs_of_nonneg h3, ← abs_div, abs_of_nonneg h3]
            congr 1
            ring
        _ ≤ δ * binomialMoment (N i) (h i) r / Nat.totient (N i) := by gcongr
        _ = _ := by ring
    have h2 := (Asymptotics.isLittleO_one_iff ℝ).1 (h1.trans_isBigO (ih.isBigO_one ℝ))
    have h3 := (h2.add (ih.const_mul c)).div_const ((r : ℝ) + 1)
    have h4 : (r : ℝ) + 1 ≠ 0 := by positivity
    refine (h3.congr fun i => ?_).trans_eq ?_
    · field_simp
      ring
    · congr 1
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring

/-! ### The exponential limit -/

/-- The Bonferroni inequalities for the indicator of `n = 0`. -/
private lemma alternating_sum_choose_bounds (n m : ℕ) :
    ∑ r ∈ range (2 * m + 2), (-1 : ℝ) ^ r * n.choose r ≤ (if n = 0 then 1 else 0) ∧
      (if n = 0 then 1 else 0) ≤ ∑ r ∈ range (2 * m + 1), (-1 : ℝ) ^ r * n.choose r := by
  cases n with
  | zero => simp [sum_range_succ' _ (2 * m), sum_range_succ' _ (2 * m + 1), Nat.choose_zero_succ]
  | succ n =>
    have h (j : ℕ) : ∑ r ∈ range (j + 1), (-1 : ℝ) ^ r * (n + 1).choose r =
        (-1) ^ j * n.choose j := by
      exact_mod_cast Int.alternating_sum_range_choose_eq_choose (n := n) (m := j)
    simp [h, pow_add, pow_mul]

/-- If `φ(N) / N → 0` and `h φ(N) / N → c`, the proportion of the residues `b` coprime to `N` for
which no `b + t`, `t ∈ [1, h]`, is coprime to `N` tends to `exp (-c)`. -/
private lemma tendsto_card_forall_not_coprime {ι : Type*} {l : Filter ι} {N h : ι → ℕ}
    (hN : ∀ i, N i ≠ 0) (hρ : Tendsto (fun i => (Nat.totient (N i) : ℝ) / N i) l (𝓝 0)) {c : ℝ}
    (hc : Tendsto (fun i => h i * ((Nat.totient (N i) : ℝ) / N i)) l (𝓝 c)) :
    Tendsto (fun i => (#{b ∈ range (N i) | b.Coprime (N i) ∧
      ∀ t ∈ Icc 1 (h i), ¬ (b + t).Coprime (N i)} : ℝ) / Nat.totient (N i)) l
      (𝓝 (Real.exp (-c))) := by
  have hser : Tendsto (fun j => ∑ r ∈ range j, (-1 : ℝ) ^ r * (c ^ r / r.factorial)) atTop
      (𝓝 (Real.exp (-c))) := by
    have h1 := (NormedSpace.expSeries_div_hasSum_exp (-c)).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at h1
    exact h1.congr fun j => sum_congr rfl fun r _ => by rw [neg_pow]; ring
  have hfin (j : ℕ) : Tendsto (fun i => ∑ r ∈ range j,
      (-1 : ℝ) ^ r * ((binomialMoment (N i) (h i) r : ℝ) / Nat.totient (N i))) l
      (𝓝 (∑ r ∈ range j, (-1 : ℝ) ^ r * (c ^ r / r.factorial))) :=
    tendsto_finsetSum _ fun r _ => (tendsto_binomialMoment hN hρ hc r).const_mul _
  have hsum (i : ι) (j : ℕ) : ∑ r ∈ range j,
      (-1 : ℝ) ^ r * ((binomialMoment (N i) (h i) r : ℝ) / Nat.totient (N i)) =
      (∑ b ∈ range (N i) with b.Coprime (N i), ∑ r ∈ range j,
        (-1 : ℝ) ^ r * (#{t ∈ Icc 1 (h i) | (b + t).Coprime (N i)}).choose r) /
          Nat.totient (N i) := by
    rw [Finset.sum_comm, sum_div]
    refine sum_congr rfl fun r _ => ?_
    rw [binomialMoment, ← mul_sum]
    push_cast
    ring
  have hcount (i : ι) : (#{b ∈ range (N i) | b.Coprime (N i) ∧
      ∀ t ∈ Icc 1 (h i), ¬ (b + t).Coprime (N i)} : ℝ) =
      ∑ b ∈ range (N i) with b.Coprime (N i),
        if #{t ∈ Icc 1 (h i) | (b + t).Coprime (N i)} = 0 then 1 else 0 := by
    rw [sum_boole, filter_filter]
    simp only [card_eq_zero, filter_eq_empty_iff]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨m, hm⟩ := ((hser.comp (tendsto_atTop_mono (fun m => (by omega : m ≤ 2 * m + 2))
      tendsto_id)).eventually_const_lt ha).exists
    filter_upwards [(hfin (2 * m + 2)).eventually_const_lt hm] with i hi
    refine hi.trans_le ?_
    rw [hsum, hcount]
    gcongr with b _
    exact (alternating_sum_choose_bounds _ m).1
  · obtain ⟨m, hm⟩ := ((hser.comp (tendsto_atTop_mono (fun m => (by omega : m ≤ 2 * m + 1))
      tendsto_id)).eventually_lt_const ha).exists
    filter_upwards [(hfin (2 * m + 1)).eventually_lt_const hm] with i hi
    refine lt_of_le_of_lt ?_ hi
    rw [hsum, hcount]
    gcongr with b _
    exact (alternating_sum_choose_bounds _ m).2

/-! ### Gaps of the list of reduced residues -/

/-- In an increasing list, the gaps at most `h` correspond to the entries followed by another entry
at distance at most `h`. -/
private lemma countP_gaps_le (h : ℕ) (L : List ℕ) (hL : L.Pairwise (· < ·)) :
    (List.zipWith (fun a b => b - a) L L.tail).countP (fun g => decide (g ≤ h)) =
      L.countP (fun a => decide (∃ t ∈ Icc 1 h, a + t ∈ L)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨ha, hL'⟩ := List.pairwise_cons.1 hL
    cases L with
    | nil => simp
    | cons b L =>
      have hb := (List.pairwise_cons.1 hL').1
      have hab : a < b := ha b List.mem_cons_self
      have h1 : (∃ t ∈ Icc 1 h, a + t ∈ a :: b :: L) ↔ b - a ≤ h := by
        constructor
        · rintro ⟨t, ht, hmem⟩
          rw [mem_Icc] at ht
          rcases List.mem_cons.1 hmem with h | hmem
          · omega
          rcases List.mem_cons.1 hmem with h | hmem
          · omega
          · have := hb _ hmem
            omega
        · intro h
          exact ⟨b - a, mem_Icc.2 ⟨by omega, h⟩, by simp [Nat.add_sub_cancel' hab.le]⟩
      have h2 : (b :: L).countP (fun x => decide (∃ t ∈ Icc 1 h, x + t ∈ a :: b :: L)) =
          (b :: L).countP (fun x => decide (∃ t ∈ Icc 1 h, x + t ∈ b :: L)) := by
        refine List.countP_congr fun x hx => ?_
        have := ha x hx
        simp only [decide_eq_true_eq]
        refine exists_congr fun t => and_congr_right fun _ => ?_
        rw [List.mem_cons (a := x + t) (b := a), or_iff_right (by omega)]
      have h3 := ih hL'
      rw [List.tail_cons] at h3 ⊢
      rw [List.zipWith_cons_cons, List.countP_cons, List.countP_cons, h2, h3]
      simp only [h1]

/-- Up to one, the number of gaps at most `h` is the number of the residues `b` coprime to `N` for
which some `b + t`, `t ∈ [1, h]`, is coprime to `N`. -/
private lemma abs_countP_coprimeGaps_sub_le {N : ℕ} (hN : 2 ≤ N) (h : ℕ) :
    |(((coprimeGaps N).countP fun g => decide (g ≤ h) : ℕ) : ℝ) - (Nat.totient N -
      #{b ∈ range N | b.Coprime N ∧ ∀ t ∈ Icc 1 h, ¬ (b + t).Coprime N})| ≤ 1 := by
  obtain ⟨V, hV⟩ : ∃ V, V = {a ∈ range N | a.Coprime N ∧
    ∃ t ∈ Icc 1 h, a + t < N ∧ (a + t).Coprime N} := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = {b ∈ range N | b.Coprime N ∧
    ∃ t ∈ Icc 1 h, (b + t).Coprime N} := ⟨_, rfl⟩
  have hmem : ∀ a, a ∈ coprimeResidues N ↔ a < N ∧ a.Coprime N := fun a => by
    rw [coprimeResidues, mem_sort, mem_filter, mem_Ico]
    refine ⟨fun ⟨h1, h2⟩ => ⟨h1.2, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨Nat.pos_of_ne_zero ?_, h1⟩, h2⟩⟩
    rintro rfl
    rw [Nat.coprime_zero_left] at h2
    omega
  have hcount : (coprimeGaps N).countP (fun g => decide (g ≤ h)) = #V := by
    rw [coprimeGaps, countP_gaps_le h (coprimeResidues N) (sortedLT_sort _).pairwise]
    simp only [hmem]
    rw [← Multiset.coe_countP, coprimeResidues, sort_eq, Multiset.countP_eq_card_filter,
      ← filter_val, card_val, hV]
    congr 1
    ext a
    have := hmem a
    rw [coprimeResidues, mem_sort] at this
    rw [mem_filter, this, mem_filter, mem_range, and_assoc]
  have hsplit : #U + #{b ∈ range N | b.Coprime N ∧ ∀ t ∈ Icc 1 h, ¬ (b + t).Coprime N} =
      Nat.totient N := by
    simp only [hU, ← filter_filter]
    rw [Nat.totient, ← card_filter_add_card_filter_not (s := {a ∈ range N | N.Coprime a})
      (fun b => ∃ t ∈ Icc 1 h, (b + t).Coprime N)]
    simp only [Nat.coprime_comm (m := N)]
    push Not
    rfl
  have h1 : #V ≤ #U := by
    rw [hV, hU]
    exact card_le_card <| monotone_filter_right _ fun a _ ⟨ha, t, ht, hat⟩ => ⟨ha, t, ht, hat.2⟩
  -- Only the largest residue `N - 1` can lack a successor below `N`.
  have h2 : #U ≤ #V + 1 := by
    refine (card_le_card (t := insert (N - 1) V) fun a ha => ?_).trans (card_insert_le _ _)
    simp only [hV, hU, mem_filter, mem_range, mem_insert, mem_Icc] at ha ⊢
    obtain ⟨haN, hac, t, ht, hat⟩ := ha
    rcases Nat.lt_or_ge (a + t) N with h3 | h3
    · exact Or.inr ⟨haN, hac, t, ht, h3, hat⟩
    rcases Nat.lt_or_ge a (N - 1) with h4 | h4
    · refine Or.inr ⟨haN, hac, N - 1 - a, by omega, by omega, ?_⟩
      rw [Nat.add_sub_cancel' h4.le]
      exact (Nat.coprime_self_sub_left (by omega)).2 (Nat.coprime_one_left N)
    · exact Or.inl (by omega)
  have h1' : (#V : ℝ) ≤ #U := by exact_mod_cast h1
  have h2' : (#U : ℝ) ≤ #V + 1 := by exact_mod_cast h2
  rw [hcount, ← hsplit, abs_le]
  push_cast
  constructor <;> linarith

/-! ### Products of the first primes -/

private lemma firstPrimesProduct_ne_zero (k : ℕ) : firstPrimesProduct k ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => (Nat.prime_nth_prime i).ne_zero

private lemma totient_div_firstPrimesProduct (k : ℕ) :
    (Nat.totient (firstPrimesProduct k) : ℝ) / firstPrimesProduct k =
      ∏ i ∈ range k, (1 - 1 / (Nat.nth Nat.Prime i : ℝ)) := by
  have hinj : Set.InjOn (Nat.nth Nat.Prime) (range k) :=
    (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn
  have h1 : (firstPrimesProduct k).primeFactors = (range k).image (Nat.nth Nat.Prime) := by
    rw [firstPrimesProduct, ← prod_image (f := fun p => p) hinj]
    refine Nat.primeFactors_prod fun p hp => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 hp
    exact Nat.prime_nth_prime i
  rw [totient_div_self (firstPrimesProduct_ne_zero k), h1, density, prod_image hinj]

private lemma tendsto_totient_div_firstPrimesProduct :
    Tendsto (fun k => (Nat.totient (firstPrimesProduct k) : ℝ) / firstPrimesProduct k) atTop
      (𝓝 0) := by
  have h1 : ¬ Summable fun i => 1 / (Nat.nth Nat.Prime i : ℝ) := by
    intro h
    refine Nat.Primes.not_summable_one_div ((h.comp_injective
      (i := fun p : Nat.Primes => Nat.count Nat.Prime p)
      fun p q hpq => Subtype.ext (Nat.count_injective p.2 q.2 hpq)).congr fun p => ?_)
    simp only [Function.comp, Nat.nth_count p.2]
  have h2 := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun i => by positivity).1 h1
  refine squeeze_zero (fun k => by positivity) (fun k => ?_)
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2)
  rw [totient_div_firstPrimesProduct, Function.comp, ← sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => (one_sub_inv_pos (Nat.prime_nth_prime i)).le)
    fun i _ => Real.one_sub_le_exp_neg _

private lemma le_totient_firstPrimesProduct (k : ℕ) :
    k ≤ Nat.totient (firstPrimesProduct k) := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    have h1 : Nat.nth Nat.Prime k ∣ firstPrimesProduct (k + 1) :=
      dvd_prod_of_mem _ (self_mem_range_succ k)
    have h2 := Nat.le_of_dvd
      (Nat.totient_pos.2 (Nat.pos_of_ne_zero (firstPrimesProduct_ne_zero _)))
      (Nat.totient_dvd_of_dvd h1)
    rw [Nat.totient_prime (Nat.prime_nth_prime k)] at h2
    have := Nat.add_two_le_nth_prime k
    omega

end Helpers

/-- **Exponential law for gaps between reduced residues of primorials.** For every real
$c \ge 0$, the proportion of indices $2 \le i \le \varphi(N_k)$ with
$a_i - a_{i-1} \le c N_k/\varphi(N_k)$, among $\varphi(N_k)$, tends to $1 - e^{-c}$ as
$k \to \infty$; here $N_k$ is the product of the first $k$ primes and, for $k \ge 1$,
$a_1 < \dots < a_{\varphi(N_k)}$ are the integers $1 \le a < N_k$ coprime to $N_k$ (at $k = 0$ there
are none, and the proportion is $0$).

Source: T. F. Bloom, Erdős Problems, Problem #235, https://www.erdosproblems.com/235 (page read 11
December 2026, in a stored copy of 28 November 2026), which attributes the exponential law to
Hooley. -/
theorem tendsto_gapProportion {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun k => gapProportion k c) atTop (𝓝 (1 - Real.exp (-c))) := by
  have hN := firstPrimesProduct_ne_zero
  have hρ := tendsto_totient_div_firstPrimesProduct
  have hφ : ∀ k, (0 : ℝ) < Nat.totient (firstPrimesProduct k) := fun k =>
    Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero (hN k)))
  have hN' : ∀ k, (0 : ℝ) < firstPrimesProduct k := fun k =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (hN k))
  have hh : Tendsto (fun k =>
      (⌊c * firstPrimesProduct k / Nat.totient (firstPrimesProduct k)⌋₊ : ℝ) *
        ((Nat.totient (firstPrimesProduct k) : ℝ) / firstPrimesProduct k)) atTop (𝓝 c) := by
    have h1 := (tendsto_nhdsWithin_iff.2
      ⟨hρ, Eventually.of_forall fun k => div_pos (hφ k) (hN' k)⟩).inv_tendsto_nhdsGT_zero
    refine ((tendsto_nat_floor_mul_div_atTop hc).comp h1).congr fun k => ?_
    simp only [Function.comp, Pi.inv_apply, inv_div, div_div_eq_mul_div, mul_div_assoc]
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_card_forall_not_coprime hN hρ hh)
  refine tendsto_of_tendsto_of_dist hlim (squeeze_zero' (Eventually.of_forall fun k => dist_nonneg)
    ?_ (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk' := le_totient_firstPrimesProduct k
  have h1 := abs_countP_coprimeGaps_sub_le (hk.trans (hk'.trans (Nat.totient_le _)))
    ⌊c * firstPrimesProduct k / Nat.totient (firstPrimesProduct k)⌋₊
  have h2 : gapProportion k c = ((coprimeGaps (firstPrimesProduct k)).countP (fun g => decide (g ≤
      ⌊c * firstPrimesProduct k / Nat.totient (firstPrimesProduct k)⌋₊)) : ℕ) /
        Nat.totient (firstPrimesProduct k) := by
    rw [gapProportion, List.countP_eq_length_filter]
    simp only [Nat.le_floor_iff (div_nonneg (mul_nonneg hc (hN' k).le) (hφ k).le), bind_pure_comp,
      List.map_eq_map, List.filter_map, List.length_map, Function.comp_def]
  rw [h2, dist_comm, Real.dist_eq, one_sub_div (hφ k).ne', ← sub_div, abs_div, abs_of_pos (hφ k)]
  calc _ ≤ 1 / (Nat.totient (firstPrimesProduct k) : ℝ) := by gcongr
    _ ≤ 1 / k := by gcongr

/--
**Limiting distribution of gaps between reduced residues of primorials.**
There is a function $F$, continuous on $[0, \infty)$, such that for every real $c \ge 0$ the
proportion of indices $2 \le i \le \varphi(N_k)$ with $a_i - a_{i-1} \le c N_k/\varphi(N_k)$, among
$\varphi(N_k)$, tends to $F(c)$ as $k \to \infty$; here $N_k$ is the product of the first $k$ primes
and, for $k \ge 1$, $a_1 < \dots < a_{\varphi(N_k)}$ are the integers $1 \le a < N_k$ coprime to
$N_k$ (at $k = 0$ there are none, and the proportion is $0$).

It asserts the proposition [Erdős Problem 235 (gaps between reduced residues of
primorials)](primorial-coprime-gap-distribution-conti.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #235, https://www.erdosproblems.com/235 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "Solved by Hooley [Ho65], who proved
  that these gaps have an exponential distribution [...]").
- C. Hooley, On the difference between consecutive numbers prime to n. II, Publ. Math. Debrecen
  12 (1965), 39–49, https://doi.org/10.5486/PMD.1965.12.1-4.06.
-/
public theorem primorialCoprimeGapDistributionContinuous_holds :
    primorialCoprimeGapDistributionContinuous :=
  ⟨fun c => 1 - Real.exp (-c), by fun_prop, fun _ hc => tendsto_gapProportion hc⟩

end MathlibExt.NumberTheory.PrimorialCoprimeGapDistributionErdosProblem235Wanted
