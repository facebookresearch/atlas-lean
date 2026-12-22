/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.Data.Finset.PeriodicCount
public import MathlibExt.Data.Set.Density

/-!
# Natural density of integers with exactly one divisor in an interval

For every natural number `m ≥ 3`, the density of positive integers with exactly one divisor in
`{2, …, m}` is at most the corresponding density for `{2, …, m - 1}`. We compute each density
by counting residues in a common period; omitting zero from the initial-segment count does not
change the limit. At a prime step, losses are controlled by comparing residues with zero and one
old divisors; for `m ≥ 7` we count disjoint sets whose unique old divisor is `2`, `3`, or `5`.
The proof thus avoids the prime-square recurrence in the source.

For `n = 3`, the same residue-count formula gives a strict dip at `m = 7` between `m = 6` and
`m = 8`. This refutes the claim that the sequence is unimodal on `m ≥ n + 2` for every `n ≥ 1`.

## References

* Stijn Cambie, *Resolution of Erdős' problems about unimodularity*, Journal of Number Theory
  280 (2026), 271–277, https://doi.org/10.1016/j.jnt.2025.08.014; Section 1 gives the `n = 3`
  counterexample. The monotonicity result appears as Theorem 1 in Section 2 of the preprint,
  https://arxiv.org/abs/2501.10333.
* Thomas F. Bloom, *Erdős Problems*, Problem 692, https://www.erdosproblems.com/692.

Source: T. F. Bloom, Erdős Problems, Problem #692, https://www.erdosproblems.com/692.
UnsolvedMath record UM-30006981 (`EP-692`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

open Finset Filter
open scoped Topology

namespace MathlibExt.NumberTheory.ExactlyOneDivisorDensityErdosProblem692Wanted

@[expose] public section

/-- The set of positive integers with exactly one divisor in the open interval `(n, m)`, i.e.
among `n + 1, …, m - 1`. -/
def exactlyOneDivisorIn (n m : ℕ) : Set ℕ :=
  {x | 0 < x ∧ ((Finset.Ioo n m).filter (· ∣ x)).card = 1}

/-- `δ₁(n, m)`: the natural density of `exactlyOneDivisorIn n m`, the limit of the proportion of
`x < N` in the set. The divisor test without the positivity condition is periodic modulo
`lcm(n + 1, …, m - 1)`, so its density exists. Excluding zero changes each count by at most one
and does not change the density. -/
noncomputable def deltaOne (n m : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop fun N : ℕ => ((exactlyOneDivisorIn n m ∩ Set.Iio N).ncard : ℝ) / N

/-- Cambie's positive case `n = 1`: `δ₁(1, m)` is non-increasing in `m ≥ 3`. -/
def exactlyOneDivisorDensityAntitoneAtOne : Prop :=
  ∀ m : ℕ, 3 ≤ m → deltaOne 1 (m + 1) ≤ deltaOne 1 m

/-- A sequence `f` is unimodal on `m ≥ a`: it increases (weakly) up to some index `M` and
decreases (weakly) from `M` on. -/
def UnimodalFrom (f : ℕ → ℝ) (a : ℕ) : Prop :=
  ∃ M : ℕ, (∀ m, a ≤ m → m < M → f m ≤ f (m + 1)) ∧ (∀ m, a ≤ m → M ≤ m → f (m + 1) ≤ f m)

/-- Erdős Problem 692, first question: for every `n ≥ 1` the sequence `δ₁(n, m)`, `m > n + 1`, is
unimodal. -/
def exactlyOneDivisorDensityUnimodal : Prop :=
  ∀ n : ℕ, 1 ≤ n → UnimodalFrom (deltaOne n) (n + 2)

end

end MathlibExt.NumberTheory.ExactlyOneDivisorDensityErdosProblem692Wanted

namespace MathlibExt.NumberTheory.ExactlyOneDivisorDensity

open ExactlyOneDivisorDensityErdosProblem692Wanted (exactlyOneDivisorIn deltaOne)

private def divisorsIn (n m x : ℕ) : Finset ℕ := (Ioo n m).filter (· ∣ x)

private theorem mem_divisorsIn {n m x d : ℕ} : d ∈ divisorsIn n m x ↔
    d ∈ Ioo n m ∧ d ∣ x := mem_filter

private theorem divisorsIn_mod {n m L : ℕ} (hL : ∀ d ∈ Ioo n m, d ∣ L) (x : ℕ) :
    divisorsIn n m (x % L) = divisorsIn n m x := by
  ext d
  simp only [mem_divisorsIn]
  by_cases hd : d ∈ Ioo n m
  · have he := (Nat.mod_modEq x L).of_dvd (hL d hd)
    simpa only [hd, true_and] using he.dvd_iff (dvd_refl d)
  · simp [hd]

private def countBelow (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℕ := ((range N).filter P).card

private theorem countBelow_mono {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {M N : ℕ} (hMN : M ≤ N) (hPQ : ∀ x, P x → Q x) :
    countBelow P M ≤ countBelow Q N := by
  apply card_le_card
  simp only [subset_iff, mem_filter, mem_range]
  exact fun x hx ↦ ⟨hx.1.trans_le hMN, hPQ x hx.2⟩

private theorem countBelow_pos_bounds (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    countBelow (fun x ↦ 0 < x ∧ P x) N ≤ countBelow P N ∧
    countBelow P N ≤ countBelow (fun x ↦ 0 < x ∧ P x) N + 1 := by
  refine ⟨countBelow_mono le_rfl (fun _ h ↦ h.2), ?_⟩
  let s := (range N).filter P
  have hs : (range N).filter (fun x ↦ 0 < x ∧ P x) = s.erase 0 := by
    ext x
    simp only [s, mem_filter, mem_erase, Nat.pos_iff_ne_zero]
    tauto
  change s.card ≤ ((range N).filter (fun x ↦ 0 < x ∧ P x)).card + 1
  rw [hs]
  by_cases h : 0 ∈ s
  · rw [card_erase_add_one h]
  · simp [erase_eq_of_notMem h]

/-- **Density of a periodic predicate on positive integers.** If `L > 0` and `P x` depends only
on `x % L`, the count of natural numbers `0 < x < N` satisfying `P`, divided by `N`, tends to
the fraction of all residues modulo `L` satisfying `P`. An incomplete period and the omission
of zero give bounded error. -/
public theorem tendsto_count_below_pos_div {P : ℕ → Prop} [DecidablePred P] {L : ℕ}
    (hL : 0 < L) (hP : ∀ x, P (x % L) ↔ P x) :
    Tendsto (fun N : ℕ ↦ (((range N).filter (fun x ↦ 0 < x ∧ P x)).card : ℝ) / N) atTop
      (𝓝 ((((range L).filter P).card : ℝ) / L)) := by
  change Tendsto (fun N : ℕ ↦ (countBelow (fun x ↦ 0 < x ∧ P x) N : ℝ) / N) atTop
    (𝓝 ((countBelow P L : ℝ) / L))
  let C := countBelow P L
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hfull (k : ℕ) : countBelow P (k * L) = k * C := card_filter_periodic L k hL P hP
  have herr := tendsto_const_div_atTop_nhds_zero_nat (C + 1 : ℝ)
  have hlim : Tendsto (fun _ : ℕ ↦ (C : ℝ) / L) atTop (𝓝 ((C : ℝ) / L)) :=
    tendsto_const_nhds
  have hbounds (N : ℕ) :
      (C : ℝ) / L * N - (C + 1) ≤ (countBelow (fun x ↦ 0 < x ∧ P x) N : ℝ) ∧
      (countBelow (fun x ↦ 0 < x ∧ P x) N : ℝ) ≤ (C : ℝ) / L * N + (C + 1) := by
    let q := N / L
    let D := countBelow (fun x ↦ 0 < x ∧ P x) N
    have hlo : q * L ≤ N := Nat.div_mul_le_self N L
    have hhi : N ≤ (q + 1) * L := by
      have hmod := Nat.mod_lt N hL
      have hdiv := Nat.div_add_mod N L
      rw [Nat.add_mul, one_mul]
      change N ≤ N / L * L + L
      rw [Nat.mul_comm L] at hdiv
      omega
    have hdlo : q * C ≤ D + 1 := by
      rw [← hfull]
      exact (countBelow_mono hlo (fun _ h ↦ h)).trans (countBelow_pos_bounds P N).2
    have hdhi : D ≤ (q + 1) * C := by
      rw [← hfull]
      exact countBelow_mono hhi (fun _ h ↦ h.2)
    have hmul (k : ℕ) : (C : ℝ) / L * ((k : ℝ) * L) = (k : ℝ) * C := by
      rw [mul_comm (k : ℝ), ← mul_assoc, div_mul_cancel₀ _ hL'.ne', mul_comm]
    have h₁ : (q : ℝ) * C ≤ (C : ℝ) / L * N := by
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlo) (by positivity)
    have h₂ : (C : ℝ) / L * N ≤ ((q : ℝ) + 1) * C := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← hmul]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hhi) (by positivity)
    have h₃ : (q : ℝ) * C ≤ (D : ℝ) + 1 := by exact_mod_cast hdlo
    have h₄ : (D : ℝ) ≤ ((q : ℝ) + 1) * C := by exact_mod_cast hdhi
    change _ ≤ (D : ℝ) ∧ (D : ℝ) ≤ _
    constructor <;> nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim.sub herr)
    (by simpa using hlim.add herr) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    apply (le_div_iff₀ (Nat.cast_pos.mpr hN)).2
    rw [sub_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
    exact (hbounds N).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).2
    rw [add_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
    exact (hbounds N).2

private theorem tendsto_exactlyOneDivisorIn (n m L : ℕ) (hL : 0 < L)
    (hperiod : ∀ d ∈ Ioo n m, d ∣ L) :
    Tendsto (fun N : ℕ ↦ ((exactlyOneDivisorIn n m ∩ Set.Iio N).ncard : ℝ) / N) atTop
      (𝓝 ((((range L).filter (fun x ↦ ((Ioo n m).filter (· ∣ x)).card = 1)).card : ℝ) / L)) := by
  have h := tendsto_count_below_pos_div (P := fun x ↦ (divisorsIn n m x).card = 1) hL
    (fun x ↦ by rw [divisorsIn_mod hperiod x])
  have hcard (N : ℕ) : (exactlyOneDivisorIn n m ∩ Set.Iio N).ncard =
      countBelow (fun x ↦ 0 < x ∧ (divisorsIn n m x).card = 1) N := by
    unfold countBelow
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    change (0 < x ∧ (divisorsIn n m x).card = 1) ∧ x < N ↔
      x ∈ (range N).filter (fun x ↦ 0 < x ∧ (divisorsIn n m x).card = 1)
    simp only [mem_filter, mem_range, and_comm]
  simp only [hcard]
  exact h

/-- **Density from a common period.** If `L > 0` is divisible by every natural number in `(n, m)`,
then `deltaOne n m` is the fraction of the `L` residues `0, …, L - 1` that have exactly one divisor
in `(n, m)`. The residue `0` is tested for divisibility like all other residues. -/
public theorem deltaOne_eq_residue_count_div (n m L : ℕ) (hL : 0 < L)
    (hperiod : ∀ d ∈ Ioo n m, d ∣ L) :
    deltaOne n m =
      (((range L).filter (fun x ↦ ((Ioo n m).filter (· ∣ x)).card = 1)).card : ℝ) / L := by
  exact (tendsto_exactlyOneDivisorIn n m L hL hperiod).limUnder_eq

/-- **The exactly-one-divisor density exists.** For any natural numbers `n` and `m`,
`deltaOne n m` is the natural density of the positive integers with exactly one divisor
in the open interval `(n, m)`. -/
public theorem hasDensity_exactlyOneDivisorIn (n m : ℕ) :
    (exactlyOneDivisorIn n m).HasDensity (deltaOne n m) := by
  let L := ∏ d ∈ Ioo n m, d
  have hL : 0 < L := prod_pos fun _ hd ↦ (Nat.zero_le n).trans_lt (mem_Ioo.mp hd).1
  have hperiod : ∀ d ∈ Ioo n m, d ∣ L := fun d hd ↦ dvd_prod_of_mem (fun i ↦ i) hd
  rw [deltaOne_eq_residue_count_div n m L hL hperiod]
  simpa only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter,
    Set.ncard_Iio_nat] using tendsto_exactlyOneDivisorIn n m L hL hperiod

private theorem interval_succ {m : ℕ} (hm : 1 < m) : Ioo 1 (m + 1) = insert m (Ioo 1 m) :=
  (Ioo_succ_right_eq_Ioc 1 m).trans (insert_right_Ioo hm).symm

private theorem card_divisorsIn_succ {m : ℕ} (hm : 1 < m) (x : ℕ) :
    (divisorsIn 1 (m + 1) x).card = (divisorsIn 1 m x).card + if m ∣ x then 1 else 0 := by
  unfold divisorsIn
  rw [interval_succ hm, filter_insert]
  split_ifs with hx
  · rw [card_insert_of_notMem (by simp)]
  · rw [Nat.add_zero]

/- A prime beyond the old interval does not alter any old divisibility test. -/
private theorem divisorsIn_mul_endpoint {m : ℕ} (hm : m.Prime) (x : ℕ) :
    divisorsIn 1 m (m * x) = divisorsIn 1 m x := by
  ext d
  simp only [mem_divisorsIn]
  by_cases hd : d ∈ Ioo 1 m
  · have hd' := mem_Ioo.mp hd
    have hcop : m.Coprime d := hm.coprime_iff_not_dvd.2 fun h ↦
      (Nat.le_of_dvd (by omega) h).not_gt hd'.2
    exact and_congr_right' ⟨hcop.symm.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h _⟩
  · simp [hd]

/- Multiplying an old-zero residue by an old prime produces exactly that one divisor. -/
private theorem divisorsIn_mul_prime_of_card_zero {m p x : ℕ} (hp : p.Prime) (hpm : p < m)
    (hx : (divisorsIn 1 m x).card = 0) : divisorsIn 1 m (p * x) = {p} := by
  have hnot (d : ℕ) (hd : d ∈ Ioo 1 m) (hdx : d ∣ x) : False := by
    have hempty := card_eq_zero.mp hx
    simpa [hempty] using (mem_divisorsIn.mpr ⟨hd, hdx⟩ : d ∈ divisorsIn 1 m x)
  ext d
  rw [mem_singleton, mem_divisorsIn]
  refine ⟨fun ⟨hd, hdx⟩ ↦ ?_, ?_⟩
  swap
  · rintro rfl
    exact ⟨mem_Ioo.mpr ⟨hp.one_lt, hpm⟩, dvd_mul_right _ _⟩
  by_contra hne
  by_cases hpd : p ∣ d
  · obtain ⟨e, rfl⟩ := hpd
    have he₁ : e ≠ 1 := fun h ↦ hne (by simp [h])
    have he₀ : e ≠ 0 := fun h ↦ by simp [h] at hd
    have he_le : e ≤ p * e := Nat.le_mul_of_pos_left _ hp.pos
    exact hnot e (mem_Ioo.mpr ⟨by omega, he_le.trans_lt (mem_Ioo.mp hd).2⟩)
      (Nat.dvd_of_mul_dvd_mul_left hp.pos hdx)
  · exact hnot d hd ((hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hdx)

/- In `30 * L` residues, the disjoint classes with unique divisor `2`, `3`, and `5` contain at
least `15`, `10`, and `6` periods' worth, respectively, of the old-zero residues. -/
private theorem count_zero_le_one {m L : ℕ} (hm : 5 < m) (hL : 0 < L)
    (hperiod : ∀ d ∈ Ioo 1 m, d ∣ L) :
    countBelow (fun x ↦ (divisorsIn 1 m x).card = 0) (30 * L) ≤
      countBelow (fun x ↦ (divisorsIn 1 m x).card = 1) (30 * L) := by
  let Z := countBelow (fun x ↦ (divisorsIn 1 m x).card = 0) L
  let S (p : ℕ) := (range (30 * L)).filter (fun x ↦ divisorsIn 1 m x = {p})
  have hscale (k : ℕ) : countBelow (fun x ↦ (divisorsIn 1 m x).card = 0) (k * L) = k * Z :=
    card_filter_periodic L k hL _ (fun x ↦ by rw [divisorsIn_mod hperiod])
  have hS {p k : ℕ} (hp : p.Prime) (hpm : p < m) (hpk : p * k = 30) : k * Z ≤ (S p).card := by
    have hdvd (x : ℕ) (hx : divisorsIn 1 m x = {p}) : p ∣ x :=
      (mem_divisorsIn.mp (show p ∈ divisorsIn 1 m x by simp [hx])).2
    rw [← hscale]
    change _ ≤ ((range (30 * L)).filter _).card
    rw [← hpk, mul_assoc, card_filter_multiples p (k * L) hp.pos _ hdvd]
    exact countBelow_mono le_rfl (fun _ hx ↦ divisorsIn_mul_prime_of_card_zero hp hpm hx)
  have hdis {p q : ℕ} (hpq : p ≠ q) : Disjoint (S p) (S q) := by
    refine disjoint_left.mpr fun x hx hy ↦ hpq ?_
    have he : ({p} : Finset ℕ) = {q} := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    simpa using he
  have hsub :
      S 2 ∪ (S 3 ∪ S 5) ⊆ (range (30 * L)).filter (fun x ↦ (divisorsIn 1 m x).card = 1) := by
    have single (p : ℕ) : S p ⊆ (range (30 * L)).filter (fun x ↦ (divisorsIn 1 m x).card = 1) := by
      intro x hx
      obtain ⟨hr, hs⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hr, by simp [hs]⟩
    exact union_subset (single 2) (union_subset (single 3) (single 5))
  have hcard : (S 2).card + ((S 3).card + (S 5).card) ≤
      countBelow (fun x ↦ (divisorsIn 1 m x).card = 1) (30 * L) := by
    have h := card_le_card hsub
    rwa [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdis (by decide), hdis (by decide)⟩),
      card_union_of_disjoint (hdis (by decide))] at h
  have h2 := hS (p := 2) (k := 15) (by decide) (by omega) (by decide)
  have h3 := hS (p := 3) (k := 10) (by decide) (by omega) (by decide)
  have h5 := hS (p := 5) (k := 6) (by decide) (by omega) (by decide)
  rw [hscale]
  omega

/- At a prime step, on the new multiples, replacing `m * x` by `x` reduces the number of gains
and losses to old-zero and old-one counts in the shorter interval. Off those multiples, the two
counts have exactly the same contributing residues. -/
private theorem count_one_succ_le_of_prime {m P : ℕ} (hm : m.Prime)
    (hcount : countBelow (fun x ↦ (divisorsIn 1 m x).card = 0) P ≤
      countBelow (fun x ↦ (divisorsIn 1 m x).card = 1) P) :
    countBelow (fun x ↦ (divisorsIn 1 (m + 1) x).card = 1) (m * P) ≤
      countBelow (fun x ↦ (divisorsIn 1 m x).card = 1) (m * P) := by
  let old := (range (m * P)).filter (fun x ↦ (divisorsIn 1 m x).card = 1)
  let new := (range (m * P)).filter (fun x ↦ (divisorsIn 1 (m + 1) x).card = 1)
  have hoff : new.filter (fun x ↦ ¬ m ∣ x) = old.filter (fun x ↦ ¬ m ∣ x) := by
    ext x
    by_cases hx : m ∣ x <;> simp [new, old, hx, card_divisorsIn_succ hm.one_lt]
  have hon : (new.filter (m ∣ ·)).card ≤ (old.filter (m ∣ ·)).card := by
    simp only [old, new, filter_filter]
    rw [card_filter_multiples m P hm.pos _ (fun _ hx ↦ hx.2),
      card_filter_multiples m P hm.pos _ (fun _ hx ↦ hx.2)]
    simpa [countBelow, card_divisorsIn_succ hm.one_lt, divisorsIn_mul_endpoint hm] using hcount
  change new.card ≤ old.card
  rw [← card_filter_add_card_filter_not (s := new) (m ∣ ·),
    ← card_filter_add_card_filter_not (s := old) (m ∣ ·), hoff]
  exact Nat.add_le_add_right hon _

private theorem count_one_succ_le_of_composite {m P : ℕ} (hm : 2 ≤ m) (hcomp : ¬ m.Prime) :
    countBelow (fun x ↦ (divisorsIn 1 (m + 1) x).card = 1) P ≤
      countBelow (fun x ↦ (divisorsIn 1 m x).card = 1) P := by
  obtain ⟨d, hd, hd₁, hdm⟩ := Nat.exists_dvd_of_not_prime2 hm hcomp
  apply countBelow_mono le_rfl
  intro x hx
  by_cases hmx : m ∣ x
  · have hmem : d ∈ divisorsIn 1 m x := mem_divisorsIn.mpr ⟨mem_Ioo.mpr ⟨hd₁, hdm⟩, hd.trans hmx⟩
    have hpos := card_pos.mpr ⟨d, hmem⟩
    rw [card_divisorsIn_succ (by omega), ite_eq_left hmx] at hx
    omega
  · simpa [card_divisorsIn_succ (by omega : 1 < m), hmx] using hx

private theorem deltaOne_succ_le_of_count {m L : ℕ} (hL : 0 < L)
    (hperiod : ∀ d ∈ Ioo 1 (m + 1), d ∣ L)
    (hcount : countBelow (fun x ↦ (divisorsIn 1 (m + 1) x).card = 1) L ≤
      countBelow (fun x ↦ (divisorsIn 1 m x).card = 1) L) : deltaOne 1 (m + 1) ≤ deltaOne 1 m := by
  rw [deltaOne_eq_residue_count_div 1 (m + 1) L hL hperiod,
    deltaOne_eq_residue_count_div 1 m L hL (fun d hd ↦
      have h := mem_Ioo.mp hd
      hperiod d (mem_Ioo.mpr ⟨h.1, by omega⟩))]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) (Nat.cast_nonneg _)

private theorem deltaOne_succ_le {m : ℕ} (hm : 3 ≤ m) : deltaOne 1 (m + 1) ≤ deltaOne 1 m := by
  have small3 : deltaOne 1 (3 + 1) ≤ deltaOne 1 3 :=
    deltaOne_succ_le_of_count (L := 6) (by decide) (by decide) (by decide)
  have small5 : deltaOne 1 (5 + 1) ≤ deltaOne 1 5 :=
    deltaOne_succ_le_of_count (L := 60) (by decide) (by decide) (by decide)
  obtain rfl | hm₃ := eq_or_ne m 3
  · exact small3
  obtain rfl | hm₅ := eq_or_ne m 5
  · exact small5
  let L := ∏ d ∈ Ioo 1 m, d
  have hL : 0 < L := prod_pos fun d hd ↦ (mem_Ioo.mp hd).1.trans' Nat.zero_lt_one
  have hperiod (d : ℕ) (hd : d ∈ Ioo 1 m) : d ∣ L := dvd_prod_of_mem (fun d ↦ d) hd
  have hperiod' (k : ℕ) (d : ℕ) (hd : d ∈ Ioo 1 (m + 1)) : d ∣ m * (k * L) := by
    rw [interval_succ (by omega), mem_insert] at hd
    rcases hd with rfl | hd
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hperiod d hd) _) _
  by_cases hp : m.Prime
  · have hm₄ : m ≠ 4 := fun h ↦ by subst m; exact (by decide : ¬ Nat.Prime 4) hp
    exact deltaOne_succ_le_of_count (mul_pos hp.pos (Nat.mul_pos (by decide) hL)) (hperiod' 30)
      (count_one_succ_le_of_prime hp (count_zero_le_one (by omega) hL hperiod))
  · exact deltaOne_succ_le_of_count (mul_pos (by omega : 0 < m) (Nat.mul_pos (by decide) hL))
      (hperiod' 1) (count_one_succ_le_of_composite (by omega) hp)

end MathlibExt.NumberTheory.ExactlyOneDivisorDensity

namespace MathlibExt.NumberTheory.ExactlyOneDivisorDensityErdosProblem692Wanted

/--
For every natural number `m ≥ 3`, `δ₁(1, m + 1) ≤ δ₁(1, m)`. This proves Cambie's `n = 1` case of
the first question in Erdős Problem 692.

Source: T. F. Bloom, Erdős Problems, Problem #692, https://www.erdosproblems.com/692;
resolution: S. Cambie, Resolution of Erdős' problems about unimodularity, arXiv:2501.10333 (2025),
Theorem 1, https://arxiv.org/abs/2501.10333.
-/
public theorem exactlyOneDivisorDensityAntitoneAtOne_holds :
    exactlyOneDivisorDensityAntitoneAtOne := by
  intro m hm
  exact ExactlyOneDivisorDensity.deltaOne_succ_le hm

set_option maxRecDepth 2048 in
/--
Cambie computed `δ₁(3, 6) = 7/20`, `δ₁(3, 7) = 1/3` and `δ₁(3, 8) = 38/105`, so
`δ₁(3, 7) < min(δ₁(3, 6), δ₁(3, 8))` and the sequence `(δ₁(3, m))_{m ≥ 5}` is not unimodal.

Source: T. F. Bloom, Erdős Problems, Problem #692, https://www.erdosproblems.com/692;
resolution: S. Cambie, Resolution of Erdős' problems about unimodularity, arXiv:2501.10333 (2025),
Section 1: δ₁(3, 6) = 7/20, δ₁(3, 7) = 1/3, δ₁(3, 8) = 38/105, so (δ₁(3, m))_{m ≥ 5} is not
unimodal, https://arxiv.org/abs/2501.10333.
-/
public theorem exactlyOneDivisorDensityUnimodal_refuted : ¬ exactlyOneDivisorDensityUnimodal := by
  have density_of_count (m L c : ℕ) (hL : 0 < L) (hperiod : ∀ d ∈ Ioo 3 m, d ∣ L)
      (hcount : ((range L).filter (fun x ↦ ((Ioo 3 m).filter (· ∣ x)).card = 1)).card = c) :
      deltaOne 3 m = (c : ℝ) / L := by
    rw [ExactlyOneDivisorDensity.deltaOne_eq_residue_count_div 3 m L hL hperiod, hcount]
  have h₆ := density_of_count 6 20 7 (by decide) (by decide) (by decide)
  have h₇ := density_of_count 7 60 20 (by decide) (by decide) (by decide)
  have h₈ := density_of_count 8 420 152 (by decide) (by decide) (by decide)
  intro h
  obtain ⟨M, hRise, hFall⟩ := h 3 (by decide)
  by_cases hM : 6 < M
  · have h67 : deltaOne 3 6 ≤ deltaOne 3 7 := hRise 6 (by decide) hM
    rw [h₆, h₇] at h67
    norm_num at h67
  · have h87 : deltaOne 3 8 ≤ deltaOne 3 7 := hFall 7 (by decide) (by omega)
    rw [h₇, h₈] at h87
    norm_num at h87

end MathlibExt.NumberTheory.ExactlyOneDivisorDensityErdosProblem692Wanted
