/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DivisorInDyadicInterval.Basic
import MathlibExt.NumberTheory.DivisorInDyadicInterval.Estimates
import MathlibExt.NumberTheory.DivisorInDyadicInterval.Upper
import MathlibExt.NumberTheory.ExactlyOneDivisorDensity
import MathlibExt.Data.Finset.PeriodicCount
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic

/-!
# Integers with exactly one divisor in `(n, 2n)`

The density `δ₁(n)` of the integers with exactly one divisor in `(n, 2n)` exists and, for large
`n`, is at least a positive constant times `(log n)^(-α) (log log n)^(-3/2)`, the order of the
density `δ(n)` of the integers with a divisor in `(n, 2n)`. So `δ₁(n) = o(δ(n))` fails
(Erdős Problem 446).

This lower bound is the case `r = 1` of Ford's theorem `δ_r(n) ≫_r δ(n)`, formalized here: K. Ford,
The distribution of integers with a divisor in a given interval, Ann. of Math. (2) 168 (2008),
367-433. This formalisation makes no claim of independence or priority.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DivisorInDyadicIntervalErdosProblem446Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #446, https://www.erdosproblems.com/446 (status
SOLVED). UnsolvedMath record UM-30006876 (`EP-446`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Densities are natural densities (`Set.HasDensity`, MathlibExt); they exist because membership
depends only on the residue modulo the product of the `d ∈ (n, 2n)`. The growth rate is Ford's `δ(n)
≍ (log n)^{-α} (log log n)^{-3/2}`, `α = 1 - (1 + log log 2)/log 2`. Ford counts divisors in `(n,
2n]`; the sets differ only on multiples of `2n`, of density `1/(2n) = o(δ(n))`. The second claim
quantifies over the density functions, so its refutation asserts that they exist. formal-conjectures
has no statement of this problem.
-/

open Asymptotics

/-- The integers with exactly one divisor in `(n, 2n)`. -/
def withOneDivisorIn (n : ℕ) : Set ℕ :=
  {m | ((Finset.Ioo n (2 * n)).filter (· ∣ m)).card = 1}

/-- Erdős Problem 446, second question: `δ₁(n) = o(δ(n))`, where `δ₁(n)` is the density of the
integers with exactly one divisor in `(n, 2n)`. -/
def exactlyOneDivisorDensityNegligible : Prop :=
  ∀ δ δ₁ : ℕ → ℝ, (∀ n, (withDivisorIn n).HasDensity (δ n)) →
    (∀ n, (withOneDivisorIn n).HasDensity (δ₁ n)) → δ₁ =o[Filter.atTop] δ

end MathlibExt.NumberTheory.DivisorInDyadicIntervalErdosProblem446Wanted

end

noncomputable section

namespace MathlibExt.NumberTheory.DivisorInDyadicInterval

open Finset Filter Real MeasureTheory
open scoped Topology
open DivisorInDyadicIntervalErdosProblem446Wanted
open ExactlyOneDivisorDensityErdosProblem692Wanted (deltaOne exactlyOneDivisorIn)
open Internal

/-! ### Points covered by exactly one divisor interval -/

/- `[log d - log 2, log d]` shrunk by `log 2 / 4` at both ends. -/
private def shrunk (d : ℕ) : Set ℝ := Set.Icc (log d - log 2 + log 2 / 4) (log d - log 2 / 4)

/- `[log d - log 2, log d]` widened by `log 2 / 4` at both ends. -/
private def widened (d : ℕ) : Set ℝ := Set.Ioo (log d - log 2 - log 2 / 4) (log d + log 2 / 4)

/- The points of the shrunk interval of a divisor of `a` in the widened interval of no other
divisor of `a`. -/
private def soleSet (a : ℕ) : Set ℝ :=
  ⋃ d ∈ a.divisors, (shrunk d \ ⋃ e ∈ a.divisors.erase d, widened e)

private def wideSet (a : ℕ) : Set ℝ := ⋃ d ∈ a.divisors, widened d

private def soleMeasure (a : ℕ) : ℝ := volume.real (soleSet a)

private lemma mem_soleSet {a : ℕ} {σ : ℝ} : σ ∈ soleSet a ↔
    ∃ d ∈ a.divisors, σ ∈ shrunk d ∧ ∀ e ∈ a.divisors, e ≠ d → σ ∉ widened e := by
  unfold soleSet
  constructor
  · intro h
    obtain ⟨d, hd, hσ⟩ := Set.mem_iUnion₂.mp h
    exact ⟨d, hd, hσ.1, fun e he hne hσe =>
      hσ.2 (Set.mem_iUnion₂.mpr ⟨e, mem_erase.mpr ⟨hne, he⟩, hσe⟩)⟩
  · rintro ⟨d, hd, hi, hn⟩
    refine Set.mem_iUnion₂.mpr ⟨d, hd, hi, fun h => ?_⟩
    obtain ⟨e, he, hσe⟩ := Set.mem_iUnion₂.mp h
    exact hn e (mem_erase.mp he).2 (mem_erase.mp he).1 hσe

private lemma mem_wideSet {a : ℕ} {σ : ℝ} : σ ∈ wideSet a ↔ ∃ d ∈ a.divisors, σ ∈ widened d := by
  simp only [wideSet, Set.mem_iUnion, exists_prop]

private lemma measurableSet_wideSet (a : ℕ) : MeasurableSet (wideSet a) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioo

private lemma measurableSet_soleSet (a : ℕ) : MeasurableSet (soleSet a) :=
  Finset.measurableSet_biUnion _ fun _ _ =>
    measurableSet_Icc.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioo)

private lemma soleSet_subset (a : ℕ) : soleSet a ⊆ wideSet a := by
  intro σ hσ
  obtain ⟨d, hd, hi, -⟩ := mem_soleSet.mp hσ
  simp only [shrunk, Set.mem_Icc] at hi
  have := Real.log_pos one_lt_two
  exact mem_wideSet.mpr ⟨d, hd, by simp only [widened, Set.mem_Ioo]; constructor <;> linarith⟩

private lemma volume_wideSet_ne_top (a : ℕ) : volume (wideSet a) ≠ ⊤ :=
  ((measure_biUnion_finset_le _ _).trans_lt
    (ENNReal.sum_lt_top.mpr fun _ _ => by simp [widened])).ne

private lemma volume_soleSet_ne_top (a : ℕ) : volume (soleSet a) ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_wideSet_ne_top a) (measure_mono (soleSet_subset a))

private lemma soleMeasure_nonneg (a : ℕ) : 0 ≤ soleMeasure a := measureReal_nonneg

private lemma soleMeasure_le (a : ℕ) : soleMeasure a ≤ a.divisors.card * (log 2 / 2) := by
  have hsub : soleSet a ⊆ ⋃ d ∈ a.divisors, shrunk d := by
    intro σ hσ
    obtain ⟨d, hd, hi, -⟩ := mem_soleSet.mp hσ
    exact Set.mem_iUnion₂.mpr ⟨d, hd, hi⟩
  have hfin : volume (⋃ d ∈ a.divisors, shrunk d) ≠ ⊤ :=
    ((measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ => by simp [shrunk])).ne
  have hl := Real.log_pos one_lt_two
  have hone (d : ℕ) : volume.real (shrunk d) = log 2 / 2 := by
    rw [shrunk, Real.volume_real_Icc, max_eq_left (by linarith)]
    ring
  calc soleMeasure a ≤ volume.real (⋃ d ∈ a.divisors, shrunk d) := measureReal_mono hsub hfin
    _ ≤ ∑ d ∈ a.divisors, volume.real (shrunk d) := measureReal_biUnion_finset_le _ _
    _ = a.divisors.card * (log 2 / 2) := by
      rw [sum_congr rfl fun d _ => hone d, sum_const, nsmul_eq_mul]

private lemma soleMeasure_one : soleMeasure 1 = log 2 / 2 := by
  have h : soleSet 1 = shrunk 1 := by
    ext σ
    rw [mem_soleSet]
    simp
  have hl := Real.log_pos one_lt_two
  rw [soleMeasure, h, shrunk, Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

/- A point at distance strictly less than `log 2 / 4` from a point of `soleSet a` lies in
`(log d - log 2, log d)` for exactly one divisor `d` of `a`. -/
private lemma window {a : ℕ} {σ τ : ℝ} (hσ : σ ∈ soleSet a) (hτ : |τ - σ| < log 2 / 4) :
    ∃ d₀ ∈ a.divisors, ∀ d ∈ a.divisors, (log d - log 2 < τ ∧ τ < log d ↔ d = d₀) := by
  obtain ⟨d₀, hd₀, hi, hn⟩ := mem_soleSet.mp hσ
  simp only [shrunk, Set.mem_Icc] at hi
  rw [abs_lt] at hτ
  refine ⟨d₀, hd₀, fun d hd => ⟨fun ⟨h3, h4⟩ => ?_, fun h => ?_⟩⟩
  · by_contra hne
    exact hn d hd hne (by simp only [widened, Set.mem_Ioo]; constructor <;> linarith)
  · subst h
    constructor <;> linarith

private lemma divisors_mul_prime {a p f : ℕ} (ha : a ≠ 0) (hp : p.Prime)
    (hf : f ∈ (a * p).divisors) : f ∈ a.divisors ∨ ∃ e ∈ a.divisors, f = p * e := by
  have hfd := Nat.dvd_of_mem_divisors hf
  by_cases hpf : p ∣ f
  · obtain ⟨e, rfl⟩ := hpf
    refine Or.inr ⟨e, Nat.mem_divisors.mpr ⟨?_, ha⟩, rfl⟩
    rw [mul_comm a p] at hfd
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos hfd
  · exact Or.inl (Nat.mem_divisors.mpr
      ⟨(hp.coprime_iff_not_dvd.mpr hpf).symm.dvd_of_dvd_mul_right hfd, ha⟩)

private lemma log_mul_nat {p e : ℕ} (hp : p ≠ 0) (he : e ≠ 0) :
    log ((p * e : ℕ) : ℝ) = log p + log e := by
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp) (by exact_mod_cast he)]

/- Adjoining a prime: the two copies of `soleSet a` lose at most the overlaps of the widened
intervals. -/
private lemma soleMeasure_mul_ge {a p : ℕ} (ha : a ≠ 0) (hp : p.Prime) :
    2 * soleMeasure a - 2 * ∑ d ∈ a.divisors, ∑ e ∈ a.divisors,
      volume.real (widened d ∩ (fun t : ℝ => t + -log p) ⁻¹' widened e) ≤
      soleMeasure (a * p) := by
  set T : ℝ → ℝ := fun t => t + -log p with hT
  have hTm : Measurable T := measurable_add_const _
  have hap : a * p ≠ 0 := mul_ne_zero ha hp.ne_zero
  have hp0 : p ≠ 0 := hp.ne_zero
  have hne (d : ℕ) (hd : d ∈ a.divisors) : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  set A := soleSet a \ T ⁻¹' wideSet a with hA
  set B := T ⁻¹' soleSet a \ wideSet a with hB
  have hAsub : A ⊆ soleSet (a * p) := by
    rintro σ ⟨hσ, hσT⟩
    obtain ⟨d, hd, hdi, hdn⟩ := mem_soleSet.mp hσ
    refine mem_soleSet.mpr ⟨d, Nat.mem_divisors.mpr
      ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hd) p, hap⟩, hdi, fun f hf hfd hσf => ?_⟩
    rcases divisors_mul_prime ha hp hf with hf' | ⟨e, he, rfl⟩
    · exact hdn f hf' hfd hσf
    · refine hσT (mem_wideSet.mpr ⟨e, he, ?_⟩)
      simp only [widened, Set.mem_Ioo, log_mul_nat hp0 (hne e he), hT] at hσf ⊢
      constructor <;> linarith [hσf.1, hσf.2]
  have hBsub : B ⊆ soleSet (a * p) := by
    rintro σ ⟨hσ, hσo⟩
    rw [Set.mem_preimage] at hσ
    obtain ⟨d, hd, hdi, hdn⟩ := mem_soleSet.mp hσ
    refine mem_soleSet.mpr ⟨p * d, Nat.mem_divisors.mpr ⟨?_, hap⟩, ?_, fun f hf hfd hσf => ?_⟩
    · rw [mul_comm a p]
      exact Nat.mul_dvd_mul_left p (Nat.dvd_of_mem_divisors hd)
    · simp only [shrunk, Set.mem_Icc, log_mul_nat hp0 (hne d hd), hT] at hdi ⊢
      constructor <;> linarith [hdi.1, hdi.2]
    · rcases divisors_mul_prime ha hp hf with hf' | ⟨e, he, rfl⟩
      · exact hσo (mem_wideSet.mpr ⟨f, hf', hσf⟩)
      · have hed : e ≠ d := fun h => hfd (by rw [h])
        refine hdn e he hed ?_
        simp only [widened, Set.mem_Ioo, log_mul_nat hp0 (hne e he), hT] at hσf ⊢
        constructor <;> linarith [hσf.1, hσf.2]
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro σ ⟨hσA, -⟩ ⟨-, hσB⟩
    exact hσB (soleSet_subset a hσA)
  have hBm : MeasurableSet B := (hTm (measurableSet_soleSet a)).diff (measurableSet_wideSet a)
  have hpre (S : Set ℝ) : volume (T ⁻¹' S) = volume S := measure_preimage_add_right _ _ _
  have hWf := volume_wideSet_ne_top a
  have hSf := volume_soleSet_ne_top a
  have hAf : volume A ≠ ⊤ := ne_top_of_le_ne_top hSf (measure_mono Set.sdiff_subset)
  have hBf : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hpre]; exact hSf) (measure_mono Set.sdiff_subset)
  have hU : volume.real A + volume.real B ≤ soleMeasure (a * p) := by
    rw [← measureReal_union hdisj hBm hAf hBf]
    exact measureReal_mono (Set.union_subset hAsub hBsub) (volume_soleSet_ne_top _)
  have hsum : volume.real (wideSet a ∩ T ⁻¹' wideSet a) ≤ ∑ d ∈ a.divisors, ∑ e ∈ a.divisors,
      volume.real (widened d ∩ T ⁻¹' widened e) := by
    change volume.real ((⋃ d ∈ a.divisors, widened d) ∩ T ⁻¹' (⋃ e ∈ a.divisors, widened e)) ≤ _
    rw [Set.iUnion₂_inter]
    refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun d _ => ?_)
    rw [Set.preimage_iUnion₂, Set.inter_iUnion₂]
    exact measureReal_biUnion_finset_le _ _
  have hWW : volume (wideSet a ∩ T ⁻¹' wideSet a) ≠ ⊤ :=
    ne_top_of_le_ne_top hWf (measure_mono Set.inter_subset_left)
  have h1 := measureReal_inter_add_sdiff (μ := volume) (s := soleSet a)
    (hTm (measurableSet_wideSet a)) hSf
  have h2 := measureReal_inter_add_sdiff (μ := volume) (s := T ⁻¹' soleSet a)
    (measurableSet_wideSet a) (by rw [hpre]; exact hSf)
  have h3 : volume.real (T ⁻¹' soleSet a) = soleMeasure a := congrArg ENNReal.toReal (hpre _)
  have h4 : volume.real (soleSet a ∩ T ⁻¹' wideSet a) ≤
      volume.real (wideSet a ∩ T ⁻¹' wideSet a) :=
    measureReal_mono (Set.inter_subset_inter_left _ (soleSet_subset a)) hWW
  have h5 : volume.real (T ⁻¹' soleSet a ∩ wideSet a) ≤
      volume.real (wideSet a ∩ T ⁻¹' wideSet a) := by
    rw [Set.inter_comm]
    exact measureReal_mono (Set.inter_subset_inter_right _
      (Set.preimage_mono (soleSet_subset a))) hWW
  rw [h3] at h2
  change volume.real (soleSet a ∩ T ⁻¹' wideSet a) + volume.real A = soleMeasure a at h1
  change volume.real (T ⁻¹' soleSet a ∩ wideSet a) + volume.real B = soleMeasure a at h2
  linarith

private lemma exists_cell {d : ℕ} (hd : d ≠ 0) {x : ℝ} (h1 : log d - log 2 / 4 < x)
    (h2 : x < log d + log 2 + log 2 / 4) : ∃ i ∈ range 3, x ∈ cell (2 ^ i * d) := by
  have hl (i : ℕ) : log ((2 ^ i * d : ℕ) : ℝ) = i * log 2 + log d := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity)
      (by exact_mod_cast hd), Real.log_pow]
  have h2l := Real.log_pos one_lt_two
  simp only [cell, Set.mem_Ico, hl]
  rcases lt_or_ge x (log d) with hx | hx
  · exact ⟨0, by simp, by push_cast; constructor <;> linarith⟩
  rcases lt_or_ge x (log d + log 2) with hx' | hx'
  · exact ⟨1, by simp, by push_cast; constructor <;> linarith⟩
  · exact ⟨2, by simp, by push_cast; constructor <;> linarith⟩

/- After translation by `log 2`, the overlap of two widened intervals is covered by nine overlaps
of plain ones. -/
private lemma volume_widened_inter_le {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (p : ℕ) :
    volume.real (widened d ∩ (fun t : ℝ => t + -log p) ⁻¹' widened e) ≤
      ∑ i ∈ range 3, ∑ j ∈ range 3, volume.real (common (2 ^ i * d) (2 ^ j * e) p) := by
  set S := widened d ∩ (fun t : ℝ => t + -log p) ⁻¹' widened e
  have hS : volume.real ((fun t : ℝ => t + -log 2) ⁻¹' S) = volume.real S :=
    congrArg ENNReal.toReal (measure_preimage_add_right _ _ _)
  have hsub : (fun t : ℝ => t + -log 2) ⁻¹' S ⊆
      ⋃ i ∈ range 3, ⋃ j ∈ range 3, common (2 ^ i * d) (2 ^ j * e) p := by
    rintro t ⟨h1, h2⟩
    simp only [widened, Set.mem_Ioo, Set.mem_preimage] at h1 h2
    obtain ⟨i, hi, hti⟩ := exists_cell hd (x := t) (by linarith [h1.1]) (by linarith [h1.2])
    obtain ⟨j, hj, htj⟩ :=
      exists_cell he (x := t + -log p) (by linarith [h2.1]) (by linarith [h2.2])
    exact Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_iUnion₂.mpr ⟨j, hj, hti, htj⟩⟩
  have hfin : volume (⋃ i ∈ range 3, ⋃ j ∈ range 3, common (2 ^ i * d) (2 ^ j * e) p) ≠ ⊤ := by
    refine ne_of_lt ((measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.mpr fun i _ => ?_))
    refine (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun j _ => ?_)
    refine (measure_mono (μ := volume)
      (show common (2 ^ i * d) (2 ^ j * e) p ⊆ cell (2 ^ i * d) from
        Set.inter_subset_left)).trans_lt ?_
    simp [cell]
  rw [← hS]
  refine (measureReal_mono hsub hfin).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun i _ => ?_)
  exact measureReal_biUnion_finset_le _ _

/-! ### The block step and the sum over squarefree products -/

private lemma sole_step (s P : Finset ℕ) (g : ℕ → ℝ) (ε : ℝ) (i : ℕ) (hε : 0 < ε)
    (hs : ∀ p ∈ s, Nat.Prime p) (hp : ∀ p ∈ P, Nat.Prime p)
    (hb : ∀ p ∈ P, 300 / ε * 2 ^ i ≤ log p) (hg : ∀ p, 0 ≤ g p)
    (hle : ∀ p ∈ P, g p ≤ (p : ℝ)⁻¹) (h : ∑ p ∈ P, g p = log 2) :
    log 2 * (2 * soleMeasure (baseProd s) / 2 ^ s.card - ε * 2 ^ s.card / 2 ^ i) ≤
      ∑ p ∈ P \ s, g p * (2 * soleMeasure (baseProd (insert p s)) / 2 ^ (insert p s).card) := by
  set Y := 300 / ε * 2 ^ i with hYdef
  set a := baseProd s with hadef
  have hW : (0 : ℝ) < 2 ^ s.card := by positivity
  have hY : 0 < Y := by positivity
  have hl2 := Real.log_pos one_lt_two
  have hl2' := Real.log_two_gt_d9
  have ha0 : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero
  have hd : (a.divisors.card : ℝ) = 2 ^ s.card := by exact_mod_cast baseProd_divisors hs
  have hM : soleMeasure a ≤ 2 ^ s.card * (log 2 / 2) := hd ▸ soleMeasure_le a
  have hM0 := soleMeasure_nonneg a
  set O : ℕ → ℝ := fun p => ∑ d ∈ a.divisors, ∑ e ∈ a.divisors,
    volume.real (widened d ∩ (fun t : ℝ => t + -log p) ⁻¹' widened e) with hOdef
  have hO0 (p : ℕ) : 0 ≤ O p := sum_nonneg fun _ _ => sum_nonneg fun _ _ => measureReal_nonneg
  have hOsum : ∑ p ∈ P, g p * O p ≤ (2 ^ s.card) ^ 2 * (72 / Y) := by
    calc ∑ p ∈ P, g p * O p
        = ∑ d ∈ a.divisors, ∑ e ∈ a.divisors, ∑ p ∈ P, g p *
            volume.real (widened d ∩ (fun t : ℝ => t + -log p) ⁻¹' widened e) := by
          simp only [hOdef, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun d _ => sum_comm
      _ ≤ ∑ d ∈ a.divisors, ∑ e ∈ a.divisors, (72 / Y) := by
          refine sum_le_sum fun d hd' => sum_le_sum fun e he' => ?_
          have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd').ne'
          have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors he').ne'
          calc ∑ p ∈ P, g p * volume.real (widened d ∩ (fun t : ℝ => t + -log p) ⁻¹' widened e)
              ≤ ∑ p ∈ P, g p * ∑ i ∈ range 3, ∑ j ∈ range 3,
                  volume.real (common (2 ^ i * d) (2 ^ j * e) p) :=
                sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
                  (volume_widened_inter_le hd0 he0 p) (hg p)
            _ = ∑ i ∈ range 3, ∑ j ∈ range 3, ∑ p ∈ P, g p *
                  volume.real (common (2 ^ i * d) (2 ^ j * e) p) := by
                simp only [mul_sum]
                rw [sum_comm]
                exact sum_congr rfl fun i _ => sum_comm
            _ ≤ ∑ i ∈ range 3, ∑ j ∈ range 3, 8 / Y :=
                sum_le_sum fun i _ => sum_le_sum fun j _ =>
                  common_sum_le _ _ P Y hY hp hb g hg hle
            _ = 72 / Y := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
      _ = (2 ^ s.card) ^ 2 * (72 / Y) := by
          rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hd]; ring
  have hrem := remaining_weight P s g Y hY hp hb hle h
  have hterm : ∀ p ∈ P \ s, g p * (2 * soleMeasure a - 2 * O p) / 2 ^ s.card ≤
      g p * (2 * soleMeasure (baseProd (insert p s)) / 2 ^ (insert p s).card) := by
    intro p hp'
    obtain ⟨hpP, hps⟩ := mem_sdiff.mp hp'
    have hins : baseProd (insert p s) = a * p := by
      rw [hadef]
      unfold baseProd DisjointUnitSums.label
      rw [prod_insert hps, mul_comm]
    rw [hins, card_insert_of_notMem hps, pow_succ]
    have h1 := soleMeasure_mul_ge ha0 (hp p hpP)
    have h2 : g p * (2 * soleMeasure a - 2 * O p) ≤ g p * soleMeasure (a * p) :=
      mul_le_mul_of_nonneg_left h1 (hg p)
    calc g p * (2 * soleMeasure a - 2 * O p) / 2 ^ s.card
        ≤ g p * soleMeasure (a * p) / 2 ^ s.card := div_le_div_of_nonneg_right h2 hW.le
      _ = g p * (2 * soleMeasure (a * p) / (2 ^ s.card * 2)) := by field_simp
  have hsplit : ∑ p ∈ P \ s, g p * (2 * soleMeasure a - 2 * O p) / 2 ^ s.card =
      (2 * soleMeasure a * ∑ p ∈ P \ s, g p - 2 * ∑ p ∈ P \ s, g p * O p) / 2 ^ s.card := by
    rw [← sum_div, mul_sum, mul_sum, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun p _ => by ring
  have hO' : ∑ p ∈ P \ s, g p * O p ≤ (2 ^ s.card) ^ 2 * (72 / Y) :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ =>
      mul_nonneg (hg p) (hO0 p)).trans hOsum
  have hG : log 2 - 2 ^ s.card / Y ≤ ∑ p ∈ P \ s, g p := by linarith
  have hYi : 1 / Y = ε / (300 * 2 ^ i) := by rw [hYdef]; field_simp
  have hu : (0 : ℝ) < 2 ^ i := by positivity
  refine le_trans ?_ (sum_le_sum hterm)
  rw [hsplit, le_div_iff₀ hW]
  have hm1 : 2 * soleMeasure a * (log 2 - 2 ^ s.card / Y) ≤
      2 * soleMeasure a * ∑ p ∈ P \ s, g p := mul_le_mul_of_nonneg_left hG (by positivity)
  have key : 2 * soleMeasure a * (2 ^ s.card / Y) + 2 * ((2 ^ s.card) ^ 2 * (72 / Y)) ≤
      log 2 * (ε * 2 ^ s.card / 2 ^ i) * 2 ^ s.card := by
    have e1 : 2 * soleMeasure a * (2 ^ s.card / Y) + 2 * ((2 ^ s.card) ^ 2 * (72 / Y)) =
        (2 * soleMeasure a + 144 * 2 ^ s.card) * 2 ^ s.card * (1 / Y) := by ring
    have e2 : log 2 * (ε * 2 ^ s.card / 2 ^ i) * 2 ^ s.card =
        (300 * log 2 * 2 ^ s.card) * 2 ^ s.card * (ε / (300 * 2 ^ i)) := by
      field_simp
    rw [e1, e2, hYi]
    have hpos : 0 ≤ 2 ^ s.card * (ε / (300 * 2 ^ i)) := by positivity
    have : 2 * soleMeasure a + 144 * 2 ^ s.card ≤ 300 * log 2 * 2 ^ s.card := by nlinarith
    nlinarith
  have e3 : log 2 * (2 * soleMeasure a / 2 ^ s.card - ε * 2 ^ s.card / 2 ^ i) * 2 ^ s.card =
      2 * soleMeasure a * log 2 - log 2 * (ε * 2 ^ s.card / 2 ^ i) * 2 ^ s.card := by
    field_simp
  rw [e3]
  nlinarith

private lemma sole_sum_ge : ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∃ T : Finset (Finset ℕ),
    (∀ s ∈ T, (∀ p ∈ s, p.Prime) ∧ 4 * log (baseProd s) ≤ log t) ∧
    c * shape t ≤ ∑ s ∈ T, soleMeasure (baseProd s) / baseProd s := by
  obtain ⟨B, ε, hB, hε, hl⟩ := block_lower
  obtain ⟨C, _, hc⟩ := primeMass_bounds
  obtain ⟨a, ha, hb⟩ := ((eventually_ge_atTop 2).and
    (primeMass_top.eventually (eventually_ge_atTop (log (300 / ε) + C)))).exists
  obtain ⟨q, hq0, hq⟩ := partition_from ha
  obtain ⟨A, hA, hsize⟩ := hq.size
  obtain ⟨g, hg, hle, he⟩ := hq.weight
  have hP := primeBlock_sep hq.incr
  have hp := primeBlock_prime q
  have hlow (i p : ℕ) (hm : p ∈ primeBlock q i) : 300 / ε * 2 ^ i ≤ log p := by
    have h1 := hq.large (by positivity : 0 < 300 / ε) (fun t ht => (hc t ht).2)
      (by rwa [hq0]) i
    have hqi : 2 ≤ q i := hq.initial.trans (hq.incr.monotone (Nat.zero_le i))
    exact h1.trans (log_le_log (by exact_mod_cast (show 0 < q i by omega))
      (Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp hm).1).1))
  obtain ⟨K, hK, hk⟩ := lower_scale (max 2 (4 * A * B)) (le_max_left _ _)
  refine ⟨log 2 / 8 / K, by positivity, ?_⟩
  filter_upwards [hk] with t ht
  obtain ⟨n, hn, hn'⟩ := ht
  have hF : 2 * soleMeasure (baseProd ∅) = log 2 := by
    rw [show baseProd ∅ = 1 from prod_empty, soleMeasure_one]; ring
  obtain ⟨S, hS, hbound⟩ := hl (primeBlock q) g (fun s => 2 * soleMeasure (baseProd s)) n hP hg
    (fun i => (he i).le) hF
    (fun v b s hs => sole_step s _ g ε v.length hε (prime_of_mem_parcel hp hs)
      (hp _) (hlow _) hg (fun p _ => hle p) (he _))
  have hpr (s : Finset ℕ) (hs : s ∈ S) : ∀ p ∈ s, Nat.Prime p := by
    obtain ⟨_, _, _, hm⟩ := hS s hs
    exact prime_of_mem_parcel hp hm
  refine ⟨S, fun s hs => ⟨hpr s hs, ?_⟩, ?_⟩
  · obtain ⟨w, hw, hc', hm⟩ := hS s hs
    have ha0 : 0 < A := (Real.log_pos one_lt_two).trans_le hA
    have hu := log_baseProd_le hP hp hsize hm
    rw [hw] at hu
    calc 4 * log (baseProd s) ≤ 4 * (A * 2 ^ n * B) := by
          gcongr
          exact hu.trans (by gcongr)
      _ = 4 * A * B * 2 ^ n := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hn
  · have hprod (s : Finset ℕ) (hs : s ∈ S) :
        (∏ p ∈ s, g p) * (2 * soleMeasure (baseProd s)) ≤
          2 * (soleMeasure (baseProd s) / baseProd s) := by
      have h1 : ∏ p ∈ s, g p ≤ ((baseProd s : ℕ) : ℝ)⁻¹ := by
        rw [baseProd, DisjointUnitSums.label, Nat.cast_prod, ← prod_inv_distrib]
        exact prod_le_prod₀ (fun p _ => hg p) (fun p _ => hle p)
      calc (∏ p ∈ s, g p) * (2 * soleMeasure (baseProd s))
          ≤ ((baseProd s : ℕ) : ℝ)⁻¹ * (2 * soleMeasure (baseProd s)) :=
            mul_le_mul_of_nonneg_right h1 (by have := soleMeasure_nonneg (baseProd s); positivity)
        _ = 2 * (soleMeasure (baseProd s) / baseProd s) := by ring
    have h2 := (hbound.trans (sum_le_sum hprod))
    rw [← mul_sum] at h2
    have h3 : log 2 / 8 / K * shape t ≤ log 2 / 8 / K * (K * (scale n * decay n)) :=
      mul_le_mul_of_nonneg_left hn' (by positivity)
    have h4 : log 2 / 8 / K * (K * (scale n * decay n)) = scale n * decay n * (log 2 / 4) / 2 := by
      field_simp
      ring
    linarith

/-! ### Primes in short multiplicative cells -/

/- The primes `p ≤ 2n` for which exactly one divisor `d` of `a` has `n < p d < 2n`. -/
private def solePrimes (n a : ℕ) : Finset ℕ :=
  (range (2 * n + 1)).filter fun p => p.Prime ∧
    (a.divisors.filter fun d => n < p * d ∧ p * d < 2 * n).card = 1

/- The primes `p` with `log n - log p ∈ [k h - 2 log 2, (k + 1) h - 2 log 2)`, `h = log 2 / 4`. -/
private def cellPrimes (n k : ℕ) : Finset ℕ :=
  (Ioc ⌊exp (log n + 2 * log 2 - (k + 1) * (log 2 / 4))⌋₊
    ⌊exp (log n + 2 * log 2 - k * (log 2 / 4))⌋₊).filter Nat.Prime

private lemma mem_cellPrimes {n k p : ℕ} (hp : p ∈ cellPrimes n k) : p.Prime ∧
    exp (log n + 2 * log 2 - (k + 1) * (log 2 / 4)) < p ∧
    (p : ℝ) ≤ exp (log n + 2 * log 2 - k * (log 2 / 4)) := by
  rw [cellPrimes, mem_filter, mem_Ioc] at hp
  exact ⟨hp.2, Nat.lt_of_floor_lt hp.1.1,
    (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le (exp_pos _).le)⟩

private lemma log_sub_mem_cell {n k p : ℕ} (hp : p ∈ cellPrimes n k) :
    k * (log 2 / 4) - 2 * log 2 ≤ log n - log p ∧
      log n - log p < (k + 1) * (log 2 / 4) - 2 * log 2 := by
  obtain ⟨hpp, h1, h2⟩ := mem_cellPrimes hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hl1 := Real.log_lt_log (exp_pos _) h1
  have hl2 := Real.log_le_log hp0 h2
  rw [Real.log_exp] at hl1 hl2
  constructor <;> linarith

private lemma theta_sub_eq_sum_cell {Y ρ : ℝ} (hY : 0 ≤ Y) (hρ : 1 ≤ ρ) :
    Chebyshev.theta (ρ * Y) - Chebyshev.theta Y =
      ∑ p ∈ (Ioc ⌊Y⌋₊ ⌊ρ * Y⌋₊).filter Nat.Prime, log p := by
  have hle : ⌊Y⌋₊ ≤ ⌊ρ * Y⌋₊ := Nat.floor_le_floor (by nlinarith)
  rw [Chebyshev.theta, Chebyshev.theta, sum_filter, sum_filter, sum_filter,
    ← sum_Ioc_consecutive _ (Nat.zero_le _) hle, add_sub_cancel_left]

/- Prime number theorem: `θ(2^(1/4) Y) - θ(Y) ≥ Y / 12` for large `Y`. -/
private lemma theta_cell_ge : ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
    Y / 12 ≤ Chebyshev.theta (exp (log 2 / 4) * Y) - Chebyshev.theta Y := by
  have h := Chebyshev.tendsto_theta_div_atTop
  have hev : ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x / x - 1| < 0.04 := by
    have := (Metric.tendsto_nhds.mp h) 0.04 (by norm_num)
    filter_upwards [this] with x hx
    rwa [Real.dist_eq] at hx
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  have hρ : (1.173 : ℝ) ≤ exp (log 2 / 4) := by
    have := Real.add_one_le_exp (log 2 / 4)
    have := Real.log_two_gt_d9
    linarith
  refine ⟨max X₀ 1, le_max_right _ _, fun Y hY => ?_⟩
  have hY1 : 1 ≤ Y := (le_max_right _ _).trans hY
  have hYX : X₀ ≤ Y := (le_max_left _ _).trans hY
  have hY2 : X₀ ≤ exp (log 2 / 4) * Y := hYX.trans (by nlinarith)
  obtain ⟨h1, -⟩ := hX₀ Y hYX
  obtain ⟨h2, -⟩ := hX₀ (exp (log 2 / 4) * Y) hY2
  have hYpos : 0 < Y := by linarith
  have hY2pos : 0 < exp (log 2 / 4) * Y := by positivity
  rw [abs_lt] at h1 h2
  have h3 : Chebyshev.theta Y ≤ 1.04 * Y := by
    have := h1.2
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hYpos] at this
    linarith
  have h4 : 0.96 * (exp (log 2 / 4) * Y) ≤ Chebyshev.theta (exp (log 2 / 4) * Y) := by
    have := h2.1
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hY2pos] at this
    linarith
  nlinarith

/- For positive `n`, `p` and `d`, `n < p d < 2n` says that `log n - log p` lies in
`(log d - log 2, log d)`. -/
private lemma lt_mul_lt_iff {n p d : ℕ} (hn : 0 < n) (hp : 0 < p) (hd : 0 < d) :
    (n < p * d ∧ p * d < 2 * n) ↔ (log d - log 2 < log n - log p ∧ log n - log p < log d) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e1 : n < p * d ↔ log n < log p + log d := by
    rw [← Real.log_mul hp'.ne' hd'.ne', Real.log_lt_log_iff hn' (by positivity)]
    norm_cast
  have e2 : p * d < 2 * n ↔ log p + log d < log 2 + log n := by
    rw [← Real.log_mul hp'.ne' hd'.ne', ← Real.log_mul two_ne_zero hn'.ne',
      Real.log_lt_log_iff (by positivity) (by positivity)]
    norm_cast
  rw [e1, e2]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma solePrimes_sum_ge : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, 0 < a →
    a * a ≤ n → c * soleMeasure a / log n ^ 2 ≤
      ∑ p ∈ solePrimes n a, primeProdBelow (2 * n + 1) / p := by
  classical
  obtain ⟨Y₀, hY₀1, hY₀⟩ := theta_cell_ge
  obtain ⟨C₁, hC₁, hW⟩ := primeProdBelow_ge
  have hl2 : 0 < log 2 := Real.log_pos one_lt_two
  have hh0 : 0 < log 2 / 4 := by positivity
  refine ⟨1 / (96 * (log 2 / 4) * C₁), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (⌈Y₀ ^ 2⌉₊ + 3)] with n hn a ha haa
  have hn3 : 3 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 < log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hnY : Y₀ ^ 2 ≤ n := by
    have := Nat.le_ceil (Y₀ ^ 2)
    have h' : (⌈Y₀ ^ 2⌉₊ : ℝ) ≤ n := by exact_mod_cast (show ⌈Y₀ ^ 2⌉₊ ≤ n by omega)
    linarith
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hla : 2 * log a ≤ log n := by
    have h1 : ((a * a : ℕ) : ℝ) ≤ n := by exact_mod_cast haa
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Nat.cast_mul, Real.log_mul ha0.ne' ha0.ne', ← two_mul] at h2
  set W := primeProdBelow (2 * n + 1) with hWdef
  have hW0 : 0 < W := primeProdBelow_pos _
  have hWlow : 1 / (C₁ * (2 * log n)) ≤ W := by
    have h1 := hW (2 * n + 1) (by omega)
    have h2 : log ((2 * n + 1 : ℕ) : ℝ) ≤ 2 * log n := by
      rw [← Real.log_rpow hn0, Real.rpow_two]
      exact Real.log_le_log (by positivity) (by
        have : ((2 * n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
          exact_mod_cast (show 2 * n + 1 ≤ n ^ 2 by nlinarith)
        exact this)
    have h3 : 0 < log ((2 * n + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega))
    calc 1 / (C₁ * (2 * log n)) ≤ 1 / (C₁ * log ((2 * n + 1 : ℕ) : ℝ)) := by
          gcongr
      _ ≤ W := h1
  have hl2n0 : 0 < log (2 * n) := Real.log_pos (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith)
  have hlog2n : log (2 * n) ≤ 2 * log n := by
    rw [Real.log_mul two_ne_zero hn0.ne']
    have : log 2 ≤ log n := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
    linarith
  -- the cells meeting `soleSet a`
  set K := ⌊(log a + 2 * log 2) / (log 2 / 4)⌋₊ + 1 with hK
  set G := (range K).filter (fun k : ℕ => ∃ σ ∈ soleSet a,
    k * (log 2 / 4) - 2 * log 2 ≤ σ ∧ σ < (k + 1) * (log 2 / 4) - 2 * log 2) with hG
  have hbounds {σ : ℝ} (hσ : σ ∈ soleSet a) :
      -log 2 + log 2 / 4 ≤ σ ∧ σ ≤ log a - log 2 / 4 := by
    obtain ⟨d, hd, hi, -⟩ := mem_soleSet.mp hσ
    simp only [shrunk, Set.mem_Icc] at hi
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hd0 : 0 ≤ log d := Real.log_nonneg hd1
    have hda : log d ≤ log a :=
      Real.log_le_log (by linarith) (by exact_mod_cast Nat.divisor_le hd)
    constructor <;> linarith
  -- (A) the measure of `soleSet a` is at most `h` times the number of these cells
  have hA : soleMeasure a ≤ log 2 / 4 * G.card := by
    have hcov : soleSet a ⊆ ⋃ k ∈ G,
        Set.Ico (k * (log 2 / 4) - 2 * log 2) ((k + 1) * (log 2 / 4) - 2 * log 2) := by
      intro σ hσ
      obtain ⟨hσ1, hσ2⟩ := hbounds hσ
      set k := ⌊(σ + 2 * log 2) / (log 2 / 4)⌋₊ with hk
      have hx : 0 ≤ (σ + 2 * log 2) / (log 2 / 4) := div_nonneg (by linarith) hh0.le
      have hk1 : (k : ℝ) ≤ (σ + 2 * log 2) / (log 2 / 4) := Nat.floor_le hx
      have hk2 : (σ + 2 * log 2) / (log 2 / 4) < k + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hh0] at hk1
      rw [div_lt_iff₀ hh0] at hk2
      have hmem : σ ∈ Set.Ico (k * (log 2 / 4) - 2 * log 2) ((k + 1) * (log 2 / 4) - 2 * log 2) :=
        ⟨by linarith, by linarith⟩
      refine Set.mem_iUnion₂.mpr ⟨k, mem_filter.mpr ⟨mem_range.mpr ?_, σ, hσ, hmem⟩, hmem⟩
      have : k ≤ ⌊(log a + 2 * log 2) / (log 2 / 4)⌋₊ :=
        Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hh0.le)
      omega
    calc soleMeasure a ≤ volume.real (⋃ k ∈ G,
          Set.Ico (k * (log 2 / 4) - 2 * log 2) ((k + 1) * (log 2 / 4) - 2 * log 2)) :=
          measureReal_mono hcov ((measure_biUnion_finset_le _ _).trans_lt
            (ENNReal.sum_lt_top.mpr fun k _ => by simp)).ne
      _ ≤ ∑ k ∈ G, volume.real
          (Set.Ico (k * (log 2 / 4) - 2 * log 2) ((k + 1) * (log 2 / 4) - 2 * log 2)) :=
          measureReal_biUnion_finset_le _ _
      _ = log 2 / 4 * G.card := by
          rw [sum_congr rfl fun (k : ℕ) _ => show volume.real (Set.Ico (k * (log 2 / 4) - 2 * log 2)
            ((k + 1) * (log 2 / 4) - 2 * log 2)) = log 2 / 4 by
              rw [Real.volume_real_Ico, max_eq_left (by linarith)]; ring, sum_const, nsmul_eq_mul]
          ring
  -- (B) the primes of such a cell are in `solePrimes n a`
  have hB (k : ℕ) (hk : k ∈ G) : cellPrimes n k ⊆ solePrimes n a := by
    intro p hp
    obtain ⟨-, σ, hσ, hσ1, hσ2⟩ := mem_filter.mp hk
    obtain ⟨hτ1, hτ2⟩ := log_sub_mem_cell hp
    have hpp := (mem_cellPrimes hp).1
    obtain ⟨d₀, hd₀, hiff⟩ :=
      window hσ (τ := log n - log p) (by rw [abs_lt]; constructor <;> linarith)
    have hfil : (a.divisors.filter fun d => n < p * d ∧ p * d < 2 * n) = {d₀} := by
      ext d
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hd, hdd⟩
        exact (hiff d hd).mp
          ((lt_mul_lt_iff (by omega) hpp.pos (Nat.pos_of_mem_divisors hd)).mp hdd)
      · intro hdd
        rw [hdd]
        exact ⟨hd₀, (lt_mul_lt_iff (by omega) hpp.pos (Nat.pos_of_mem_divisors hd₀)).mpr
          ((hiff d₀ hd₀).mpr rfl)⟩
    have hd₀p : n < p * d₀ ∧ p * d₀ < 2 * n := by
      have := mem_filter.mp (hfil ▸ mem_singleton_self d₀ : d₀ ∈ a.divisors.filter
        fun d => n < p * d ∧ p * d < 2 * n)
      exact this.2
    have hp2 : p < 2 * n + 1 := by
      have := Nat.pos_of_mem_divisors hd₀
      nlinarith [hd₀p.2]
    exact mem_filter.mpr ⟨mem_range.mpr hp2, hpp, by rw [hfil, card_singleton]⟩
  -- (C) each such cell contributes at least `1 / (96 C₁ (log n)^2)`
  have hC (k : ℕ) (hk : k ∈ G) :
      1 / (96 * C₁ * log n ^ 2) ≤ ∑ p ∈ cellPrimes n k, W / p := by
    obtain ⟨-, σ, hσ, hσ1, hσ2⟩ := mem_filter.mp hk
    obtain ⟨-, hσa⟩ := hbounds hσ
    set Y := exp (log n + 2 * log 2 - (k + 1) * (log 2 / 4)) with hYdef
    have hY0 : 0 < Y := exp_pos _
    have hYY : Y₀ ≤ Y := by
      have hY₀0 : 0 < Y₀ := by linarith
      rw [hYdef, ← Real.log_le_iff_le_exp hY₀0]
      have : 2 * log Y₀ ≤ log n := by
        rw [← Real.log_rpow hY₀0, Real.rpow_two]
        exact Real.log_le_log (by positivity) hnY
      linarith
    have hρ1 : 1 ≤ exp (log 2 / 4) := Real.one_le_exp hh0.le
    have hρ2 : exp (log 2 / 4) ≤ 2 := by
      calc exp (log 2 / 4) ≤ exp (log 2) := Real.exp_le_exp.mpr (by linarith)
        _ = 2 := Real.exp_log two_pos
    have hρY : exp (log 2 / 4) * Y = exp (log n + 2 * log 2 - k * (log 2 / 4)) := by
      rw [hYdef, ← Real.exp_add]
      congr 1
      ring
    have hθ := hY₀ Y hYY
    rw [theta_sub_eq_sum_cell hY0.le hρ1, hρY] at hθ
    have hcp : (Ioc ⌊Y⌋₊ ⌊exp (log n + 2 * log 2 - k * (log 2 / 4))⌋₊).filter Nat.Prime =
        cellPrimes n k := rfl
    rw [hcp] at hθ
    have hterm (p : ℕ) (hp : p ∈ cellPrimes n k) :
        W * log p / (exp (log 2 / 4) * Y * log (2 * n)) ≤ W / p := by
      obtain ⟨hpp, -, h2⟩ := mem_cellPrimes hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hlp : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
      have hp2n : (p : ℝ) ≤ 2 * n := by
        have := mem_range.mp (mem_filter.mp (hB k hk hp)).1
        exact_mod_cast (show p ≤ 2 * n by omega)
      have hl2n : log p ≤ log (2 * n) := Real.log_le_log hp0 hp2n
      rw [← hρY] at h2
      rw [div_le_div_iff₀ (mul_pos (mul_pos (exp_pos _) hY0) hl2n0) hp0]
      calc W * log p * p ≤ W * log (2 * n) * (exp (log 2 / 4) * Y) := by
            gcongr
        _ = W * (exp (log 2 / 4) * Y * log (2 * n)) := by ring
    calc 1 / (96 * C₁ * log n ^ 2) ≤ W / (12 * exp (log 2 / 4) * log (2 * n)) := by
          rw [div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos hlogn 2))
            (mul_pos (mul_pos (by norm_num) (exp_pos _)) hl2n0)]
          have h1 : 1 ≤ W * (C₁ * (2 * log n)) := by
            rw [div_le_iff₀ (by positivity)] at hWlow
            linarith
          have h2 : 12 * exp (log 2 / 4) * log (2 * n) ≤ 48 * log n := by nlinarith
          nlinarith
      _ = W / (exp (log 2 / 4) * Y * log (2 * n)) * (Y / 12) := by
          field_simp
      _ ≤ W / (exp (log 2 / 4) * Y * log (2 * n)) * ∑ p ∈ cellPrimes n k, log p :=
          mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = ∑ p ∈ cellPrimes n k, W * log p / (exp (log 2 / 4) * Y * log (2 * n)) := by
          rw [mul_sum]
          exact sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ cellPrimes n k, W / p := sum_le_sum hterm
  -- (D) distinct cells hold distinct primes
  have hD : (G : Set ℕ).PairwiseDisjoint (cellPrimes n) := by
    intro k _ k' _ hkk'
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    have h1 := log_sub_mem_cell hp
    have h2 := log_sub_mem_cell hp'
    rcases lt_or_gt_of_ne hkk' with hlt | hlt
    · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hlt
      nlinarith
    · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      nlinarith
  have hnonneg : ∀ p ∈ solePrimes n a, 0 ≤ W / (p : ℝ) := fun p _ => by positivity
  calc 1 / (96 * (log 2 / 4) * C₁) * soleMeasure a / log n ^ 2
      ≤ 1 / (96 * (log 2 / 4) * C₁) * (log 2 / 4 * G.card) / log n ^ 2 := by
        gcongr
    _ = ∑ k ∈ G, 1 / (96 * C₁ * log n ^ 2) := by
        rw [sum_const, nsmul_eq_mul]
        field_simp
    _ ≤ ∑ k ∈ G, ∑ p ∈ cellPrimes n k, W / p := sum_le_sum hC
    _ = ∑ p ∈ G.biUnion (cellPrimes n), W / p := (sum_biUnion hD).symm
    _ ≤ ∑ p ∈ solePrimes n a, W / p :=
        sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr hB) fun p hp _ => hnonneg p hp

/-! ### Counting the integers `a p r` -/

private lemma sum_le_deltaOne (n : ℕ) (A : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a * a ≤ n ∧ a ∣ primorialBelow (2 * n + 1)) :
    ∑ a ∈ A, ∑ p ∈ solePrimes n a, primeProdBelow (2 * n + 1) / (a * p) ≤
      deltaOne n (2 * n) := by
  classical
  set Q := primorialBelow (2 * n + 1) with hQ
  have hQ0 : 0 < Q := primorialBelow_pos _
  have hD0 : 0 < dyadicPeriod n :=
    prod_pos fun d hd => (Nat.zero_le n).trans_lt (mem_Ioo.mp hd).1
  set L := dyadicPeriod n * Q * Q with hL
  have hL0 : 0 < L := by positivity
  have hperiod : ∀ d ∈ Ioo n (2 * n), d ∣ L := fun d hd =>
    ((dvd_prod_of_mem (fun i => i) hd).mul_right Q).mul_right Q
  rw [ExactlyOneDivisorDensity.deltaOne_eq_residue_count_div n (2 * n) L hL0 hperiod]
  set good := (range L).filter (fun x => ((Ioo n (2 * n)).filter (· ∣ x)).card = 1) with hgood
  -- facts about the pairs `(a, p)`
  have hprime_dvd (q : ℕ) (hq : q.Prime) (hq2 : q < 2 * n + 1) : q ∣ Q :=
    dvd_prod_of_mem _ (Nat.mem_primesBelow.mpr ⟨hq2, hq⟩)
  have hfacts (a : ℕ) (ha : a ∈ A) (p : ℕ) (hp : p ∈ solePrimes n a) :
      p.Prime ∧ a < p ∧ a * p ∣ Q ∧
        (a.divisors.filter fun d => n < p * d ∧ p * d < 2 * n).card = 1 := by
    obtain ⟨ha0, haa, haQ⟩ := hA a ha
    obtain ⟨hp2, hpp, hcard⟩ := mem_filter.mp hp
    obtain ⟨d₀, hd₀⟩ := card_eq_one.mp hcard
    have hd₀m : d₀ ∈ a.divisors.filter fun d => n < p * d ∧ p * d < 2 * n := by
      rw [hd₀]; exact mem_singleton_self d₀
    obtain ⟨hd₀a, hlt, -⟩ := mem_filter.mp hd₀m
    have hd₀le : d₀ ≤ a := Nat.divisor_le hd₀a
    have hap : a < p := by
      by_contra hc
      push Not at hc
      have : p * d₀ ≤ a * a := Nat.mul_le_mul hc hd₀le
      omega
    have hpa : ¬ p ∣ a := fun h => absurd (Nat.le_of_dvd ha0 h) (by omega)
    refine ⟨hpp, hap, ?_, hcard⟩
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
      ((hpp.coprime_iff_not_dvd.mpr hpa).symm) haQ (hprime_dvd p hpp (mem_range.mp hp2))
  set I := A.sigma fun a => solePrimes n a with hI
  -- the integers `a p r` with `r` free of primes up to `2n`
  set E : (Σ _ : ℕ, ℕ) → Finset ℕ := fun x =>
    ((range (L / (x.1 * x.2))).filter (Nat.Coprime Q)).image (fun r => x.1 * x.2 * r) with hE
  have hsub (x : Σ _ : ℕ, ℕ) (hx : x ∈ I) : E x ⊆ good := by
    obtain ⟨a, p⟩ := x
    obtain ⟨ha, hp⟩ := mem_sigma.mp hx
    obtain ⟨ha0, haa, -⟩ := hA a ha
    obtain ⟨hpp, hap, hapQ, hcard⟩ := hfacts a ha p hp
    intro y hy
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
    obtain ⟨hrL, hrQ⟩ := mem_filter.mp hr
    have hapL : a * p ∣ L := hapQ.trans (dvd_mul_left Q _)
    have hap0 : 0 < a * p := Nat.mul_pos ha0 hpp.pos
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · have h1 : r < L / (a * p) := mem_range.mp hrL
      calc a * p * r < a * p * (L / (a * p)) := Nat.mul_lt_mul_of_pos_left h1 hap0
        _ = L := Nat.mul_div_cancel' hapL
    · rw [← hcard]
      refine card_bij (fun f _ => f / p) ?_ ?_ ?_
      · intro f hf
        obtain ⟨hfI, hfd⟩ := mem_filter.mp hf
        obtain ⟨hf1, hf2⟩ := mem_Ioo.mp hfI
        -- `f` is coprime to `r`
        have hfr : Nat.Coprime f r := by
          refine Nat.coprime_of_dvd fun q hq hqf hqr => ?_
          have hq2 : q < 2 * n + 1 := by
            have := Nat.le_of_dvd (by omega) hqf
            omega
          have h1 : q ∣ Nat.gcd Q r := Nat.dvd_gcd (hprime_dvd q hq hq2) hqr
          rw [hrQ] at h1
          exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
        have hfap : f ∣ a * p := hfr.dvd_of_dvd_mul_right hfd
        by_cases hpf : p ∣ f
        · obtain ⟨d, rfl⟩ := hpf
          have hda : d ∣ a := by
            rw [mul_comm a p] at hfap
            exact Nat.dvd_of_mul_dvd_mul_left hpp.pos hfap
          rw [Nat.mul_div_cancel_left d hpp.pos]
          exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hda, ha0.ne'⟩, hf1, hf2⟩
        · have hfa : f ∣ a := (hpp.coprime_iff_not_dvd.mpr hpf).symm.dvd_of_dvd_mul_right hfap
          have := Nat.le_of_dvd ha0 hfa
          have : a ≤ a * a := Nat.le_mul_self a
          omega
      · intro f hf f' hf' hff
        have hpf : ∀ g ∈ (Ioo n (2 * n)).filter (· ∣ a * p * r), p ∣ g := by
          intro g hg
          obtain ⟨hgI, hgd⟩ := mem_filter.mp hg
          obtain ⟨hg1, hg2⟩ := mem_Ioo.mp hgI
          have hgr : Nat.Coprime g r := by
            refine Nat.coprime_of_dvd fun q hq hqg hqr => ?_
            have hq2 : q < 2 * n + 1 := by
              have := Nat.le_of_dvd (by omega) hqg
              omega
            have h1 : q ∣ Nat.gcd Q r := Nat.dvd_gcd (hprime_dvd q hq hq2) hqr
            rw [hrQ] at h1
            exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
          have hgap : g ∣ a * p := hgr.dvd_of_dvd_mul_right hgd
          by_contra hpg
          have hga : g ∣ a := (hpp.coprime_iff_not_dvd.mpr hpg).symm.dvd_of_dvd_mul_right hgap
          have := Nat.le_of_dvd ha0 hga
          have : a ≤ a * a := Nat.le_mul_self a
          omega
        rw [← Nat.div_mul_cancel (hpf f hf), ← Nat.div_mul_cancel (hpf f' hf'), hff]
      · intro d hd
        obtain ⟨hda, hd1, hd2⟩ := mem_filter.mp hd
        refine ⟨p * d, mem_filter.mpr ⟨mem_Ioo.mpr ⟨hd1, hd2⟩, ?_⟩,
          Nat.mul_div_cancel_left d hpp.pos⟩
        obtain ⟨c, hc⟩ := Nat.dvd_of_mem_divisors hda
        exact ⟨c * r, by rw [hc]; ring⟩
  have hdisj : (I : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint E := by
    rintro ⟨a, p⟩ hx ⟨a', p'⟩ hx' hne
    obtain ⟨ha, hp⟩ := mem_sigma.mp hx
    obtain ⟨ha', hp'⟩ := mem_sigma.mp hx'
    obtain ⟨hpp, hap, hapQ, -⟩ := hfacts a ha p hp
    obtain ⟨hpp', hap', hapQ', -⟩ := hfacts a' ha' p' hp'
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
    obtain ⟨r', hr', hrr⟩ := mem_image.mp hy'
    have hrQ := (mem_filter.mp hr).2
    have hrQ' := (mem_filter.mp hr').2
    have hg1 : Nat.gcd (a * p * r) Q = a * p := by
      rw [Nat.Coprime.gcd_mul_right_cancel _ hrQ.symm, Nat.gcd_eq_left hapQ]
    have hg2 : Nat.gcd (a' * p' * r') Q = a' * p' := by
      rw [Nat.Coprime.gcd_mul_right_cancel _ hrQ'.symm, Nat.gcd_eq_left hapQ']
    have heq : a' * p' = a * p := by
      change a' * p' * r' = a * p * r at hrr
      rw [← hg1, ← hg2, hrr]
    have hpp_eq : p = p' := by
      have h1 : p ∣ a' * p' := heq ▸ dvd_mul_left p a
      have h2 : p' ∣ a * p := heq.symm ▸ dvd_mul_left p' a'
      rcases (Nat.Prime.dvd_mul hpp).mp h1 with h | h
      · rcases (Nat.Prime.dvd_mul hpp').mp h2 with h' | h'
        · have := Nat.le_of_dvd (hA a' ha').1 h
          have := Nat.le_of_dvd (hA a ha).1 h'
          omega
        · exact ((Nat.prime_dvd_prime_iff_eq hpp' hpp).mp h').symm
      · exact (Nat.prime_dvd_prime_iff_eq hpp hpp').mp h
    subst hpp_eq
    have haa : a = a' := (Nat.eq_of_mul_eq_mul_right hpp.pos heq).symm
    subst haa
    exact hne rfl
  have hcard (x : Σ _ : ℕ, ℕ) (hx : x ∈ I) :
      ((E x).card : ℝ) = L * (primeProdBelow (2 * n + 1) / (x.1 * x.2)) := by
    obtain ⟨a, p⟩ := x
    obtain ⟨ha, hp⟩ := mem_sigma.mp hx
    obtain ⟨ha0, -, -⟩ := hA a ha
    obtain ⟨hpp, -, hapQ, -⟩ := hfacts a ha p hp
    have hap0 : 0 < a * p := Nat.mul_pos ha0 hpp.pos
    obtain ⟨k₀, hk₀⟩ := hapQ
    have hLdiv : L / (a * p) = dyadicPeriod n * k₀ * Q := by
      rw [hL, hk₀]
      rw [show dyadicPeriod n * (a * p * k₀) * (a * p * k₀) =
        a * p * (dyadicPeriod n * k₀ * (a * p * k₀)) by ring, Nat.mul_div_cancel_left _ hap0]
    have hinj : Set.InjOn (fun r => a * p * r)
        ((range (L / (a * p))).filter (Nat.Coprime Q) : Set ℕ) :=
      fun r _ r' _ h => Nat.eq_of_mul_eq_mul_left hap0 h
    change ((((range (L / (a * p))).filter (Nat.Coprime Q)).image (fun r => a * p * r)).card : ℝ) =
      L * (primeProdBelow (2 * n + 1) / (a * p))
    rw [card_image_of_injOn hinj, hLdiv,
      Finset.card_filter_periodic Q (dyadicPeriod n * k₀) hQ0 _ (fun x => by
        rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm Q (x % Q), ← Nat.gcd_rec])]
    have htot : ((range Q).filter (Nat.Coprime Q)).card = Q.totient := rfl
    rw [htot]
    push_cast
    have h1 := totient_primorialBelow (2 * n + 1)
    rw [← hQ] at h1
    rw [h1]
    have hQr : (Q : ℝ) = a * p * k₀ := by exact_mod_cast hk₀
    have hLr : (L : ℝ) = dyadicPeriod n * Q * Q := by rw [hL]; push_cast; ring
    have hap0' : (a : ℝ) * p ≠ 0 := by exact_mod_cast hap0.ne'
    rw [hLr]
    simp only [hQr]
    field_simp
  have hcount : ∑ x ∈ I, ((E x).card : ℝ) ≤ good.card := by
    rw [← Nat.cast_sum, ← card_biUnion hdisj]
    exact_mod_cast card_le_card (biUnion_subset.mpr hsub)
  rw [le_div_iff₀ (by exact_mod_cast hL0), sum_mul]
  calc ∑ a ∈ A, (∑ p ∈ solePrimes n a, primeProdBelow (2 * n + 1) / (a * p)) * L
      = ∑ x ∈ I, ((E x).card : ℝ) := by
        rw [hI, sum_sigma]
        refine sum_congr rfl fun a ha => ?_
        rw [sum_mul]
        refine sum_congr rfl fun p hp => ?_
        rw [hcard ⟨a, p⟩ (mem_sigma.mpr ⟨ha, hp⟩)]
        ring
    _ ≤ good.card := hcount

private lemma deltaOne_ge : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * fordBound n ≤ deltaOne n (2 * n) := by
  classical
  obtain ⟨c₁, hc₁, h₁⟩ := solePrimes_sum_ge
  obtain ⟨c₂, hc₂, h₂⟩ := sole_sum_ge
  refine ⟨c₁ * c₂, by positivity, ?_⟩
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h₁, h₂, hlog.eventually_gt_atTop 1, eventually_ge_atTop 3]
    with n hn1 hn2 hl hn
  obtain ⟨T, hT, hsum⟩ := hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL0 : 0 < log n := by linarith
  -- the products `baseProd s`, `s ∈ T`
  have hfacts (s : Finset ℕ) (hs : s ∈ T) : 0 < baseProd s ∧ baseProd s * baseProd s ≤ n ∧
      baseProd s ∣ primorialBelow (2 * n + 1) := by
    obtain ⟨hpr, h4⟩ := hT s hs
    have ha0 : 0 < baseProd s := prod_pos fun p hp => (hpr p hp).pos
    have ha0' : (0 : ℝ) < baseProd s := by exact_mod_cast ha0
    have ha4 : ((baseProd s : ℕ) : ℝ) ^ 4 ≤ n := by
      rw [← Real.log_le_log_iff (by positivity) hn0, Real.log_pow, Nat.cast_ofNat]
      exact h4
    have haa : baseProd s * baseProd s ≤ n := by
      have hb1 : (1 : ℝ) ≤ baseProd s := by exact_mod_cast ha0
      have hb2 : (1 : ℝ) ≤ (baseProd s : ℝ) * baseProd s := by nlinarith
      have h1 : ((baseProd s : ℕ) : ℝ) * baseProd s ≤ ((baseProd s : ℕ) : ℝ) ^ 4 := by
        nlinarith [mul_le_mul_of_nonneg_left hb2
          (by positivity : (0 : ℝ) ≤ baseProd s * baseProd s)]
      have h2 : ((baseProd s * baseProd s : ℕ) : ℝ) ≤ n := by
        rw [Nat.cast_mul]
        exact h1.trans ha4
      exact_mod_cast h2
    refine ⟨ha0, haa, ?_⟩
    refine prod_dvd_prod_of_subset _ _ (fun q => q) fun q hq => ?_
    have hqa : q ≤ baseProd s := Nat.le_of_dvd ha0 (dvd_prod_of_mem (fun q => q) hq)
    have : baseProd s ≤ baseProd s * baseProd s := Nat.le_mul_self _
    exact Nat.mem_primesBelow.mpr ⟨by omega, hpr q hq⟩
  have hinj : Set.InjOn baseProd T := fun s hs t ht h =>
    baseProd_injective (hT s hs).1 (hT t ht).1 h
  have hA : ∀ a ∈ T.image baseProd, 0 < a ∧ a * a ≤ n ∧ a ∣ primorialBelow (2 * n + 1) := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
    exact hfacts s hs
  have hden := sum_le_deltaOne n (T.image baseProd) hA
  rw [sum_image hinj] at hden
  have hterm (s : Finset ℕ) (hs : s ∈ T) :
      c₁ / log n ^ 2 * (soleMeasure (baseProd s) / baseProd s) ≤
        ∑ p ∈ solePrimes n (baseProd s), primeProdBelow (2 * n + 1) / (baseProd s * p) := by
    obtain ⟨ha0, haa, -⟩ := hfacts s hs
    have ha0' : (0 : ℝ) < baseProd s := by exact_mod_cast ha0
    have h1 := hn1 (baseProd s) ha0 haa
    calc c₁ / log n ^ 2 * (soleMeasure (baseProd s) / baseProd s)
        = (c₁ * soleMeasure (baseProd s) / log n ^ 2) / baseProd s := by ring
      _ ≤ (∑ p ∈ solePrimes n (baseProd s), primeProdBelow (2 * n + 1) / p) / baseProd s :=
          div_le_div_of_nonneg_right h1 ha0'.le
      _ = ∑ p ∈ solePrimes n (baseProd s), primeProdBelow (2 * n + 1) / (baseProd s * p) := by
          rw [sum_div]
          refine sum_congr rfl fun p _ => ?_
          rw [div_div, mul_comm (p : ℝ)]
  have hV : 0 < log (log n) := Real.log_pos hl
  have hkey : c₁ * c₂ * fordBound n = c₁ / log n ^ 2 * (c₂ * shape n) := by
    unfold fordBound shape
    rw [Real.rpow_sub hL0, Real.rpow_neg hV.le, Real.rpow_two]
    have h1 : 0 < log n ^ fordExponent := Real.rpow_pos_of_pos hL0 _
    have h2 : 0 < log (log n) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hV _
    field_simp
  calc c₁ * c₂ * fordBound n = c₁ / log n ^ 2 * (c₂ * shape n) := hkey
    _ ≤ c₁ / log n ^ 2 * ∑ s ∈ T, soleMeasure (baseProd s) / baseProd s :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ∑ s ∈ T, c₁ / log n ^ 2 * (soleMeasure (baseProd s) / baseProd s) := mul_sum _ _ _
    _ ≤ _ := (sum_le_sum hterm).trans hden

private lemma hasDensity_withOneDivisorIn (n : ℕ) :
    (withOneDivisorIn n).HasDensity (deltaOne n (2 * n)) := by
  have h := ExactlyOneDivisorDensity.hasDensity_exactlyOneDivisorIn n (2 * n)
  rw [Set.hasDensity_nat_iff] at h ⊢
  have hfin (S : Set ℕ) (N : ℕ) : (S ∩ Set.Iio N).Finite := (Set.finite_Iio N).inter_of_right S
  have hlo (N : ℕ) : ((exactlyOneDivisorIn n (2 * n) ∩ Set.Iio N).ncard : ℝ) ≤
      ((withOneDivisorIn n ∩ Set.Iio N).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _
      fun x (hx : x ∈ exactlyOneDivisorIn n (2 * n)) => hx.2) (hfin _ N)
  have hhi (N : ℕ) : ((withOneDivisorIn n ∩ Set.Iio N).ncard : ℝ) ≤
      ((exactlyOneDivisorIn n (2 * n) ∩ Set.Iio N).ncard : ℝ) + 1 := by
    have hsub : withOneDivisorIn n ∩ Set.Iio N ⊆
        (exactlyOneDivisorIn n (2 * n) ∩ Set.Iio N) ∪ {0} := by
      rintro x ⟨hx, hxN⟩
      rcases Nat.eq_zero_or_pos x with rfl | hx0
      · exact Or.inr rfl
      · exact Or.inl ⟨⟨hx0, hx⟩, hxN⟩
    have h1 := Set.ncard_le_ncard hsub ((hfin _ N).union (Set.finite_singleton 0))
    have h2 := Set.ncard_union_le (exactlyOneDivisorIn n (2 * n) ∩ Set.Iio N) {0}
    rw [Set.ncard_singleton] at h2
    exact_mod_cast h1.trans h2
  have herr := h.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rw [add_zero] at herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h herr ?_ ?_
  · filter_upwards with N
    exact div_le_div_of_nonneg_right (hlo N) (Nat.cast_nonneg N)
  · filter_upwards with N
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hhi N) (Nat.cast_nonneg N)

end MathlibExt.NumberTheory.DivisorInDyadicInterval

end

namespace MathlibExt.NumberTheory.DivisorInDyadicIntervalErdosProblem446Wanted

open Filter DivisorInDyadicInterval
open ExactlyOneDivisorDensityErdosProblem692Wanted (deltaOne)

/--
Resolved false: Ford proved that the density `δ_r(n)` of the integers with exactly `r` divisors in
`(n, 2n)` satisfies `δ_r(n) ≫_r δ(n)`; for `r = 1` this rules out `δ₁(n) = o(δ(n))`, which Erdős had
expected (erdosproblems.com/446). Source: T. F. Bloom, Erdős Problems, Problem #446,
https://www.erdosproblems.com/446 (status SOLVED); resolution: K. Ford, The distribution of integers
with a divisor in a given interval, Ann. of Math. (2) 168 (2008), 367-433, δ(n) ≍ (log n)^{-α} (log
log n)^{-3/2}, and δ_r(n) ≫_r δ(n) (erdosproblems.com/446).
-/
public theorem exactlyOneDivisorDensityNegligible_refuted :
    ¬ exactlyOneDivisorDensityNegligible := by
  intro h
  have ho := h dyadicDensity (fun n => deltaOne n (2 * n)) hasDensity_withDivisorIn
    hasDensity_withOneDivisorIn
  obtain ⟨C, hC⟩ := dyadicDensity_le
  obtain ⟨c, hc, hc'⟩ := deltaOne_ge
  have hε : 0 < c / (2 * (|C| + 1)) := by positivity
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < fordBound n :=
    (eventually_ge_atTop 16).mono fun n hn => fordBound_pos hn
  obtain ⟨n, h1, h2, h3, h4⟩ := ((ho.def hε).and (hC.and (hc'.and hpos))).exists
  have hd0 := dyadicDensity_nonneg n
  have h10 : 0 ≤ deltaOne n (2 * n) := le_trans (by positivity) h3
  rw [Real.norm_of_nonneg h10, Real.norm_of_nonneg hd0] at h1
  have h5 : dyadicDensity n ≤ (|C| + 1) * fordBound n :=
    h2.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) h4.le)
  have h6 : c / (2 * (|C| + 1)) * dyadicDensity n ≤ c / 2 * fordBound n := by
    calc c / (2 * (|C| + 1)) * dyadicDensity n ≤ c / (2 * (|C| + 1)) * ((|C| + 1) * fordBound n) :=
          mul_le_mul_of_nonneg_left h5 hε.le
      _ = c / 2 * fordBound n := by field_simp
  nlinarith

end MathlibExt.NumberTheory.DivisorInDyadicIntervalErdosProblem446Wanted
