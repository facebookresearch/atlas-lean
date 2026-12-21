/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.ADMIXTOOLS

/-!
# Frequency-based ABBA–BABA counts and the minimum D score of a trio

For derived-allele frequencies `q` over `n` sites with coordinates P1, P2, P3, O,
`polarizedTotals` are the expected ABBA, BABA and BBAA site-pattern counts when the
outgroup carries the ancestral allele (`q i 3 = 0`), and `unpolarizedTotals` the expected
ABBA and BABA counts with both allele orientations; `signedD` is the Green/Durand D-score,
`orderedD` its form after ordering P1 and P2, and `minimumD` the minimum over the three
choices of P3 (`trioOrder`, `trioPair`). The main theorem `frequency_counts_minimum_d`
identifies the polarized totals as sums of `sampleExpect` values, relates each trio
reordering to its pair of totals, and shows the `orderedD` and `minimumD` facts, for
frequencies in [0, 1] with an ancestral outgroup and positive pair sums; identifies the
unpolarized totals as `sampleExpect` sums for frequencies in [0, 1] with no ancestral
outgroup needed, shows they reduce to the polarized ABBA and BABA totals with an
ancestral outgroup, and that for a positive denominator their Green/Durand signed D
is the negative of Patterson's four-population ratio; equates the expected polarized
ABBA and BABA counts under a no-gene-flow `DriftModel` with disjoint P1–P2 and P3–O
paths, an ancestral outgroup, frequencies in [0, 1] and integrable unpolarized
expectations; and checks the totals `(1, 3, 6)` example.

## References

* M. Malinsky, M. Matschiner, H. Svardal, “Dsuite — Fast D-statistics and related
  admixture evidence from VCF files”, Molecular Ecology Resources (2020),
  doi: 10.1111/1755-0998.13265.
* M. Malinsky, H. Svardal, A. M. Tyers et al., “Whole-genome sequences of Malawi
  cichlids reveal multiple radiations interconnected by gene flow”,
  Nature Ecology & Evolution 2 (2018), 1940–1955, doi: 10.1038/s41559-018-0717-x.
-/

@[expose] public section

open MeasureTheory MathlibExt.Biology.PopulationGenetics.ADMIXTOOLS
open MathlibExt.Biology.PopulationGenetics.FStatistics

namespace WantedExt.Biology.FrequencyDMin

/-- Indicator `b ↦ b.toNat` as a real function (proof-only abbreviation). -/
private def tn (b : Bool) : ℝ := b.toNat

/-- Complementary indicator `b ↦ 1 - b.toNat` (proof-only abbreviation). -/
private def tc (b : Bool) : ℝ := 1 - b.toNat

/-- Polarized ABBA expectation as a product of coordinate terms. -/
private theorem sampleExpect_abbaPol_eq (q : Fin 4 → ℝ) :
    sampleExpect abbaPol q = (1 - q 0) * q 1 * q 2 * (1 - q 3) := by
  have h : abbaPol = fun x =>
      ∏ i, (![tc, tn, tn, tc] : Fin 4 → Bool → ℝ) i (x i) := by
    funext x
    simp only [Fin.prod_univ_four]
    rcases h0 : x 0 <;> rcases h1 : x 1 <;> rcases h2 : x 2 <;> rcases h3 : x 3 <;>
      simp [abbaPol, tn, tc, h0, h1, h2, h3]
  rw [h, sampleExpect_prod]
  simp only [Fin.prod_univ_four]
  simp [tn, tc]

/-- Polarized BABA expectation as a product of coordinate terms. -/
private theorem sampleExpect_babaPol_eq (q : Fin 4 → ℝ) :
    sampleExpect babaPol q = q 0 * (1 - q 1) * q 2 * (1 - q 3) := by
  have h : babaPol = fun x =>
      ∏ i, (![tn, tc, tn, tc] : Fin 4 → Bool → ℝ) i (x i) := by
    funext x
    simp only [Fin.prod_univ_four]
    rcases h0 : x 0 <;> rcases h1 : x 1 <;> rcases h2 : x 2 <;> rcases h3 : x 3 <;>
      simp [babaPol, tn, tc, h0, h1, h2, h3]
  rw [h, sampleExpect_prod]
  simp only [Fin.prod_univ_four]
  simp [tn, tc]

/-- Unpolarized ABBA expectation: the two complementary orientations. -/
private theorem sampleExpect_abba_eq (q : Fin 4 → ℝ) :
    sampleExpect abba q = (1 - q 0) * q 1 * q 2 * (1 - q 3) +
      q 0 * (1 - q 1) * (1 - q 2) * q 3 := by
  have h : abba = fun x =>
      (∏ i, (![tc, tn, tn, tc] : Fin 4 → Bool → ℝ) i (x i)
        + ∏ i, (![tn, tc, tc, tn] : Fin 4 → Bool → ℝ) i (x i)) := by
    funext x
    simp only [Fin.prod_univ_four]
    rcases h0 : x 0 <;> rcases h1 : x 1 <;> rcases h2 : x 2 <;> rcases h3 : x 3 <;>
      simp [abba, tn, tc, h0, h1, h2, h3]
  rw [h, sampleExpect_add, sampleExpect_prod, sampleExpect_prod]
  simp only [Fin.prod_univ_four]
  simp [tn, tc]

/-- Unpolarized BABA expectation: the two complementary orientations. -/
private theorem sampleExpect_baba_eq (q : Fin 4 → ℝ) :
    sampleExpect baba q = q 0 * (1 - q 1) * q 2 * (1 - q 3) +
      (1 - q 0) * q 1 * (1 - q 2) * q 3 := by
  have h : baba = fun x =>
      (∏ i, (![tn, tc, tn, tc] : Fin 4 → Bool → ℝ) i (x i)
        + ∏ i, (![tc, tn, tc, tn] : Fin 4 → Bool → ℝ) i (x i)) := by
    funext x
    simp only [Fin.prod_univ_four]
    rcases h0 : x 0 <;> rcases h1 : x 1 <;> rcases h2 : x 2 <;> rcases h3 : x 3 <;>
      simp [baba, tn, tc, h0, h1, h2, h3]
  rw [h, sampleExpect_add, sampleExpect_prod, sampleExpect_prod]
  simp only [Fin.prod_univ_four]
  simp [tn, tc]

/-- For derived-allele frequencies `q i j` at site `i` (coordinates 0, 1, 2 are P1, P2, P3;
coordinate 3, the outgroup, is not used), the ABBA, BABA and BBAA totals ∑ᵢ (1 − qᵢ₀) qᵢ₁ qᵢ₂,
∑ᵢ qᵢ₀ (1 − qᵢ₁) qᵢ₂ and ∑ᵢ qᵢ₀ qᵢ₁ (1 − qᵢ₂); with the outgroup fixed for the ancestral allele
these are the expected site-pattern counts (Malinsky, Matschiner and Svardal, equations 1a–c). -/
def polarizedTotals {n : ℕ} (q : Fin n → Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![∑ i, (1 - q i 0) * q i 1 * q i 2,
    ∑ i, q i 0 * (1 - q i 1) * q i 2,
    ∑ i, q i 0 * q i 1 * (1 - q i 2)]

/-- Unpolarized ABBA and BABA totals, including complementary allele orientations:
∑ᵢ ((1 − qᵢ₀) qᵢ₁ qᵢ₂ (1 − qᵢ₃) + qᵢ₀ (1 − qᵢ₁) (1 − qᵢ₂) qᵢ₃) and
∑ᵢ (qᵢ₀ (1 − qᵢ₁) qᵢ₂ (1 − qᵢ₃) + (1 − qᵢ₀) qᵢ₁ (1 − qᵢ₂) qᵢ₃). -/
def unpolarizedTotals {n : ℕ} (q : Fin n → Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![∑ i, ((1 - q i 0) * q i 1 * q i 2 * (1 - q i 3) +
      q i 0 * (1 - q i 1) * (1 - q i 2) * q i 3),
    ∑ i, (q i 0 * (1 - q i 1) * q i 2 * (1 - q i 3) +
      (1 - q i 0) * q i 1 * (1 - q i 2) * q i 3)]

/-- The three choices of P3, keeping the outgroup in coordinate 3: the reorderings
(0, 1, 2, 3), (0, 2, 1, 3) and (1, 2, 0, 3). -/
def trioOrder : Fin 3 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 2, 1, 3], ![1, 2, 0, 3]]

/-- The pattern-total pair for each choice of P3: (t₀, t₁), (t₀, t₂) and (t₁, t₂). -/
def trioPair (t : Fin 3 → ℝ) : Fin 3 → Fin 2 → ℝ :=
  ![![t 0, t 1], ![t 0, t 2], ![t 1, t 2]]

/-- Every denominator used in the trio minimum is positive. -/
def positivePairSums (t : Fin 3 → ℝ) : Prop :=
  0 < t 0 + t 1 ∧ 0 < t 0 + t 2 ∧ 0 < t 1 + t 2

/-- Green/Durand signed D, (u − v)/(u + v), with a positive denominator u + v > 0 required at use
sites. -/
noncomputable def signedD (u v : ℝ) (_h : 0 < u + v) : ℝ :=
  (u - v) / (u + v)

/-- D after ordering the first two populations to make its numerator nonnegative. -/
noncomputable def orderedD (u v : ℝ) (h : 0 < u + v) : ℝ :=
  if v ≤ u then signedD u v h else signedD v u (by simpa [add_comm] using h)

/-- For totals t with positive pairwise sums,
min(|t₀ − t₁|/(t₀ + t₁), |t₀ − t₂|/(t₀ + t₂), |t₁ − t₂|/(t₁ + t₂)). -/
noncomputable def minimumD (t : Fin 3 → ℝ) (_h : positivePairSums t) : ℝ :=
  min (|t 0 - t 1| / (t 0 + t 1))
    (min (|t 0 - t 2| / (t 0 + t 2)) (|t 1 - t 2| / (t 1 + t 2)))

/-- The ABBA component of the polarized totals. -/
private theorem pol0 {n : ℕ} (q : Fin n → Fin 4 → ℝ) :
    (polarizedTotals q) 0 = ∑ i, (1 - q i 0) * q i 1 * q i 2 := rfl

/-- The BABA component of the polarized totals. -/
private theorem pol1 {n : ℕ} (q : Fin n → Fin 4 → ℝ) :
    (polarizedTotals q) 1 = ∑ i, q i 0 * (1 - q i 1) * q i 2 := rfl

/-- The BBAA component of the polarized totals. -/
private theorem pol2 {n : ℕ} (q : Fin n → Fin 4 → ℝ) :
    (polarizedTotals q) 2 = ∑ i, q i 0 * q i 1 * (1 - q i 2) := rfl

/-- The ABBA component of the unpolarized totals. -/
private theorem unpol0 {n : ℕ} (q : Fin n → Fin 4 → ℝ) :
    (unpolarizedTotals q) 0 = ∑ i, ((1 - q i 0) * q i 1 * q i 2 * (1 - q i 3) +
      q i 0 * (1 - q i 1) * (1 - q i 2) * q i 3) := rfl

/-- The BABA component of the unpolarized totals. -/
private theorem unpol1 {n : ℕ} (q : Fin n → Fin 4 → ℝ) :
    (unpolarizedTotals q) 1 = ∑ i, (q i 0 * (1 - q i 1) * q i 2 * (1 - q i 3) +
      (1 - q i 0) * q i 1 * (1 - q i 2) * q i 3) := rfl

/-- The total pairs selected by each choice of P3. -/
private theorem trioPair00 (t : Fin 3 → ℝ) : trioPair t 0 0 = t 0 := rfl

/-- The total pairs selected by each choice of P3. -/
private theorem trioPair01 (t : Fin 3 → ℝ) : trioPair t 0 1 = t 1 := rfl

/-- The total pairs selected by each choice of P3. -/
private theorem trioPair10 (t : Fin 3 → ℝ) : trioPair t 1 0 = t 0 := rfl

/-- The total pairs selected by each choice of P3. -/
private theorem trioPair11 (t : Fin 3 → ℝ) : trioPair t 1 1 = t 2 := rfl

/-- The total pairs selected by each choice of P3. -/
private theorem trioPair20 (t : Fin 3 → ℝ) : trioPair t 2 0 = t 1 := rfl

/-- The total pairs selected by each choice of P3. -/
private theorem trioPair21 (t : Fin 3 → ℝ) : trioPair t 2 1 = t 2 := rfl

/-- Coordinates of the trio reorderings. -/
private theorem trioOrder00 : trioOrder 0 0 = 0 := rfl

/-- Coordinates of the trio reorderings. -/
private theorem trioOrder01 : trioOrder 0 1 = 1 := rfl

/-- Coordinates of the trio reorderings. -/
private theorem trioOrder02 : trioOrder 0 2 = 2 := rfl

/-- Coordinates of the trio reorderings. -/
private theorem trioOrder10 : trioOrder 1 0 = 0 := rfl

/-- Coordinates of the trio reorderings. -/
private theorem trioOrder11 : trioOrder 1 1 = 2 := rfl

/-- Coordinates of the trio reorderings. -/
private theorem trioOrder12 : trioOrder 1 2 = 1 := rfl

/-- Coordinates of the trio reorderings. -/
private theorem trioOrder20 : trioOrder 2 0 = 1 := rfl

/-- Coordinates of the trio reorderings. -/
private theorem trioOrder21 : trioOrder 2 1 = 2 := rfl

/-- Coordinates of the trio reorderings. -/
private theorem trioOrder22 : trioOrder 2 2 = 0 := rfl

/-- Absolute signed D as an absolute difference over the pair sum. -/
private theorem abs_signedD (u v : ℝ) (h : 0 < u + v) :
    |signedD u v h| = |u - v| / (u + v) := by
  unfold signedD
  rw [abs_div, abs_of_pos h]

/-- Ordering the first two populations gives the absolute signed D. -/
private theorem orderedD_eq (u v : ℝ) (h : 0 < u + v) :
    0 ≤ orderedD u v h ∧ orderedD u v h = |signedD u v h| := by
  unfold orderedD
  by_cases hle : v ≤ u
  · rw [ite_eq_left hle]
    unfold signedD
    have hnn : 0 ≤ (u - v) / (u + v) := div_nonneg (sub_nonneg.mpr hle) h.le
    exact ⟨hnn, (abs_of_nonneg hnn).symm⟩
  · rw [ite_eq_right hle]
    unfold signedD
    have huv : u < v := not_le.mp hle
    have hnn : 0 ≤ (v - u) / (v + u) :=
      div_nonneg (sub_nonneg.mpr huv.le) (by linarith [h])
    have heq : (u - v) / (u + v) = -((v - u) / (v + u)) := by
      rw [← neg_div]
      congr 1
      · ring
      · exact add_comm _ _
    refine ⟨hnn, ?_⟩
    simp only [heq, abs_neg, abs_of_nonneg hnn]

/-- Frequency-based ABBA–BABA counts and the minimum D score of a trio.

Coordinates 0, 1, 2, 3 represent P1, P2, P3, O. Frequencies lie in [0, 1];
polarized counts assume an ancestral outgroup. The counts are real expected counts
under independent draws of one allele per population at each site, as encoded by
`sampleExpect` and its product factorization `sampleExpect_prod`. The BBAA expectation
uses `abbaPol` with coordinates (P3, P1, P2, O). No independence across sites is needed
to add expectations. `integral_eq_sampleExpect` supplies the probabilistic interpretation
for measurable independent Boolean draws with the specified marginals.

The three choices of P3 select the three pairs of totals. Ordering P1 and P2 gives
the absolute signed D, and `minimumD` minimizes normalized differences, not raw
numerators. All three denominators must be positive; no score is assigned when
this fails. The totals (1, 3, 6) illustrate the distinction.

For a fixed true tree arrangement without gene flow, the null clause uses a finite-edge
`DriftModel`, its square-integrability and orthogonality assumptions, explicit disjoint
P1–P2 and P3–O paths, integrable unpolarized expectations, and an ancestral outgroup.
It is the finite-site polarized consequence of
`DriftModel.integral_sampleExpect_abba_eq_baba`. The minimum is pointwise at most
absolute D in that arrangement. The null conclusion is equality of expected counts.
Selection of the arrangement and sign makes the score nonnegative; the page's warning
that this does not give a finite-sample expectation-zero statistic is interpretation,
not an additional expectation claim here. A significantly positive score assessed by
block jackknife is evidence of gene flow without knowing the trio topology; this
statistical interpretation is not an unconditional implication from a positive observed score.

With a polymorphic outgroup, complementary orientations give the unpolarized totals.
Their Green/Durand signed D is the negative of Patterson's four-population D with
numerator ∑ᵢ (pᵢ₁ - pᵢ₂)(pᵢ₃ - pᵢO) and denominator
∑ᵢ (pᵢ₁ + pᵢ₂ - 2pᵢ₁pᵢ₂)(pᵢ₃ + pᵢO - 2pᵢ₃pᵢO).
Swapping P1 and P2 reconciles the signs.

Sources: M. Malinsky, M. Matschiner, H. Svardal, “Dsuite — Fast D-statistics and related
admixture evidence from VCF files”, Molecular Ecology Resources (2020),
doi: 10.1111/1755-0998.13265; M. Malinsky, H. Svardal, A. M. Tyers et al.,
“Whole-genome sequences of Malawi cichlids reveal multiple radiations interconnected
by gene flow”, Nature Ecology & Evolution 2 (2018), 1940–1955,
doi: 10.1038/s41559-018-0717-x. -/
public theorem frequency_counts_minimum_d (n : ℕ) :
    (∀ (q : Fin n → Fin 4 → ℝ)
      (hq : ∀ i j, q i j ∈ Set.Icc (0 : ℝ) 1)
      (hO : ∀ i, q i 3 = 0)
      (hPos : positivePairSums (polarizedTotals q)),
      let t := polarizedTotals q
      t = ![∑ i, sampleExpect abbaPol (q i),
        ∑ i, sampleExpect babaPol (q i),
        ∑ i, sampleExpect abbaPol ![q i 2, q i 0, q i 1, q i 3]] ∧
      (∀ r : Fin 3,
        ![(polarizedTotals (fun i j => q i (trioOrder r j))) 0,
          (polarizedTotals (fun i j => q i (trioOrder r j))) 1] = trioPair t r) ∧
      (∀ r : Fin 3, ∃ hPair : 0 < trioPair t r 0 + trioPair t r 1,
        0 ≤ orderedD (trioPair t r 0) (trioPair t r 1) hPair ∧
        orderedD (trioPair t r 0) (trioPair t r 1) hPair =
          |signedD (trioPair t r 0) (trioPair t r 1) hPair| ∧
        minimumD t hPos ≤ |signedD (trioPair t r 0) (trioPair t r 1) hPair|) ∧
      minimumD t hPos =
        min (|signedD (t 0) (t 1) hPos.1|)
          (min (|signedD (t 0) (t 2) hPos.2.1|)
            (|signedD (t 1) (t 2) hPos.2.2|)) ∧
      0 ≤ minimumD t hPos) ∧
    (∀ (q : Fin n → Fin 4 → ℝ) (hq : ∀ i j, q i j ∈ Set.Icc (0 : ℝ) 1),
      let u := unpolarizedTotals q
      u = ![∑ i, sampleExpect abba (q i), ∑ i, sampleExpect baba (q i)] ∧
      (∀ hO : ∀ i, q i 3 = 0,
        u = ![(polarizedTotals q) 0, (polarizedTotals q) 1]) ∧
      (∀ hPos : 0 < u 0 + u 1,
        signedD (u 0) (u 1) hPos =
          -((∑ i, (q i 0 - q i 1) * (q i 2 - q i 3)) /
            (∑ i, (q i 0 + q i 1 - 2 * q i 0 * q i 1) *
              (q i 2 + q i 3 - 2 * q i 2 * q i 3))))) ∧
    (∀ (Ω E : Type) [m : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] [Fintype E]
      (M : Fin n → DriftModel μ E (Fin 4))
      (hFreq : ∀ i j ω, (M i).freq j ω ∈ Set.Icc (0 : ℝ) 1)
      (hO : ∀ i ω, (M i).freq 3 ω = 0)
      (hDisjoint : ∀ i e,
        ((M i).weight 0 e - (M i).weight 1 e) *
          ((M i).weight 2 e - (M i).weight 3 e) = 0)
      (hAbba : ∀ i, Integrable
        (fun ω => sampleExpect abba (fun j => (M i).freq j ω)) μ)
      (hBaba : ∀ i, Integrable
        (fun ω => sampleExpect baba (fun j => (M i).freq j ω)) μ),
      (∫ ω, (polarizedTotals (fun i j => (M i).freq j ω)) 0 ∂μ) =
        ∫ ω, (polarizedTotals (fun i j => (M i).freq j ω)) 1 ∂μ) ∧
    (∃ hExample : positivePairSums (![1, 3, 6] : Fin 3 → ℝ),
      minimumD ![1, 3, 6] hExample = 3 / 9 ∧
      |(1 : ℝ) - 3| < |(3 : ℝ) - 6| ∧
      |(1 : ℝ) - 3| < |(1 : ℝ) - 6| ∧
      |(1 : ℝ) - 3| / (1 + 3) = 2 / 4 ∧
      (3 : ℝ) / 9 < 2 / 4)
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q _ hO hPos
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [funext_iff]
      intro j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl | rfl
      · simp only [pol0, Matrix.cons_val_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [sampleExpect_abbaPol_eq, hO i]
        ring
      · simp only [pol1, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [sampleExpect_babaPol_eq, hO i]
        ring
      · simp only [pol2, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [sampleExpect_abbaPol_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          hO i]
        ring
    · intro r
      have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr with rfl | rfl | rfl
      · rw [funext_iff, Fin.forall_fin_two]
        refine ⟨?_, ?_⟩
        · simp only [Matrix.cons_val_zero, trioPair00, pol0, trioOrder00, trioOrder01,
            trioOrder02]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, trioPair01, pol1,
            trioOrder00, trioOrder01, trioOrder02]
      · rw [funext_iff, Fin.forall_fin_two]
        refine ⟨?_, ?_⟩
        · simp only [Matrix.cons_val_zero, trioPair10, pol0, trioOrder10, trioOrder11,
            trioOrder12]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, trioPair11, pol1,
            trioOrder10, trioOrder11, trioOrder12]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      · rw [funext_iff, Fin.forall_fin_two]
        refine ⟨?_, ?_⟩
        · simp only [Matrix.cons_val_zero, trioPair20, pol0, trioOrder20, trioOrder21,
            trioOrder22]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, trioPair21, pol1,
            trioOrder20, trioOrder21, trioOrder22]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
    · intro r
      have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr with rfl | rfl | rfl
      · simp only [trioPair00, trioPair01]
        refine ⟨hPos.1, (orderedD_eq _ _ hPos.1).1, (orderedD_eq _ _ hPos.1).2, ?_⟩
        simp only [abs_signedD]
        unfold minimumD
        exact min_le_left _ _
      · simp only [trioPair10, trioPair11]
        refine ⟨hPos.2.1, (orderedD_eq _ _ hPos.2.1).1, (orderedD_eq _ _ hPos.2.1).2, ?_⟩
        simp only [abs_signedD]
        unfold minimumD
        exact (min_le_right _ _).trans (min_le_left _ _)
      · simp only [trioPair20, trioPair21]
        refine ⟨hPos.2.2, (orderedD_eq _ _ hPos.2.2).1, (orderedD_eq _ _ hPos.2.2).2, ?_⟩
        simp only [abs_signedD]
        unfold minimumD
        exact (min_le_right _ _).trans (min_le_right _ _)
    · unfold minimumD
      simp only [abs_signedD]
    · unfold minimumD
      apply le_min
      · exact div_nonneg (abs_nonneg _) hPos.1.le
      · apply le_min
        · exact div_nonneg (abs_nonneg _) hPos.2.1.le
        · exact div_nonneg (abs_nonneg _) hPos.2.2.le
  · intro q _
    refine ⟨?_, ?_, ?_⟩
    · rw [funext_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simp only [unpol0, Matrix.cons_val_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [sampleExpect_abba_eq]
      · simp only [unpol1, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [sampleExpect_baba_eq]
    · intro hO
      rw [funext_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simp only [unpol0, Matrix.cons_val_zero, pol0]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hO i]
        ring
      · simp only [unpol1, Matrix.cons_val_zero, Matrix.cons_val_one, pol1]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hO i]
        ring
    · intro hPos
      have hu0 : (unpolarizedTotals q) 0
          = ∑ i, ((1 - q i 0) * q i 1 * q i 2 * (1 - q i 3) +
            q i 0 * (1 - q i 1) * (1 - q i 2) * q i 3) := unpol0 q
      have hu1 : (unpolarizedTotals q) 1
          = ∑ i, (q i 0 * (1 - q i 1) * q i 2 * (1 - q i 3) +
            (1 - q i 0) * q i 1 * (1 - q i 2) * q i 3) := unpol1 q
      have hsub : (unpolarizedTotals q) 0 - (unpolarizedTotals q) 1
          = -(∑ i, (q i 0 - q i 1) * (q i 2 - q i 3)) := by
        simp only [hu0, hu1, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hadd : (unpolarizedTotals q) 0 + (unpolarizedTotals q) 1
          = ∑ i, (q i 0 + q i 1 - 2 * q i 0 * q i 1) *
              (q i 2 + q i 3 - 2 * q i 2 * q i 3) := by
        simp only [hu0, hu1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      unfold signedD
      simp only [hsub, hadd]
      exact neg_div _ _
  · intro Ω E m μ _ _ M _ hO hDisjoint hAbba hBaba
    have hpol0 : ∀ ω, (polarizedTotals (fun i j => (M i).freq j ω)) 0
        = ∑ i, sampleExpect abba (fun j => (M i).freq j ω) := by
      intro ω
      simp only [pol0]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [sampleExpect_abba_eq, hO i ω]
      ring
    have hpol1 : ∀ ω, (polarizedTotals (fun i j => (M i).freq j ω)) 1
        = ∑ i, sampleExpect baba (fun j => (M i).freq j ω) := by
      intro ω
      simp only [pol1]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [sampleExpect_baba_eq, hO i ω]
      ring
    have e0 : (fun ω => (polarizedTotals (fun i j => (M i).freq j ω)) 0)
        = fun ω => ∑ i, sampleExpect abba (fun j => (M i).freq j ω) := funext hpol0
    have e1 : (fun ω => (polarizedTotals (fun i j => (M i).freq j ω)) 1)
        = fun ω => ∑ i, sampleExpect baba (fun j => (M i).freq j ω) := funext hpol1
    rw [e0, e1, integral_finsetSum _ (fun i _ => hAbba i),
      integral_finsetSum _ (fun i _ => hBaba i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfun : ∀ ω, (fun j => (M i).freq j ω)
        = ![(M i).freq 0 ω, (M i).freq 1 ω, (M i).freq 2 ω, (M i).freq 3 ω] :=
      fun ω => (FinVec.etaExpand_eq _).symm
    have eab : (fun ω => sampleExpect abba (fun j => (M i).freq j ω))
        = fun ω => sampleExpect abba
          ![(M i).freq 0 ω, (M i).freq 1 ω, (M i).freq 2 ω, (M i).freq 3 ω] :=
      funext fun ω => by simp only [hfun ω]
    have eba : (fun ω => sampleExpect baba (fun j => (M i).freq j ω))
        = fun ω => sampleExpect baba
          ![(M i).freq 0 ω, (M i).freq 1 ω, (M i).freq 2 ω, (M i).freq 3 ω] :=
      funext fun ω => by simp only [hfun ω]
    rw [eab, eba]
    refine (M i).integral_sampleExpect_abba_eq_baba (hDisjoint i) ?_ ?_
    · simp only [← eab]
      exact hAbba i
    · simp only [← eba]
      exact hBaba i
  · have ex0 : (![1, 3, 6] : Fin 3 → ℝ) 0 = 1 := rfl
    have ex1 : (![1, 3, 6] : Fin 3 → ℝ) 1 = 3 := rfl
    have ex2 : (![1, 3, 6] : Fin 3 → ℝ) 2 = 6 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold positivePairSums
      simp only [ex0, ex1, ex2]
      refine ⟨?_, ?_, ?_⟩ <;> norm_num
    · unfold minimumD
      simp only [ex0, ex1, ex2]
      have hle1 : |(3 : ℝ) - 6| / (3 + 6) ≤ |(1 : ℝ) - 6| / (1 + 6) := by norm_num
      simp only [min_eq_right hle1]
      have hle2 : |(3 : ℝ) - 6| / (3 + 6) ≤ |(1 : ℝ) - 3| / (1 + 3) := by norm_num
      simp only [min_eq_right hle2]
      norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num

end WantedExt.Biology.FrequencyDMin
