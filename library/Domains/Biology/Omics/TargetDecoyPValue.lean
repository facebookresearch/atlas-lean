/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Nonparametric.EmpiricalPValue
public import MathlibExt.Probability.CdfContinuityPoints
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Order.Lattice

/-!
# Target–decoy p-values for peptide–spectrum matches

In tandem mass spectrometry each of `q` observed spectra `g` is scored against every peptide of a
target database `T` and of a decoy database `D` by a score `BF g p` (in the source, a Bayes
factor). The target and decoy scores of spectrum `g` are the best scores over the two databases,
`z_g^(T) = max_{p ∈ T} BF g p` and `z_g^(D) = max_{p ∈ D} BF g p` (`bestScore`), and
`H_g = 1` when the peptide that generated spectrum `g` belongs to `T` (`inDatabase`). Here
`H g ω = false` encodes `H_g = 0`. A score-ordering error (`IsScoreOrderingError`) is the case
where the generator belongs to `T` but some peptide of `T` scores strictly higher.

The target–decoy p-value of spectrum `g` is the empirical p-value of the target score against all
`q` decoy scores, `p_g = (1 + #{h | z_g^(T) ≤ z_h^(D)}) / (q + 1)`, which is
`ProbabilityTheory.empiricalPValue (zT g ω) (zD · ω)`.

## Main results

* `isScoreOrderingError_iff_lt_bestScore`: for a nonempty target database, a score-ordering
  error occurs exactly when the generator belongs to `T` and its score is strictly smaller than
  the best target score.
* `inDatabase_eq_true_of_isScoreOrderingError`: a score-ordering error happens only when
  `H_g = 1`.
* `abs_cond_measureReal_empiricalPValue_le_sub_le`: suppose the target scores, decoy scores and
  indicators are measurable, (i) the triples `(zT h, zD h, H h)` are independent and
  identically distributed under a probability measure `μ`, and (ii) for a spectrum `g` the law of
  `zT g` under `μ` conditioned on `H g = false` is the law of `zD g`, whose distribution function
  is continuous. Then for every `u ∈ [0, 1]`, `|P(p_g ≤ u | H_g = 0) - u| ≤ 2 / q`.
* `abs_cond_measureReal_empiricalPValue_neg_le_sub_le`: under the same hypotheses, the same bound
  for the p-value `(1 + #{h | z_h^(D) ≤ z_g^(T)}) / (q + 1)` that counts decoy scores at most the
  target score.
* `abs_cond_measureReal_bestScore_le_sub_le`: the first bound for scores that are best scores
  over nonempty target and decoy databases, with measurable peptide scores, and `H_g` the
  membership of the generating peptide in the target database, assumed measurable, under
  hypotheses (i) and (ii) on these triples.

The bound `2 / q` makes the source's `O(q⁻¹)` explicit. In the proof, conditioning on `H g = false`
keeps the family obtained from the decoy scores by replacing `zD g` with `zT g` independent and
identically distributed with the law of `zD g` (`ProbabilityTheory.iIndepFun.cond`), and the
remaining decoy score `zD g` changes the count by at most one
(`ProbabilityTheory.abs_measureReal_empiricalPValue_le_sub_le`).

## References

* C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in peptide-tandem
  mass spectrum matches with application to nanobody peptide identification*, Ann. Appl. Stat.
  19 (2025), 614–636, <https://doi.org/10.1214/24-aoas1975>; numbering as in arXiv:2110.07818v1:
  Section 1 (score-ordering and database incompleteness errors), Section 3 (definition of `H_g`),
  Section 3.1 (Proposition 3.1), and Section S8.1 of the Supplement (proof of Proposition 3.1).
-/

@[expose] public section

namespace Domains.Biology.Omics.TargetDecoyPValue

open MeasureTheory ProbabilityTheory Finset

variable {P : Type*}

/-- **Best database score of a spectrum.** For a nonempty finite peptide database `S` and scores
`BF : P → ℝ` of one spectrum against the peptides, `bestScore S hS BF = max_{p ∈ S} BF p`, the
`Finset.sup'` of `BF` over `S`.

Source: C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in
peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann.
Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Proposition 3.1 (the target
and decoy scores `z_g^(T) = max_{P ∈ T} BF_g(P)` and `z_g^(D) = max_{P ∈ D} BF_g(P)`). -/
noncomputable def bestScore (S : Finset P) (hS : S.Nonempty) (BF : P → ℝ) : ℝ :=
  S.sup' hS BF

/-- **Database membership of the generating peptide.** For a peptide database `S` and a peptide
`p`, `inDatabase S p = decide (p ∈ S)`. With `S` the target database and `p` the peptide that
generated spectrum `g`, this is the indicator `H_g`: `true` encodes `H_g = 1` and `false` encodes
`H_g = 0`.

Source: C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in
peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann.
Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Section 3
(`H_g = I(spectrum g was generated by some P ∈ T)`). -/
def inDatabase [DecidableEq P] (S : Finset P) (p : P) : Bool :=
  decide (p ∈ S)

/-- **Score-ordering error.** For a target database `S`, scores `BF : P → ℝ` of one spectrum and
the peptide `p` that generated it, `IsScoreOrderingError S BF p` holds when `p ∈ S` and some
peptide `p' ∈ S` has `BF p < BF p'`.

Source: C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in
peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann.
Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Section 1 (the inferred
match `P̂` is wrong although `T` contains the true generator `P*`, because
`Score(P̂, S) > Score(P*, S)`) and Section 3.1 (the score-ordering error rate). -/
def IsScoreOrderingError (S : Finset P) (BF : P → ℝ) (p : P) : Prop :=
  p ∈ S ∧ ∃ p' ∈ S, BF p < BF p'

/-- **Score-ordering errors are strict deficits from the best target score.** For a nonempty
target database `S`, scores `BF : P → ℝ` and a generating peptide `p`, a score-ordering error
occurs iff `p ∈ S` and `BF p < bestScore S hS BF`.

Source: C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in
peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann.
Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Section 1 (score-ordering
errors, with the inferred match `P̂ = argmax_{P ∈ T} Score(P, S)`) and Section 3.1. -/
theorem isScoreOrderingError_iff_lt_bestScore (S : Finset P) (hS : S.Nonempty) (BF : P → ℝ)
    (p : P) : IsScoreOrderingError S BF p ↔ p ∈ S ∧ BF p < bestScore S hS BF := by
  constructor
  · rintro ⟨hp, p', hp', hlt⟩
    exact ⟨hp, hlt.trans_le (Finset.le_sup' BF hp')⟩
  · rintro ⟨hp, hlt⟩
    obtain ⟨p', hp', heq⟩ := Finset.exists_mem_eq_sup' hS BF
    exact ⟨hp, p', hp', by rw [bestScore, heq] at hlt; exact hlt⟩

/-- **Score-ordering errors happen only when the generator is in the target database.** For a
target database `S`, scores `BF : P → ℝ` and a generating peptide `p`, a score-ordering error
implies `inDatabase S p = true`, that is `H_g = 1`.

Source: C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in
peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann.
Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Section 1 (score-ordering
errors need `T` to contain the true generator) and Section 3.1 (the score-ordering error rate
`1 - P{G_g(P̂_g) | H_g = 1, S_g, t_g}`). -/
theorem inDatabase_eq_true_of_isScoreOrderingError [DecidableEq P] {S : Finset P}
    {BF : P → ℝ} {p : P} (h : IsScoreOrderingError S BF p) : inDatabase S p = true := by
  simpa [inDatabase] using h.1

/-- Under the target–decoy hypotheses, conditioning on `H g = false` makes the decoy scores with
the `g`-th one replaced by the target score i.i.d. with the law of `zD g`, which has no atoms. -/
private theorem cond_iid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q : ℕ} {zT zD : Fin q → Ω → ℝ} {H : Fin q → Ω → Bool}
    (hzT : ∀ h, Measurable (zT h)) (hzD : ∀ h, Measurable (zD h)) (hH : ∀ h, Measurable (H h))
    (hind : iIndepFun (fun h ω => (zT h ω, zD h ω, H h ω)) μ)
    (hident : ∀ h h', IdentDistrib (fun ω => (zT h ω, zD h ω, H h ω))
      (fun ω => (zT h' ω, zD h' ω, H h' ω)) μ μ)
    (g : Fin q) (hnull : (μ[|H g ⁻¹' {false}]).map (zT g) = μ.map (zD g))
    (hcont : Continuous (cdf (μ.map (zD g)))) :
    IsProbabilityMeasure (μ[|H g ⁻¹' {false}]) ∧
      iIndepFun (Function.update zD g (zT g)) (μ[|H g ⁻¹' {false}]) ∧
      (∀ h, HasLaw (Function.update zD g (zT g) h) (μ.map (zD g)) (μ[|H g ⁻¹' {false}])) ∧
      ∀ x, μ.map (zD g) {x} = 0 := by
  classical
  set E := H g ⁻¹' {false} with hE
  have hμE : μ E ≠ 0 := by
    intro h0
    have h1 : (μ[|E]).map (zT g) = 0 := by
      rw [cond_eq_zero_of_meas_eq_zero h0, Measure.map_zero]
    rw [hnull] at h1
    have h2 := measure_univ (μ := μ.map (zD g))
    rw [h1] at h2
    simp at h2
  have hprob : IsProbabilityMeasure (μ[|E]) := cond_isProbabilityMeasure hμE
  set t : Fin q → Set Bool := fun h => if h = g then {false} else Set.univ with ht
  have hEeq : E = ⋂ h, H h ⁻¹' t h := by
    ext ω
    simp only [hE, ht, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    constructor
    · intro hω h
      by_cases hh : h = g
      · subst hh
        simpa using hω
      · simp [hh]
    · intro hω
      simpa using hω g
  set Y := Function.update zD g (zT g) with hY
  have hpair : iIndepFun (fun h ω => (Y h ω, H h ω)) μ := by
    have hc := hind.comp (fun h (x : ℝ × ℝ × Bool) => (if h = g then x.1 else x.2.1, x.2.2))
      fun h => by
        by_cases hh : h = g
        · simpa [hh] using measurable_fst.prodMk (measurable_snd.comp measurable_snd)
        · simpa [hh] using (measurable_fst.comp measurable_snd).prodMk
            (measurable_snd.comp measurable_snd)
    convert hc using 2 with h
    funext ω
    by_cases hh : h = g
    · subst hh
      simp [hY]
    · simp [hY, hh]
  have htm : ∀ h, MeasurableSet (t h) := fun h => by
    by_cases hh : h = g <;> simp [ht, hh]
  have hpos : ∀ h, μ (H h ⁻¹' t h) ≠ 0 := by
    intro h
    by_cases hh : h = g
    · subst hh
      simpa [ht] using hμE
    · rw [show t h = Set.univ from ite_eq_right hh, Set.preimage_univ, measure_univ]
      exact one_ne_zero
  have hYm : ∀ h, Measurable (Y h) := by
    intro h
    by_cases hh : h = g
    · subst hh
      simpa [hY] using hzT h
    · simpa [hY, Function.update_of_ne hh] using hzD h
  refine ⟨hprob, ?_, ?_, ?_⟩
  · rw [hEeq]
    exact hpair.cond hH hpos htm
  · intro h
    refine ⟨(hYm h).aemeasurable, ?_⟩
    by_cases hh : h = g
    · subst hh
      simpa [hY] using hnull
    · ext A hA
      have hci := cond_iInter (s := {h}) (f := fun i => Y i ⁻¹' A) hH hpair
        (fun i hi => ⟨A, hA, rfl⟩) (fun i _ => hpos i) htm
      simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton] at hci
      rw [Measure.map_apply (hYm h) hA, hEeq, hci]
      have hth : H h ⁻¹' t h = Set.univ := by
        rw [show t h = Set.univ from ite_eq_right hh, Set.preimage_univ]
      rw [hth, cond_univ]
      have hid : IdentDistrib (zD h) (zD g) μ μ :=
        (hident h g).comp (measurable_fst.comp measurable_snd)
      rw [← hid.map_eq, Measure.map_apply (hzD h) hA]
      simp [hY, Function.update_of_ne hh]
  · intro x
    exact MathlibExt.Probability.CdfContinuityPoints.cdf_continuousAt_singleton_null _ x
      hcont.continuousAt

/-- **Target–decoy p-values are uniform up to `2 / q` under the null.** For spectra
`h = 0, …, q - 1` on a probability space with measure `μ`, let `zT h` and `zD h` be the target and
decoy scores and `H h` the target-membership indicator, where `H h ω = false` encodes `H_h = 0`.
Suppose that all scores and indicators are measurable, that (i) the triples
`(zT h, zD h, H h)` are independent under `μ` and identically distributed, and that (ii) for the
spectrum `g` the law of `zT g` under `μ` conditioned on `H g = false` equals the law of `zD g`,
whose distribution function is continuous. Then for every `u ∈ [0, 1]` the target–decoy p-value
`p_g = (1 + #{h | zT g ≤ zD h}) / (q + 1)` satisfies `|P(p_g ≤ u | H_g = 0) - u| ≤ 2 / q`, where
the conditional probability is taken under `μ[|H g ⁻¹' {false}]`.

Source: C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in
peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann.
Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Proposition 3.1
(`sup_{u ∈ [0, 1]} |P(p_g ≤ u | H_g = 0) - u| = O(q⁻¹)`, stated there for the count
`∑_h I{z_g^(T) ≥ z_h^(D)}`, which is `abs_cond_measureReal_empiricalPValue_neg_le_sub_le`) and
its proof in Section S8.1 of the Supplement. -/
theorem abs_cond_measureReal_empiricalPValue_le_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℕ} {zT zD : Fin q → Ω → ℝ}
    {H : Fin q → Ω → Bool} (hzT : ∀ h, Measurable (zT h)) (hzD : ∀ h, Measurable (zD h))
    (hH : ∀ h, Measurable (H h))
    (hind : iIndepFun (fun h ω => (zT h ω, zD h ω, H h ω)) μ)
    (hident : ∀ h h', IdentDistrib (fun ω => (zT h ω, zD h ω, H h ω))
      (fun ω => (zT h' ω, zD h' ω, H h' ω)) μ μ)
    (g : Fin q) (hnull : (μ[|H g ⁻¹' {false}]).map (zT g) = μ.map (zD g))
    (hcont : Continuous (cdf (μ.map (zD g)))) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |(μ[|H g ⁻¹' {false}]).real {ω | empiricalPValue (zT g ω) (fun h => zD h ω) ≤ u} - u| ≤
      2 / q := by
  obtain ⟨hprob, hYind, hYlaw, hAtom⟩ := cond_iid hzT hzD hH hind hident g hnull hcont
  have h := abs_measureReal_empiricalPValue_le_sub_le g hYind (μ.map (zD g)) hYlaw hAtom hu0 hu1
  simpa using h

/-- **Target–decoy p-values counting decoys at most the target are uniform up to `2 / q`.** Under
the hypotheses of `abs_cond_measureReal_empiricalPValue_le_sub_le`: target scores `zT h`, decoy
scores `zD h` and indicators `H h` (with `H h ω = false` encoding `H_h = 0`) are measurable, (i)
the triples `(zT h, zD h, H h)` are independent under the probability measure `μ` and identically
distributed, and (ii) for the spectrum `g` the law of `zT g` under `μ` conditioned on
`H g = false` equals the law of `zD g`, whose distribution function is continuous. Then for every
`u ∈ [0, 1]` the p-value `(1 + #{h | zD h ≤ zT g}) / (q + 1)`, written
`empiricalPValue (-zT g) (-zD)`, satisfies `|P(p_g ≤ u | H_g = 0) - u| ≤ 2 / q`.

Source: C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in
peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann.
Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Proposition 3.1, with
`p_g = [1 + ∑_{h=1}^q I{z_g^(T) ≥ z_h^(D)}] / (q + 1)`, and its proof in Section S8.1 of the
Supplement. -/
theorem abs_cond_measureReal_empiricalPValue_neg_le_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℕ} {zT zD : Fin q → Ω → ℝ}
    {H : Fin q → Ω → Bool} (hzT : ∀ h, Measurable (zT h)) (hzD : ∀ h, Measurable (zD h))
    (hH : ∀ h, Measurable (H h))
    (hind : iIndepFun (fun h ω => (zT h ω, zD h ω, H h ω)) μ)
    (hident : ∀ h h', IdentDistrib (fun ω => (zT h ω, zD h ω, H h ω))
      (fun ω => (zT h' ω, zD h' ω, H h' ω)) μ μ)
    (g : Fin q) (hnull : (μ[|H g ⁻¹' {false}]).map (zT g) = μ.map (zD g))
    (hcont : Continuous (cdf (μ.map (zD g)))) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |(μ[|H g ⁻¹' {false}]).real
        {ω | empiricalPValue (-zT g ω) (fun h => -zD h ω) ≤ u} - u| ≤ 2 / q := by
  obtain ⟨hprob, hYind, hYlaw, hAtom⟩ := cond_iid hzT hzD hH hind hident g hnull hcont
  have h := abs_measureReal_empiricalPValue_neg_le_sub_le g hYind (μ.map (zD g)) hYlaw hAtom
    hu0 hu1
  simpa using h

/-- **Target–decoy p-values from database scores.** Let `T` and `D` be nonempty finite target
and decoy peptide databases, `BF h p` the measurable score of spectrum `h` against peptide `p`,
and `gen h` the peptide that generated spectrum `h`, on a probability space with measure `μ`. Put
`zT h = bestScore T hT (BF h · ·)`, `zD h = bestScore D hD (BF h · ·)` and
`H h = inDatabase T (gen h ·)`, and suppose `H h` is measurable for every `h`. Suppose (i) the
triples `(zT h, zD h, H h)` are independent under `μ` and identically distributed, and (ii) for
the spectrum `g` the law of `zT g` conditioned on `H g = false` equals the law of `zD g`, whose
distribution function is continuous. Then for every `u ∈ [0, 1]` the target–decoy p-value
`p_g = (1 + #{h | zT g ≤ zD h}) / (q + 1)` satisfies `|P(p_g ≤ u | H_g = 0) - u| ≤ 2 / q`.

Source: C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in
peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann.
Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Section 3 (definition of
`H_g`) and Proposition 3.1, with its proof in Section S8.1 of the Supplement. -/
theorem abs_cond_measureReal_bestScore_le_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [DecidableEq P] {q : ℕ} (T D : Finset P)
    (hT : T.Nonempty) (hD : D.Nonempty) (BF : Fin q → P → Ω → ℝ) (gen : Fin q → Ω → P)
    (hBF : ∀ h p, Measurable (BF h p)) (hH : ∀ h, Measurable fun ω => inDatabase T (gen h ω))
    (hind : iIndepFun (fun h ω => (bestScore T hT (fun p => BF h p ω),
      bestScore D hD (fun p => BF h p ω), inDatabase T (gen h ω))) μ)
    (hident : ∀ h h', IdentDistrib
      (fun ω => (bestScore T hT (fun p => BF h p ω), bestScore D hD (fun p => BF h p ω),
        inDatabase T (gen h ω)))
      (fun ω => (bestScore T hT (fun p => BF h' p ω), bestScore D hD (fun p => BF h' p ω),
        inDatabase T (gen h' ω))) μ μ)
    (g : Fin q)
    (hnull : (μ[|(fun ω => inDatabase T (gen g ω)) ⁻¹' {false}]).map
      (fun ω => bestScore T hT (fun p => BF g p ω)) =
        μ.map (fun ω => bestScore D hD (fun p => BF g p ω)))
    (hcont : Continuous (cdf (μ.map (fun ω => bestScore D hD (fun p => BF g p ω)))))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |(μ[|(fun ω => inDatabase T (gen g ω)) ⁻¹' {false}]).real
        {ω | empiricalPValue (bestScore T hT (fun p => BF g p ω))
          (fun h => bestScore D hD (fun p => BF h p ω)) ≤ u} - u| ≤ 2 / q := by
  have hmeas : ∀ (S : Finset P) (hS : S.Nonempty) h,
      Measurable fun ω => bestScore S hS (fun p => BF h p ω) := by
    intro S hS h
    have hm := Finset.measurable_sup' hS (f := fun p => BF h p) fun p _ => hBF h p
    convert hm using 1
    funext ω
    simp [bestScore, Finset.sup'_apply]
  exact abs_cond_measureReal_empiricalPValue_le_sub_le
    (zT := fun h ω => bestScore T hT (fun p => BF h p ω))
    (zD := fun h ω => bestScore D hD (fun p => BF h p ω))
    (H := fun h ω => inDatabase T (gen h ω)) (hmeas T hT) (hmeas D hD) hH hind hident g hnull
    hcont hu0 hu1

end Domains.Biology.Omics.TargetDecoyPValue
