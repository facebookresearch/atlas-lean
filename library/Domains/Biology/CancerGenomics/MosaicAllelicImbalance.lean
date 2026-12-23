/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.Absolute
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Allelic imbalance as a function of clonal cell fraction

At a heterozygous site the two homologues of a diploid genome carry the alleles `A` and `B`. In a
sample in which a fraction `c` of cells carries a mosaic chromosomal alteration and the other cells
are normal, a normal cell carries one copy of each allele and an altered cell the copies the
alteration leaves. Jacobs et al. (2012, Supplementary Note, Table 1) tabulate three alterations;
`MosaicEvent` takes each in the orientation that shifts the balance of the site toward `A`:

* `loss`: loss of the homologue bearing `B` (`AB → A`);
* `cnLOH`: copy-neutral loss of heterozygosity, the homologue bearing `B` replaced by a copy of the
  one bearing `A` (`AB → AA`);
* `gain`: gain of one extra copy of the homologue bearing `A` (`AB → AAB`).

Weighting the normal cells by `1 - c` and the altered ones by `c` gives the mean numbers of copies
of `A` and of `B` per cell (`copiesA`, `copiesB`) and their total (`totalCopies`), the mixture copy
number `mixCopy` of the ABSOLUTE model. Under an idealized linear-intensity model the intensity of
each allele's probe is proportional to its number of copies, so the B-allele frequency (BAF), the
share `I_B / (I_A + I_B)` of the `B` probe, is the share of the allele copies that are `B` (`baf`,
the allelic fraction `germlineAF` of the heterozygous allele `B`), and the log₂ R ratio (LRR), the
total intensity relative to a normal diploid site, is `log₂ (total / 2)` (`logR`). The allelic
imbalance is `|ΔBAF| = |BAF - 1/2|` (`allelicImbalance`).

**Conventions.** As in the source, the BAF is the share of `B`. No alteration here raises the share
of `B`, so for `c ∈ [0, 1]` the BAF is `1/2 - |ΔBAF|` and the share of `A` is `1/2 + |ΔBAF|`. The
source's two heterozygote BAF bands `1/2 ± |ΔBAF|` are the two orientations of a site:
`1/2 - |ΔBAF|` here, and `1/2 + |ΔBAF|` at a site whose `B` allele lies on the homologue that is
kept or gained, where the roles of the alleles swap. The fraction `c` lies in `[0, 1]`; the
definitions are total functions of a real `c`, which outside `[0, 1]` are only the values of their
formulas, and each statement says which `c` it needs.

## Main results

`allelicImbalance_spec` states the table of copies and imbalances, `|ΔBAF| = c / (2 (2 - c))` for
a loss, `c / 2` for a copy-neutral loss of heterozygosity and `c / (2 (2 + c))` for a gain, and
that each is strictly increasing in `c` on `[0, 1]` and vanishes at `c = 0`. To first order in `c`
the point `(LRR, |ΔBAF|)` of an event moves from the origin along `(-1 / (2 ln 2), 1 / 4)`,
`(0, 1 / 2)` or `(1 / (2 ln 2), 1 / 4)`: to first order the events of each type lie on the line
through the origin in that direction, three lines in all, and all three points tend to the origin
as `c → 0`. The theorem also states the recovery of `c` from `|ΔBAF|` once the event type is known
(`cellFraction`, the source's mosaic proportion), and that no event produces a larger imbalance
than a copy-neutral loss of heterozygosity at the same cell fraction.

## References

* K. B. Jacobs, M. Yeager, W. Zhou et al., *Detectable clonal mosaicism and its relationship to
  aging and cancer*, Nature Genetics 44 (2012), 651–658, Supplementary Note, Table 1.
* P.-R. Loh, G. Genovese, R. E. Handsaker et al., *Insights into clonal haematopoiesis from 8,342
  mosaic chromosomal alterations*, Nature 559 (2018), 350–355, Methods ("Detection of mCAs using
  long-range haplotype phase") and Fig. 2a.
* S. L. Carter et al., *Absolute quantification of somatic DNA alterations in human cancer*,
  Nature Biotechnology 30 (2012), 413–421 (Eq. 11, for `germlineAF`).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.MosaicAllelicImbalance

open Filter Set Topology
open MathlibExt.Biology.CancerGenomics.Absolute (mixCopy germlineAF)

/-- A mosaic chromosomal alteration of a heterozygous site whose two homologues carry the alleles
`A` and `B`: one of the three alterations that Jacobs et al. (2012) tabulate, each taken in the
orientation that shifts the balance of the site toward `A`. -/
inductive MosaicEvent
  /-- Loss of the homologue bearing `B` (monosomic loss): an altered cell keeps one copy of `A`. -/
  | loss
  /-- Copy-neutral loss of heterozygosity (reciprocal gain and loss): the homologue bearing `B` is
  replaced by a copy of the one bearing `A`, so an altered cell carries two copies of `A`. -/
  | cnLOH
  /-- Gain of one extra copy of the homologue bearing `A` (trisomic gain): an altered cell carries
  two copies of `A` and one of `B`. -/
  | gain
  deriving DecidableEq

namespace MosaicEvent

/-- The number of copies of the allele `A` in a cell carrying the alteration: `1` after a loss and
`2` after a copy-neutral loss of heterozygosity or a gain, as in the abnormal genotypes `A`, `AA`
and `AAB` of Jacobs et al. (2012, Supplementary Note, Table 1). -/
def alteredCopiesA : MosaicEvent → ℕ
  | loss => 1
  | cnLOH => 2
  | gain => 2

/-- The number of copies of the allele `B` in a cell carrying the alteration: `0` after a loss or
a copy-neutral loss of heterozygosity and `1` after a gain, as in the abnormal genotypes `A`, `AA`
and `AAB` of Jacobs et al. (2012, Supplementary Note, Table 1). -/
def alteredCopiesB : MosaicEvent → ℕ
  | loss => 0
  | cnLOH => 0
  | gain => 1

/-- The mean number of copies of the allele `A` per cell in a sample in which a fraction `c` of
cells carries the alteration `e` and the other cells are normal: `(1 - c) + c a`, as a normal cell
carries one copy of `A` and an altered cell `a = e.alteredCopiesA` copies (Jacobs et al. 2012,
Supplementary Note, Table 1, a mixture of normal cells with frequency `1 - c` and abnormal cells
with frequency `c`). -/
def copiesA (e : MosaicEvent) (c : ℝ) : ℝ := (1 - c) + c * e.alteredCopiesA

/-- The mean number of copies of the allele `B` per cell in a sample in which a fraction `c` of
cells carries the alteration `e` and the other cells are normal: `(1 - c) + c b`, as a normal cell
carries one copy of `B` and an altered cell `b = e.alteredCopiesB` copies (Jacobs et al. 2012,
Supplementary Note, Table 1, a mixture of normal cells with frequency `1 - c` and abnormal cells
with frequency `c`). -/
def copiesB (e : MosaicEvent) (c : ℝ) : ℝ := (1 - c) + c * e.alteredCopiesB

/-- The mean total number of copies of the site per cell in a sample in which a fraction `c` of
cells carries the alteration `e` and the other cells are normal: the mixture copy number
`c (a + b) + 2 (1 - c)` of the ABSOLUTE model, with `a + b` copies in an altered cell, which is the
ploidy `2 - c`, `2` or `2 + c` of Jacobs et al. (2012, Supplementary Note, Table 1). It is
`copiesA e c + copiesB e c` (`copiesA_add_copiesB`). -/
def totalCopies (e : MosaicEvent) (c : ℝ) : ℝ :=
  mixCopy c ((e.alteredCopiesA : ℝ) + e.alteredCopiesB)

/-- The B-allele frequency (BAF) of the site in a sample in which a fraction `c` of cells carries
the alteration `e` and the other cells are normal, under an idealized linear-intensity model: the
share `copiesB e c / totalCopies e c` of the allele copies that are `B` (Jacobs et al. 2012,
Supplementary Note, Table 1), which is the allelic fraction `germlineAF` of the ABSOLUTE model for
the heterozygous allele `B`. -/
noncomputable def baf (e : MosaicEvent) (c : ℝ) : ℝ :=
  germlineAF c ((e.alteredCopiesA : ℝ) + e.alteredCopiesB) e.alteredCopiesB

/-- The log₂ R ratio (LRR) of the site in a sample in which a fraction `c` of cells carries the
alteration `e` and the other cells are normal, under an idealized linear-intensity model: the
logarithm to base `2` of the total intensity relative to that of a normal diploid site,
`log₂ (totalCopies e c / 2)`, which is `log₂ ((2 - c) / 2)`, `0` or `log₂ ((2 + c) / 2)` as in
Jacobs et al. (2012, Supplementary Note, Table 1). -/
noncomputable def logR (e : MosaicEvent) (c : ℝ) : ℝ := Real.logb 2 (totalCopies e c / 2)

/-- The allelic imbalance `|ΔBAF| = |BAF - 1/2|` of the site in a sample in which a fraction `c`
of cells carries the alteration `e`: the absolute deviation of its B-allele frequency `baf e c`
from the value `1/2` of a normal heterozygous site (Loh et al. 2018, Methods). -/
noncomputable def allelicImbalance (e : MosaicEvent) (c : ℝ) : ℝ := |baf e c - 1 / 2|

/-- The cell fraction read off a measured allelic imbalance `d = |ΔBAF|` once the event type is
known (Jacobs et al. 2012, Supplementary Note, Table 1): `4 d / (1 + 2 d)` for a loss, `2 d` for a
copy-neutral loss of heterozygosity and `4 d / (1 - 2 d)` for a gain. With `μ₂ - μ₁ = 2 d` the
separation of the two heterozygote BAF bands `1/2 ± d`, these are the source's mosaic proportions
`2 (μ₂ - μ₁) / (1 + μ₂ - μ₁)`, `μ₂ - μ₁` and `2 (μ₂ - μ₁) / (1 - (μ₂ - μ₁))`. They are meant for
the imbalances the events produce at cell fractions in `[0, 1]`, `0 ≤ d ≤ 1/2` (`d ≤ 1/6` for a
gain); at `d = 1/2` the gain formula divides by zero, and Lean's `x / 0 = 0` makes it `0`. -/
noncomputable def cellFraction : MosaicEvent → ℝ → ℝ
  | loss, d => 4 * d / (1 + 2 * d)
  | cnLOH, d => 2 * d
  | gain, d => 4 * d / (1 - 2 * d)

theorem copiesA_add_copiesB (e : MosaicEvent) (c : ℝ) :
    copiesA e c + copiesB e c = totalCopies e c := by
  simp only [copiesA, copiesB, totalCopies, mixCopy]
  ring

theorem baf_eq_div (e : MosaicEvent) (c : ℝ) : baf e c = copiesB e c / totalCopies e c := rfl

/-! ### Closed forms -/

/-- The closed form of the allelic imbalance of each event on `[0, 1]`. -/
private noncomputable def imbalance : MosaicEvent → ℝ → ℝ
  | loss, c => c / (2 * (2 - c))
  | cnLOH, c => c / 2
  | gain, c => c / (2 * (2 + c))

private theorem totalCopies_loss (c : ℝ) : totalCopies loss c = 2 - c := by
  simp only [totalCopies, mixCopy, alteredCopiesA, alteredCopiesB]
  push_cast
  ring

private theorem totalCopies_cnLOH (c : ℝ) : totalCopies cnLOH c = 2 := by
  simp only [totalCopies, mixCopy, alteredCopiesA, alteredCopiesB]
  push_cast
  ring

private theorem totalCopies_gain (c : ℝ) : totalCopies gain c = 2 + c := by
  simp only [totalCopies, mixCopy, alteredCopiesA, alteredCopiesB]
  push_cast
  ring

private theorem totalCopies_pos (e : MosaicEvent) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    0 < totalCopies e c := by
  obtain ⟨h0, h1⟩ := hc
  cases e
  · rw [totalCopies_loss]
    linarith
  · rw [totalCopies_cnLOH]
    norm_num
  · rw [totalCopies_gain]
    linarith

/-- For `c ∈ [0, 1]`, the B-allele frequency of each event lies below `1/2` by the closed form of
its imbalance. -/
private theorem baf_eq (e : MosaicEvent) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    baf e c = 1 / 2 - imbalance e c := by
  obtain ⟨h0, h1⟩ := hc
  rw [baf_eq_div]
  cases e
  · have h : (2 : ℝ) - c ≠ 0 := by linarith
    rw [totalCopies_loss]
    simp only [copiesB, alteredCopiesB, imbalance]
    field_simp
    push_cast
    ring
  · rw [totalCopies_cnLOH]
    simp only [copiesB, alteredCopiesB, imbalance]
    push_cast
    ring
  · have h : (2 : ℝ) + c ≠ 0 := by linarith
    rw [totalCopies_gain]
    simp only [copiesB, alteredCopiesB, imbalance]
    field_simp
    push_cast
    ring

private theorem imbalance_nonneg (e : MosaicEvent) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    0 ≤ imbalance e c := by
  obtain ⟨h0, h1⟩ := hc
  cases e
  · exact div_nonneg h0 (by nlinarith)
  · exact div_nonneg h0 (by norm_num)
  · exact div_nonneg h0 (by nlinarith)

private theorem allelicImbalance_eq (e : MosaicEvent) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    allelicImbalance e c = imbalance e c := by
  rw [allelicImbalance, baf_eq e hc, sub_sub_cancel_left, abs_neg,
    abs_of_nonneg (imbalance_nonneg e hc)]

private theorem strictMonoOn_imbalance (e : MosaicEvent) :
    StrictMonoOn (imbalance e) (Icc 0 1) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  cases e
  · simp only [imbalance]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · simp only [imbalance]
    linarith
  · simp only [imbalance]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-! ### First order in the cell fraction -/

private theorem hasDerivAt_imbalance_loss :
    HasDerivAt (imbalance loss) (1 / 4) 0 := by
  have h := (hasDerivAt_id' (x := (0 : ℝ))).div
    ((hasDerivAt_id' (x := (0 : ℝ))).const_sub 2 |>.const_mul 2) (by norm_num)
  convert h using 1
  · rfl
  · norm_num

private theorem hasDerivAt_imbalance_cnLOH :
    HasDerivAt (imbalance cnLOH) (1 / 2) 0 :=
  (hasDerivAt_id' (x := (0 : ℝ))).div_const 2

private theorem hasDerivAt_imbalance_gain :
    HasDerivAt (imbalance gain) (1 / 4) 0 := by
  have h := (hasDerivAt_id' (x := (0 : ℝ))).div
    ((hasDerivAt_id' (x := (0 : ℝ))).const_add 2 |>.const_mul 2) (by norm_num)
  convert h using 1
  · rfl
  · norm_num

/-- `|ΔBAF|` agrees with its closed form near `0` within `[0, ∞)`. -/
private theorem allelicImbalance_eventuallyEq (e : MosaicEvent) :
    allelicImbalance e =ᶠ[𝓝[≥] 0] imbalance e :=
  Filter.mem_of_superset (Icc_mem_nhdsGE one_pos) fun _ hc => allelicImbalance_eq e hc

private theorem hasDerivWithinAt_allelicImbalance {e : MosaicEvent} {d : ℝ}
    (h : HasDerivAt (imbalance e) d 0) : HasDerivWithinAt (allelicImbalance e) d (Ici 0) 0 :=
  h.hasDerivWithinAt.congr_of_eventuallyEq_of_mem (allelicImbalance_eventuallyEq e) self_mem_Ici

private theorem logR_eq (e : MosaicEvent) (c : ℝ) :
    logR e c = Real.log (totalCopies e c / 2) / Real.log 2 := rfl

/-- If `totalCopies e` has derivative `t` at `0`, then `logR e = log₂ (totalCopies e / 2)` has
derivative `t / (2 log 2)` at `0`, since `totalCopies e 0 = 2`. -/
private theorem hasDerivAt_logR {e : MosaicEvent} {t : ℝ} (h : HasDerivAt (totalCopies e) t 0) :
    HasDerivAt (logR e) (t / (2 * Real.log 2)) 0 := by
  have h0 : totalCopies e 0 / 2 = 1 := by simp [totalCopies, mixCopy]
  have h₂ := ((h.div_const 2).log (by rw [h0]; exact one_ne_zero)).div_const (Real.log 2)
  rw [h0, div_one, div_div] at h₂
  simpa only [← logR_eq] using h₂

private theorem hasDerivAt_logR_loss :
    HasDerivAt (logR loss) (-1 / (2 * Real.log 2)) 0 := by
  have h : HasDerivAt (totalCopies loss) (-1) 0 := by
    rw [funext totalCopies_loss]
    exact (hasDerivAt_id' 0).const_sub 2
  exact hasDerivAt_logR h

private theorem hasDerivAt_logR_gain :
    HasDerivAt (logR gain) (1 / (2 * Real.log 2)) 0 := by
  have h : HasDerivAt (totalCopies gain) 1 0 := by
    rw [funext totalCopies_gain]
    exact (hasDerivAt_id' 0).const_add 2
  exact hasDerivAt_logR h

private theorem logR_cnLOH (c : ℝ) : logR cnLOH c = 0 := by
  rw [logR, totalCopies_cnLOH, div_self two_ne_zero, Real.logb_one]

private theorem logR_zero (e : MosaicEvent) : logR e 0 = 0 := by
  cases e
  · rw [logR, totalCopies_loss, sub_zero, div_self two_ne_zero, Real.logb_one]
  · exact logR_cnLOH 0
  · rw [logR, totalCopies_gain, add_zero, div_self two_ne_zero, Real.logb_one]

private theorem allelicImbalance_zero (e : MosaicEvent) : allelicImbalance e 0 = 0 := by
  rw [allelicImbalance_eq e ⟨le_rfl, zero_le_one⟩]
  cases e <;> simp [imbalance]

private theorem hasDerivWithinAt_plot_loss :
    HasDerivWithinAt (fun c => (logR loss c, allelicImbalance loss c))
      (-1 / (2 * Real.log 2), 1 / 4) (Ici 0) 0 :=
  hasDerivAt_logR_loss.hasDerivWithinAt.prodMk
    (hasDerivWithinAt_allelicImbalance hasDerivAt_imbalance_loss)

private theorem hasDerivWithinAt_plot_cnLOH :
    HasDerivWithinAt (fun c => (logR cnLOH c, allelicImbalance cnLOH c)) (0, 1 / 2) (Ici 0) 0 := by
  have h : logR cnLOH = fun _ => (0 : ℝ) := funext logR_cnLOH
  have hc : HasDerivAt (logR cnLOH) 0 0 := by
    rw [h]
    exact hasDerivAt_const 0 0
  exact hc.hasDerivWithinAt.prodMk (hasDerivWithinAt_allelicImbalance hasDerivAt_imbalance_cnLOH)

private theorem hasDerivWithinAt_plot_gain :
    HasDerivWithinAt (fun c => (logR gain c, allelicImbalance gain c))
      (1 / (2 * Real.log 2), 1 / 4) (Ici 0) 0 :=
  hasDerivAt_logR_gain.hasDerivWithinAt.prodMk
    (hasDerivWithinAt_allelicImbalance hasDerivAt_imbalance_gain)

private theorem tendsto_plot (e : MosaicEvent) :
    Tendsto (fun c => (logR e c, allelicImbalance e c)) (𝓝[≥] 0) (𝓝 (0, 0)) := by
  have h : ContinuousWithinAt (fun c => (logR e c, allelicImbalance e c)) (Ici 0) 0 := by
    cases e
    · exact hasDerivWithinAt_plot_loss.continuousWithinAt
    · exact hasDerivWithinAt_plot_cnLOH.continuousWithinAt
    · exact hasDerivWithinAt_plot_gain.continuousWithinAt
  have h0 : (logR e 0, allelicImbalance e 0) = ((0 : ℝ), (0 : ℝ)) := by
    rw [logR_zero, allelicImbalance_zero]
  rw [← h0]
  exact h.tendsto

/-! ### Cell fraction and comparison of the events -/

private theorem cellFraction_imbalance (e : MosaicEvent) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    cellFraction e (imbalance e c) = c := by
  obtain ⟨h0, h1⟩ := hc
  cases e
  · have h : (2 : ℝ) - c ≠ 0 := by linarith
    simp only [cellFraction, imbalance]
    field_simp
    ring
  · simp only [cellFraction, imbalance]
    ring
  · have h : (2 : ℝ) + c ≠ 0 := by linarith
    simp only [cellFraction, imbalance]
    field_simp
    ring

private theorem imbalance_le_cnLOH (e : MosaicEvent) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    imbalance e c ≤ imbalance cnLOH c := by
  obtain ⟨h0, h1⟩ := hc
  cases e
  · simp only [imbalance]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  · exact le_rfl
  · simp only [imbalance]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith

private theorem imbalance_lt_cnLOH {e : MosaicEvent} (he : e ≠ cnLOH) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) : imbalance e c < imbalance cnLOH c := by
  obtain ⟨h0, h1⟩ := hc
  cases e
  · simp only [imbalance]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  · exact absurd rfl he
  · simp only [imbalance]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith

/-! ### The page -/

/-- **Allelic imbalance as a function of clonal cell fraction** (Jacobs et al. 2012, Supplementary
Note, Table 1; Loh et al. 2018, Methods and Fig. 2a). At a heterozygous site whose homologues carry
the alleles `A` and `B`, let a fraction `c` of cells carry a loss of the homologue bearing `B`, a
copy-neutral loss of heterozygosity replacing it by a copy of the homologue bearing `A`, or a gain
of one extra copy of the homologue bearing `A`, and let the other cells be normal. Under an
idealized linear-intensity model, with the B-allele frequency `BAF` the share of the allele copies
that are `B`, the allelic imbalance `|ΔBAF| = |BAF - 1/2|` and the log₂ R ratio
`LRR = log₂ (total / 2)`:

* for `c ∈ [0, 1]`, the mean numbers of copies of `A` and of `B` per cell, their total and
  `|ΔBAF|` are `1`, `1 - c`, `2 - c` and `c / (2 (2 - c))` for the loss, `1 + c`, `1 - c`, `2` and
  `c / 2` for the copy-neutral loss of heterozygosity, and `1 + c`, `1`, `2 + c` and
  `c / (2 (2 + c))` for the gain;
* for `c ∈ [0, 1]`, the BAF is `1/2 - |ΔBAF|` and the share of the allele copies that are `A` is
  `1/2 + |ΔBAF|`;
* each `|ΔBAF|` is strictly increasing in `c` on `[0, 1]`, and `|ΔBAF|` and the `LRR` vanish at
  `c = 0`;
* to first order in `c` as `c` decreases to `0`, the point `(LRR, |ΔBAF|)` is
  `c (-1 / (2 ln 2), 1 / 4)` for the loss, `c (0, 1 / 2)` for the copy-neutral loss of
  heterozygosity and `c (1 / (2 ln 2), 1 / 4)` for the gain: these are the right derivatives of the
  point at `c = 0`, where it is the origin, so that to first order the events of each type lie on
  the line through the origin in that direction, three lines, one per event type. The copy-neutral
  loss of heterozygosity leaves the `LRR` at `0` for every `c`;
* for each event type the point `(LRR, |ΔBAF|)` tends to the origin as `c` decreases to `0`;
* once the event type is known, `cellFraction` recovers `c ∈ [0, 1]` from `|ΔBAF|`;
* for `c ∈ [0, 1]`, no event has a larger `|ΔBAF|` than the copy-neutral loss of heterozygosity,
  and the loss and the gain have a smaller one for `0 < c < 1`. -/
theorem allelicImbalance_spec :
    (∀ c ∈ Icc (0 : ℝ) 1, copiesA loss c = 1 ∧ copiesB loss c = 1 - c ∧
      totalCopies loss c = 2 - c ∧ allelicImbalance loss c = c / (2 * (2 - c))) ∧
    (∀ c ∈ Icc (0 : ℝ) 1, copiesA cnLOH c = 1 + c ∧ copiesB cnLOH c = 1 - c ∧
      totalCopies cnLOH c = 2 ∧ allelicImbalance cnLOH c = c / 2) ∧
    (∀ c ∈ Icc (0 : ℝ) 1, copiesA gain c = 1 + c ∧ copiesB gain c = 1 ∧
      totalCopies gain c = 2 + c ∧ allelicImbalance gain c = c / (2 * (2 + c))) ∧
    (∀ e, ∀ c ∈ Icc (0 : ℝ) 1, baf e c = 1 / 2 - allelicImbalance e c ∧
      copiesA e c / totalCopies e c = 1 / 2 + allelicImbalance e c) ∧
    (∀ e, StrictMonoOn (allelicImbalance e) (Icc 0 1) ∧ allelicImbalance e 0 = 0 ∧
      logR e 0 = 0) ∧
    HasDerivWithinAt (fun c => (logR loss c, allelicImbalance loss c))
      (-1 / (2 * Real.log 2), 1 / 4) (Ici 0) 0 ∧
    HasDerivWithinAt (fun c => (logR cnLOH c, allelicImbalance cnLOH c)) (0, 1 / 2) (Ici 0) 0 ∧
    HasDerivWithinAt (fun c => (logR gain c, allelicImbalance gain c))
      (1 / (2 * Real.log 2), 1 / 4) (Ici 0) 0 ∧
    (∀ c, logR cnLOH c = 0) ∧
    (∀ e, Tendsto (fun c => (logR e c, allelicImbalance e c)) (𝓝[≥] 0) (𝓝 (0, 0))) ∧
    (∀ e, ∀ c ∈ Icc (0 : ℝ) 1, cellFraction e (allelicImbalance e c) = c) ∧
    (∀ e, ∀ c ∈ Icc (0 : ℝ) 1, allelicImbalance e c ≤ allelicImbalance cnLOH c) ∧
    (∀ e, e ≠ cnLOH → ∀ c ∈ Ioo (0 : ℝ) 1, allelicImbalance e c < allelicImbalance cnLOH c) := by
  refine ⟨fun c hc => ⟨?_, ?_, totalCopies_loss c, allelicImbalance_eq loss hc⟩,
    fun c hc => ⟨?_, ?_, totalCopies_cnLOH c, allelicImbalance_eq cnLOH hc⟩,
    fun c hc => ⟨?_, ?_, totalCopies_gain c, allelicImbalance_eq gain hc⟩,
    fun e c hc => ⟨?_, ?_⟩, fun e => ⟨?_, allelicImbalance_zero e, logR_zero e⟩,
    hasDerivWithinAt_plot_loss, hasDerivWithinAt_plot_cnLOH, hasDerivWithinAt_plot_gain,
    logR_cnLOH, tendsto_plot, fun e c hc => ?_, fun e c hc => ?_, fun e he c hc => ?_⟩
  · simp [copiesA, alteredCopiesA]
  · simp [copiesB, alteredCopiesB]
  · simp only [copiesA, alteredCopiesA]
    push_cast
    ring
  · simp [copiesB, alteredCopiesB]
  · simp only [copiesA, alteredCopiesA]
    push_cast
    ring
  · simp [copiesB, alteredCopiesB]
  · rw [baf_eq e hc, allelicImbalance_eq e hc]
  · have hT := totalCopies_pos e hc
    have hA : copiesA e c / totalCopies e c = 1 - baf e c := by
      rw [eq_sub_iff_add_eq, baf_eq_div, ← add_div, copiesA_add_copiesB, div_self hT.ne']
    rw [hA, baf_eq e hc, allelicImbalance_eq e hc]
    ring
  · exact (strictMonoOn_imbalance e).congr fun c hc => (allelicImbalance_eq e hc).symm
  · rw [allelicImbalance_eq e hc]
    exact cellFraction_imbalance e hc
  · rw [allelicImbalance_eq e hc, allelicImbalance_eq cnLOH hc]
    exact imbalance_le_cnLOH e hc
  · have hc' : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
    rw [allelicImbalance_eq e hc', allelicImbalance_eq cnLOH hc']
    exact imbalance_lt_cnLOH he hc

end MosaicEvent

end Domains.Biology.CancerGenomics.MosaicAllelicImbalance
