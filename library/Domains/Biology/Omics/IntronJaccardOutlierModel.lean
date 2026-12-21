/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.IntronJaccard
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg
import MathlibExt.Probability.Distributions.BetaBinomial

/-! # Intron Jaccard quantification and the FRASER 2.0 outlier model

The raw intron Jaccard index (`rawIntronJaccard`), the pseudocount-smoothed ratio
(`smoothedRatio`), the fitted denoising autoencoder (`FittedAutoencoder`), the two-sided count
p-value (`twoSidedCountPValue`), Holm-adjusted p-values (`holmAdjusted`), gene p-values
(`genePValue`) and FRASER 2.0 rejections (`fraser2Rejections`), with the main result
`intronJaccard_spec`: evidence-unit counting of donor and acceptor observations, the
split/boundary-count formula for the index, the smoothed ratio in `(0, 1)`, the beta-binomial
mean, and the Benjamini–Yekutieli step-up characterization of the rejections.

Sources: I. F. Scheller, K. Lutz, C. Mertes, V. A. Yépez and J. Gagneur,
"Improved detection of aberrant splicing with FRASER 2.0 and the intron Jaccard index",
American Journal of Human Genetics 110 (2023), 2056–2067, Material and methods,
"Splicing quantification with the intron Jaccard index", "Denoising autoencoder" and
"Multiple-testing correction and effect-size cutoff", Figure 1,
https://doi.org/10.1016/j.ajhg.2023.10.014;
C. Mertes, I. F. Scheller, V. A. Yépez et al., "Detection of aberrant splicing events
in RNA-seq data using FRASER", Nature Communications 12 (2021), 529, Methods,
beta-binomial model, Equation (5), https://doi.org/10.1038/s41467-020-20573-7.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.IntronJaccardWanted

open Finset Domains.Biology.Omics.IntronJaccard
open MathlibExt.Probability.Statistics.MultipleTesting

/-- The raw intron Jaccard index of the intron `j = (d, a)`: `none` when no read gives evidence at
its donor or its acceptor (the union `D ∪ A` of the donor-associated observations `D` at `d` and
the acceptor-associated observations `A` at `a` is empty), and otherwise `some (intronJaccard j)`,
the ratio `|D ∩ A| / |D ∪ A|`. -/
noncomputable def rawIntronJaccard {Site ι κ : Type*} [DecidableEq Site]
    [DecidableEq ι] [DecidableEq κ] (x : AlignedReads Site ι κ) (j : Site × Site) :
    Option ℝ :=
  if (x.donorObservations j.1 ∪ x.acceptorObservations j.2).card = 0 then none
  else some (x.intronJaccard j)

/-- The pseudocount-smoothed ratio `(k + α) / (n + 2 α)` of `k` successes in `n` trials with
pseudocount `α`. For `α > 0` its denominator is positive also when `n = 0`. -/
noncomputable def smoothedRatio (k n : ℕ) (α : ℝ) : ℝ :=
  ((k : ℝ) + α) / ((n : ℝ) + 2 * α)

/-- A fitted encoder and decoder share a latent representation across samples. The dispersion
is indexed only by intron. Training supplies these together; the decoder predicts proportions.
The open intervals exclude the singular beta-binomial shape parameters. -/
structure FittedAutoencoder (m latent : ℕ) where
  encoder : (Fin m → ℝ) → (Fin latent → ℝ)
  decoder : (Fin latent → ℝ) → (Fin m → Set.Ioo (0 : ℝ) 1)
  dispersion : Fin m → Set.Ioo (0 : ℝ) 1

/-- Two-sided count p-value with both tails inclusive, capped at one:
`2 * min {1/2, P(K ≤ k), P(K ≥ k)}` for a mass function supported on `0, …, n`.
Source: Mertes et al. (2021), Methods, Equation (5),
https://doi.org/10.1038/s41467-020-20573-7. -/
noncomputable def twoSidedCountPValue (n : ℕ) (mass : ℕ → ℝ) (k : ℕ) : ℝ :=
  2 * min (1 / 2) (min (∑ t ∈ range (n + 1) with t ≤ k, mass t)
    (∑ t ∈ range (n + 1) with k ≤ t, mass t))

/-- Holm's adjusted p-value: the running maximum of the scaled sorted p-values, capped at one.
Counting strictly smaller p-values uses the first rank of each tie. -/
noncomputable def holmAdjusted {m : ℕ} (G : Finset (Fin m)) (hG : G.Nonempty)
    (p : Fin m → ℝ) (j : Fin m) : ℝ :=
  min 1 ((G.image fun l =>
    if p l ≤ p j then ((G.card - (G.filter fun t => p t < p l).card : ℕ) : ℝ) * p l
    else 0).max' (G.image_nonempty.mpr hG))

/-- Gene p-values are minima after correcting the introns within that gene. -/
noncomputable def genePValue {m : ℕ} (G : Finset (Fin m)) (hG : G.Nonempty)
    (p : Fin m → ℝ) : ℝ :=
  (G.image (holmAdjusted G hG p)).min' (G.image_nonempty.mpr hG)

/-- Benjamini–Yekutieli is applied to the gene p-values separately in each sample: sample `i`
rejects the genes that the Benjamini–Hochberg procedure at level `q / H(g)` rejects for the gene
p-values `genePValue (genes a) (hgenes a) (p i)`, where `H(g) = harmonic g` is the `g`-th harmonic
number. -/
noncomputable def fraser2Rejections {s m g : ℕ} (genes : Fin g → Finset (Fin m))
    (hgenes : ∀ a, (genes a).Nonempty) (p : Fin s → Fin m → ℝ) (q : ℝ) :
    Fin s → Finset (Fin g) :=
  fun i => bhRejections (q / harmonic g) (fun a => genePValue (genes a) (hgenes a) (p i))

/-- Intron Jaccard quantification in evidence units and its FRASER 2.0 refinement.
Each sample has finitely many junction observations and non-split reads. An intron is its
donor–acceptor pair, with distinct sites; `I` contains every observed split-read intron.
The donor and acceptor observation sets reuse `AlignedReads`: a non-split read spanning both
boundaries supplies two distinct units, while their intersection contains exactly the target
intron's junctions. The raw ratio is defined precisely for nonempty unions, has the stated
split/boundary-count formula and belongs to `[0,1]`.

Positive pseudocount smoothing belongs to `(0,1)` even with no evidence. Its logits across
all samples are the input to `fit`, which abstracts the denoising autoencoder training algorithm
and supplies a shared encoder/decoder and the intron-specific dispersion fitted alongside it.
The fitted proportions and dispersions use `(0,1)`, the nonsingular beta-binomial regime.
Each observed count is tested using the inclusive two-sided beta-binomial p-value of Mertes
et al. (2021), Equation (5). The conditional mean is trials times fitted proportion.
Holm correction is within each nonempty gene and sample, followed by the gene minimum and
Benjamini–Yekutieli across genes within each sample. At a level `q ∈ [0,1]`, a gene is rejected
exactly when its corrected p-value is at most a qualifying step-up threshold: at least `r` genes
are at most `q * r / (g * harmonic g)` for some rank `1 ≤ r ≤ g`.

Sources: I. F. Scheller, K. Lutz, C. Mertes, V. A. Yépez and J. Gagneur,
"Improved detection of aberrant splicing with FRASER 2.0 and the intron Jaccard index",
American Journal of Human Genetics 110 (2023), 2056–2067, Material and methods,
"Splicing quantification with the intron Jaccard index", "Denoising autoencoder" and
"Multiple-testing correction and effect-size cutoff", Figure 1,
https://doi.org/10.1016/j.ajhg.2023.10.014;
C. Mertes, I. F. Scheller, V. A. Yépez et al., "Detection of aberrant splicing events
in RNA-seq data using FRASER", Nature Communications 12 (2021), 529, Methods,
beta-binomial model, Equation (5), https://doi.org/10.1038/s41467-020-20573-7. -/
public theorem intronJaccard_spec {Site ι κ : Type*} [DecidableEq Site]
    [DecidableEq ι] [DecidableEq κ] (s m g latent : ℕ)
    (samples : Fin s → AlignedReads Site ι κ) (introns : Fin m → Site × Site)
    (hj : ∀ j, (introns j).1 ≠ (introns j).2)
    (I : Finset (Site × Site)) (hI : ∀ i r, r ∈ (samples i).split → (samples i).intron r ∈ I)
    (genes : Fin g → Finset (Fin m)) (hgenes : ∀ a, (genes a).Nonempty)
    (α : ℝ) (hα : 0 < α)
    (fit : (Fin s → Fin m → ℝ) → FittedAutoencoder m latent) (i : Fin s) (j : Fin m) :
    let x := samples i
    let J := introns j
    let D := x.donorObservations J.1
    let A := x.acceptorObservations J.2
    let k := (D ∩ A).card
    let n := (D ∪ A).card
    let input := fun a b =>
      let y := samples a
      let K := introns b
      let z := smoothedRatio (y.donorObservations K.1 ∩ y.acceptorObservations K.2).card
        (y.donorObservations K.1 ∪ y.acceptorObservations K.2).card α
      Real.log (z / (1 - z))
    let fitted := fit input
    let predicted := fun a b => (fitted.decoder (fitted.encoder (input a)) b).val
    let ρ := fun b => (fitted.dispersion b).val
    let law := fun a b =>
      let y := samples a
      let K := introns b
      ProbabilityTheory.betaBinomialPMF
        (y.donorObservations K.1 ∪ y.acceptorObservations K.2).card
        (predicted a b * ((1 - ρ b) / ρ b))
        ((1 - predicted a b) * ((1 - ρ b) / ρ b))
    let p := fun a b =>
      let y := samples a
      let K := introns b
      twoSidedCountPValue (y.donorObservations K.1 ∪ y.acceptorObservations K.2).card
        (law a b) (y.donorObservations K.1 ∩ y.acceptorObservations K.2).card
    let geneP := fun a => genePValue (genes a) (hgenes a) (p i)
    (D ∩ A = {r ∈ x.split | x.intron r = J}.map Function.Embedding.inl) ∧
    (∀ r ∈ x.nonSplit, J.1 ∈ x.spans r → J.2 ∈ x.spans r →
      Sum.inr (r, J.1) ∈ D ∧ Sum.inr (r, J.2) ∈ A ∧
        (Sum.inr (r, J.1) : ι ⊕ κ × Site) ≠ Sum.inr (r, J.2)) ∧
    (k = #{r ∈ x.split | x.intron r = J}) ∧
    ((n : ℝ) =
      ∑ K ∈ I with K.1 = J.1, (#{r ∈ x.split | x.intron r = K} : ℝ) +
      ∑ K ∈ I with K.2 = J.2, (#{r ∈ x.split | x.intron r = K} : ℝ) +
      ∑ t ∈ {J.1, J.2}, (#{r ∈ x.nonSplit | t ∈ x.spans r} : ℝ) -
      #{r ∈ x.split | x.intron r = J}) ∧
    ((0 < n) ↔ (∃ r ∈ x.split, (x.intron r).1 = J.1 ∨ (x.intron r).2 = J.2) ∨
      ∃ r ∈ x.nonSplit, J.1 ∈ x.spans r ∨ J.2 ∈ x.spans r) ∧
    ((rawIntronJaccard x J = none) ↔ n = 0) ∧
    (0 < n → rawIntronJaccard x J = some ((k : ℝ) / n) ∧
      x.intronJaccard J = (#{r ∈ x.split | x.intron r = J} : ℝ) /
        (∑ K ∈ I with K.1 = J.1, (#{r ∈ x.split | x.intron r = K} : ℝ) +
        ∑ K ∈ I with K.2 = J.2, (#{r ∈ x.split | x.intron r = K} : ℝ) +
        ∑ t ∈ {J.1, J.2}, (#{r ∈ x.nonSplit | t ∈ x.spans r} : ℝ) -
        #{r ∈ x.split | x.intron r = J}) ∧ x.intronJaccard J ∈ Set.Icc 0 1) ∧
    (0 < (n : ℝ) + 2 * α ∧ smoothedRatio k n α ∈ Set.Ioo 0 1) ∧
    (n = 0 → smoothedRatio k n α = 1 / 2) ∧
    (∑ t ∈ range (n + 1), (t : ℝ) * law i j t = n * predicted i j) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ a : Fin g,
      a ∈ fraser2Rejections genes hgenes p q i ↔
        ∃ r ∈ Icc 1 g,
          r ≤ #{b : Fin g | geneP b ≤ (q / harmonic g) * (r : ℝ) / g} ∧
          geneP a ≤ (q / harmonic g) * (r : ℝ) / g)
    := by
  intro x J D A k n input fitted predicted ρ law p geneP
  have hJ : J.1 ≠ J.2 := hj j
  have hIx : ∀ r ∈ x.split, x.intron r ∈ I := fun r hr => hI i r hr
  have hcard : (x.donorObservations J.1 ∪ x.acceptorObservations J.2).card = n := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact x.donorObservations_inter_acceptorObservations hJ
  · intro r hr h1 h2
    refine ⟨(x.inr_mem_donorObservations).mpr ⟨hr, h1, rfl⟩,
      (x.inr_mem_acceptorObservations).mpr ⟨hr, h2, rfl⟩, ?_⟩
    intro hcon
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hcon
    exact hJ hcon.2
  · exact x.card_donorObservations_inter_acceptorObservations hJ
  · exact x.cast_card_donorObservations_union_acceptorObservations hJ I hIx
  · exact x.card_donorObservations_union_acceptorObservations_pos_iff
  · simp only [rawIntronJaccard, hcard]
    by_cases h : n = 0 <;> simp [h]
  · intro hn
    have hne : n ≠ 0 := hn.ne'
    have hraw : rawIntronJaccard x J = some ((k : ℝ) / n) := by
      have h1 : rawIntronJaccard x J = some (x.intronJaccard J) := by
        unfold rawIntronJaccard
        rw [hcard]
        simp [hne]
      exact h1
    refine ⟨hraw, x.intronJaccard_eq hJ I hIx, ?_⟩
    exact ⟨x.intronJaccard_nonneg J, x.intronJaccard_le_one J⟩
  · have hnpos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    refine ⟨by linarith, x.pseudocount_ratio_mem_Ioo J hα⟩
  · intro hn0
    have hkn : (D ∩ A).card ≤ (D ∪ A).card :=
      Finset.card_le_card Finset.inter_subset_union
    have hkn' : k ≤ n := hkn
    have hk0 : k = 0 := by omega
    have hα0 : α ≠ 0 := hα.ne'
    have h2α : (2 : ℝ) * α ≠ 0 := by
      have h2 : (0 : ℝ) < 2 := by linarith
      exact mul_ne_zero h2.ne' hα0
    simp only [smoothedRatio, hk0, hn0, Nat.cast_zero, zero_add]
    field_simp
  · have hP : predicted i j ∈ Set.Ioo (0 : ℝ) 1 :=
      (fitted.decoder (fitted.encoder (input i)) j).property
    have hR : ρ j ∈ Set.Ioo (0 : ℝ) 1 := (fitted.dispersion j).property
    have hC : (0 : ℝ) < (1 - ρ j) / ρ j := div_pos (by linarith [hR.1, hR.2]) hR.1
    have hA : (0 : ℝ) < predicted i j * ((1 - ρ j) / ρ j) := mul_pos hP.1 hC
    have hB : (0 : ℝ) < (1 - predicted i j) * ((1 - ρ j) / ρ j) :=
      mul_pos (by linarith [hP.1, hP.2]) hC
    have hmean := ProbabilityTheory.sum_mul_betaBinomialPMF (n := n)
      (α := predicted i j * ((1 - ρ j) / ρ j))
      (β := (1 - predicted i j) * ((1 - ρ j) / ρ j)) hA hB
    have hC0 : (1 - ρ j) / ρ j ≠ 0 := hC.ne'
    have h1 : predicted i j + (1 - predicted i j) = 1 := by ring
    have hsum : predicted i j * ((1 - ρ j) / ρ j) +
        (1 - predicted i j) * ((1 - ρ j) / ρ j) = (1 - ρ j) / ρ j := by
      rw [← add_mul, h1, one_mul]
    have hAlg : (n : ℝ) * (predicted i j * ((1 - ρ j) / ρ j)) /
        (predicted i j * ((1 - ρ j) / ρ j) + (1 - predicted i j) * ((1 - ρ j) / ρ j)) =
        (n : ℝ) * predicted i j := by
      rw [hsum, ← mul_assoc]
      exact mul_div_cancel_right₀ _ hC0
    exact hmean.trans hAlg
  · intro q hq a
    have hnum : ∀ t : ℝ, #{b : Fin g | geneP b ≤ t} = numBelow geneP t := fun t => rfl
    have hq0 : (0 : ℝ) ≤ q := hq.1
    have hq' : (0 : ℝ) ≤ q / harmonic g := by
      by_cases hg0 : g = 0
      · subst hg0
        simp [harmonic_zero]
      · have h1 := one_le_harmonic (Nat.pos_of_ne_zero hg0)
        have hpos : (0 : ℝ) < harmonic g := lt_of_lt_of_le zero_lt_one h1
        exact div_nonneg hq0 (le_of_lt hpos)
    by_cases hg : g = 0
    · subst hg
      rw [show fraser2Rejections genes hgenes p q i =
        bhRejections (q / harmonic 0) geneP from rfl]
      simp only [hnum]
      constructor
      · intro ha
        have hle := bhIndex_le (q / harmonic 0) geneP
        have hbcard := card_bhRejections hq' geneP
        have h0 : (bhRejections (q / harmonic 0) geneP).card = 0 := by omega
        rw [Finset.card_eq_zero.mp h0] at ha
        exact absurd ha (Finset.notMem_empty a)
      · intro hcon
        rcases hcon with ⟨r, hr, -⟩
        rw [Finset.mem_Icc] at hr
        have hfalse : False := by omega
        exact hfalse.elim
    · have hg1 : 1 ≤ g := by omega
      rw [show fraser2Rejections genes hgenes p q i =
        bhRejections (q / harmonic g) geneP from rfl]
      simp only [bhRejections, Finset.mem_filter, Finset.mem_univ, true_and, hnum]
      constructor
      · intro ha
        by_cases hk : bhIndex (q / harmonic g) geneP = 0
        · have hk0 : ((bhIndex (q / harmonic g) geneP : ℕ) : ℝ) = 0 := by
            exact_mod_cast hk
          rw [hk0, mul_zero, zero_div] at ha
          have hthr : (0 : ℝ) ≤ (q / harmonic g) * ((1 : ℕ) : ℝ) / g :=
            div_nonneg (mul_nonneg hq' (Nat.cast_nonneg 1)) (Nat.cast_nonneg g)
          have hle1 : geneP a ≤ (q / harmonic g) * ((1 : ℕ) : ℝ) / g := le_trans ha hthr
          refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hg1⟩, ?_, hle1⟩
          have hmem : a ∈ Finset.univ.filter
              (fun b => geneP b ≤ (q / harmonic g) * ((1 : ℕ) : ℝ) / g) := by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hle1
          have hpos : 0 < numBelow geneP ((q / harmonic g) * ((1 : ℕ) : ℝ) / g) :=
            Finset.card_pos.mpr ⟨a, hmem⟩
          omega
        · have hkpos : 1 ≤ bhIndex (q / harmonic g) geneP := by omega
          have hkle : bhIndex (q / harmonic g) geneP ≤ g := bhIndex_le _ _
          refine ⟨bhIndex (q / harmonic g) geneP,
            Finset.mem_Icc.mpr ⟨hkpos, hkle⟩, bhIndex_le_numBelow _ _, ha⟩
      · intro hcon
        rcases hcon with ⟨r, hr, hrle, hle⟩
        rw [Finset.mem_Icc] at hr
        have hrk : r ≤ bhIndex (q / harmonic g) geneP := le_bhIndex hr.2 hrle
        have hgposN : (0 : ℕ) < g := lt_of_lt_of_le zero_lt_one (hr.1.trans hr.2)
        have hgpos : (0 : ℝ) < g := by exact_mod_cast hgposN
        have hmono : (q / harmonic g) * ((r : ℕ) : ℝ) / (g : ℝ) ≤
            (q / harmonic g) * ((bhIndex (q / harmonic g) geneP : ℕ) : ℝ) / (g : ℝ) := by
          rw [div_le_div_iff_of_pos_right hgpos]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hrk) hq'
        exact le_trans hle hmono

end WantedExt.Biology.IntronJaccardWanted
