/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.CutoffScanningSignature
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests for the cutoff-scanning distance signature

On a 3–4–5 triangle, the four cutoffs `2, 3, 4, 5` give `0, 1, 2, 3` edges. The radius-`3`
site around atom `0` excludes the mixed edge at cutoff `4`. The full signature reads that bin as
`0`, the hydrophobic residue-count change as `-1`, and the supplied pH as `15 / 2`.
-/

namespace DomainsTest.Biology.Biophysics.CutoffScanningSignature

open Domains.Biology.Biophysics.CutoffScanningSignature

private abbrev Point := EuclideanSpace ℝ (Fin 3)

-- All three coordinates occur: this 3–4–5 triangle lies in the plane x = 1.
private noncomputable def pos (a : Fin 3) : Point :=
  WithLp.toLp 2 (![![1, 2, 1], ![1, 5, 1], ![1, 2, 5]] a)

private def lengths : Fin 3 → Fin 3 → ℕ := ![![0, 3, 4], ![3, 0, 5], ![4, 5, 0]]

-- Check the integral table against the real Euclidean metric, not the product supremum metric.
private theorem dist_pos (a b : Fin 3) : dist (pos a) (pos b) = lengths a b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [EuclideanSpace.dist_eq, pos, Real.dist_eq, Fin.sum_univ_three, lengths,
      Matrix.cons_val_succ]

private def tableGraph (k : ℕ) : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel (fun a b ↦ lengths a b ≤ k)

private instance (k : ℕ) : DecidableRel (tableGraph k).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel (fun a b ↦ lengths a b ≤ k)).Adj)

private theorem edges_eq_table (k : ℕ) :
    (contactGraph pos (k : ℝ)).edgeFinset = (tableGraph k).edgeFinset := by
  apply SimpleGraph.edgeFinset_inj.mpr
  ext a b
  have hsymm : lengths b a = lengths a b := by revert a b; decide
  simp [dist_pos, tableGraph, SimpleGraph.fromRel_adj, hsymm]

-- At cutoffs 2, 3, 4 and 5 the three non-loop edges enter one at a time, at equality.
example : (contactGraph pos (2 : ℕ)).edgeFinset.card = 0 ∧
    (contactGraph pos (3 : ℕ)).edgeFinset.card = 1 ∧
    (contactGraph pos (4 : ℕ)).edgeFinset.card = 2 ∧
    (contactGraph pos (5 : ℕ)).edgeFinset.card = 3 := by
  rw [edges_eq_table 2, edges_eq_table 3, edges_eq_table 4, edges_eq_table 5]
  decide

private def label : Fin 3 → Polarity := ![.polar, .polar, .hydrophobic]

-- At cutoff 4, one same-class and one mixed-class contact, no hydrophobic–hydrophobic contact.
example : classPairCount pos label (4 : ℕ) s(.polar, .polar) = 1 ∧
    classPairCount pos label (4 : ℕ) s(.hydrophobic, .polar) = 1 ∧
    classPairCount pos label (4 : ℕ) s(.hydrophobic, .hydrophobic) = 0 := by
  unfold classPairCount
  rw [edges_eq_table 4]
  decide

-- At saturation both mixed edges fall in the same bin, not two bins for their two orientations.
example : classPairCount pos label (5 : ℕ) s(.polar, .hydrophobic) = 2 ∧
    classPairCount pos label (5 : ℕ) s(.hydrophobic, .polar) = 2 := by
  unfold classPairCount
  rw [edges_eq_table 5]
  decide

example : ∑ p : Sym2 Polarity, classPairCount pos label (4 : ℕ) p = 2 := by
  rw [sum_classPairCount, edges_eq_table 4]
  decide

private def residue : {s : Finset (Fin 3) // s.Nonempty} := ⟨{0}, by simp⟩

-- Atom 1 is exactly three units from the wild-type centre; atom 2 lies outside this site.
private theorem radius_three : environment pos residue 3 = {0, 1} := by
  have hc : residue.val.centroid ℝ pos = pos 0 := Finset.centroid_singleton ℝ pos 0
  ext a
  rw [mem_environment, hc, dist_pos]
  fin_cases a <;> norm_num [lengths, Matrix.cons_val_succ]

private noncomputable def shift := AffineIsometryEquiv.constVAdd ℝ Point (pos 1)

example : environment (shift ∘ pos) residue 3 = environment pos residue 3 :=
  environment_affineIsometry pos shift.toAffineIsometry residue 3

example : (contactGraph (shift ∘ pos) (4 : ℕ)).edgeFinset.card = 2 := by
  rw [SimpleGraph.edgeFinset_inj.mpr (contactGraph_isometry pos shift.isometry _), edges_eq_table]
  decide

private def wtLabel : Fin 3 → Pharmacophore := ![.hydrophobic, .hydrophobic, .hydrogenDonor]
private def mutLabel : Fin 2 → Pharmacophore := ![.hydrogenDonor, .positive]
private def wtAtoms : {s : Finset (Fin 3) // s ⊆ residue.val} := ⟨residue.val, fun _ h ↦ h⟩
private def mutAtoms : Finset (Fin 2) := {0, 1}

-- Raw histograms remain available independently of a particular site.
private def wt := residueCounts ({0, 1, 2} : Finset (Fin 3)) wtLabel
private def mt := residueCounts mutAtoms mutLabel

-- No truncation of losses, and the donor count does not change.
example : pharmacophoreChange wt mt .hydrophobic = -2 ∧ pharmacophoreChange wt mt .positive = 1 ∧
    pharmacophoreChange wt mt .hydrogenDonor = 0 := by decide

private noncomputable def grid : CutoffGrid 3 := ⟨3, 1, by norm_num, by norm_num⟩

example : signature grid (shift ∘ pos) label wt mt = signature grid pos label wt mt :=
  signature_isometry grid pos label wt mt shift.isometry

-- The middle sample of the uniform grid is cutoff 4; read one coordinate from each block.
example : signature grid pos label wt mt (.inl (1, s(.hydrophobic, .polar))) = 1 ∧
    signature grid pos label wt mt (.inr .hydrophobic) = -2 := by
  constructor
  · have hk : grid.cutoff 1 = ((4 : ℕ) : ℝ) := by norm_num [grid, CutoffGrid.cutoff]
    change (classPairCount pos label (grid.cutoff 1) s(.hydrophobic, .polar) : ℤ) = 1
    rw [hk, classPairCount, edges_eq_table]
    decide
  · decide

example : Fintype.card (SignatureIndex 3 Polarity Pharmacophore) = 17 := by
  rw [card_signatureIndex]
  decide

example : Fintype.card (SignatureIndex 3 Pharmacophore Pharmacophore) = 116 := by
  rw [card_signatureIndex]
  decide

-- Finite scans do not distinguish labels in the single-class mode: all edges share one bin.
example : classPairCount pos singleClass (5 : ℕ) s((), ()) = 3 := by
  rw [classPairCount, edges_eq_table]
  decide

-- The third atom participates in a mixed edge at cutoff 4 on the full triangle. The site
-- centred on atom 0 with radius 3 excludes it: all surviving atoms have the polar label.
private theorem site_mixed_bin : siteSignature grid pos residue 3 label wtAtoms mutAtoms
    wtLabel mutLabel (.inl (1, s(.polar, .hydrophobic))) = 0 := by
  unfold siteSignature
  rw [radius_three]
  change (classPairCount (fun a : ({0, 1} : Finset (Fin 3)) ↦ pos a) (fun a ↦ label a.val)
    (grid.cutoff 1) s(.polar, .hydrophobic) : ℤ) = 0
  unfold classPairCount
  have hlabel (a : ({0, 1} : Finset (Fin 3))) : label a.val = .polar := by
    have ha := a.property
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha <;> simp [ha, label]
  have hpair (e : Sym2 ↥({0, 1} : Finset (Fin 3))) :
      e.map (fun a ↦ label a.val) ≠ s(.polar, .hydrophobic) := by
    induction e using Sym2.inductionOn with
    | _ x y => simp [hlabel]
  simp [hpair]

-- Both polar atoms survive at radius 3, and their separation equals the first sampled cutoff.
private theorem site_polar_bin : siteSignature grid pos residue 3 label wtAtoms mutAtoms
    wtLabel mutLabel (.inl (0, s(.polar, .polar))) = 1 := by
  unfold siteSignature
  rw [radius_three]
  let E := ↥({0, 1} : Finset (Fin 3))
  let G : SimpleGraph E := SimpleGraph.fromRel fun a b ↦ lengths a.val b.val ≤ 3
  have hg : contactGraph (fun a : E ↦ pos a) (grid.cutoff 0) = G := by
    ext a b
    have hsymm : lengths b.val a.val = lengths a.val b.val := by
      exact (show ∀ x y, lengths y x = lengths x y by decide) a.val b.val
    simp [G, grid, CutoffGrid.cutoff, dist_pos, SimpleGraph.fromRel_adj, hsymm]
  change (classPairCount (fun a : E ↦ pos a) (fun a ↦ label a.val) (grid.cutoff 0)
    s(.polar, .polar) : ℤ) = 1
  unfold classPairCount
  rw [SimpleGraph.edgeFinset_inj.mpr hg]
  decide

-- Atom 1 is in the site but not in the residue: it cannot add a second hydrophobic loss.
-- The mutant labels give a donor gain and a positive gain without any mutant coordinates.
example : let v := siteSignature grid pos residue 3 label wtAtoms mutAtoms wtLabel mutLabel
    v (.inr .hydrophobic) = -1 ∧ v (.inr .hydrogenDonor) = 1 ∧ v (.inr .positive) = 1 := by
  decide

example : ¬ ({0, 1} : Finset (Fin 3)) ⊆ residue.val := by decide

example :
    siteSignature grid (shift ∘ pos) residue 3 label wtAtoms mutAtoms wtLabel mutLabel =
      siteSignature grid pos residue 3 label wtAtoms mutAtoms wtLabel mutLabel :=
  siteSignature_affineIsometry grid pos residue 3 label wtAtoms mutAtoms wtLabel mutLabel
    shift.toAffineIsometry

-- Distinct identities at coincident positions make a contact at zero; an atom with itself doesn't.
example : (contactGraph (fun _ : Fin 2 ↦ pos 0) 0).Adj 0 1 ∧
    ¬ (contactGraph (fun _ : Fin 2 ↦ pos 0) 0).Adj 0 0 := by simp

-- Supplying just pH adds one coordinate, not three implicitly zero measurements.
private def measured : Finset Measurement := {.pH}

example : Fintype.card (SignatureIndex 3 Polarity Pharmacophore ⊕ ↥measured) = 18 := by
  rw [card_withMeasurements]
  decide

-- Read all three blocks of the same vector. The polar contact is on the cutoff boundary; the
-- mixed contact lies outside the site. The residue loses one hydrophobic atom. pH is fractional.
example : let v := mutationSignature grid pos residue 3 label wtAtoms mutAtoms wtLabel mutLabel
            measured (fun _ ↦ 15 / 2)
    v (.inl (.inl (0, s(.polar, .polar)))) = 1 ∧ v (.inl (.inl (1, s(.polar, .hydrophobic)))) = 0 ∧
    v (.inl (.inr .hydrophobic)) = -1 ∧ v (.inr ⟨.pH, by simp [measured]⟩) = 15 / 2 := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · change ((siteSignature grid pos residue 3 label wtAtoms mutAtoms wtLabel mutLabel
        (.inl (0, s(.polar, .polar))) : ℤ) : ℝ) = 1
    exact_mod_cast site_polar_bin
  · change ((siteSignature grid pos residue 3 label wtAtoms mutAtoms wtLabel mutLabel
        (.inl (1, s(.polar, .hydrophobic))) : ℤ) : ℝ) = 0
    exact_mod_cast site_mixed_bin
  · change ((pharmacophoreChange (residueCounts wtAtoms.val wtLabel)
        (residueCounts mutAtoms mutLabel) .hydrophobic : ℤ) : ℝ) = -1
    exact_mod_cast (show pharmacophoreChange (residueCounts wtAtoms.val wtLabel)
      (residueCounts mutAtoms mutLabel) .hydrophobic = -1 by decide)

example : mutationSignature grid (shift ∘ pos) residue 3 label wtAtoms mutAtoms wtLabel mutLabel
      measured (fun _ ↦ 15 / 2) =
    mutationSignature grid pos residue 3 label wtAtoms mutAtoms wtLabel mutLabel
      measured (fun _ ↦ 15 / 2) :=
  mutationSignature_affineIsometry grid pos residue 3 label wtAtoms mutAtoms wtLabel mutLabel
    measured (fun _ ↦ 15 / 2) shift.toAffineIsometry

end DomainsTest.Biology.Biophysics.CutoffScanningSignature
