/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.RandomCluster.MultiEdgeDecay

/-!
# Centred-box shift identities for `q = 2` FK measures

A translation of `ℤᵈ` has a free (wired) placement, provided the free (wired) `q = 2` multi-edge
open probabilities of every edge set and its translate agree in all large centred boxes.

## i. Overview

A finite edge set and its translate by `g` both fit in a common box `Λ_N`. The finite-volume measure
on a translated box is the push-forward of the centred-box measure, so the placement condition for
`g` (`med_wiredPlacement`, `med_freePlacement`) reduces to an equality of multi-edge open
probabilities in large centred boxes, the "centred shift decay" premise `WiredCentredShiftIdentity`
(resp. `FreeCentredShiftIdentity`). This premise is an exact equality in finite boxes. It holds for
the trivial translation `g = 1`; for `d ≥ 2` it fails for the edge `{0, e₂}` and its translate by
`2e₁`. The infinite-volume limits are translation invariant without it:
`wiredInfiniteVolume_isTranslationInvariant` and `freeInfiniteVolume_isTranslationInvariant`.

## ii. Key results

- `plc_wiredPlacement_of_decay`, `plc_freePlacement_of_decay` : a translation has a wired (free)
  placement, assuming the wired (free) centred-shift identities for every finite edge set.
- The placement identity for the identity translation is `med_wiredPlacement_one` /
  `med_freePlacement_one` (`MultiEdgeDecay`).

## iii. Table of contents

- A. Common boxes and translated boxes
- B. Centred-shift identities

## iv. References

- G. Grimmett, *The Random-Cluster Model*, Springer (2006), Chapter 4.
-/

@[expose] public section

open MeasureTheory Filter Topology SimpleGraph Set
open StatMech.ConfigSpace StatMech.Lattice
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false

namespace StatMech

namespace FK

open StatMech.IsingFK

variable {d : ℕ}

/-! ## A. Common boxes and translated boxes -/

lemma plc_relift_image (N₀ N : ℕ) (h : N₀ ≤ N) (t₀ : Finset (Sym2 (boxVerts d N₀))) :
    (t₀.image (innerEdgeLE d h)).image (edgeIncl d N) = t₀.image (edgeIncl d N₀) := by
  rw [Finset.image_image]
  refine Finset.image_congr fun eb _ => ?_
  exact edgeIncl_innerEdgeLE d h eb

lemma plc_common_box (g : Multiplicative (Site d)) (s : Finset (Sym2 (Site d))) :
    ∃ (N : ℕ) (t t' : Finset (Sym2 (boxVerts d N))),
      s = t.image (edgeIncl d N)
        ∧ s.image (fun e => g⁻¹ • e) = t'.image (edgeIncl d N) := by
  classical
  obtain ⟨N₁, t₁, hst₁⟩ := cdc_finset_in_box s
  obtain ⟨N₂, t₂, hst₂⟩ := cdc_finset_in_box (s.image (fun e => g⁻¹ • e))
  refine ⟨max N₁ N₂,
    t₁.image (innerEdgeLE d (le_max_left N₁ N₂)),
    t₂.image (innerEdgeLE d (le_max_right N₁ N₂)), ?_, ?_⟩
  · rw [hst₁, plc_relift_image N₁ (max N₁ N₂) (le_max_left N₁ N₂) t₁]
  · rw [hst₂, plc_relift_image N₂ (max N₁ N₂) (le_max_right N₁ N₂) t₂]

lemma plc_htrans_iff_centred_shift_wired (m : ℕ) (v : Site d) (N : ℕ) (hNm : N ≤ m)
    (t t' : Finset (Sym2 (boxVerts d N))) {p : ℝ} :
    (med_multiMassProb
          (wiredFkProb (fvs_transBoxGraph d m v) (fvs_transBoxBoundary d m v) p 2)
          ((t.image (innerEdgeLE d hNm)).image (Sym2.map (fvs_transEquiv d m v)))
        = med_multiMassProb (wiredFkProb (boxGraph d m) (boxBoundary d m) p 2)
            (t'.image (innerEdgeLE d hNm)))
      ↔ (med_multiMassProb (wiredFkProb (boxGraph d m) (boxBoundary d m) p 2)
            (t.image (innerEdgeLE d hNm))
          = med_multiMassProb (wiredFkProb (boxGraph d m) (boxBoundary d m) p 2)
              (t'.image (innerEdgeLE d hNm))) := by
  rw [← med_centred_eq_translated_wired m v (t.image (innerEdgeLE d hNm))]

lemma plc_htrans_iff_centred_shift_free (m : ℕ) (v : Site d) (N : ℕ) (hNm : N ≤ m)
    (t t' : Finset (Sym2 (boxVerts d N))) {p : ℝ} :
    (med_multiMassProb (fkProb (fvs_transBoxGraph d m v) p 2)
          ((t.image (innerEdgeLE d hNm)).image (Sym2.map (fvs_transEquiv d m v)))
        = med_multiMassProb (fkProb (boxGraph d m) p 2) (t'.image (innerEdgeLE d hNm)))
      ↔ (med_multiMassProb (fkProb (boxGraph d m) p 2) (t.image (innerEdgeLE d hNm))
          = med_multiMassProb (fkProb (boxGraph d m) p 2) (t'.image (innerEdgeLE d hNm))) := by
  rw [← med_centred_eq_translated_free m v (t.image (innerEdgeLE d hNm))]

/-! ## B. Centred-shift identities -/

/-- For all large centred boxes `Λₘ`, the wired `q = 2` probabilities that all edges of `t` are
open and that all edges of `t'` are open coincide. -/
def WiredCentredShiftIdentity {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (N : ℕ)
    (t t' : Finset (Sym2 (boxVerts d N))) : Prop :=
  ∀ᶠ m in atTop, ∀ (hNm : N ≤ m),
    med_multiMassProb (wiredFkProb (boxGraph d m) (boxBoundary d m) p 2)
        (t.image (innerEdgeLE d hNm))
      = med_multiMassProb (wiredFkProb (boxGraph d m) (boxBoundary d m) p 2)
          (t'.image (innerEdgeLE d hNm))

/-- For all large centred boxes `Λₘ`, the free `q = 2` probabilities that all edges of `t` are
open and that all edges of `t'` are open coincide. -/
def FreeCentredShiftIdentity {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (N : ℕ)
    (t t' : Finset (Sym2 (boxVerts d N))) : Prop :=
  ∀ᶠ m in atTop, ∀ (hNm : N ≤ m),
    med_multiMassProb (fkProb (boxGraph d m) p 2) (t.image (innerEdgeLE d hNm))
      = med_multiMassProb (fkProb (boxGraph d m) p 2) (t'.image (innerEdgeLE d hNm))

lemma plc_wiredPlacement_of_decay {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (g : Multiplicative (Site d))
    (hdecay : ∀ s : Finset (Sym2 (Site d)),
      ∃ (N : ℕ) (t t' : Finset (Sym2 (boxVerts d N))),
        s = t.image (edgeIncl d N)
          ∧ s.image (fun e => g⁻¹ • e) = t'.image (edgeIncl d N)
          ∧ WiredCentredShiftIdentity hp hp1 N t t') :
    med_wiredPlacement hp hp1 g := by
  intro s
  obtain ⟨N, t, t', hst, hst', hres⟩ := hdecay s
  refine ⟨N, t, t', hst, hst', ?_⟩
  filter_upwards [hres] with m hm hNm
  rw [plc_htrans_iff_centred_shift_wired m (Multiplicative.toAdd g) N hNm t t']
  exact hm hNm

lemma plc_freePlacement_of_decay {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (g : Multiplicative (Site d))
    (hdecay : ∀ s : Finset (Sym2 (Site d)),
      ∃ (N : ℕ) (t t' : Finset (Sym2 (boxVerts d N))),
        s = t.image (edgeIncl d N)
          ∧ s.image (fun e => g⁻¹ • e) = t'.image (edgeIncl d N)
          ∧ FreeCentredShiftIdentity hp hp1 N t t') :
    med_freePlacement hp hp1 g := by
  intro s
  obtain ⟨N, t, t', hst, hst', hres⟩ := hdecay s
  refine ⟨N, t, t', hst, hst', ?_⟩
  filter_upwards [hres] with m hm hNm
  rw [plc_htrans_iff_centred_shift_free m (Multiplicative.toAdd g) N hNm t t']
  exact hm hNm

lemma plc_wiredCentredShiftDecay_one {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (s : Finset (Sym2 (Site d))) :
    ∃ (N : ℕ) (t t' : Finset (Sym2 (boxVerts d N))),
      s = t.image (edgeIncl d N)
        ∧ s.image (fun e => (1 : Multiplicative (Site d))⁻¹ • e) = t'.image (edgeIncl d N)
        ∧ WiredCentredShiftIdentity hp hp1 N t t' := by
  obtain ⟨N, t, hst⟩ := cdc_finset_in_box s
  exact ⟨N, t, t, hst, by simpa using hst, Filter.Eventually.of_forall fun _ _ => rfl⟩

lemma plc_freeCentredShiftDecay_one {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (s : Finset (Sym2 (Site d))) :
    ∃ (N : ℕ) (t t' : Finset (Sym2 (boxVerts d N))),
      s = t.image (edgeIncl d N)
        ∧ s.image (fun e => (1 : Multiplicative (Site d))⁻¹ • e) = t'.image (edgeIncl d N)
        ∧ FreeCentredShiftIdentity hp hp1 N t t' := by
  obtain ⟨N, t, hst⟩ := cdc_finset_in_box s
  exact ⟨N, t, t, hst, by simpa using hst, Filter.Eventually.of_forall fun _ _ => rfl⟩

end FK

end StatMech
