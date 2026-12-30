/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Sectors
import Mathlib.GroupTheory.Perm.Fin

/-! # Relabelling a sector before and after deleting two coordinates -/

open MeasureTheory Set Function

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section

variable {k : ℕ} {u : LabelledConfig → ℝ}

/-- Invariance of every labelled sector under every permutation of its coordinates. -/
@[expose] public def SymmetricLabels (u : LabelledConfig → ℝ) : Prop :=
  ∀ n (e : Equiv.Perm (Fin n)) (x : Fin n → ℝ), u ⟨n, x ∘ e⟩ = u ⟨n, x⟩

/-- Reindexing the coordinates preserves the orthant measure by
`measurePreserving_piCongrLeft`. -/
public theorem sector_permute (e : Equiv.Perm (Fin k)) :
    MeasurePreserving (fun x : Fin k → ℝ => x ∘ e) (sector k) (sector k) := by
  have h : sector k = Measure.pi (fun _ : Fin k => volume.restrict (Ici (0 : ℝ))) :=
    Measure.restrict_pi_pi (fun _ => volume) (fun _ => Ici 0)
  rw [h]
  exact (measurePreserving_piCongrLeft (α := fun _ => ℝ)
    (fun _ => volume.restrict (Ici 0)) e).symm

/-- Integrating a function after relabelling gives its original integral. -/
public theorem integral_permute (e : Equiv.Perm (Fin k)) (f : (Fin k → ℝ) → ℝ) :
    (∫ x, f (x ∘ e) ∂sector k) = ∫ x, f x ∂sector k := by
  exact (sector_permute e).integral_comp
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).symm.measurableEmbedding f

/-- Relabelling the last `k` traits of a symmetric function leaves it unchanged. -/
public theorem SymmetricLabels.cons (h : SymmetricLabels u) (t : ℝ) (e : Equiv.Perm (Fin k))
    (x : Fin k → ℝ) : u ⟨k + 1, Fin.cons t (x ∘ e)⟩ = u ⟨k + 1, Fin.cons t x⟩ := by
  have he : (Fin.cons t (x ∘ e) : Fin (k + 1) → ℝ) =
      (Fin.cons t x : Fin (k + 1) → ℝ) ∘ (Equiv.Perm.decomposeFin.symm (0, e)) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [he, h]

private def deletePerm (e : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1)) :
    Equiv.Perm (Fin k) :=
  (finSuccAboveEquiv i).trans ((e.subtypeEquiv (p := (· ≠ i)) (q := (· ≠ e i))
    (fun _ => e.injective.ne_iff.symm)).trans (finSuccAboveEquiv (e i)).symm)

private theorem delete_comp (e : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1))
    (x : Fin (k + 1) → ℝ) :
    i.removeNth (x ∘ e) = (e i).removeNth x ∘ deletePerm e i := by
  funext j
  have he : (finSuccAboveEquiv (e i)) (deletePerm e i j) =
      ⟨e (i.succAbove j), e.injective.ne (Fin.succAbove_ne i j)⟩ :=
    (finSuccAboveEquiv (e i)).apply_symm_apply _
  exact congrArg (fun z : {z // z ≠ e i} => x z.val) he.symm

/-- The ordered division gain takes symmetric inputs to symmetric outputs. -/
public theorem SymmetricLabels.division (h : SymmetricLabels u) (G : ℝ → ℝ → ℝ) :
    SymmetricLabels (divisionInflow G u) := by
  rintro (_ | _ | n) e x
  · rfl
  · rfl
  simp only [divisionInflow]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  refine Fintype.sum_equiv (deletePerm e i) _ _ fun j => ?_
  rw [delete_comp e i x, delete_comp (deletePerm e i) j, h.cons]
  rfl

/-- The integrated death gain of a symmetric function is symmetric. -/
public theorem SymmetricLabels.death (h : SymmetricLabels u) : SymmetricLabels (deathInflow u) := by
  intro n e x
  simp only [deathInflow, h.cons]

/-- Under a permutation the partial at label `i` of a symmetric input becomes the partial
at the image of `i`. This also holds where the derivative is undefined. -/
public theorem SymmetricLabels.partial (h : SymmetricLabels u) (e : Equiv.Perm (Fin k))
    (i : Fin k) (x : Fin k → ℝ) :
    partialDeriv u k i (x ∘ e) = partialDeriv u k (e i) x := by
  unfold partialDeriv
  refine congrArg (fun f : ℝ → ℝ => deriv f (x (e i))) (funext fun s => ?_)
  have he := h k e (update x (e i) s)
  rwa [update_comp_equiv, Equiv.symm_apply_apply] at he

/-- The sum of all partial derivatives of a symmetric density is symmetric. -/
public theorem SymmetricLabels.drift (h : SymmetricLabels u) : SymmetricLabels (drift u) := by
  intro n e x
  exact Fintype.sum_equiv e _ _ (fun i => h.partial e i x)

/-- Applying the drift–division generator to a symmetric representative preserves symmetry. -/
public theorem SymmetricLabels.generator (h : SymmetricLabels u) (G : DaughterDensity) (m : ℝ) :
    SymmetricLabels (generatorApply G m u) := by
  intro k e x
  simp only [generatorApply, h.drift k e x, h.death k e x, h k e x, h.division G.density k e x]

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
