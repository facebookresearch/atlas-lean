/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Abstract.Basic
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import MathlibExt.Topology.Convenient.QuotientProduct
import MathlibExt.Topology.Category.CompactlyGenerated.GeneratedBy
import MathlibExt.Topology.Category.TopCat.PushoutOpenComplement

/-!
# The compactly generated product of CW spaces

Use the chosen characteristic disks in the categorical CW structures. Their products generate
the compactly generated product topology, without a countability or local compactness hypothesis
on either CW space.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Appendix,
  Theorem A.6, p. 524. Page numbers here are those of that edition.
-/

noncomputable section
open CategoryTheory Limits Topology TopologicalSpace
open scoped TopCat
universe u v

namespace TopCat.CWComplex

variable {X Y : TopCat.{u}}

private abbrev Disks (c : TopCat.CWComplex X) := Σ i : c.Cells, ↑(𝔻 i.j)
private def evalDisks (c : TopCat.CWComplex X) (s : Disks c) : X := s.1.ι s.2

private theorem disks_quotient (c : TopCat.CWComplex X) : IsQuotientMap (evalDisks c) := by
  have hempty : IsEmpty (c.F.obj 0) := ⟨fun x ↦
    (initial.to (TopCat.of PEmpty.{u + 1}) (c.isoBot.hom x)).elim⟩
  refine ⟨.of_isOpen_preimage_iff_isOpen (fun V ↦ ⟨?_, fun h ↦ h.preimage
    (continuous_sigma fun i ↦ i.ι.hom.continuous)⟩), ?_⟩
  · intro h
    apply (TopCat.isOpen_iff_of_isColimit _ c.isColimit V).mpr
    intro n; induction n with
    | zero => exact isOpen_discrete _
    | succ n ih =>
      let a := c.attachCells n (not_isMax n)
      apply (TopCat.isQuotientMap_sumElim_of_isPushout a.isPushout).isOpen_preimage.mp
      apply isOpen_sum_iff.mpr
      constructor
      · have e : c.F.map (homOfLE (Order.le_succ n)) ≫ c.incl.app (Order.succ n) = c.incl.app n :=
          (c.incl.naturality _).trans (Category.comp_id _)
        exact (congrArg (fun k : c.F.obj n ⟶ X ↦ IsOpen (k ⁻¹' V)) e).mpr ih
      · apply (TopCat.isOpen_iff_of_isColimit _ a.isColimit₂ _).mpr
        rintro ⟨i⟩
        exact isOpen_sigma_iff.mp h (⟨n, not_isMax n, i⟩ : c.Cells)
  -- The disks cover the underlying space: two maps agreeing on them and on the empty
  -- initial stage are equal. Test the characteristic function of their union.
  · let T := TopCat.trivial.obj (ULift.{u} Prop)
    let f : X ⟶ T := TopCat.ofHom (X := X) (Y := T) ⟨fun x ↦ ULift.up (x ∈ Set.range (evalDisks c)),
      continuous_top⟩
    have e : f = TopCat.const (ULift.up True : T) := by
      apply c.hom_ext (initial.hom_ext _ _)
      intro i; apply TopCat.ext; intro x
      change ULift.up (i.ι x ∈ Set.range (evalDisks c)) = ULift.up True
      exact congrArg ULift.up (propext (iff_true_intro (Set.mem_range_self (f := evalDisks c)
        (⟨i, x⟩ : Disks c))))
    intro x; exact of_eq_true (congrArg ULift.down (CategoryTheory.congr_fun e x))

private theorem continuous_prod_disks {T : Type v} [TopologicalSpace T] [LocallyCompactSpace T]
    {W : Type*} [TopologicalSpace W] (c : TopCat.CWComplex X) (h : X × T → W)
    (hc : ∀ i : c.Cells, Continuous (fun p : (𝔻 i.j) × T ↦ h (i.ι p.1, p.2))) : Continuous h := by
  apply (IsQuotientMap.prodMap_left (K := T) (disks_quotient c)).continuous_iff.mpr
  apply (Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff).mpr
  exact continuous_sigma hc

private theorem continuous_kprod {W : Type*} [tW : TopologicalSpace W] (c : TopCat.CWComplex X)
    (d : TopCat.CWComplex Y) (h : X × Y → W)
    (diskCont : ∀ (i : c.Cells) (j : d.Cells), Continuous
      (fun p : (𝔻 i.j) × (𝔻 j.j) ↦ h (i.ι p.1, j.ι p.2))) :
    Continuous[compactlyGenerated.{u} (X × Y), tW] h := by
  apply continuous_from_compactlyGenerated
  intro K g
  -- First hold a disk of X fixed, and then hold the compact Hausdorff probe fixed.
  have mix (i : c.Cells) : Continuous (fun p : Y × (𝔻 i.j) ↦ h (i.ι p.2, p.1)) := by
    let _ : LocallyCompactSpace (𝔻 i.j) := inferInstanceAs
      (LocallyCompactSpace (ULift (Metric.closedBall (0 : EuclideanSpace ℝ (Fin i.j)) 1)))
    apply continuous_prod_disks d
    intro j; exact (diskCont i j).comp continuous_swap
  have left : Continuous (fun p : X × K ↦ h (p.1, (g p.2).2)) := by
    apply continuous_prod_disks c; intro i
    exact (mix i).comp (((g.continuous.comp continuous_snd).snd).prodMk continuous_fst)
  exact left.comp (g.continuous.fst.prodMk continuous_id)

/-- **The compactly generated CW product topology.** For CW spaces $X$ and $Y$ with chosen
characteristic maps, the compactly generated refinement of the ordinary product topology on
$X\times Y$ is the final topology for all products of a characteristic disk of $X$ and a
characteristic disk of $Y$. The disks in each such product have their ordinary product topology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Theorem A.6, p. 524 (the topology generated by the cell products). -/
public theorem compactlyGenerated_prod_eq (c : TopCat.CWComplex X) (d : TopCat.CWComplex Y) :
    compactlyGenerated.{u} (X × Y) = ⨆ (i : c.Cells) (j : d.Cells),
      coinduced (fun p : (𝔻 i.j) × (𝔻 j.j) ↦ (i.ι p.1, j.ι p.2)) inferInstance := by
  apply le_antisymm
  · apply continuous_id_iff_le.mp
    apply continuous_kprod (tW := ⨆ (i : c.Cells) (j : d.Cells),
      coinduced (fun p : (𝔻 i.j) × (𝔻 j.j) ↦ (i.ι p.1, j.ι p.2)) inferInstance) c d id
    intro i j; exact continuous_iff_coinduced_le.mpr (le_iSup_of_le i (le_iSup_of_le j le_rfl))
  · apply iSup_le; intro i; apply iSup_le; intro j
    let D := (𝔻 i.j) × (𝔻 j.j)
    let _ : T2Space (𝔻 i.j) := inferInstanceAs
      (T2Space (ULift (Metric.closedBall (0 : EuclideanSpace ℝ (Fin i.j)) 1)))
    let _ : T2Space (𝔻 j.j) := inferInstanceAs
      (T2Space (ULift (Metric.closedBall (0 : EuclideanSpace ℝ (Fin j.j)) 1)))
    let K := CompHaus.of D
    let g : C(K, X × Y) := ⟨_, i.ι.hom.continuous.prodMap j.ι.hom.continuous⟩
    rw [← TopologicalSpace.generatedBy_compactHausProbes_eq_compactlyGenerated]
    exact le_iSup_of_le K (le_iSup_of_le g le_rfl)

end TopCat.CWComplex
