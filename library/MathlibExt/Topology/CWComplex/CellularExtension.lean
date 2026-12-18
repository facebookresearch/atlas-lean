/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Abstract.Basic
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import MathlibExt.Topology.Sphere.StandardCover
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Extending maps across the cells of a relative CW complex

At a single stage it is necessary and sufficient to extend the actual attaching maps after
composition with the given map. A sufficient condition for the whole complex is that every
boundary map extends in each dimension in which the construction actually attaches a cell.
The zero-dimensional boundary is empty; its filling consists of choosing a point in the target.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0, p. 5,
  and §4.1, p. 346 and Lemma 4.7, p. 348. Page numbers here are those of that edition.
-/

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe u

namespace TopCat.RelativeCWComplex

variable {A X Y : TopCat.{u}} {i : A ⟶ X}

/-- **Gluing prescribed disk maps.** Suppose a layer of $n$-disks is attached to $A$ to form
$X$. A continuous map on $A$ and a continuous map on each disk that agrees with it along the
attaching sphere determine a unique continuous map on $X$ with those restrictions.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 5, for the attaching quotient. -/
theorem existsUnique_extension_with_cells {n : ℕ} (c : AttachCells.{u} (basicCell n) i)
    (f : A ⟶ Y) (d : c.ι → (disk n ⟶ Y))
    (hd : ∀ j, diskBoundaryInclusion n ≫ d j = c.cofan₁.inj j ≫ c.g₁ ≫ f) :
    ∃! g : X ⟶ Y, i ≫ g = f ∧ ∀ j, c.cell j ≫ g = d j := by
  let D := Cofan.IsColimit.desc c.isColimit₂ d
  have hD (j) : c.cofan₂.inj j ≫ D = d j := Cofan.IsColimit.fac c.isColimit₂ d j
  have hw : c.g₁ ≫ f = c.m ≫ D := by
    apply Cofan.IsColimit.hom_ext c.isColimit₁
    intro j; rw [c.hm_assoc, hD]; exact (hd j).symm
  let g := c.isPushout.desc f D hw
  have hi : i ≫ g = f := c.isPushout.inl_desc ..
  have hg (j) : c.cell j ≫ g = d j := by
    rw [c.cell_def, Category.assoc, show c.g₂ ≫ g = D from c.isPushout.inr_desc .., hD]
  exact ⟨g, ⟨hi, hg⟩, fun k hk ↦ c.hom_ext (hk.1.trans hi.symm)
    (fun j ↦ (hk.2 j).trans (hg j).symm)⟩

/-- **Extension across one layer of cells.** Suppose $X$ is obtained from $A$ by attaching a
family of $n$-disks. A continuous map $f:A\to Y$ extends to $X$ if and only if for each
attaching map $a_j:\partial D^n\to A$ the composite $f\circ a_j$ extends over $D^n$. The
extensions on distinct disks can be chosen independently.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, proof of Lemma 4.7, p. 348. -/
theorem exists_extension_attachCells_iff {n : ℕ} (c : AttachCells.{u} (basicCell n) i)
    (f : A ⟶ Y) : (∃ g : X ⟶ Y, i ≫ g = f) ↔
      ∀ j : c.ι, ∃ d : disk n ⟶ Y,
        diskBoundaryInclusion n ≫ d = c.cofan₁.inj j ≫ c.g₁ ≫ f := by
  constructor
  · rintro ⟨g, rfl⟩ j
    refine ⟨c.cell j ≫ g, ?_⟩
    simp only [AttachCells.cell_def, Category.assoc, c.isPushout.w_assoc, c.hm_assoc]
  · intro h; choose d hd using h
    obtain ⟨g, hg, _⟩ := existsUnique_extension_with_cells c f d hd
    exact ⟨g, hg.1⟩

-- Only generators represented by an actual cell belong to W; in particular an empty layer
-- creates no lifting hypothesis.
theorem hasLiftingProperty_of_cells (c : RelativeCWComplex i) {E B : TopCat.{u}} (p : E ⟶ B)
    (h : ∀ γ : c.Cells, HasLiftingProperty (diskBoundaryInclusion γ.j) p) :
    HasLiftingProperty i p := by
  let W := MorphismProperty.ofHoms (fun γ : c.Cells ↦ diskBoundaryInclusion.{u} γ.j)
  have hc := c.transfiniteCompositionOfShape' (I := W) (fun γ ↦ MorphismProperty.ofHoms.mk γ)
  apply (W.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp ℕ _ ⟨hc⟩) p
  rintro _ _ _ ⟨γ⟩; exact h γ

/-- **Extension over a relative CW complex.** Let $X$ be built from $A$ by attaching disks
in increasing dimensions, with the colimit topology. Suppose that for every dimension $n$
in which a relative cell occurs, every continuous map $\partial D^n\to Y$ extends over $D^n$.
Then every continuous map $f:A\to Y$ has a continuous extension to $X$ whose restriction
is exactly $f$. No condition is imposed in dimensions with no relative cells.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, Lemma 4.7, p. 348, for a path-connected target, and p. 346 for the
disk-extension criterion. The version testing all attached dimensions does not need a separate
path-connectedness assumption. -/
theorem exists_extension_of_disk_fillings (c : RelativeCWComplex i) (f : A ⟶ Y)
    (h : ∀ γ : c.Cells, ∀ b : diskBoundary γ.j ⟶ Y,
      ∃ d : disk γ.j ⟶ Y, diskBoundaryInclusion γ.j ≫ d = b) :
    ∃ g : X ⟶ Y, i ≫ g = f := by
  let p := TopCat.isTerminalPUnit.from Y
  have hl : HasLiftingProperty i p := c.hasLiftingProperty_of_cells p (fun γ ↦ by
    constructor; intro b _ _
    obtain ⟨d, hd⟩ := h γ b
    exact CommSq.HasLift.mk' ⟨d, hd, TopCat.isTerminalPUnit.hom_ext _ _⟩)
  let sq : CommSq f i p (TopCat.isTerminalPUnit.from X) := ⟨TopCat.isTerminalPUnit.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

private noncomputable abbrev north : diskBoundary.{u} 1 := ULift.up (AlgebraicTopology.northPt 0)
private noncomputable abbrev south : diskBoundary.{u} 1 := ULift.up (AlgebraicTopology.southPt 0)

-- The two possible boundary values extend along a one-cell just when a path joins them.
theorem exists_extension_diskOne_iff (b : diskBoundary.{u} 1 ⟶ Y) :
    (∃ d : disk 1 ⟶ Y, diskBoundaryInclusion 1 ≫ d = b) ↔
      Joined (b (ULift.up (AlgebraicTopology.southPt 0)))
        (b (ULift.up (AlgebraicTopology.northPt 0))) := by
  constructor
  · rintro ⟨d, hd⟩
    have : PathConnectedSpace (disk.{u} 1) := by
      let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
      have : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp
        ((convex_closedBall _ _).isPathConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
      exact (Homeomorph.ulift (X := D)).symm.surjective.pathConnectedSpace
        Homeomorph.ulift.symm.continuous
    have h := (PathConnectedSpace.joined (diskBoundaryInclusion 1 south)
      (diskBoundaryInclusion 1 north)).map d.hom.continuous
    exact (ConcreteCategory.congr_hom hd south) ▸ (ConcreteCategory.congr_hom hd north) ▸ h
  · rintro ⟨p⟩
    let c : C(disk.{u} 1, ℝ) := ⟨fun z ↦ (z.down.val 0 + 1) / 2, by
      exact (((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp
        continuous_uliftDown)).add continuous_const).div_const _⟩
    refine ⟨TopCat.ofHom (⟨p.extend ∘ c, p.continuous_extend.comp c.continuous⟩ : C(disk 1, Y)), ?_⟩
    ext z
    have hz : z = south ∨ z = north := by
      cases h : AlgebraicTopology.sphereZeroHomeoBool.{u} z with
      | false => exact .inl (AlgebraicTopology.sphereZeroHomeoBool.{u}.injective
          (h.trans AlgebraicTopology.sphereZeroHomeoBool_southPt.{u}.symm))
      | true => exact .inr (AlgebraicTopology.sphereZeroHomeoBool.{u}.injective
          (h.trans AlgebraicTopology.sphereZeroHomeoBool_northPt.{u}.symm))
    change p.extend (c (diskBoundaryInclusion 1 z)) = b z
    rcases hz with rfl | rfl
    · have h : c (diskBoundaryInclusion 1 south) = 0 := by
        change (((AlgebraicTopology.southPt 0).val 0 + 1) / 2 : ℝ) = 0
        norm_num [AlgebraicTopology.southPt, Fin.last_zero, EuclideanSpace.single,
          PiLp.single_apply]
      rw [h, p.extend_zero]
    · have h : c (diskBoundaryInclusion 1 north) = 1 := by
        change (((AlgebraicTopology.northPt 0).val 0 + 1) / 2 : ℝ) = 1
        norm_num [AlgebraicTopology.northPt, Fin.last_zero, EuclideanSpace.single,
          PiLp.single_apply]
      rw [h, p.extend_one]

/-- **The CW extension lemma in disk form.** Suppose $Y$ is path-connected and $X$ is built
from $A$ by attaching cells. Every continuous map $A\to Y$ extends continuously to $X$ if every
continuous map $S^{k-1}\to Y$ extends over $D^k$ for each occurring relative dimension $k\ge 2$.
There is no disk-extension hypothesis on vertices or edges.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, Lemma 4.7, p. 348; p. 346 gives the equivalent disk-extension test for
vanishing of a homotopy group at every basepoint. -/
theorem exists_extension_of_pathConnected (c : RelativeCWComplex i) [PathConnectedSpace Y]
    (f : A ⟶ Y) (h : ∀ γ : c.Cells, 2 ≤ γ.j → ∀ b : diskBoundary γ.j ⟶ Y,
      ∃ d : disk γ.j ⟶ Y, diskBoundaryInclusion γ.j ≫ d = b) : ∃ g : X ⟶ Y, i ≫ g = f := by
  apply c.exists_extension_of_disk_fillings f
  intro γ
  by_cases hn : 2 ≤ γ.j
  · exact h γ hn
  rcases (show γ.j = 0 ∨ γ.j = 1 by omega) with hj | hj <;> rw [hj]
  · intro b
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    refine ⟨TopCat.const y, ?_⟩
    ext z; exact isEmptyElim (show Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 from z.down)
  · intro b; exact (exists_extension_diskOne_iff b).mpr (PathConnectedSpace.joined _ _)

end TopCat.RelativeCWComplex
