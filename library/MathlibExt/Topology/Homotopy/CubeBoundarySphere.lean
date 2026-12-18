/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# The sphere obtained by collapsing the boundary of a cube

The interior of a finite cube is Euclidean space. Sending its complement to infinity gives the
sphere with a prescribed pole. Both the quotient map and the homeomorphism of the actual quotient
are constructed without an input presentation of the sphere.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.1, pp. 340–341.
  Page numbers here are those of that edition.
-/

@[expose] public section

open Set Topology Metric Module Submodule
open scoped unitInterval OnePoint

namespace Cube

variable {n : ℕ}

-- Extend the inclusion of an open set in its one-point compactification by infinity.
private noncomputable def collapseOutside {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (U : Set Z) (hU : IsOpen U) : C(Z, OnePoint U) := by
  classical
  let q (z : Z) : OnePoint U := if hz : z ∈ U then (⟨z, hz⟩ : U) else ∞
  refine ⟨q, continuous_def.mpr fun V hV ↦ ?_⟩
  by_cases h : ∞ ∈ V
  · have he : (q ⁻¹' V)ᶜ = Subtype.val '' (((↑) : U → OnePoint U) ⁻¹' V)ᶜ := by
      ext z
      by_cases hz : z ∈ U
      · simp [q, hz]
      · simp [q, hz, h]
    apply isClosed_compl_iff.mp
    rw [he]
    exact (((OnePoint.isOpen_iff_of_mem h).mp hV).2.image continuous_subtype_val).isClosed
  · have he : q ⁻¹' V = Subtype.val '' (((↑) : U → OnePoint U) ⁻¹' V) := by
      ext z
      by_cases hz : z ∈ U <;> simp [q, hz, h]
    rw [he]
    exact hU.isOpenEmbedding_subtypeVal.isOpenMap _ ((OnePoint.isOpen_iff_of_notMem h).mp hV)

private theorem isOpen_compl_boundary (n : ℕ) : IsOpen (boundary (Fin n))ᶜ := by
  have h : (boundary (Fin n))ᶜ = ⋂ i : Fin n, (fun u : I^Fin n ↦ u i) ⁻¹' ({0, 1} : Set I)ᶜ := by
    ext u; simp [boundary]
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦
    ((Set.finite_singleton (1 : I)).insert 0).isClosed.isOpen_compl.preimage (continuous_apply i)

private noncomputable def interiorHomeo (n : ℕ) :
    ↥((boundary (Fin n))ᶜ : Set (I^Fin n)) ≃ₜ (Fin n → Ioo (-1 : ℝ) 1) where
  toFun z i := ⟨2 * (z.val i : ℝ) - 1, by
    have h₀ : (z.val i : ℝ) ≠ 0 := fun h ↦ z.2 ⟨i, Or.inl (Subtype.ext h)⟩
    have h₁ : (z.val i : ℝ) ≠ 1 := fun h ↦ z.2 ⟨i, Or.inr (Subtype.ext h)⟩
    constructor <;> linarith [lt_of_le_of_ne (z.val i).2.1 (Ne.symm h₀),
      lt_of_le_of_ne (z.val i).2.2 h₁]⟩
  invFun y := ⟨fun i ↦ ⟨((y i).val + 1) / 2, by constructor <;> linarith [(y i).2.1, (y i).2.2]⟩,
    by
      rintro ⟨i, hi | hi⟩
      all_goals apply_fun ((↑) : I → ℝ) at hi
      all_goals change ((y i).val + 1) / 2 = _ at hi
      all_goals norm_num at hi; linarith [(y i).2.1, (y i).2.2]⟩
  left_inv z := by apply Subtype.ext; funext i; apply Subtype.ext; dsimp; ring
  right_inv y := by funext i; apply Subtype.ext; dsimp; ring
  continuous_toFun := by
    apply continuous_pi; intro i; apply Continuous.subtype_mk
    exact (continuous_const.mul (continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_subtype_val))).sub continuous_const
  continuous_invFun := by fun_prop

private noncomputable def euclideanPoleHomeo (s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    OnePoint (Fin n → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n (ne_zero_of_mem_unit_sphere s)
  let e := (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).symm.trans b.repr.symm.toHomeomorph
  exact e.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere (mem_sphere_zero_iff_norm.mp s.2))

/-- **Cube with boundary collapsed to a prescribed pole.** For $n\ge1$ and $s$ on the Euclidean
unit sphere $S^n$, there exists a quotient map $q:[0,1]^n\to S^n$ whose fibre over $s$ is the
boundary. Two cube points have the same image exactly when they are equal or both are on the
boundary. The boundary consists of points with at least one coordinate equal to $0$ or $1$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 340–341, for the sphere model marked by the collapsed boundary class. -/
theorem exists_boundaryQuotientMap_sphere [NeZero n]
    (s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ q : C(I^Fin n, sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), IsQuotientMap q ∧
      (∀ u, q u = s ↔ u ∈ boundary (Fin n)) ∧
      ∀ u v, q u = q v ↔ u = v ∨ u ∈ boundary (Fin n) ∧ v ∈ boundary (Fin n) := by
  classical
  let U := (boundary (Fin n))ᶜ
  let r := collapseOutside U (isOpen_compl_boundary n)
  let e := ((interiorHomeo n).trans (Homeomorph.piCongrRight
    (fun _ : Fin n ↦ (orderIsoIooNegOneOne ℝ).symm.toHomeomorph))).onePointCongr.trans
      (euclideanPoleHomeo s)
  have he : e ∞ = s := rfl
  have hr (u : I^Fin n) : r u = ∞ ↔ u ∈ boundary (Fin n) := by
    by_cases hu : u ∈ boundary (Fin n) <;> simp [r, collapseOutside, U, hu]
  have hr' (u : U) : r u.val = (u : OnePoint U) := by simp [r, collapseOutside, u.2]
  have onto : Function.Surjective r := by
    intro a; induction a using OnePoint.rec with
    | infty => exact ⟨0, (hr 0).mpr ⟨0, Or.inl rfl⟩⟩
    | coe u => exact ⟨u.val, hr' u⟩
  let q : C(I^Fin n, _) := (ContinuousMap.ofClass e).comp r
  refine ⟨q, .of_surjective_continuous (e.surjective.comp onto) q.continuous,
    fun u ↦ ?_, fun u v ↦ ?_⟩
  · change e (r u) = s ↔ _
    rw [← he, e.injective.eq_iff, hr]
  · change e (r u) = e (r v) ↔ _
    rw [e.injective.eq_iff]
    constructor
    · intro h
      by_cases hu : u ∈ boundary (Fin n)
      · exact Or.inr ⟨hu, (hr v).mp (h.symm.trans ((hr u).mpr hu))⟩
      · by_cases hv : v ∈ boundary (Fin n)
        · exact (hu ((hr u).mp (h.trans ((hr v).mpr hv)))).elim
        · exact Or.inl (congrArg Subtype.val (OnePoint.coe_injective
            ((hr' ⟨u, hu⟩).symm.trans (h.trans (hr' ⟨v, hv⟩)))))
    · rintro (rfl | ⟨hu, hv⟩)
      · rfl
      · exact ((hr u).mpr hu).trans ((hr v).mpr hv).symm

/-- **Identification of the cube boundary.** In the $n$-cube two points are equivalent if they
coincide or both have a coordinate equal to $0$ or $1$. The two boundary points need not lie on
the same face. In dimension zero there are no boundary points, so the relation is equality.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 340 (the relation defining the boundary quotient). -/
def boundarySetoid (n : ℕ) : Setoid (I^Fin n) where
  r u v := u = v ∨ u ∈ boundary _ ∧ v ∈ boundary _
  iseqv := ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.elim (fun e ↦ Or.inl e.symm) (fun b ↦ Or.inr b.symm),
    fun h k ↦ by
      rcases h with rfl | ⟨hu, hv⟩
      · exact k
      · rcases k with rfl | ⟨_, hw⟩
        · exact Or.inr ⟨hu, hv⟩
        · exact Or.inr ⟨hu, hw⟩⟩

/-- **The boundary quotient of a cube is a sphere.** For $n\ge1$ and any chosen $s\in S^n$ in
Euclidean $(n+1)$-space, there is a homeomorphism $I^n/\partial I^n\to S^n$ sending the class of
a cube point to $s$ exactly when the point lies on a coordinate face.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 340–341, for the quotient sphere with its boundary class marked. -/
theorem exists_boundaryQuotientHomeomorph_sphere [NeZero n]
    (s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ e : Quotient (boundarySetoid n) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ u, e (Quotient.mk _ u) = s ↔ u ∈ boundary (Fin n) := by
  obtain ⟨q, hq, hb, hk⟩ := exists_boundaryQuotientMap_sphere s
  have hr : boundarySetoid n = Setoid.ker q := Setoid.ext fun u v ↦ (hk u v).symm
  rw [hr]
  exact ⟨hq.homeomorph, fun u ↦ by simpa using hb u⟩

end Cube
