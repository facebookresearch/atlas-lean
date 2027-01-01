/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sphere.ContinuousLinearEquiv
import MathlibExt.Topology.Homotopy.SphereSimplyConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import MathlibExt.Topology.CWComplex.CellularCompactHomotopies

/-!
# Extension from the two-skeleton into a space with contractible cover

A map from the relative two-skeleton of a CW complex extends over the whole complex when its
target admits a contractible covering space. The extension keeps the prescribed values, not
just their homotopy classes. If all relative cells have dimension at least three, this gives
an extension of any map on the base of the pair.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.B,
  definition of a $K(G,1)$ on p. 87 and proof of Proposition 1B.9, pp. 90–91, especially
  the higher-cell extension step on p. 91. Page numbers here are those of that edition.
-/

open Set Metric Topology Function unitInterval

noncomputable section

namespace Topology.CWComplex.Aspherical

private abbrev Disk (n : ℕ) := closedBall (0 : Fin n → ℝ) 1

private abbrev Sphere (n : ℕ) := sphere (0 : Fin n → ℝ) 1

private def rad (n : ℕ) : C(I × Sphere n, Disk n) where
  toFun z := ⟨z.1.val • z.2.val, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere z.2, Real.norm_eq_abs,
      abs_of_nonneg z.1.2.1, mul_one]
    exact z.1.2.2⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

private lemma rad_quot (n : ℕ) [Nonempty (Sphere n)] : IsQuotientMap (rad n) := by
  apply (rad n).continuous.isClosedMap.isQuotientMap (rad n).continuous
  intro z
  by_cases h : z.val = 0
  · exact ⟨⟨0, Classical.arbitrary _⟩, Subtype.ext (by simpa [rad] using h.symm)⟩
  · let r : I := ⟨‖z.val‖, norm_nonneg _, mem_closedBall_zero_iff.mp z.2⟩
    let s : Sphere n := ⟨‖z.val‖⁻¹ • z.val, by simp [Sphere, norm_smul, h]⟩
    refine ⟨(r, s), Subtype.ext ?_⟩
    change ‖z.val‖ • (‖z.val‖⁻¹ • z.val) = z.val
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

private lemma fill_null {Y : Type*} [TopologicalSpace Y] {n : ℕ} [Nonempty (Sphere n)]
    (f : C(Sphere n, Y)) (hf : f.Nullhomotopic) :
    ∃ g : C(Disk n, Y), ∀ t : Sphere n, g ⟨t.val, sphere_subset_closedBall t.2⟩ = f t := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  let h := H.symm
  have hfac : FactorsThrough h.toContinuousMap (rad n) := by
    rintro ⟨t, s⟩ ⟨u, v⟩ he
    have hs : t.val • s.val = u.val • v.val := congrArg Subtype.val he
    have ht : t = u := Subtype.ext (by
      simpa [norm_smul, norm_eq_of_mem_sphere, abs_of_nonneg t.2.1, abs_of_nonneg u.2.1]
        using congrArg norm hs)
    subst u
    by_cases h0 : t = 0
    · subst t
      exact (h.apply_zero s).trans (h.apply_zero v).symm
    · have ht' : t.val ≠ 0 := fun e ↦ h0 (Subtype.ext e)
      have hsv : s = v := Subtype.ext (smul_right_injective _ ht' hs)
      rw [hsv]
  let q := rad_quot n
  refine ⟨q.lift h.toContinuousMap hfac, fun t ↦ ?_⟩
  have eqt := DFunLike.congr_fun (q.lift_comp h.toContinuousMap hfac) (1, t)
  have hr : rad n (1, t) = ⟨t.val, sphere_subset_closedBall t.2⟩ := Subtype.ext (one_smul ℝ t.val)
  change q.lift h.toContinuousMap hfac (rad n (1, t)) = _ at eqt
  rw [← hr]
  exact eqt.trans (h.apply_one t)

variable {Y E : Type*} [TopologicalSpace Y] [TopologicalSpace E] {p : E → Y}

private lemma fill_cell [ContractibleSpace E] (hp : IsCoveringMap p) (hs : Surjective p) (n : ℕ)
    (f : C(Sphere (n + 3), Y)) : ∃ F : C(Disk (n + 3), Y), ∀ t : Sphere (n + 3),
      F ⟨t.val, sphere_subset_closedBall t.2⟩ = f t := by
  let Z := EuclideanSpace ℝ (Fin (n + 3))
  let H : sphere (0 : Z) 1 ≃ₜ Sphere (n + 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 3) ↦ ℝ)).unitSphereHomeomorph
  have : SimplyConnectedSpace (sphere (0 : Z) 1) :=
    simplyConnectedSpace_sphere_of_three_le_finrank (by simp [Z])
  have : SimplyConnectedSpace (Sphere (n + 3)) := H.symm.toHomotopyEquiv.simplyConnectedSpace
  have : LocallyPathConnectedSpace (sphere (0 : Z) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (n + 2))) _
  have := H.locallyPathConnectedSpace
  let t : Sphere (n + 3) := Classical.arbitrary _
  obtain ⟨e, he⟩ := hs (f t)
  obtain ⟨g, ⟨_, hg⟩, _⟩ := hp.existsUnique_continuousMap_lifts f t e he
  have hnull : g.Nullhomotopic := (id_nullhomotopic E).comp_left g
  obtain ⟨k, hk⟩ := fill_null g hnull
  exact ⟨(⟨p, hp.continuous⟩ : C(E, Y)).comp k, fun s ↦ (congrArg p (hk s)).trans (congrFun hg s)⟩

open RelCWComplex
open CWContraction (characteristicDiskMap continuous_of_comp_characteristicDiskMap
  skeletonPointOfDisk skeletonPointOfSphere skeletonInclusion exists_extension_skeleton_succ)

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C B : Set X} [RelCWComplex C B]

private abbrev sk (C : Set X) {B : Set X} [RelCWComplex C B] (n : ℕ) := skeleton C n

private lemma next [ContractibleSpace E] (hp : IsCoveringMap p) (hs : Surjective p) (n : ℕ)
    (f : C(sk C (n + 2), Y)) : ∃ F : C(sk C (n + 3), Y),
      ∀ x : sk C (n + 2), F (skeletonInclusion (Nat.le_succ (n + 2)) x) = f x := by
  let a (i : cell C (n + 3)) : C(Sphere (n + 3), Y) := f.comp ⟨skeletonPointOfSphere (n + 2) i,
    show Continuous (skeletonPointOfSphere (n + 2) i) from
      ((RelCWComplex.continuousOn (n + 3) i).mono sphere_subset_closedBall).domRestrict.subtype_mk
        _⟩
  choose g hg using fun i ↦ fill_cell hp hs n (a i)
  exact (exists_extension_skeleton_succ (n + 2) f g hg).imp fun _ h ↦ h.1

private def seq [ContractibleSpace E] (hp : IsCoveringMap p) (hs : Surjective p)
    (f : C(sk C 2, Y)) :
    (n : ℕ) → C(sk C (n + 2), Y)
  | 0 => f
  | n + 1 => (next hp hs n (seq hp hs f n)).choose

private lemma seq_agree [ContractibleSpace E] (hp : IsCoveringMap p) (hs : Surjective p)
    (f : C(sk C 2, Y))
    {n m : ℕ} (hnm : n ≤ m) (x : sk C (n + 2)) :
    seq hp hs f m (skeletonInclusion (Nat.add_le_add_right hnm 2) x) = seq hp hs f n x := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    exact ((next hp hs m (seq hp hs f m)).choose_spec
      (skeletonInclusion (Nat.add_le_add_right hm 2) x)).trans ih

/-- **Maps into a space with contractible cover extend from the two-skeleton.** Let $(C,B)$
be a relative CW complex in a Hausdorff space, and suppose $p:E\to Y$ is a surjective covering
map with $E$ contractible. The relative two-skeleton consists of $B$ and the cells of dimension
at most two. Every continuous map from this skeleton to $Y$ is the restriction of a continuous
map $C\to Y$, with equality on the entire skeleton.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=100),
online edition, §1.B, proof of Proposition 1B.9, pp. 90–91, for extending over cells of
dimension greater than two in the construction of a map to a $K(G,1)$. Here the prescribed map
on the relative two-skeleton is arbitrary. -/
public theorem extend_from_twoSkeleton_of_contractible_cover [ContractibleSpace E]
    (hp : IsCoveringMap p)
    (hs : Surjective p)
    (f : C(skeleton C 2, Y)) : ∃ F : C(C, Y), ∀ x : skeleton C 2,
      F (Set.inclusion (skeleton C 2).subset_complex x) = f x := by
  let fs := seq hp hs f
  have covers (x : C) : ∃ n : ℕ, x.val ∈ sk C (n + 2) := by
    obtain ⟨m, hm⟩ := mem_iUnion.mp ((RelCWComplex.iUnion_skeleton_eq_complex (C := C)).ge x.2)
    exact ⟨m, skeleton_mono (by exact_mod_cast Nat.le_add_right m 2) hm⟩
  let F (x : C) := fs (covers x).choose ⟨x.val, (covers x).choose_spec⟩
  have eqn (n : ℕ) (x : sk C (n + 2)) :
      F (Set.inclusion (sk C (n + 2)).subset_complex x) = fs n x := by
    let y : C := Set.inclusion (sk C (n + 2)).subset_complex x
    let m := (covers y).choose
    let z : sk C (m + 2) := ⟨y.val, (covers y).choose_spec⟩
    change fs m z = fs n x
    rcases le_total m n with h | h
    · exact (seq_agree hp hs f h z).symm
    · exact seq_agree hp hs f h x
  refine ⟨⟨F, continuous_of_comp_characteristicDiskMap F ?_ ?_⟩, fun x ↦ eqn 0 x⟩
  · exact ((fs 0).continuous.comp (continuous_inclusion (sk C 2).base_subset)).congr
      (fun _ ↦ (eqn 0 _).symm)
  · intro m i
    let a (t : Disk m) : sk C (m + 2) :=
      skeletonInclusion (Nat.le_add_right m 2) (skeletonPointOfDisk i t)
    have ha : Continuous a :=
      (continuous_subtype_val.comp (characteristicDiskMap i).continuous).subtype_mk _
    exact ((fs m).continuous.comp ha).congr (fun t ↦ (eqn m (a t)).symm)

/-- **Extension across relative cells of dimension at least three.** Let $(C,B)$ be a relative
CW complex in a Hausdorff space. Assume there are no relative zero-, one- or two-cells. If $Y$
has a surjective covering map with contractible total space, every continuous map $B\to Y$
extends to a continuous map $C\to Y$ agreeing with it on $B$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=100),
online edition, §1.B, proof of Proposition 1B.9, p. 91, for the extension step over larger
cells, also applied there to the relative cells in a cylinder. Here the relative CW pair is
arbitrary subject to the dimension condition. -/
public theorem extend_of_no_low_cells [ContractibleSpace E] (hp : IsCoveringMap p)
    (hs : Surjective p)
    (hlow : ∀ n : ℕ, n ≤ 2 → IsEmpty (cell C n)) (f : C(B, Y)) :
    ∃ F : C(C, Y), ∀ b : B, F (Set.inclusion (base_subset_complex (C := C)) b) = f b := by
  have heq : (sk C 2 : Set X) = B := by
    refine subset_antisymm (fun x hx ↦ ?_) (sk C 2).base_subset
    rcases RelCWComplex.mem_skeleton_iff.mp hx with h | ⟨n, hn, i, _⟩
    · exact h
    · exact ((hlow n (by exact_mod_cast hn)).false i).elim
  let g : C(sk C 2, Y) := f.comp (ContinuousMap.inclusion heq.le)
  obtain ⟨F, hF⟩ := extend_from_twoSkeleton_of_contractible_cover (C := C) hp hs g
  exact ⟨F, fun b ↦ hF ⟨b.val, (sk C 2).base_subset b.2⟩⟩

end Topology.CWComplex.Aspherical

end
