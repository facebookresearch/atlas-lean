/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Tactic

/-! # Extending a circle map from the entire solid-torus boundary

For the real sweep we use the family-lifting idea of ATLAS #41126 (`CylinderTwist.lean`);
the one-turn normalization and real correction are related to #47510 (`SolidTorusKnot.lean`).
-/
noncomputable section
open Set Metric Topology Function ContinuousMap
open scoped unitInterval

namespace SolidBoundary

local notation "T" => UnitAddCircle

local notation "D" => closedBall (0 : ℂ) 1

local notation "V" => T × D

local notation "B" => T × T

private abbrev π : C(ℝ, T) := ⟨(↑), continuous_quotient_mk'⟩

private abbrev circle : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

private def edge (v : T) : D := ⟨(circle v : ℂ), by simp [mem_closedBall]⟩

private lemma ce : Continuous edge := (continuous_subtype_val.comp circle.continuous).subtype_mk _

/-- **The ordered torus as the full boundary of a solid torus.**
The first turn coordinate is longitude; the second travels positively around the
boundary of the closed complex unit disk. The radius of the disk coordinate is one.

Source: The solid torus and its boundary occur in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§1.1, Exercise 16(b), p. 39. -/
public def rim : C(B, V) := ⟨Prod.map id edge, continuous_id.prodMap ce⟩

public theorem rim_apply (u v : T) : (rim (u, v)).1 = u ∧
    ((rim (u, v)).2 : ℂ) = (AddCircle.toCircle v : ℂ) :=
  ⟨rfl, congrArg Subtype.val (AddCircle.homeomorphCircle_apply one_ne_zero v)⟩

private lemma inj : Injective rim := injective_id.prodMap fun _ _ h ↦
  circle.injective (Subtype.ext (congrArg (fun d : D ↦ (d : ℂ)) h))

public theorem rim_closedEmbedding : IsClosedEmbedding rim :=
  Continuous.isClosedEmbedding rim.continuous inj

public theorem rim_range : range rim = {z : V | ‖(z.2 : ℂ)‖ = 1} := by
  ext z; constructor
  · rintro ⟨⟨u, v⟩, rfl⟩; change ‖(circle v : ℂ)‖ = 1; simp
  · intro h; let c : Circle := ⟨z.2.val, mem_sphere_zero_iff_norm.mpr h⟩
    refine ⟨(z.1, circle.symm c), Prod.ext rfl (Subtype.ext ?_)⟩
    exact congrArg (fun x : Circle ↦ (x : ℂ)) (circle.apply_symm_apply c)

/-- **The meridional winding of a circle-valued boundary map.**
At a specified longitude, follow one positive turn around the disk boundary and take
the winding of its image. The image loop is based at its actual starting value.

Source: Derived for the nonretraction problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§1.1, Exercise 16(b), p. 39, using Theorem 1.7, pp. 29–31. -/
@[expose]
public def meridian (b : C(B, T)) (x : T) : ℤ :=
  AddCircle.windingNumber (FundamentalGroup.fromPath (.mk ((AddCircle.zsmulLoop 1 0 1).map
    (b.continuous.comp (continuous_const.prodMk continuous_id : Continuous fun v : T ↦ (x, v))))))

public theorem meridian_snd (u : T) : meridian (ContinuousMap.snd : C(B, T)) u = 1 :=
  AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 1

private def sweep (b : C(B, T)) : C(I × T, T) :=
  ⟨fun z ↦ b (z.2, π (z.1 : ℝ)) - b (z.2, 0), by fun_prop⟩

private lemma sweep_zero (b : C(B, T)) (x : T) : sweep b (0, x) = π (0 : ℝ) := by
  change b (x, 0) - b (x, 0) = 0; exact sub_self _

private abbrev cov := AddCircle.isCoveringMap_coe (1 : ℝ)

private def angle (b : C(B, T)) := cov.liftHomotopy (sweep b) (.const _ 0) (sweep_zero b)

private lemma readAngle (b : C(B, T)) (t : I) (x : T) : π (angle b (t, x)) = b (x, π t) - b
    (x, 0) :=
  congrFun (cov.liftHomotopy_lifts (sweep b) _ (sweep_zero b)) (t, x)

private lemma bottom (b : C(B, T)) (x : T) : angle b (0, x) = 0 :=
  cov.liftHomotopy_zero (sweep b) _ (sweep_zero b) x

private lemma winding (b : C(B, T)) (x : T) : (meridian b x : ℝ) = angle b (1, x) := by
  obtain ⟨r, hr⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective (b (x, 0))
  let L : C(I, ℝ) := ⟨fun t ↦ angle b (t, x) + r, by fun_prop⟩
  let l := (AddCircle.zsmulLoop 1 0 1).map
    (b.continuous.comp (continuous_const.prodMk continuous_id : Continuous fun v : T ↦ (x, v)))
  have eq : (↑) ∘ L = l := by
    funext t; change (↑(angle b (t, x) + r) : T) = _; rw [AddCircle.coe_add]
    change π (angle b (t, x)) + (r : T) = b (x, AddCircle.zsmulLoop 1 0 1 t)
    rw [readAngle, hr, sub_add_cancel]; simp [AddCircle.zsmulLoop, π]
  have h := AddCircle.windingNumber_eq_div l L eq
  change (meridian b x : ℝ) = (angle b (1, x) + r - (angle b (0, x) + r)) / 1 at h
  simpa [bottom] using h

private lemma end_same (b : C(B, T)) (u v : T) : angle b (1, u) = angle b (1, v) := by
  have hz (w : T) : π (angle b (1, w)) = 0 := by
    rw [readAngle, show π ((1 : I) : ℝ) = 0 from AddCircle.coe_period 1, sub_self]
  exact cov.const_of_comp (g := fun w : T ↦ angle b (1, w)) (by fun_prop)
    (fun x y ↦ (hz x).trans (hz y).symm) u v

/-- **Meridional winding is independent of longitude.**
All positively oriented meridians of the boundary torus have the same winding under
any fixed continuous circle-valued map, even if their image loops have different marks.

Source: Derived for the nonretraction problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§1.1, Exercise 16(b), p. 39. -/
public theorem meridian_eq (b : C(B, T)) (x y : T) : meridian b x = meridian b y := by
  have h := (winding b x).trans ((end_same b x y).trans (winding b y).symm)
  exact_mod_cast h

private lemma phase (b : C(B, T)) {x : T} (zero : meridian b x = 0) :
    ∃ L : C(B, ℝ), ∀ z, π (L z) = b z - b (z.1, 0) := by
  have : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  let c : C(ℝ, C(T, ℝ)) := (angle b).curry.comp (ContinuousMap.projIccCM (a := (0 : ℝ)) (b := 1))
  have eq : c 0 = c 1 := by
    ext w; change angle b (Set.projIcc 0 1 zero_le_one 0, w) = angle b
      (Set.projIcc 0 1 zero_le_one 1, w)
    rw [Set.projIcc_left, Set.projIcc_right]; change angle b (0, w) = angle b (1, w)
    rw [bottom, end_same b w x,← winding, zero]; simp
  let H : C(T, C(T, ℝ)) :=
    ⟨AddCircle.liftIco 1 0 c, AddCircle.liftIco_zero_continuous eq c.continuous.continuousOn⟩
  refine ⟨H.uncurry.comp ⟨Prod.swap, continuous_swap⟩,?_⟩
  rintro ⟨u, v⟩; let r := AddCircle.equivIco 1 0 v
  have hr : π (r : ℝ) = v := AddCircle.coe_equivIco ..
  have hI : (r : ℝ) ∈ Ico 0 1 := by simpa using r.property
  let t : I := ⟨r, hI.1, hI.2.le⟩
  change π (H v u) = _; rw [← hr]
  change π (AddCircle.liftIco 1 0 c (↑(r : ℝ)) u) = _
  rw [AddCircle.liftIco_zero_coe_apply (f := (c : ℝ → C(T, ℝ))) hI]
  have ht : Set.projIcc 0 1 zero_le_one (r : ℝ) = t := Set.projIcc_of_mem _ t.property
  change π (angle b (Set.projIcc 0 1 zero_le_one (r : ℝ), u)) = _
  rw [ht]; exact readAngle b t u

private lemma necessary (F : C(V, T)) (x : T) : meridian (F.comp rim) x = 0 := by
  let g : C(D, T) := ⟨fun d ↦ F (x, d), by fun_prop⟩
  have : ContractibleSpace D :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace D := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨c, hc⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective (g (edge 0))
  obtain ⟨l, ⟨_, hl⟩, _⟩ := cov.existsUnique_continuousMap_lifts g (edge 0) c hc
  let m := (AddCircle.zsmulLoop 1 0 1).map
    ((F.comp rim).continuous.comp (continuous_const.prodMk continuous_id : Continuous fun v : T ↦
      (x, v)))
  let L : C(I, ℝ) :=
    ⟨fun t ↦ l (edge (AddCircle.zsmulLoop 1 0 1 t)), l.continuous.comp (ce.comp
    (Path.continuous _))⟩
  have pr : (↑) ∘ L = m := funext fun t ↦ congrFun hl _
  have h := AddCircle.windingNumber_eq_div m L pr
  have endpt : L 1 = L 0 :=
    congrArg (fun v ↦ l (edge v)) ((AddCircle.zsmulLoop 1 0 1).target.trans
    (AddCircle.zsmulLoop 1 0 1).source.symm)
  change (meridian (F.comp rim) x : ℝ) = (L 1 - L 0) / 1 at h
  rw [endpt, sub_self, zero_div] at h; exact_mod_cast h

/-- **Zero meridional winding characterizes circle-valued extensions from a solid-torus boundary.**
For a continuous boundary map to the circle, compute the meridional winding at any one
specified longitude. It vanishes exactly when there is a continuous extension to the
closed solid torus agreeing with the prescribed map on its entire boundary.

Source: Derived for the nonretraction problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§1.1, Exercise 16(b), p. 39. -/
public theorem circle_iff (b : C(B, T)) (x : T) :
    (∃ F : C(V, T), F.comp rim = b) ↔ meridian b x = 0 := by
  constructor
  · rintro ⟨F, rfl⟩; exact necessary F x
  · intro h; obtain ⟨L, hL⟩ := phase b h; obtain ⟨l, el⟩ := L.exists_extension rim_closedEmbedding
    let base : C(V, T) := b.comp ((ContinuousMap.fst : C(V, T)).prodMk (.const _ 0))
    refine ⟨base + π.comp l, ContinuousMap.ext fun z ↦ ?_⟩
    change b (z.1, 0) + π (l (rim z)) = b z
    have eq : l (rim z) = L z := DFunLike.congr_fun el z
    rw [eq, hL]; abel

end SolidBoundary
end
