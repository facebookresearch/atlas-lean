/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.IsFrameOn
import MathlibExt.AlgebraicGeometry.Modules.CechOne

/-!
# Gluing local frames

The inverse to multiplication by a local frame is the coordinate in that frame.
If the section is global these local coordinates agree on overlaps, so they glue.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Modules

universe u v

variable {X : Scheme.{u}} {L : X.Modules} {V W D : X.Opens}

/-- A frame gives unique coordinates over its full domain by `IsFrameOn.bijective`. -/
theorem IsFrameOn.bijective_self {s : Γ(L, V)} (hs : IsFrameOn s V) :
    Function.Bijective (fun r : Γ(X, V) => r • s) := by
  simpa using hs.bijective le_rfl le_rfl

/-- A section whose multiple by a unit is a frame is itself a frame. -/
theorem isFrameOn_of_unit_smul {r : Γ(X, V)} (hr : IsUnit r) {s : Γ(L, V)}
    (hs : IsFrameOn (r • s) V) : IsFrameOn s V := by
  intro W e k
  have h := hs.bijective e k
  let a := X.presheaf.map (homOfLE e).op
  have hu : IsUnit (a r) := hr.map a.hom
  have hb : Function.Bijective (fun x : Γ(X, W) => x * a r) := by
    refine ⟨fun x y hxy => hu.mul_left_inj.mp hxy, fun y => ?_⟩
    obtain ⟨x, hx⟩ := hu.dvd (a := y)
    exact ⟨x, (mul_comm _ _).trans hx.symm⟩
  apply (Function.Bijective.of_comp_iff _ hb).mp
  simpa only [map_smul, Function.comp_def, mul_smul, a] using h

/-- Restriction along nested opens `D ≤ W ≤ V` equals direct restriction from `V` to `D`,
by `AlgebraicGeometry.Scheme.Modules.restr_restr` in presheaf notation. -/
theorem res_res (k : D ≤ W) (e : W ≤ V) (s : Γ(L, V)) :
    L.presheaf.map (homOfLE k).op (L.presheaf.map (homOfLE e).op s) =
      L.presheaf.map (homOfLE (k.trans e)).op s :=
  restr_restr L k e s

variable {I : Type v} (U : I → X.Opens) (cov : ∀ x : X, ∃ i, x ∈ U i)

include cov in
/-- Sections agreeing on all subopens cut out by a cover agree on their domain,
by `TopCat.Sheaf.eq_of_locally_eq'` applied to the underlying abelian sheaf. -/
theorem eq_of_cover {s t : Γ(L, V)}
    (e : ∀ i (W : X.Opens) (h : W ≤ V), W ≤ U i →
      L.presheaf.map (homOfLE h).op s = L.presheaf.map (homOfLE h).op t) : s = t := by
  let F : TopCat.Sheaf Ab X := ⟨L.presheaf, L.isSheaf⟩
  apply F.eq_of_locally_eq' (fun i => V ⊓ U i) V (fun _ => homOfLE inf_le_left) _
  · exact fun i => e i _ _ inf_le_right
  · intro x hx
    obtain ⟨i, hi⟩ := cov x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hx, hi⟩

include cov in
/-- It suffices to check the frame condition on subopens of an open cover. -/
theorem isFrameOn_of_cover {s : Γ(L, V)}
    (e : ∀ i (W : X.Opens) (h : W ≤ V), W ≤ U i →
      IsFrameOn (L.presheaf.map (homOfLE h).op s) W) : IsFrameOn s V := by
  intro W h _
  let A := fun i => W ⊓ U i
  have ha : W ≤ iSup A := by
    intro x hx
    obtain ⟨i, hi⟩ := cov x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hx, hi⟩
  let b := fun (D : X.Opens) (k : D ≤ W) => L.presheaf.map (homOfLE (k.trans h)).op s
  rw [Function.bijective_iff_existsUnique]
  intro t
  choose r hr using fun i => (e i (A i) (inf_le_left.trans h) inf_le_right).bijective_self.2
    (L.presheaf.map (homOfLE inf_le_left).op t)
  have he (i) {D : X.Opens} (k : D ≤ A i) :
      X.presheaf.map (homOfLE k).op (r i) • b D (k.trans inf_le_left) =
        L.presheaf.map (homOfLE (k.trans inf_le_left)).op t := by
    have hi := congrArg (L.presheaf.map (homOfLE k).op) (hr i)
    simp only [map_smul, res_res] at hi
    exact hi.trans (res_res k inf_le_left t)
  have hc : TopCat.Presheaf.IsCompatible X.presheaf A r := by
    intro i j
    apply (e i _ (inf_le_left.trans (inf_le_left.trans h))
      (inf_le_left.trans inf_le_right)).bijective_self.1
    exact (he i inf_le_left).trans (he j inf_le_right).symm
  obtain ⟨a, ea, ua⟩ := X.sheaf.existsUnique_gluing' A W
    (fun _ => homOfLE inf_le_left) ha r hc
  have eq (a : Γ(X, W)) (i : I) : L.presheaf.map (homOfLE (show A i ≤ W from inf_le_left)).op
      (a • L.presheaf.map (homOfLE h).op s) =
        X.presheaf.map (homOfLE (show A i ≤ W from inf_le_left)).op a •
          b (A i) inf_le_left := by
    rw [map_smul, res_res]
  refine ⟨a, ?_, ?_⟩
  · let F : TopCat.Sheaf Ab X := ⟨L.presheaf, L.isSheaf⟩
    apply F.eq_of_locally_eq' A W (fun _ => homOfLE inf_le_left) ha
    intro i
    exact (eq a i).trans
      ((congrArg (fun x : Γ(X, A i) => x • b (A i) inf_le_left) (ea i)).trans (hr i))
  · intro a' e'
    apply ua
    intro i
    apply (e i _ (inf_le_left.trans h) inf_le_right).bijective_self.1
    exact (eq a' i).symm.trans ((congrArg
      (L.presheaf.map (homOfLE (show A i ≤ W from inf_le_left)).op) e').trans (hr i).symm)

include cov in
/-- Glue frames on all subopens of an open cover, compatible with restriction and
agreeing on common subopens, to a global frame. -/
theorem glue_frames (s : ∀ i (W : X.Opens), W ≤ U i → Γ(L, W))
    (hs : ∀ i W h, IsFrameOn (s i W h) W)
    (res : ∀ i V W h (k : W ≤ V),
      L.presheaf.map (homOfLE k).op (s i V h) = s i W (k.trans h))
    (agree : ∀ i j V h k, s i V h = s j V k) :
    ∃ t : Γ(L, ⊤), IsFrameOn t ⊤ ∧ ∀ i W h,
      L.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op t = s i W h := by
  let F : TopCat.Sheaf Ab X := ⟨L.presheaf, L.isSheaf⟩
  have hc : ⊤ ≤ iSup U := fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (cov x)
  obtain ⟨t, ht, _⟩ := F.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hc
    (fun i => s i _ le_rfl) (by
      intro i j
      exact (res i _ _ le_rfl inf_le_left).trans ((agree i j _ _ _).trans
        (res j _ _ le_rfl inf_le_right).symm))
  have e (i W) (h : W ≤ U i) :
      L.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op t = s i W h :=
    (res_res h le_top (L := L) t).symm.trans
      ((congrArg (L.presheaf.map (homOfLE h).op) (ht i)).trans (res i _ _ le_rfl h))
  refine ⟨t, isFrameOn_of_cover U cov ?_, e⟩
  intro i W _ h
  rw [e i W h]
  exact hs i W h

end AlgebraicGeometry.Scheme.Modules
