/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimplyReducible.Inertia
public import MathlibExt.GroupTheory.SimplyReducible.TwoSectors
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# A finite cover of the inertia subgroup

Pairs consisting of a stabilizing element and a determinant-one intertwiner
form a group. For a simple normal type in a finite ambient group, the projection
is surjective and the kernel is central and acts by roots of unity. If the normal
subgroup is perfect, its given representation already has determinant one.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory BurnsidePaqb Finset

namespace SimplyReducible

variable {G H : Type} [Group G] [Group H]

open MathlibExt.RepresentationTheory.FourierTransformFiniteGroup

variable {N : Subgroup G} [N.Normal] (U : FDRep ℂ N)

/-- The group of pairs of an inertia element and a determinant-one operator
implementing its conjugation action in the representation `U`. -/
def cover : Subgroup (inertia U × (Module.End ℂ U)ˣ) where
  carrier := {p | LinearMap.det p.2.val = 1 ∧ ∀ t : N,
    p.2.val * U.ρ t = U.ρ (MulAut.conjNormal p.1.val t) * p.2.val}
  one_mem' := by
    refine ⟨map_one _, fun t => ?_⟩
    change 1 * U.ρ t = U.ρ (MulAut.conjNormal (1 : G) t) * 1
    rw [one_mul, mul_one, map_one]
    rfl
  mul_mem' := by
    rintro ⟨h, a⟩ ⟨k, b⟩ ⟨ha, ea⟩ ⟨hb, eb⟩
    change LinearMap.det a.val = 1 at ha
    change LinearMap.det b.val = 1 at hb
    constructor
    · exact (map_mul LinearMap.det a.val b.val).trans (by rw [ha, hb, one_mul])
    intro t
    change a.val * b.val * U.ρ t = U.ρ (MulAut.conjNormal (h.val * k.val) t) * (a.val * b.val)
    rw [mul_assoc, eb, ← mul_assoc, ea, mul_assoc, map_mul, MulAut.mul_apply]
  inv_mem' := by
    rintro ⟨h, a⟩ ⟨ha, ea⟩
    change LinearMap.det a.val = 1 at ha
    constructor
    · have e := map_mul LinearMap.det a.val (a⁻¹).val
      rw [Units.mul_inv, map_one, ha, one_mul] at e
      exact e.symm
    intro t
    change (a⁻¹).val * U.ρ t = U.ρ (MulAut.conjNormal h.val⁻¹ t) * (a⁻¹).val
    have e := ea (MulAut.conjNormal h.val⁻¹ t)
    change a.val * _ = U.ρ (MulAut.conjNormal h.val _) * a.val at e
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one] at e
    change a.val * U.ρ (MulAut.conjNormal h.val⁻¹ t) = U.ρ t * a.val at e
    calc
      _ = (a⁻¹).val * (U.ρ t * a.val) * (a⁻¹).val := by
        rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [← e, ← mul_assoc, Units.inv_mul, one_mul]

/-- Projection of the intertwiner group to the inertia subgroup. -/
def proj : cover U →* inertia U :=
  (MonoidHom.fst _ _).comp (cover U).subtype

/-- The tautological action of the intertwiner group on the space of `U`. -/
def action : Representation ℂ (cover U) U where
  toFun x := x.val.2.val
  map_one' := rfl
  map_mul' _ _ := rfl

/-- For a representation `U` of a normal subgroup `N`, the operator of a cover element `x`
intertwines the action of each `t ∈ N` with that of its conjugate by the projection of `x`. -/
theorem action_intertwines (x : cover U) (t : N) (v : U) :
    action U x (U.ρ t v) =
      U.ρ (MulAut.conjNormal (proj U x).val t) (action U x v) :=
  DFunLike.congr_fun (x.property.2 t) v

/-- For a representation `U` of a normal subgroup, two elements of its cover are equal if their
projections and their operators on `U` agree. -/
theorem cover_ext {x y : cover U} (h : proj U x = proj U y) (e : action U x = action U y) :
    x = y :=
  Subtype.ext (Prod.ext h (Units.ext e))

variable [Finite G] [Simple U]

/-- For a simple representation `U` of a normal subgroup of a finite group, every element of the
inertia subgroup lifts to the determinant-one intertwiner group. -/
theorem proj_surjective : Function.Surjective (proj U) := by
  intro h
  let _ := Fintype.ofFinite N
  let b : MulAut N := MulAut.conjNormal h.val
  let V := pull b.toMonoidHom U
  have : Simple V := simple_pull (f := b.toMonoidHom) b.surjective U
  let := irreducible_of_simple_fdrep N U
  let := irreducible_of_simple_fdrep N V
  obtain ⟨u⟩ := (CharacterTheory.nonempty_equiv_iff_character_eq V.ρ U.ρ).mpr
    (funext h.property)
  let a : (Module.End ℂ U)ˣ := ⟨u.toLinearEquiv.toLinearMap,
    u.toLinearEquiv.symm.toLinearMap, LinearMap.ext fun v => u.toLinearEquiv.apply_symm_apply v,
    LinearMap.ext fun v => u.toLinearEquiv.symm_apply_apply v⟩
  have hn := (LinearMap.isUnit_det _ a.isUnit).ne_zero
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (LinearMap.det a.val)⁻¹ (deg_pos U)
  have hne : z ≠ 0 := fun e => inv_ne_zero hn (by rw [← hz, e, zero_pow (deg_pos U).ne'])
  let c : (Module.End ℂ U)ˣ := ⟨z • a.val, z⁻¹ • (a⁻¹).val,
    by rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hne, one_smul, Units.mul_inv],
    by rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hne, one_smul, Units.inv_mul]⟩
  refine ⟨⟨(h, c), ?_, ?_⟩, rfl⟩
  · change LinearMap.det (z • a.val) = 1
    rw [LinearMap.det_smul, hz, inv_mul_cancel₀ hn]
  · intro t
    change (z • a.val) * U.ρ t = V.ρ t * (z • a.val)
    rw [smul_mul_assoc, mul_smul_comm]
    exact congrArg (z • ·) (u.toIntertwiningMap.isIntertwining' t)

/-- For a simple representation `U` of a normal subgroup of a finite group, each element of the
projection kernel acts on `U` by some complex scalar. -/
theorem kernel_scalar (x : (proj U).ker) : ∃ z : ℂ, action U x.val = z • 1 := by
  let := irreducible_of_simple_fdrep N U
  apply exists_eq_smul_one_of_commute U.ρ
  intro t
  apply LinearMap.ext
  intro v
  rw [mul_apply_eq_comp, action_intertwines, show proj U x.val = 1 from x.property,
    Subgroup.coe_one, map_one]
  rfl

/-- For a finite ambient group and simple normal type `U`, the scalar by which
a kernel element acts on `U`. -/
def scalar (x : (proj U).ker) : ℂ := (kernel_scalar U x).choose

/-- For a simple representation `U` of a normal subgroup of a finite group, the operator of a
projection kernel element `x` is `scalar U x` times the identity. -/
theorem action_scalar (x : (proj U).ker) : action U x.val = scalar U x • 1 :=
  (kernel_scalar U x).choose_spec

/-- For a simple representation `U` of a normal subgroup of a finite group, the scalar of each
projection kernel element raised to the degree of `U` equals one. -/
theorem scalar_pow (x : (proj U).ker) : scalar U x ^ deg U = 1 := by
  have h : LinearMap.det (action U x.val) = 1 := x.val.property.1
  rw [action_scalar, LinearMap.det_smul, map_one, mul_one] at h
  exact h

/-- For a simple representation `U` of a normal subgroup of a finite group, the scalars of a
projection kernel element and its inverse multiply to one. -/
theorem scalar_inv (x : (proj U).ker) : scalar U x⁻¹ * scalar U x = 1 := by
  have := Module.finrank_pos_iff.mp (deg_pos U)
  obtain ⟨v, hv⟩ := exists_ne (0 : U)
  have e := Representation.inv_self_apply (action U) x.val v
  rw [show x.val⁻¹ = (x⁻¹ : (proj U).ker).val from rfl, action_scalar, action_scalar,
    LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, one_apply_eq_self,
    smul_smul] at e
  exact smul_left_injective ℂ hv (e.trans (one_smul ℂ v).symm)

/-- For a simple representation `U` of a normal subgroup of a finite group, the kernel of the
projection to the inertia subgroup lies in the center of the cover. -/
theorem kernel_central : (proj U).ker ≤ Subgroup.center (cover U) := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro y
  apply cover_ext
  · rw [map_mul, map_mul, show proj U x = 1 from hx, one_mul, mul_one]
  · rw [map_mul, map_mul, show action U x = _ from action_scalar U ⟨x, hx⟩,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- The determinant-one intertwiner group of a simple complex representation of a normal subgroup
of a finite group is finite. -/
instance finiteCover : Finite (cover U) := by
  refine (proj U).finite_iff_finite_ker_range.mpr ⟨?_, inferInstance⟩
  let : NeZero (deg U) := ⟨(deg_pos U).ne'⟩
  refine Finite.of_injective (fun x : (proj U).ker =>
    rootsOfUnity.mkOfPowEq (scalar U x) (scalar_pow U x)) ?_
  intro x y h
  have e : scalar U x = scalar U y := congrArg (fun z : rootsOfUnity (deg U) ℂ => z.val.val) h
  apply Subtype.ext
  apply cover_ext
  · exact (show proj U x.val = 1 from x.property).trans (show proj U y.val = 1 from y.property).symm
  · rw [action_scalar, action_scalar, e]

/-- For a simple representation `U` of a normal subgroup of a finite group, the tautological
action of the cover restricts to scalar multiplication by `scalar U` on the projection kernel. -/
theorem action_on_kernel : ScalarOn (proj U).ker (scalar U) (FDRep.of (action U)) := by
  intro x v
  change action U x.val v = _
  rw [action_scalar, LinearMap.smul_apply, one_apply_eq_self]

variable [Group.IsPerfect N]

omit [N.Normal] [Finite G] [Simple U] in
/-- In any finite-dimensional complex representation of a perfect subgroup, every group element
acts with determinant one. -/
theorem det_one (t : N) : LinearMap.det (U.ρ t) = 1 := by
  let f := (LinearMap.det.comp U.ρ).toHomUnits
  have h : f t = 1 := Group.Abelianization.commutator_le_ker f Group.IsPerfect.mem_commutator
  exact congrArg Units.val h

/-- A perfect normal subgroup maps to the cover by its inclusion and its action on `U`. -/
def embed : N →* cover U where
  toFun t := ⟨(inside U t, Representation.asGroupHom U.ρ t), det_one U t, by
    intro s
    change U.ρ t * U.ρ s = U.ρ (MulAut.conjNormal t.val s) * U.ρ t
    rw [MulAut.conjNormal_val, MulAut.conj_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]⟩
  map_one' := cover_ext U (map_one (inside U)) (map_one U.ρ)
  map_mul' x y := cover_ext U (map_mul (inside U) x y) (map_mul U.ρ x y)

omit [Finite G] [Simple U] in
private theorem proj_embed (t : N) : proj U (embed U t) = inside U t := rfl

omit [Finite G] [Simple U] in
private theorem action_embed (t : N) : action U (embed U t) = U.ρ t := rfl

/-- For a simple complex representation `U` of a perfect normal subgroup of a finite group, the
tautological representation of its cover on the space of `U` is simple. -/
theorem simple_action : Simple (FDRep.of (action U)) := by
  let := irreducible_of_simple_fdrep N U
  let F : Subrepresentation (action U) → Subrepresentation (U.ρ : Representation ℂ N U) :=
    fun P => ⟨P.toSubmodule, fun t => P.apply_mem_toSubmodule (embed U t)⟩
  have : Nontrivial (Subrepresentation (action U)) :=
    ⟨⊥, ⊤, fun e => (bot_ne_top : (⊥ : Subrepresentation (U.ρ : Representation ℂ N U)) ≠ ⊤)
      (congrArg F e)⟩
  have : Representation.IsIrreducible (action U) := by
    apply IsSimpleOrder.of_forall_eq_top
    intro P hP
    rcases eq_bot_or_eq_top (F P) with h | h
    · have e := congrArg Subrepresentation.toSubmodule h
      exact (hP (Subrepresentation.toSubmodule_injective e)).elim
    · have e := congrArg Subrepresentation.toSubmodule h
      exact Subrepresentation.toSubmodule_injective e
  exact simple_fdrep_of_irreducible _ _

end SimplyReducible
