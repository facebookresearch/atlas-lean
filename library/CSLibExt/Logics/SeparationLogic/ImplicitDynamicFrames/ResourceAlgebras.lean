/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.SeparationLogic.ImplicitDynamicFrames.PermissionMasks
public import CSLibExt.Logics.SeparationLogic.UnitalResourceAlgebra

/-!
# Resource algebras of masks and fractional heaps

A partial heap carries its own values, so compatibility needs more than just a bound on
shares. For associativity we can work in one total completion of the final heap and regroup
only the shares there.
-/

namespace Cslib.ImplicitDynamicFrames

private theorem totalize {M : Type*} (J : M → M → M → Prop) (e : M)
    (unit : ∀ a, J e a a) (comm : ∀ {a b c}, J a b c → J b a c)
    (uniq : ∀ {a b c d}, J a b c → J a b d → c = d)
    (assoc : ∀ {a b c x d}, J a b x → J x c d → ∃ y, J b c y ∧ J a y d) :
    ∃ R : ResourceAlgebra (Option M),
      (∀ a b c, R.mul (some a) (some b) = some c ↔ J a b c) ∧
      (∀ a, R.mul none a = none) ∧ (∀ a, R.Valid a ↔ a.isSome) ∧
      R.IsUnit (some e) ∧ (∀ a, R.pcore a = ↑(some e)) := by
  classical
  let op (a b : M) : Option M := if h : ∃ c, J a b c then some h.choose else none
  have spec (a b c) : op a b = some c ↔ J a b c := by
    unfold op
    split
    next h =>
      rw [Option.some.injEq]
      exact ⟨fun he => he ▸ h.choose_spec, uniq h.choose_spec⟩
    next h => exact iff_of_false (by simp) (fun hc => h ⟨c, hc⟩)
  have swap (a b) : op a b = op b a := by
    apply Option.ext
    intro c
    rw [spec, spec]
    exact ⟨comm, comm⟩
  have regroup (a b c) : (op a b).bind (fun x => op x c) = (op b c).bind (op a) := by
    apply Option.ext
    intro d
    simp only [Option.bind_eq_some_iff, spec]
    constructor
    · rintro ⟨x, hx, hd⟩
      exact assoc hx hd
    · rintro ⟨y, hy, hd⟩
      obtain ⟨x, hx, h⟩ := assoc (comm hy) (comm hd)
      exact ⟨x, comm hx, comm h⟩
  obtain ⟨R, mul, rest⟩ := ResourceAlgebra.exists_of_partialCommMonoid op e
    (fun a => (spec _ _ _).mpr (unit a)) swap regroup
  exact ⟨R, fun a b c => (mul a b) ▸ spec a b c, rest⟩

variable {O F : Type*}

private theorem mask_unique {a b m n : Mask O F} (h : a.Join b m) (k : a.Join b n) : m = n :=
  funext fun l => Subtype.ext ((h l).symm.trans (k l))

private theorem mask_assoc {a b c x m : Mask O F} (hx : a.Join b x) (hm : x.Join c m) :
    ∃ y, b.Join c y ∧ a.Join y m := by
  have h (l) : (a l).val + ((b l).val + (c l).val) = (m l).val := by
    rw [← add_assoc, hx l, hm l]
  have hbc : b.Compatible c := fun l =>
    (le_add_of_nonneg_left (a l).property.1).trans ((h l).le.trans (m l).property.2)
  obtain ⟨y, hy⟩ := (Mask.exists_join_iff b c).mpr hbc
  exact ⟨y, hy, fun l => by rw [← hy l, h l]⟩

/-- There is a resource algebra on optional masks in which two present masks multiply to a
present mask exactly for their pointwise sum. Absence absorbs and is the only invalid element,
the present zero mask is a unit, and every core is that unit embedded in `WithOne`. -/
public theorem Mask.exists_resourceAlgebra (O F : Type*) :
    ∃ R : ResourceAlgebra (Option (Mask O F)),
      (∀ a b c, R.mul (some a) (some b) = some c ↔ Join a b c) ∧
      (∀ a, R.mul none a = none) ∧ (∀ a, R.Valid a ↔ a.isSome) ∧
      R.IsUnit (some empty) ∧ (∀ a, R.pcore a = ↑(some (empty (O := O) (F := F)))) :=
  totalize Join empty (fun _ _ => zero_add _) Join.comm mask_unique mask_assoc

namespace FracHeap

/-- The empty fractional heap has no entries. -/
@[expose] public def empty : FracHeap O F := fun _ => none

/-- Two fractional heaps admit a sum exactly when their masks are compatible and their
stored values agree at each location with positive shares in both heaps. -/
public theorem exists_join_iff (a b : FracHeap O F) : (∃ c, a.Join b c) ↔
    a.mask.Compatible b.mask ∧
      ∀ l, 0 < (a.mask l).val → 0 < (b.mask l).val → a.total l = b.total l := by
  constructor
  · rintro ⟨c, hm, ha, hb⟩
    exact ⟨(Mask.exists_join_iff _ _).mp ⟨_, hm⟩,
      fun l h k => (ha l h).symm.trans (hb l k)⟩
  · rintro ⟨hm, h⟩
    obtain ⟨m, hs⟩ := (Mask.exists_join_iff _ _).mpr hm
    let H : Heap O F := fun l => if 0 < (a.mask l).val then a.total l else b.total l
    refine ⟨restrict H m, (join_restrict_iff _ _ _ _).mpr ⟨hs, ?_, ?_⟩⟩
    · exact ((restrict_eq_iff H a.total a.mask).mpr (fun l hl => by simp [H, hl])).trans
        a.restrict_total
    · refine ((restrict_eq_iff H b.total b.mask).mpr ?_).trans b.restrict_total
      intro l hl
      unfold H
      split
      · exact h l (by assumption) hl
      · rfl

private theorem unique_sum {a b c d : FracHeap O F} (h : a.Join b c) (k : a.Join b d) :
    c = d := by
  have he := mask_unique h.1 k.1
  have hag : Agree c.total d.total c.mask := by
    intro l hl
    by_cases ha : 0 < (a.mask l).val
    · exact (h.2.1 l ha).trans (k.2.1 l ha).symm
    · have hz := le_antisymm (le_of_not_gt ha) (a.mask l).property.1
      rw [← h.1 l, hz, zero_add] at hl
      exact (h.2.2 l hl).trans (k.2.2 l hl).symm
  have hcd := (restrict_eq_iff _ _ _).mpr hag
  rwa [restrict_total, he, restrict_total] at hcd

private theorem regroup {a b c x d : FracHeap O F} (hx : a.Join b x) (hd : x.Join c d) :
    ∃ y, b.Join c y ∧ a.Join y d := by
  obtain ⟨m, hm, hs⟩ := mask_assoc hx.1 hd.1
  have hdx := (restrict_eq_iff _ _ _).mpr hd.2.1 |>.trans x.restrict_total
  have hdc := (restrict_eq_iff _ _ _).mpr hd.2.2 |>.trans c.restrict_total
  obtain ⟨_, ha, hb⟩ := (join_restrict_iff a b d.total x.mask).mp (hdx.symm ▸ hx)
  refine ⟨restrict d.total m, ?_, ?_⟩
  · exact (join_restrict_iff _ _ _ _).mpr ⟨hm, hb, hdc⟩
  · simpa only [ha, restrict_total] using (restrict_join_iff d.total _ _ _).mpr hs

/-- There is a resource algebra on optional fractional heaps. Two present heaps multiply to
a present heap exactly for their `Join` (shares add and both values are preserved). The outer
`none` absorbs and is the only invalid element, `some empty` is a unit, and every core is
that unit embedded in `WithOne`. -/
public theorem exists_resourceAlgebra (O F : Type*) :
    ∃ R : ResourceAlgebra (Option (FracHeap O F)),
      (∀ a b c, R.mul (some a) (some b) = some c ↔ Join a b c) ∧
      (∀ a, R.mul none a = none) ∧ (∀ a, R.Valid a ↔ a.isSome) ∧
      R.IsUnit (some empty) ∧ (∀ a, R.pcore a = ↑(some (empty (O := O) (F := F)))) := by
  refine totalize Join empty ?_ (fun h => ⟨h.1.comm, h.2.2, h.2.1⟩) unique_sum regroup
  intro a
  exact ⟨fun _ => zero_add _, fun _ h => (lt_irrefl (0 : ℚ) h).elim, fun _ _ => rfl⟩

end FracHeap

end Cslib.ImplicitDynamicFrames
