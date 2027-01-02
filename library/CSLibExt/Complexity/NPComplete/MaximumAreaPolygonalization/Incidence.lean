/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Medial

/-!
# Alternating positions and clause incidences

The positions of each variable form one cycle. Every step to the next
position has an inner and an outer binary disk. There may also be a
clause incidence between the two outer incidences at a position. The
binary disks force the decisions to alternate around the variable.
The clause disks require at least one turning position each.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Incidence

open Equiv Equiv.Perm Switch

variable {X : Type} {live : X → Bool}

/-- Incidences around an original switch, in order of rotation.
The optional clause incidence is present exactly at the live positions. -/
inductive Arm (live : X → Bool)
  | innerOut (x : X)
  | outerOut (x : X)
  | clause (x : {x // live x})
  | outerIn (x : X)
  | innerIn (x : X)

open Arm

/-- Original switch of an incidence. -/
def position : Arm live → X
  | innerOut x | outerOut x | outerIn x | innerIn x => x
  | clause x => x.1

private def tag : Arm live → Fin 5
  | innerOut _ => 0
  | outerOut _ => 1
  | clause _ => 2
  | outerIn _ => 3
  | innerIn _ => 4

/-- If `X` is finite, the arms indexed by `X`, including clause arms at positions selected by
`live`, form a finite type. -/
instance instFiniteArm [Finite X] : Finite (Arm live) := by
  apply Finite.of_injective (fun a : Arm live => (position a, tag a))
  intro a b h
  cases a <;> cases b <;> simp [position, tag, Subtype.ext_iff] at * <;> aesop

/-- Step across the possible clause incidence going forward or backward. -/
def middle (live : X → Bool) (x : X) (forward : Bool) : Arm live :=
  if h : live x then clause ⟨x, h⟩ else if forward then outerIn x else outerOut x

/-- The switch rotation, with the optional incidence between the outer arms. -/
def rotate (live : X → Bool) : Perm (Arm live) where
  toFun
    | innerOut x => outerOut x
    | outerOut x => middle live x true
    | clause x => outerIn x.1
    | outerIn x => innerIn x
    | innerIn x => innerOut x
  invFun
    | innerOut x => innerIn x
    | outerOut x => innerOut x
    | clause x => outerOut x.1
    | outerIn x => middle live x false
    | innerIn x => outerIn x
  left_inv := by
    rintro (x | x | ⟨x, h⟩ | x | x) <;>
      by_cases hx : live x = true <;> simp_all [middle]
  right_inv := by
    rintro (x | x | ⟨x, h⟩ | x | x) <;>
      by_cases hx : live x = true <;> simp_all [middle]

variable (r : Perm X) (c : Perm {x // live x})

/-- The disk step across the pair of binary disks between successive
positions, or around the corresponding clause. -/
def cross (r : Perm X) (c : Perm {x // live x}) : Arm live → Arm live
  | innerOut x => innerIn (r x)
  | outerOut x => outerIn (r x)
  | clause x => clause (c x)
  | outerIn x => outerOut (r.symm x)
  | innerIn x => innerOut (r.symm x)

/-- Rotation at binary disks and clauses. -/
def disk : Perm (Arm live) where
  toFun := cross r c
  invFun := cross r c.symm
  left_inv := by intro e; cases e <;> simp [cross]
  right_inv := by intro e; cases e <;> simp [cross]

/-- The diagram of the incidence system. All private disks use the
rotation taking the leaf contact to the incoming contact. -/
def system : Diagram (Arm live) where
  s := rotate live
  t := disk r c
  binary
    | clause _ => False
    | _ => True
  rev _ := true

/-- A predicate preserved by both position steps and clause steps
is constant on positions. -/
def Connected : Prop :=
  ∀ p : X → Prop, (∀ x, p (r x) = p x) → (∀ x, p (c x) = p x) → ∀ x y, p x = p y

/-- Some assignment of turning decisions to positions alternates along
each variable and turns at least once around every clause. -/
def Satisfied : Prop :=
  ∃ u : X → Bool, (∀ x, u (r x) = !(u x)) ∧
    ∀ x, ∃ y, c.SameCycle x y ∧ u y = true

private theorem fixed (e : Arm live) : position (rotate live e) = position e := by
  cases e with
  | outerOut x => by_cases h : live x = true <;> simp [rotate, middle, h, position]
  | _ => rfl

private theorem cyclic (e : Arm live) :
    (rotate live).SameCycle e (innerOut (position e)) := by
  have h (x : X) : (rotate live).SameCycle (innerIn x) (innerOut x) :=
    sameCycle_apply_right.mpr (.refl _ _)
  have h' (x : X) : (rotate live).SameCycle (outerIn x) (innerOut x) :=
    sameCycle_apply_left.mp (h x)
  cases e with
  | innerOut x => exact .refl _ _
  | outerOut x => exact sameCycle_apply_left.mpr (SameCycle.refl (rotate live) (innerOut x))
  | innerIn x => exact h x
  | outerIn x => exact h' x
  | clause x => exact sameCycle_apply_left.mp (h' x.1)

private theorem at_switch {α : Type} {u : Arm live → α}
    (h : ∀ e, u (rotate live e) = u e) (e : Arm live) :
    u e = u (innerOut (position e)) :=
  (sameCycle_setoid_le_iff (s := Setoid.ker u)).mpr (fun x => (h x).symm) (cyclic e)

private theorem lens (x : X) :
    (system r c).face (innerOut x) = outerIn (r x) ∧
      (system r c).face (outerIn (r x)) = innerOut x := by
  refine ⟨rfl, ?_⟩
  change innerOut (r.symm (r x)) = _
  rw [symm_apply_apply]

variable {r c}

/-- The doubled links provide the two-step faces and each position has
at most one clause arm. With the stated connectivity this gives a
regular switch diagram. -/
theorem regular (hc : Connected r c) : (system r c).Regular where
  period e he := by
    cases e <;> simp_all [system, disk, cross]
  lens e he := by
    have out (x : X) (e : Arm live) (hx : position e = x)
        (hy : position (disk r c e) = r x) :
        ∃ u v w, (system r c).face u = v ∧ (system r c).face v = u ∧
          w ≠ u ∧ w ≠ v ∧ (rotate live).SameCycle e u ∧
          (rotate live).SameCycle (disk r c e) v := by
      refine ⟨_, _, outerOut x, (lens r c x).1, (lens r c x).2, by simp, by simp,
        hx ▸ cyclic e, ?_⟩
      exact (cyclic _).trans (by rw [hy]; exact (cyclic (outerIn (r x))).symm)
    have inn (x : X) (e : Arm live) (hx : position e = x)
        (hy : position (disk r c e) = r.symm x) :
        ∃ u v w, (system r c).face u = v ∧ (system r c).face v = u ∧
          w ≠ u ∧ w ≠ v ∧ (rotate live).SameCycle e u ∧
          (rotate live).SameCycle (disk r c e) v := by
      refine ⟨_, _, outerOut x, (lens r c (r.symm x)).2, (lens r c (r.symm x)).1,
        by simp, by simp, ?_, hy ▸ cyclic _⟩
      rw [apply_symm_apply, ← hx]
      exact (cyclic _).trans (cyclic (live := live) (outerIn (position e))).symm
    cases e with
    | clause => contradiction
    | innerOut x | outerOut x => exact out x _ rfl rfl
    | innerIn x | outerIn x => exact inn x _ rfl rfl
  unique e f he hf h := by
    have hpos : position e = position f :=
      (sameCycle_setoid_le_iff (s := Setoid.ker (@position X live))).mpr
        (fun x => (fixed x).symm) h
    cases e <;> cases f <;> simp_all [system, position, Subtype.ext_iff]
  connected p hs ht e f := by
    have eq := at_switch hs
    rw [eq e, eq f]
    apply hc (fun x => p (innerOut x))
    · intro x
      exact (eq (innerIn (r x))).symm.trans (ht (innerOut x))
    · intro x
      exact ((eq (clause (c x))).symm.trans (ht (clause x))).trans (eq _)

private theorem clause_cycle {x : {x // live x}} {e : Arm live} :
    (disk r c).SameCycle (clause x) e ↔
      ∃ y, c.SameCycle x y ∧ e = clause y := by
  constructor
  · let p : Arm live → Prop := fun a => ∃ y, c.SameCycle x y ∧ a = clause y
    have step (a : Arm live) : p a = p (disk r c a) := by
      cases a <;> simp [p, disk, cross, -Subtype.exists]
    intro h
    have he : p (clause x) = p e := (sameCycle_setoid_le_iff (s := Setoid.ker p)).mpr step h
    exact he.mp ⟨_, .refl _ _, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    let s := Setoid.comap clause (SameCycle.setoid (disk r c))
    have hs : SameCycle.setoid c ≤ s :=
      sameCycle_setoid_le_iff.mpr fun z =>
        sameCycle_apply_right.mpr (SameCycle.refl (disk r c) (clause z))
    exact hs hy

private theorem alternating {u : Arm live → Bool} (hu : (system r c).Uniform u)
    (hv : (system r c).Valid u) (x : X) :
    u (innerOut (r x)) = !(u (innerOut x)) := by
  let a : Arm live := innerOut x
  let b : Arm live := innerIn (r x)
  have hb : disk r c b = a := by simp [b, a, disk, cross]
  change u (innerOut (position b)) = !(u a)
  rw [← at_switch hu b]
  cases h : u a
  · obtain ⟨e, he, ht⟩ := hv.1 a
    let p := fun f => f = a ∨ f = b
    have hstep (f : Arm live) : p f = p (disk r c f) := by
      have ha : disk r c a = b := rfl
      apply propext
      unfold p
      constructor
      · rintro (rfl | rfl)
        · exact .inr ha
        · exact .inl hb
      · rintro (h' | h')
        · exact .inr ((disk r c).injective (h'.trans hb.symm))
        · exact .inl ((disk r c).injective (h'.trans ha.symm))
    have heq : p a = p e :=
      (sameCycle_setoid_le_iff (s := Setoid.ker p)).mpr hstep he
    rcases heq.mp (.inl rfl) with eq | eq
    · rw [eq, h] at ht
      contradiction
    · rw [eq] at ht
      exact ht
  · exact hv.2 a trivial h

/-- The valid uniform decisions are exactly the alternating choices of
positions meeting every clause, in the sense of existence. -/
theorem valid_iff (r : Perm X) (c : Perm {x // live x}) :
    (∃ u, (system r c).Uniform u ∧ (system r c).Valid u) ↔ Satisfied r c := by
  constructor
  · rintro ⟨u, hu, hv⟩
    refine ⟨fun x => u (innerOut x), alternating hu hv, ?_⟩
    intro x
    obtain ⟨e, he, ht⟩ := hv.1 (clause x)
    obtain ⟨y, hy, rfl⟩ := clause_cycle.mp he
    exact ⟨y, hy, (at_switch hu (clause y)).symm.trans ht⟩
  · rintro ⟨u, h, hs⟩
    let f := fun e : Arm live => u (position e)
    have flip (e : Arm live) (he : (system r c).binary e) :
        f ((system r c).t e) = !(f e) := by
      have inv (x : X) : u (r.symm x) = !(u x) := by
        simpa using (congrArg Bool.not (h (r.symm x))).symm
      cases e <;> simp_all [system, f, position, disk, cross]
    refine ⟨f, fun e => congrArg u (fixed e), ?_, fun e he h' => by rw [flip _ he, h']; rfl⟩
    intro e
    by_cases he : (system r c).binary e
    · cases h' : f e
      · exact ⟨_, sameCycle_apply_right.mpr (.refl _ _), by rw [flip e he, h']; rfl⟩
      · exact ⟨_, .refl _ _, h'⟩
    cases e with
    | clause x =>
      obtain ⟨y, hy, ht⟩ := hs x
      exact ⟨clause y, clause_cycle.mpr ⟨_, hy, rfl⟩, ht⟩
    | _ => exact absurd trivial he

/-- For a finite connected system, a spanning path after opening the
specified wire exists exactly when the positions admit an alternating
choice meeting every clause. -/
theorem spans_iff {V : Type} [Finite V] [Finite X]
    (w : Medial.Wiring V (system r c).disk) (hc : Connected r c) :
    Spans (w.Adj (Medial.advance (system r c))) (w.next w.cut) ↔ Satisfied r c :=
  (Medial.spans_iff _ w (regular hc)).trans (valid_iff _ _)

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Incidence
