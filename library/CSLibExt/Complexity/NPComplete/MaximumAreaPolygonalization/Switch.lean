/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

/-!
# Switches and optional joins

Each incidence has one contact at an original disk and three at a
private disk. Turning an original switch advances through all its
contacts. Each additional switch can exchange two contacts at successive
corners. In a finite regular diagram with uniform choices, a single
cycle requires a turn at each disk. The two-step face in `Regular.lens`
omits an incidence, so two turns at a binary disk would trap a
proper subset of the contacts.

For the converse, minimize the number of cycles over the optional
choices. The transposition formula shows that both ends of each
optional join are then in the same cycle.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Switch

open Equiv Equiv.Perm

/-- A principal contact and three contacts at its private disk. The optional
switch after `e` joins the outgoing contact of `e` to the incoming contact
of its face successor. -/
inductive Kind
  | main | leaf | outgoing | incoming
  deriving DecidableEq

open Kind

/-- Enumerate the four kinds of contacts: `main`, `leaf`, `outgoing`, and `incoming`. -/
instance instFintypeKind : Fintype Kind :=
  ⟨{main, leaf, outgoing, incoming}, by intro k; cases k <;> simp⟩

variable {E : Type}

/-- A contact is indexed by its kind and its original incidence. -/
abbrev Contact (E : Type) := Kind × E

/-- Original switch and disk rotations, designated binary disks, and
orientation choices for the three contacts at each private disk. -/
structure Diagram (E : Type) where
  s : Perm E
  t : Perm E
  binary : E → Prop
  rev : E → Bool

namespace Diagram

variable (g : Diagram E)

/-- One step around a face, first around a switch and then around a disk. -/
def face := g.t * g.s

/-- Each designated disk has successor of period dividing two. Its
incident switches border a two-step face omitting some incidence. Each
switch has at most one nonbinary incidence. A predicate invariant under
both rotations is constant. -/
structure Regular : Prop where
  period : ∀ e, g.binary e → g.t (g.t e) = e
  lens : ∀ e, g.binary e → ∃ u v w, g.face u = v ∧ g.face v = u ∧
    w ≠ u ∧ w ≠ v ∧ g.s.SameCycle e u ∧ g.s.SameCycle (g.t e) v
  unique : ∀ e f, ¬g.binary e → ¬g.binary f → g.s.SameCycle e f → e = f
  connected : ∀ c : E → Prop, (∀ e, c (g.s e) = c e) → (∀ e, c (g.t e) = c e) →
    ∀ e f, c e = c f

/-- Turning decisions agree around every original switch. -/
def Uniform (u : E → Bool) := ∀ e, u (g.s e) = u e

/-- Every disk has a turning incidence, and the two incidences of any
designated binary disk cannot both turn. -/
def Valid (u : E → Bool) : Prop :=
  (∀ e, ∃ f, g.t.SameCycle e f ∧ u f = true) ∧
  ∀ e, g.binary e → u e = true → u (g.t e) = false

/-- One disk step, using the inverse rotation when `back` is true. -/
def rotateDisk (back : Bool) : Contact E → Contact E
  | (main, e) => (main, if back then g.t.symm e else g.t e)
  | (leaf, e) => (if g.rev e = back then outgoing else incoming, e)
  | (outgoing, e) => (if g.rev e = back then incoming else leaf, e)
  | (incoming, e) => (if g.rev e = back then leaf else outgoing, e)

/-- Rotation at the original disks and at the private three-contact disks. -/
def disk : Perm (Contact E) where
  toFun := g.rotateDisk false
  invFun := g.rotateDisk true
  left_inv := by
    rintro ⟨k, e⟩
    cases k <;> cases he : g.rev e <;> simp [rotateDisk, he]
  right_inv := by
    rintro ⟨k, e⟩
    cases k <;> cases he : g.rev e <;> simp [rotateDisk, he]

/-- The contact reached after a single switch step. -/
def route (u o : E → Bool) : Contact E → Contact E
  | (main, e) => if u e then (leaf, e) else (main, e)
  | (leaf, e) => if u e then (main, g.s e) else (leaf, e)
  | (outgoing, e) => if o e then (incoming, g.face e) else (outgoing, e)
  | (incoming, e) =>
      if o (g.face.symm e) then (outgoing, g.face.symm e) else (incoming, e)

/-- A backward switch step, using the decision at the current contact. -/
def back (u o : E → Bool) : Contact E → Contact E
  | (main, e) => if u e then (leaf, g.s.symm e) else (main, e)
  | (leaf, e) => if u e then (main, e) else (leaf, e)
  | (outgoing, e) => g.route u o (outgoing, e)
  | (incoming, e) => g.route u o (incoming, e)

variable {g} {u : E → Bool}

/-- Rotation at the original switches with uniform decisions `u`, together
with the optional exchanges selected by `o`. -/
def switches (hu : g.Uniform u) (o : E → Bool) : Perm (Contact E) where
  toFun := g.route u o
  invFun := g.back u o
  left_inv := by
    rintro ⟨k, e⟩
    cases k
    · cases he : u e <;> simp [route, back, he]
    · cases he : u e <;> simp [route, back, hu e, he]
    · cases he : o e <;> simp [route, back, he]
    · cases he : o (g.face.symm e) <;> simp [route, back, he]
  right_inv := by
    have hs (e : E) : u (g.s.symm e) = u e := by simpa using (hu (g.s.symm e)).symm
    rintro ⟨k, e⟩
    cases k
    · cases he : u e <;> simp [route, back, hs e, he]
    · cases he : u e <;> simp [route, back, he]
    · cases he : o e <;> simp [route, back, he]
    · cases he : o (g.face.symm e) <;> simp [route, back, he]

/-- Traverse a switch followed by a disk. -/
def walk (hu : g.Uniform u) (o : E → Bool) := g.disk * switches hu o

/-- All contacts are in the same cycle. -/
def Single (p : Perm (Contact E)) : Prop := ∀ x y, p.SameCycle x y

/-- Apply `MetaMathlibExt.sameCycle_setoid_le_iff` to the kernel
of a labeling preserved by one step of the permutation. -/
private theorem constant_on {α β : Type} {p : Perm α} {c : α → β}
    (hc : ∀ e, c (p e) = c e) {x y : α} (h : p.SameCycle x y) : c x = c y :=
  (MetaMathlibExt.sameCycle_setoid_le_iff (τ := p) (s := Setoid.ker c)).mpr
    (fun e => (hc e).symm) h
private theorem closed_on {α : Type} [Finite α] {p : Perm α} {c : α → Prop}
    (hc : ∀ x, c x → c (p x)) {x y : α} (h : p.SameCycle x y) (hx : c x) : c y := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [pow_succ', mul_apply]
    exact hc _ ih

variable [Finite E] {hu : g.Uniform u} {o : E → Bool}

private theorem served (h : Single (walk hu o)) (e : E) :
    ∃ f, g.t.SameCycle e f ∧ u f = true := by
  by_contra! he
  let c (x : Contact E) := x.1 = main ∧ g.t.SameCycle e x.2
  have hc : ∀ x, c x → c (walk hu o x) := by
    rintro ⟨k, f⟩ ⟨hk, hf⟩
    change k = main at hk
    subst k
    change g.t.SameCycle e f at hf
    simpa [c, walk, disk, rotateDisk, switches, route, he f hf] using hf
  exact absurd (closed_on hc (h (main, e) (leaf, e)) ⟨rfl, SameCycle.refl _ _⟩).1
    (by decide : leaf ≠ main)

/-- In a finite regular diagram with uniform choices, a single cycle
serves every disk and rules out double turns at binary disks. -/
theorem sound (hr : g.Regular) (h : Single (walk hu o)) : g.Valid u := by
  refine ⟨served h, ?_⟩
  intro e he h1
  apply Bool.eq_false_iff.mpr
  intro h2
  obtain ⟨a, b, w, ha, hb, hwa, hwb, ea, eb⟩ := hr.lens e he
  let inside (x : E) := x = a ∨ x = b
  have ht : ∀ x, inside x → u x = true := by
    rintro x (rfl | rfl)
    · exact (constant_on hu ea).symm.trans h1
    · exact (constant_on hu eb).symm.trans h2
  have hf : ∀ x, inside x → inside (g.face x) := by
    rintro x (rfl | rfl)
    · exact .inr ha
    · exact .inl hb
  have hi : ∀ x, inside x → inside (g.face.symm x) := by
    rintro x (rfl | rfl)
    · exact .inr (g.face.symm_apply_eq.mpr hb.symm)
    · exact .inl (g.face.symm_apply_eq.mpr ha.symm)
  have hc : ∀ x : Contact E, inside x.2 → inside (walk hu o x).2 := by
    rintro ⟨k, x⟩ hx
    change inside x at hx
    change inside (g.rotateDisk false (g.route u o (k, x))).2
    cases k
    · simpa [route, rotateDisk, ht x hx] using hx
    · simpa [route, rotateDisk, ht x hx, face] using hf x hx
    · cases ho : o x <;> simp [route, rotateDisk, ho, hx, hf x hx]
    · cases ho : o (g.face.symm x) <;> simp [route, rotateDisk, ho, hx, hi x hx]
  exact (closed_on (c := fun x : Contact E => inside x.2) hc
    (h (leaf, a) (leaf, w)) (.inl rfl)).elim hwa hwb

omit [Finite E] in
private theorem toggle [DecidableEq E] (hu : g.Uniform u) (o : E → Bool) (e : E) :
    walk hu (fun x => if x = e then !(o x) else o x) =
      walk hu o * swap (outgoing, e) (incoming, g.face e) := by
  rw [walk, walk, mul_assoc]
  congr 1
  apply Perm.ext
  rintro ⟨k, x⟩
  cases k
  · rw [mul_apply, swap_apply_of_ne_of_ne (by simp) (by simp)]
    rfl
  · rw [mul_apply, swap_apply_of_ne_of_ne (by simp) (by simp)]
    rfl
  · by_cases h : x = e
    · subst x
      rw [mul_apply, swap_apply_left]
      cases hd : o e <;> simp [switches, route, hd]
    · rw [mul_apply, swap_apply_of_ne_of_ne (by simp [h]) (by simp)]
      simp [switches, route, h]
  · by_cases h : x = g.face e
    · subst x
      rw [mul_apply, swap_apply_right]
      cases hd : o e <;> simp [switches, route, hd]
    · rw [mul_apply, swap_apply_of_ne_of_ne (by simp) (by simp [h])]
      simp [switches, route, symm_apply_eq, h]

private theorem minimize (hu : g.Uniform u) :
    ∃ o, ∀ e, (walk hu o).SameCycle (outgoing, e) (incoming, g.face e) := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨o, _, ho⟩ := Finset.univ.exists_min_image
    (fun d => cycleQuotientCount (walk hu d)) Finset.univ_nonempty
  refine ⟨o, ?_⟩
  intro e
  by_contra h
  have smaller := ho (fun x => if x = e then !(o x) else o x) (Finset.mem_univ _)
  rw [toggle, ← cycleQuotientCount_inv (_ * _), mul_inv_rev, swap_inv] at smaller
  have hdrop := cycleQuotientCount_swap_mul_of_not_sameCycle (mt sameCycle_inv.mp h)
  rw [cycleQuotientCount_inv] at hdrop
  omega

-- Closing the one possibly missing step by following the rest of the switch.
private theorem along (hr : g.Regular) (c : E → Prop) (e : E)
    (step : ∀ x, g.s.SameCycle e x → g.binary (g.s x) → c (g.s x) = c x) :
    c (g.s e) = c e := by
  by_cases h : g.binary (g.s e)
  · exact step e (.refl _ _) h
  let p (x : E) := g.s.SameCycle e x ∧ c (g.s e) = c x
  have hp : ∀ x, p x → p (g.s x) := by
    rintro x ⟨hx, hc⟩
    refine ⟨sameCycle_apply_right.mpr hx, ?_⟩
    by_cases h' : g.binary (g.s x)
    · exact hc.trans (step x hx h').symm
    · exact congrArg c (hr.unique _ _ h h' (by simpa using hx))
  have hse : g.s.SameCycle e (g.s e) := by simp [SameCycle.refl]
  exact (closed_on hp hse.symm ⟨hse, rfl⟩).2

private theorem labels (hr : g.Regular) (hu : g.Uniform u) (hv : g.Valid u)
    (m l : E → Prop) (hf : ∀ e, l (g.face e) = l e)
    (pass : ∀ e, u e = false → m (g.t e) = m e)
    (turn : ∀ e, u e = true → m e = l e ∧ m (g.face e) = l e) :
    (∀ e f, l e = l f) ∧ ∀ e, m e = l e := by
  have hturn (e : E) (he : u e = true) : l (g.s e) = l e := by
    apply along hr
    intro x hx hb
    have h1 := (constant_on hu hx).symm.trans he
    have h2 := (hu x).trans h1
    have eq := pass _ (hv.2 _ hb h2)
    rw [hr.period _ hb] at eq
    exact (turn _ h2).1.symm.trans (eq.trans (turn x h1).2)
  have ht (e : E) (he : u e = true) : l (g.t e) = l e := by
    have he' : u (g.s.symm e) = true := by simpa [he] using (hu (g.s.symm e)).symm
    simpa [face] using (hf (g.s.symm e)).trans (hturn _ he').symm
  have hbin (e : E) (he : g.binary e) : l (g.t e) = l e := by
    obtain ⟨f, h, h'⟩ := hv.1 e
    have step : ∀ x, x = e ∨ x = g.t e → g.t x = e ∨ g.t x = g.t e := by
      rintro x (rfl | hx)
      · exact .inr rfl
      · exact .inl (hx ▸ hr.period _ he)
    rcases closed_on (c := fun x => x = e ∨ x = g.t e) step h (.inl rfl) with rfl | hfe
    · exact ht _ h'
    · subst f
      simpa [hr.period e he] using (ht _ h').symm
  have hs (e : E) : l (g.s e) = l e := by
    apply along hr
    exact fun x _ hb => (hbin _ hb).symm.trans (hf x)
  have hl := hr.connected l hs (fun e => by
    simpa [face] using (hf (g.s.symm e)).trans (hs (g.s.symm e)).symm)
  have hm (e : E) : m (g.t e) = m e := by
    cases h : u e
    · exact pass _ h
    · have he' : u (g.s.symm e) = true := by simpa [h] using (hu (g.s.symm e)).symm
      simpa [face] using ((turn _ he').2.trans (hl _ e)).trans (turn _ h).1.symm
  refine ⟨hl, ?_⟩
  intro e
  obtain ⟨f, hf', h⟩ := hv.1 e
  exact ((constant_on hm hf').trans (turn _ h).1).trans (hl _ _)

private theorem agree (hr : g.Regular) (hu : g.Uniform u) (hv : g.Valid u)
    (c : Contact E → Prop) (hw : ∀ x, c (walk hu o x) = c x)
    (ho : ∀ e, c (outgoing, e) = c (incoming, g.face e)) :
    ∀ x y, c x = c y := by
  have hrule (x : Contact E) : c (g.rotateDisk false (g.route u o x)) = c x := hw x
  have hex (e : E) :
      c (g.rotateDisk false (outgoing, e)) = c (outgoing, e) ∧
      c (g.rotateDisk false (incoming, g.face e)) = c (incoming, g.face e) := by
    have h₁ := hrule (outgoing, e)
    have h₂ := hrule (incoming, g.face e)
    cases h : o e <;> simp only [route, symm_apply_apply, h, Bool.false_eq_true,
      ↓reduceIte] at h₁ h₂
    · exact ⟨h₁, h₂⟩
    · exact ⟨h₂.trans (ho e).symm, h₁.trans (ho e)⟩
  have heq (e : E) : c (outgoing, e) = c (leaf, e) ∧ c (incoming, e) = c (leaf, e) := by
    have h₁ := (hex e).1
    have h₂ := (hex (g.face.symm e)).2
    cases h : g.rev e <;> simp [rotateDisk, h] at h₁ h₂ <;> grind
  have hf (e : E) : c (leaf, g.face e) = c (leaf, e) :=
    ((heq _).2.symm.trans (ho e).symm).trans (heq e).1
  have hpass (e : E) (h : u e = false) : c (main, g.t e) = c (main, e) := by
    simpa [rotateDisk, route, h] using hrule (main, e)
  have hturn (e : E) (h : u e = true) :
      c (main, e) = c (leaf, e) ∧ c (main, g.face e) = c (leaf, e) := by
    constructor
    · have eq := (hrule (main, e)).symm
      cases hd : g.rev e <;> simpa [route, rotateDisk, hd, h, (heq e).1, (heq e).2] using eq
    · simpa [face, rotateDisk, route, h] using hrule (leaf, e)
  obtain ⟨hl, hm⟩ := labels hr hu hv (fun e => c (main, e)) (fun e => c (leaf, e))
    hf hpass hturn
  have reduce (x : Contact E) : c x = c (leaf, x.2) := by
    obtain ⟨k, e⟩ := x
    cases k
    · exact hm _
    · rfl
    · exact (heq _).1
    · exact (heq _).2
  exact fun x y => ((reduce x).trans (hl _ _)).trans (reduce y).symm

/-- For uniform choices in a finite regular diagram, the disk conditions
are equivalent to the existence of optional joins giving a single cycle. -/
theorem single_iff (hr : g.Regular) (hu : g.Uniform u) :
    (∃ o, Single (walk hu o)) ↔ g.Valid u := by
  refine ⟨fun ⟨_, h⟩ => sound hr h, ?_⟩
  intro hv
  obtain ⟨o, ho⟩ := minimize hu
  refine ⟨o, ?_⟩
  intro x y
  let c := (walk hu o).SameCycle x
  have hw : ∀ z, c (walk hu o z) = c z := fun z => propext sameCycle_apply_right
  have hj (e : E) : c (outgoing, e) = c (incoming, g.face e) :=
    propext ⟨fun h => h.trans (ho e), fun h => h.trans (ho e).symm⟩
  exact (agree hr hu hv c hw hj x y).mp (.refl _ _)

end Diagram

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Switch
