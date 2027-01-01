/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Irreducible.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Logic.Equiv.Prod

/-!
# Extending multiplication to permutations

On the bottom level of `(M × M) × ℕ` we want to multiply the first coordinate by `a`.
The other levels let us fill the missing image, compatibly with the units on both sides of `a`.
-/

noncomputable section

namespace WordSeries.RigidMonoid

open Equiv

variable {M : Type*} [Monoid M]

private abbrev Space (M : Type*) := (M × M) × ℕ

private def act (u : Mˣ) : Perm (Space M) :=
  prodCongr (prodCongr u.mulLeft (Equiv.refl _)) (Equiv.refl _)

private lemma act_mul (u v : Mˣ) : act (u * v) = act u * act v := by
  ext ⟨⟨x, y⟩, n⟩ <;> simp [act, Units.mulLeft, mul_assoc]

private lemma act_one : act (1 : Mˣ) = 1 := by
  ext ⟨⟨x, y⟩, n⟩ <;> simp [act, Units.mulLeft]

-- Choose a coordinate in each orbit of a free action by units.
private lemma coordinate [IsRightCancelMul M] {H : Type*} [Group H] (f : H →* Mˣ)
    (hf : Function.Injective f) :
    ∃ t : M → H, ∀ g x, t (↑(f g) * x) = g * t x := by
  let s : Setoid M :=
    { r := fun x y => ∃ g, ↑(f g) * x = y
      iseqv := ⟨fun x => ⟨1, by simp⟩, by
        rintro x y ⟨g, rfl⟩
        exact ⟨g⁻¹, by simp⟩, by
        rintro x y z ⟨g, rfl⟩ ⟨h, rfl⟩
        exact ⟨h * g, by simp [mul_assoc]⟩⟩ }
  let q := Quotient.mk s
  have h (x : M) : ∃ g, ↑(f g) * (q x).out = x := Quotient.exact (Quotient.out_eq (q x))
  choose t ht using h
  refine ⟨t, fun g x => hf (Units.ext (mul_right_cancel (b := (q x).out) ?_))⟩
  have he : q (↑(f g) * x) = q x := (Quotient.sound (s := s) ⟨g, rfl⟩).symm
  have e := ht (↑(f g) * x)
  rw [he] at e
  rw [e, map_mul, Units.val_mul, mul_assoc, ht]

-- Two shears, with a swap between them, intertwine the actions on the spare levels.
private lemma intertwine [IsLeftCancelMul M] [IsRightCancelMul M] (a : M) :
    ∃ e : Perm (M × M), ∀ (u v : Mˣ), ↑u * a = a * ↑v → ∀ x y,
      e (↑v * x, y) = (↑u * (e (x, y)).1, (e (x, y)).2) := by
  let H : Subgroup (Mˣ × Mˣ) :=
    { carrier := {p | ↑p.1 * a = a * ↑p.2}
      one_mem' := by simp
      mul_mem' := by
        intro p q hp hq
        change ↑p.1 * a = a * ↑p.2 at hp
        change ↑q.1 * a = a * ↑q.2 at hq
        change ↑(p.1 * q.1) * a = a * ↑(p.2 * q.2)
        rw [Units.val_mul, Units.val_mul, mul_assoc, hq, ← mul_assoc, hp, mul_assoc]
      inv_mem' := by
        intro p hp
        change ↑p.1 * a = a * ↑p.2 at hp
        change ↑p.1⁻¹ * a = a * ↑p.2⁻¹
        apply mul_left_cancel (a := (p.1 : M))
        rw [Units.mul_inv_cancel_left, ← mul_assoc, hp, Units.mul_inv_cancel_right] }
  let l : H →* Mˣ := (MonoidHom.fst _ _).comp H.subtype
  let r : H →* Mˣ := (MonoidHom.snd _ _).comp H.subtype
  have e (p : H) : ↑(l p) * a = a * ↑(r p) := p.property
  obtain ⟨t, ht⟩ := coordinate r (by
    intro p q h
    exact Subtype.ext (Prod.ext (Units.ext (mul_right_cancel ((e p).trans
      (by rw [h]; exact (e q).symm)))) h))
  obtain ⟨s, hs⟩ := coordinate l (by
    intro p q h
    exact Subtype.ext (Prod.ext h (Units.ext (mul_left_cancel ((e p).symm.trans
      (by rw [h]; exact e q))))))
  refine ⟨(prodCongrRight fun x => (l (t x)).mulLeft).trans <|
    (prodComm M M).trans (prodCongrRight fun y => (r (s y))⁻¹.mulLeft), ?_⟩
  intro u v huv x y
  let p : H := ⟨(u, v), huv⟩
  change (↑(l (t (↑(r p) * x))) * y,
    ↑(r (s (↑(l (t (↑(r p) * x))) * y)))⁻¹ * (↑(r p) * x)) =
    (↑(l p) * (↑(l (t x)) * y), ↑(r (s (↑(l (t x)) * y)))⁻¹ * x)
  rw [ht, map_mul, Units.val_mul, mul_assoc, hs, map_mul, mul_inv_rev, Units.val_mul,
    mul_assoc, Units.inv_mul_cancel_left]

private def shift (a : M) : Space M → Space M
  | ((x, y), 0) => ((a * x, y), 0)
  | ((x, y), n + 1) => by
    classical
    exact ((x, y), if x ∈ Set.range (a * ·) then n + 1 else n)

private lemma bijective_shift [IsLeftCancelMul M] (a : M) : Function.Bijective (shift a) := by
  classical
  constructor
  · rintro ⟨⟨x, y⟩, _ | n⟩ ⟨⟨z, w⟩, _ | m⟩ h <;> simp only [shift, Prod.mk.injEq] at *
    · exact ⟨⟨mul_left_cancel h.1.1, h.1.2⟩, trivial⟩
    · obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      simp at h
    · obtain ⟨⟨hx, rfl⟩, h⟩ := h
      subst x
      simp at h
    · obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      split at h <;> simp_all
  · rintro ⟨⟨x, y⟩, n⟩
    by_cases h : x ∈ Set.range (a * ·)
    · cases n with
      | zero => obtain ⟨z, rfl⟩ := h; exact ⟨((z, y), 0), rfl⟩
      | succ n => exact ⟨((x, y), n + 1), by simp [shift, h]⟩
    · exact ⟨((x, y), n + 1), by simp [shift, h]⟩

private lemma extend [IsLeftCancelMul M] [IsRightCancelMul M] (a : M) :
    ∃ f : Perm (Space M), (∀ x, f ((x, 1), 0) = ((a * x, 1), 0)) ∧
      ∀ (u v : Mˣ), ↑u * a = a * ↑v → act u * f = f * act v := by
  classical
  obtain ⟨e, he⟩ := intertwine a
  let spare : Perm (Space M) := (prodComm _ _).trans <|
    (prodCongrRight (fun n => if n = 0 then Equiv.refl _ else e)).trans (prodComm _ _)
  refine ⟨spare.trans (Equiv.ofBijective _ (bijective_shift a)), fun x => rfl, ?_⟩
  intro u v huv
  have h (z : M) : ↑u * z ∈ Set.range (a * ·) ↔ z ∈ Set.range (a * ·) := by
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨↑v⁻¹ * m, mul_left_cancel (a := (u : M)) ?_⟩
      rw [← mul_assoc, huv, mul_assoc, Units.mul_inv_cancel_left]
      exact hm
    · rintro ⟨m, rfl⟩
      exact ⟨↑v * m, by simp only; rw [← mul_assoc, ← huv, mul_assoc]⟩
  apply Perm.ext
  rintro ⟨⟨x, y⟩, _ | n⟩
  · change ((↑u * (a * x), y), 0) = ((a * (↑v * x), y), 0)
    rw [← mul_assoc, huv, mul_assoc]
  · change ((↑u * (e (x, y)).1, (e (x, y)).2),
      if (e (x, y)).1 ∈ Set.range (a * ·) then n + 1 else n) =
      shift a (e (↑v * x, y), n + 1)
    rw [he u v huv, shift, h]

private lemma extensions [IsLeftCancelMul M] [IsRightCancelMul M] :
    ∃ f : M → Perm (Space M), (∀ a x, f a ((x, 1), 0) = ((a * x, 1), 0)) ∧
      ∀ (a : M) (u v : Mˣ), f (↑u * a * ↑v) = act u * f a * act v := by
  let s : Setoid M :=
    { r := fun x y => ∃ u v : Mˣ, ↑u * x * ↑v = y
      iseqv := ⟨fun x => ⟨1, 1, by simp⟩, by
        rintro x y ⟨u, v, rfl⟩
        exact ⟨u⁻¹, v⁻¹, by simp [← mul_assoc]⟩, by
        rintro x y z ⟨u, v, rfl⟩ ⟨w, t, rfl⟩
        exact ⟨w * u, v * t, by simp [mul_assoc]⟩⟩ }
  let q := Quotient.mk s
  choose l r h using show ∀ x, ∃ u v : Mˣ, ↑u * (q x).out * ↑v = x from
    fun x => Quotient.exact (Quotient.out_eq (q x))
  choose f hf he using (extend (M := M))
  refine ⟨fun a => act (l a) * f (q a).out * act (r a), fun a x => ?_, fun a u v => ?_⟩
  · change act (l a) (f (q a).out ((↑(r a) * x, 1), 0)) = _
    rw [hf]
    change ((↑(l a) * ((q a).out * (↑(r a) * x)), 1), 0) = _
    rw [← mul_assoc, ← mul_assoc, h]
  · let b := ↑u * a * ↑v
    have hb : q b = q a := (Quotient.sound (s := s) ⟨u, v, rfl⟩).symm
    have eq : ↑(l b) * (q a).out * ↑(r b) = ↑(u * l a) * (q a).out * ↑(r a * v) := by
      rw [← hb, h, hb, Units.val_mul, Units.val_mul]
      change ↑u * a * ↑v = _
      conv => lhs; rw [← h a]
      simp only [mul_assoc]
    have move := he (q a).out ((u * l a)⁻¹ * l b) (r a * v * (r b)⁻¹) (by
      apply mul_left_cancel (a := (↑(u * l a) : M))
      apply mul_right_cancel (b := (↑(r b) : M))
      rw [Units.val_mul (u * l a)⁻¹, mul_assoc (↑(u * l a)⁻¹ : M),
        Units.mul_inv_cancel_left, Units.val_mul (r a * v), ← mul_assoc (q a).out,
        ← mul_assoc (↑(u * l a) : M), mul_assoc _ (↑(r b)⁻¹ : M), Units.inv_mul,
        mul_one, eq, mul_assoc])
    change act (l b) * f (q b).out * act (r b) = _
    rw [hb]
    have aux := congrArg (fun z => act (u * l a) * z * act (r b)) move
    rw [← mul_assoc (act (u * l a)), ← act_mul, mul_inv_cancel_left,
      mul_assoc _ (f _ * _), mul_assoc (f _), ← act_mul, inv_mul_cancel_right] at aux
    simpa only [act_mul, mul_assoc] using aux

-- The value of a factorization into atoms, allowing a final unit.
private inductive Value (f : M → Perm (Space M)) : M → Perm (Space M) → Prop
  | unit (u : Mˣ) : Value f u (act u)
  | step {a b : M} {p : Perm (Space M)} (ha : Irreducible a) (h : Value f b p) :
      Value f (a * b) (f a * p)

variable {f : M → Perm (Space M)}
  (hf : ∀ (a : M) (u v : Mˣ), f (↑u * a * ↑v) = act u * f a * act v)

include hf in
private lemma left_unit (u : Mˣ) {a : M} {p : Perm (Space M)} (h : Value f a p) :
    Value f (↑u * a) (act u * p) := by
  cases h with
  | unit v => rw [← act_mul]; exact .unit (u * v)
  | @step x y p hx hy =>
    have e := hf x u 1
    simp only [Units.val_one, act_one, mul_one] at e
    rw [← mul_assoc, ← mul_assoc, ← e]
    exact .step ((irreducible_units_mul _).2 hx) hy

include hf in
private lemma combine {a b : M} {p q : Perm (Space M)} (h : Value f a p) (k : Value f b q) :
    Value f (a * b) (p * q) := by
  induction h with
  | unit u => exact left_unit hf u k
  | step hx _ ih => rw [mul_assoc, mul_assoc]; exact .step hx ih

variable (ord : M → ℕ) (hm : ∀ a b, ord (a * b) = ord a + ord b)
  (hu : ∀ a, ord a = 0 ↔ IsUnit a)
  (hd : ∀ a b c d, a * b = c * d → ord a ≤ ord c → ∃ e, a * e = c)

include hf hm hu in
private lemma value_exists (a : M) : ∃ p, Value f a p := by
  induction a using WellFounded.induction (measure ord).wf with
  | h a ih =>
    by_cases ha : IsUnit a
    · obtain ⟨u, rfl⟩ := ha
      exact ⟨_, .unit u⟩
    rcases irreducible_or_factor ha with h | ⟨x, y, hx, hy, rfl⟩
    · simpa only [Units.val_one, mul_one] using
        (show ∃ p, Value f (a * ↑(1 : Mˣ)) p from ⟨_, .step h (.unit 1)⟩)
    have h₁ := mt (hu x).mp hx
    have h₂ := mt (hu y).mp hy
    obtain ⟨p, hp⟩ := ih x (show ord x < ord (x * y) by rw [hm]; omega)
    obtain ⟨q, hq⟩ := ih y (show ord y < ord (x * y) by rw [hm]; omega)
    exact ⟨_, combine hf hp hq⟩

include hd in
private lemma compare_atoms {a b c d : M} (ha : Irreducible a) (hc : Irreducible c)
    (h : a * b = c * d) : ∃ u : Mˣ, a * ↑u = c := by
  rcases le_total (ord a) (ord c) with le | le
  · obtain ⟨e, he⟩ := hd _ _ _ _ h le
    obtain ⟨u, rfl⟩ := (hc.isUnit_or_isUnit he.symm).resolve_left ha.not_isUnit
    exact ⟨u, he⟩
  · obtain ⟨e, he⟩ := hd _ _ _ _ h.symm le
    obtain ⟨u, rfl⟩ := (ha.isUnit_or_isUnit he.symm).resolve_left hc.not_isUnit
    exact ⟨u⁻¹, by rw [← he, Units.mul_inv_cancel_right]⟩

include hf hm hu hd in
private lemma unique [IsLeftCancelMul M] {a : M} {p q : Perm (Space M)} (h : Value f a p)
    (k : Value f a q) : p = q := by
  have bad (u : Mˣ) {x y : M} (hx : Irreducible x) (e : ↑u = x * y) : False := by
    have z := (hu _).mpr u.isUnit
    rw [e, hm] at z
    exact hx.not_isUnit ((hu _).mp (by omega))
  suffices ∀ {b q}, Value f b q → a = b → p = q from this k rfl
  clear k
  induction h with
  | unit u =>
    rintro b q h e
    cases h with
    | unit v => rw [Units.ext e]
    | step hx => exact (bad u hx e).elim
  | @step x y p hx _ ih =>
    rintro b q h e
    cases h with
    | unit v => exact (bad v hx e.symm).elim
    | @step z w q hz hw =>
      obtain ⟨u, rfl⟩ := compare_atoms ord hd hx hz e
      rw [mul_assoc] at e
      have eq := ih (left_unit hf u hw) (mul_left_cancel e)
      have ez := hf x 1 u
      simp only [act_one, Units.val_one, one_mul] at ez
      rw [ez, mul_assoc, eq]

/-- A cancellative monoid with additive natural order, zero exactly on the units, embeds in a
permutation group if left factors of a common product are comparable in order of divisibility. -/
public theorem embeds [IsLeftCancelMul M] [IsRightCancelMul M]
    (ord : M → ℕ) (hm : ∀ a b, ord (a * b) = ord a + ord b)
    (hu : ∀ a, ord a = 0 ↔ IsUnit a)
    (hd : ∀ a b c d, a * b = c * d → ord a ≤ ord c → ∃ e, a * e = c) :
    ∃ g : M →* Perm ((M × M) × ℕ), Function.Injective g := by
  obtain ⟨f, hbot, hf⟩ := extensions (M := M)
  choose g hg using value_exists hf ord hm hu
  have h1 : g 1 = 1 := (unique hf ord hm hu hd (hg 1) (.unit 1)).trans act_one
  have hmul (x y) : g (x * y) = g x * g y :=
    unique hf ord hm hu hd (hg _) (combine hf (hg _) (hg _))
  have bottom {a : M} {p} (h : Value f a p) : p ((1, 1), 0) = ((a, 1), 0) := by
    induction h with
    | unit u => change ((↑u * (1 : M), 1), 0) = _; rw [mul_one]
    | step _ _ ih => rw [Perm.mul_apply, ih, hbot]
  refine ⟨⟨⟨g, h1⟩, hmul⟩, fun x y e => ?_⟩
  change g x = g y at e
  have h := bottom (hg x)
  rw [e, bottom (hg y)] at h
  exact (Prod.mk.inj (Prod.mk.inj h).1).1.symm

end WordSeries.RigidMonoid
