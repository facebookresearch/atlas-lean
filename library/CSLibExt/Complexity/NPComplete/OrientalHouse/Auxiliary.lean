/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Orbit

/-!
# Exact-one constraints on a switch network

An arm is an incidence of a signal with a constraint. Two permutations
record the clockwise orders at signals and at constraints. The five tracks
at a constraint run from `west` to `east`. A signal uses the inner three in
reverse order, followed by a private dummy. A pair of two-slot switches
can join the dummy to the outer tracks on either side of its gap.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Equiv Perm

/-- Connected incidence network. The constraint permutation has cycles
of length at most three. The signal permutation meets at most one
nonbinary constraint in each cycle. -/
structure Net (A : Type) where
  sig : Perm A
  gate : Perm A
  small (a) : gate a = a ∨ gate (gate a) = a ∨ gate (gate (gate a)) = a
  isolated (a b) : sig.SameCycle a b →
    ¬ (gate a ≠ a ∧ gate (gate a) = a) → ¬ (gate b ≠ b ∧ gate (gate b) = b) → a = b
  connected (p : A → Prop) : (∀ a, p a → p (sig a)) → (∀ a, p a → p (gate a)) →
    ∀ a, p a → ∀ b, p b

namespace Net

/-- Clockwise track order at a constraint, followed by the three
contacts of a private dummy circle. -/
inductive Track
  | west | left | center | right | east | dummy | before | after
  deriving DecidableEq

open Track

instance : Fintype Track := ⟨{west, left, center, right, east, dummy, before, after},
  by intro k; cases k <;> decide⟩

variable {A : Type} (N : Net A)

/-- Each constraint has exactly one selected arm. -/
def Exact (v : A → Bool) : Prop :=
  ∀ a, ∃! b, N.gate.SameCycle a b ∧ v b = true

/-- Selection is constant around each signal. -/
def Consistent (v : A → Bool) : Prop := ∀ a, v (N.sig a) = v a

/-- The successor with all switches off. Track `center` travels clockwise
around its constraint. For a unary constraint the sectors are separate. -/
def circles [DecidableEq A] : Perm (A × Track) where
  toFun
    | (a, center) => (N.gate a, center)
    | (a, right) => (a, east)
    | (a, east) => if N.gate a = a then (a, right) else (N.gate a, west)
    | (a, west) => (a, left)
    | (a, left) => if N.gate a = a then (a, west) else (N.gate.symm a, right)
    | (a, dummy) => (a, before)
    | (a, before) => (a, after)
    | (a, after) => (a, dummy)
  invFun
    | (a, center) => (N.gate.symm a, center)
    | (a, east) => (a, right)
    | (a, right) => if N.gate a = a then (a, east) else (N.gate a, left)
    | (a, left) => (a, west)
    | (a, west) => if N.gate a = a then (a, left) else (N.gate.symm a, east)
    | (a, before) => (a, dummy)
    | (a, after) => (a, before)
    | (a, dummy) => (a, after)
  left_inv := by
    rintro ⟨a, k⟩
    cases k <;> simp only [symm_apply_apply]
    all_goals by_cases h : N.gate a = a <;> simp [h, eq_symm_apply]
  right_inv := by
    rintro ⟨a, k⟩
    cases k <;> simp only [apply_symm_apply]
    all_goals by_cases h : N.gate a = a <;> simp [h, eq_symm_apply]

variable {v : A → Bool}

/-- The rotation of the selected signal switches. -/
def main (hv : N.Consistent v) : Perm (A × Track) where
  toFun
    | (a, right) => if v a then (a, center) else (a, right)
    | (a, center) => if v a then (a, left) else (a, center)
    | (a, left) => if v a then (a, dummy) else (a, left)
    | (a, dummy) => if v a then (N.sig a, right) else (a, dummy)
    | x => x
  invFun
    | (a, center) => if v a then (a, right) else (a, center)
    | (a, left) => if v a then (a, center) else (a, left)
    | (a, dummy) => if v a then (a, left) else (a, dummy)
    | (a, right) => if v a then (N.sig.symm a, dummy) else (a, right)
    | x => x
  left_inv := by
    rintro ⟨a, k⟩
    cases k <;> cases h : v a <;> simp [hv _, h]
  right_inv := by
    rintro ⟨a, k⟩
    have hc : v (N.sig.symm a) = v a := by simpa using (hv (N.sig.symm a)).symm
    cases k <;> cases h : v a <;> simp [hc, h]

variable [DecidableEq A]

/-- Action of the selected two-slot switches on tracks. -/
def exchange (s : Finset (A × Bool)) : A × Track → A × Track
  | (a, west) => if (a, false) ∈ s then (a, before) else (a, west)
  | (a, before) => if (a, false) ∈ s then (a, west) else (a, before)
  | (a, after) => if (a, true) ∈ s then (N.sig a, east) else (a, after)
  | (a, east) => if (N.sig.symm a, true) ∈ s then (N.sig.symm a, after) else (a, east)
  | x => x

/-- The two optional transpositions in each gap. -/
def aux (s : Finset (A × Bool)) : Perm (A × Track) :=
  Function.Involutive.toPerm (N.exchange s) (by
    rintro ⟨a, k⟩
    cases k <;> simp [exchange] <;> split_ifs <;> simp_all)

/-- The contracted successor for a consistent signal choice and a set of
enabled auxiliary switches. -/
def route (hv : N.Consistent v) (s : Finset (A × Bool)) : Perm (A × Track) :=
  N.aux s * N.main hv * N.circles

private def outer (i : A × Bool) : A × Track :=
  if i.2 then (N.sig i.1, east) else (i.1, west)

private def inner (i : A × Bool) : A × Track :=
  if i.2 then (i.1, after) else (i.1, before)

private lemma update (hv : N.Consistent v) (i) (s : Finset (A × Bool)) (hi : i ∉ s) :
    N.route hv (insert i s) = swap (N.outer i) (inner i) * N.route hv s := by
  suffices N.aux (insert i s) = swap (N.outer i) (inner i) * N.aux s by
    rw [route, route, this, mul_assoc, mul_assoc, mul_assoc]
  ext1 ⟨a, k⟩
  change N.exchange _ _ = swap _ _ (N.exchange s _)
  rcases i with ⟨b, _ | _⟩ <;> cases k <;>
    simp only [exchange, swap_apply_def, outer, inner] <;> split_ifs <;> simp_all [symm_apply_eq]

variable [Finite A]

omit [DecidableEq A] in
private lemma neighbors {a b : A} (h : N.gate.SameCycle a b) :
    a = b ∨ N.gate a = b ∨ N.gate b = a := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    have := N.small a
    grind

/-- In a finite network with a consistent choice of signals, a single orbit
of the route forces exactly one active arm at each constraint. -/
theorem exact_of_oneOrbit (hv : N.Consistent v) {s}
    (h : OneOrbit (N.route hv s)) : N.Exact v := by
  have adjacent (a) (ha : v a = true) (hb : v (N.gate a) = true)
      (hne : N.gate a ≠ a) : False := by
    have h₁ : N.route hv s (a, center) = (N.gate a, left) := by
      change N.exchange s (N.main hv (N.circles (a, center))) = _
      simp [circles, main, hb, exchange]
    have h₂ : N.route hv s (N.gate a, left) = (a, center) := by
      change N.exchange s (N.main hv (N.circles (N.gate a, left))) = _
      simp [circles, main, hne, ha, exchange]
    have hl := h (fun x => x = (a, center) ∨ x = (N.gate a, left)) (by
      rintro x (rfl | rfl)
      · exact .inr h₁
      · exact .inl h₂) _ (.inl rfl) (a, dummy)
    simp at hl
  intro a
  obtain ⟨b, hb, hvb⟩ : ∃ b, N.gate.SameCycle a b ∧ v b = true := by
    by_contra! none
    have hl := h (fun x => N.gate.SameCycle a x.1 ∧ x.2 = center) (by
      rintro ⟨b, k⟩ ⟨hb, hk⟩
      change k = center at hk
      subst k
      have e : N.route hv s (b, center) = (N.gate b, center) := by
        change N.exchange s (N.main hv (N.circles (b, center))) = _
        simp [circles, main, none _ hb.apply_right, exchange]
      rw [e]
      exact ⟨hb.apply_right, rfl⟩) (a, center) ⟨.rfl, rfl⟩ (a, dummy)
    exact Track.noConfusion hl.2
  refine ⟨b, ⟨hb, hvb⟩, ?_⟩
  rintro c ⟨hc, hvc⟩
  rcases N.neighbors (hb.symm.trans hc) with he | rfl | he
  · exact he.symm
  · exact by_contra (adjacent _ hvb hvc)
  · rw [← he] at hvb ⊢
    exact (by_contra (adjacent _ hvc hvb)).symm

private def sector : A × Track → Option (A × Track)
  | (_, center) => none
  | (a, left) | (a, west) =>
    if N.gate a = a then some (a, left) else some (N.gate.symm a, right)
  | (a, right) | (a, east) => some (a, right)
  | (a, _) => some (a, dummy)

omit [Finite A] in
private lemma marker (x : A × Track) :
    N.gate.SameCycle x.1 (N.circles x).1 ∧ N.sector x = N.sector (N.circles x) := by
  rcases x with ⟨a, k⟩
  cases k <;> by_cases h : N.gate a = a <;> simp [circles, sector, h, SameCycle.refl]

private lemma separate (hv : N.Consistent v) (he : N.Exact v)
    (x y) (hx : N.main hv x ≠ x) (hy : N.main hv y ≠ y) (h : N.circles.SameCycle x y) :
    x = y := by
  have active (a : A) (k : Track) (h : N.main hv (a, k) ≠ (a, k)) :
      v a = true ∧ (k = right ∨ k = center ∨ k = left ∨ k = dummy) := by
    cases k <;> cases e : v a <;> simp [main, e] at *
  have hc : N.gate.SameCycle x.1 y.1 ∧ N.sector x = N.sector y := by
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h hy
    induction n with
    | zero => exact ⟨.rfl, rfl⟩
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      have hh := N.marker ((N.circles ^ n) x)
      exact ⟨ih.1.trans hh.1, ih.2.trans hh.2⟩
  obtain ⟨a, j⟩ := x
  obtain ⟨b, k⟩ := y
  obtain ⟨ha, hj⟩ := active _ _ hx
  obtain ⟨hb, hk⟩ := active _ _ hy
  have eq : a = b := (he a).unique ⟨.rfl, ha⟩ ⟨hc.1, hb⟩
  subst b
  have hs := hc.2
  have hsfix : N.gate.symm a = a ↔ N.gate a = a := N.gate.symm_apply_eq.trans eq_comm
  by_cases hfix : N.gate a = a <;>
    rcases hj with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl <;>
    first | rfl | simp [sector, hfix, hsfix, eq_comm (a := a) (b := N.gate.symm a)] at hs

private lemma connected_slots (hv : N.Consistent v) (he : N.Exact v) (f : Perm (A × Track))
    (hc : ∀ x, f.SameCycle x (N.circles x))
    (hm : ∀ x, f.SameCycle x (N.main hv x))
    (hg : ∀ i, f.SameCycle (N.outer i) (inner i)) : OneOrbit f := by
  have side (a) : f.SameCycle (a, right) (N.gate a, left) ∨ N.gate a = a := by
    by_cases h : N.gate a = a
    · exact .inr h
    have e : f.SameCycle (a, east) (N.gate a, west) := by
      simpa [circles, h] using hc (a, east)
    exact .inl ((hc (a, right)).trans (e.trans (hc (N.gate a, west))))
  have win (a) (ha : v a = true) :
      f.SameCycle (a, right) (a, center) ∧ f.SameCycle (a, center) (a, left) := by
    constructor
    · simpa [main, ha] using hm (a, right)
    · simpa [main, ha] using hm (a, center)
  have gap (a) : f.SameCycle (a, left) (N.sig a, right) :=
    (hc (a, west)).symm.trans ((hg (a, false)).trans
      ((hc (a, before)).trans ((hg (a, true)).symm.trans (hc (N.sig a, right)).symm)))
  have binary (a) (h : N.gate a ≠ a ∧ N.gate (N.gate a) = a) :
      f.SameCycle (a, right) (a, left) := by
    obtain ⟨b, ⟨hb, ha⟩, -⟩ := he a
    have eq : b = a ∨ b = N.gate a := by
      have hn := N.neighbors hb
      grind [Equiv.injective]
    rcases eq with rfl | rfl
    · exact (win _ ha).1.trans (win _ ha).2
    have e := (side (N.gate a)).resolve_right (by rw [h.2]; exact h.1.symm)
    rw [h.2] at e
    exact ((side a).resolve_right h.1).trans
      (((win _ ha).1.trans (win _ ha).2).symm.trans e)
  have both (a) : f.SameCycle (a, right) (a, left) := by
    by_cases h : N.gate a ≠ a ∧ N.gate (N.gate a) = a
    · exact binary _ h
    have around (b) (hb : N.sig.SameCycle a b) :
        f.SameCycle (a, left) (N.sig b, right) := by
      obtain ⟨n, rfl⟩ := hb.exists_nat_pow_eq
      clear hb
      induction n with
      | zero => exact gap a
      | succ n ih =>
        let b := N.sig ((N.sig ^ n) a)
        rw [pow_succ', Perm.mul_apply]
        by_cases hb : N.gate b ≠ b ∧ N.gate (N.gate b) = b
        · exact ih.trans ((binary b hb).trans (gap _))
        have e := N.isolated a b (SameCycle.rfl.pow_right.apply_right) h hb
        change f.SameCycle (a, left) (N.sig b, right)
        rw [← e]
        exact gap a
    simpa using (around (N.sig.symm a) SameCycle.rfl.symm_apply_right).symm
  have all (a b) : f.SameCycle (a, right) (b, right) := by
    apply N.connected (fun b => f.SameCycle (a, right) (b, right)) _ _ a .rfl b
    · exact fun j h => h.trans ((both j).trans (gap j))
    · intro j h
      rcases side j with e | e
      · exact h.trans (e.trans (both _).symm)
      · rwa [e]
  have reach (a b : A) (k : Track) : f.SameCycle (a, right) (b, k) := by
    have hw : f.SameCycle (a, right) (b, west) :=
      (all a b).trans ((both b).trans (hc (b, west)).symm)
    have hp : f.SameCycle (a, right) (b, before) := hw.trans (hg (b, false))
    cases k with
    | west => exact hw
    | left => exact (all a b).trans (both b)
    | center =>
      obtain ⟨c, ⟨hc', hv'⟩, -⟩ := he b
      apply ((all a c).trans (win c hv').1).trans
      obtain ⟨n, rfl⟩ := hc'.symm.exists_nat_pow_eq
      clear hc' hw hp
      induction n with
      | zero => exact .rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        exact ih.trans (hc (_, center))
    | right => exact all a b
    | east => exact (all a b).trans (hc (b, right))
    | dummy => exact hp.trans (hc (b, dummy)).symm
    | before => exact hp
    | after => exact hp.trans (hc (b, before))
  rw [oneOrbit_iff]
  rintro ⟨a, j⟩ ⟨b, k⟩
  exact (reach a a j).symm.trans (reach a b k)

/-- For a finite connected network with a consistent signal choice,
some set of auxiliary switches gives a single orbit precisely when
each constraint has one selected arm. -/
theorem solvable_iff (hv : N.Consistent v) :
    (∃ s, OneOrbit (N.route hv s)) ↔ N.Exact v := by
  refine ⟨fun ⟨s, h⟩ => N.exact_of_oneOrbit hv h, fun he => ?_⟩
  let := Fintype.ofFinite A
  obtain ⟨s, -, keep, pairs⟩ :=
    Orbit.select (N.route hv) N.outer inner (N.update hv) Finset.univ
  have e : N.aux ∅ = 1 := by
    ext1 ⟨a, k⟩
    change N.exchange ∅ _ = _
    cases k <;> simp [exchange]
  rw [route, e, one_mul] at keep
  obtain ⟨old, active⟩ := Orbit.splice (N.separate hv he)
  exact ⟨s, N.connected_slots hv he _ (fun x => keep _ _ (old _ _ SameCycle.rfl.apply_right))
    (fun x => keep _ _ (active x)) (fun i => pairs i (Finset.mem_univ _))⟩

end Net

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
