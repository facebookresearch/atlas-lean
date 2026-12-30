/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.NonAbelianVarietyElementaryTheoryKourovka4Problem63.Patterns

/-!
# Interpreting colored graphs

A vertex has a private site and shares a site with each neighbor. Two layers of guards isolate
one color at a time. Within a color, two sets of vertices meet precisely when their supports
meet. A nonempty set is a singleton if any two sets meeting it also meet each other.
-/

@[expose] public section

namespace Cslib.GroupInterpretation

variable {S V G B : Type} [Group G] [Group B]

/-- A guard at `none` and one at each color restrict a test to a single color. -/
def Restricted (g : Option S → G) (s : S) (x : G) : Prop :=
  ¬ Overlap x (g none) ∧ ∀ t, t ≠ s → ¬ Overlap x (g (some t))

/-- A nonempty test that cannot meet two disjoint tests of its own color. -/
def Atom (g : Option S → G) (s : S) (x : G) : Prop :=
  Restricted g s x ∧ Overlap x x ∧ ∀ y z, Restricted g s y → Restricted g s z →
    Overlap x y → Overlap x z → Overlap y z

/-- Edges go between distinct colors. Their orientation is immaterial to the interpretation. -/
structure Colored (S V : Type) where
  color : V → S
  edge : V → V → Prop
  proper : ∀ {u v}, edge u v → color u ≠ color v

namespace Colored

variable (d : Colored S V) (c : Coeff B)

/-- Private and shared sites, together with the two layers used to isolate colors. -/
inductive Site where
  | root
  | label (s : S)
  | point (v : V)
  | pair (u v : V) (h : d.edge u v)

/-- The exponent of a site is the sum of the coefficients incident to it. -/
def pattern : (ℤ × (S → ℤ) × (V → ℤ)) →+ (d.Site → ℤ) where
  toFun p
    | .root => p.1
    | .label s => p.1 + p.2.1 s
    | .point v => p.2.1 (d.color v) + p.2.2 v
    | .pair u v _ => p.2.2 u + p.2.2 v
  map_zero' := by funext i; cases i <;> simp
  map_add' p q := by funext i; cases i <;> simp [add_add_add_comm]

/-- The interpreting subgroup of a power of the coefficient group. -/
abbrev Model := c.power d.pattern

open scoped Classical in
/-- The root coefficient and the individual color coefficients give the guards. -/
noncomputable def guards : Option S → d.Model c
  | none => c.realize d.pattern (1, 0, 0)
  | some s => c.realize d.pattern (0, fun t ↦ if t = s then 1 else 0, 0)

variable {d c}

/-- Noncentrality on a tail of the fiber. -/
def Live (x : d.Model c) (i : d.Site) : Prop :=
  ∀ᶠ n in Filter.atTop, x.val (i, n) ∉ Subgroup.center B

private theorem live_iff {x : d.Model c} {p} (h : c.Tracks d.pattern x.val p) (i : d.Site) :
    Live x i ↔ c.a ^ d.pattern p i ∉ Subgroup.center B := by
  constructor
  · intro hl
    obtain ⟨n, hn, he⟩ := (Filter.Eventually.and hl (h i)).exists
    rwa [← he]
  · intro ha
    exact (h i).mono fun n hn ↦ by rwa [hn]

private theorem meet {x y : d.Model c} : Overlap x y ↔ ∃ i, Live x i ∧ Live y i := by
  obtain ⟨p, hp⟩ := x.property
  obtain ⟨q, hq⟩ := y.property
  simp only [Coeff.overlap_iff hp hq, live_iff hp, live_iff hq]

private theorem root (i : d.Site) : Live (d.guards c none) i ↔
    match i with | .root | .label _ => True | _ => False := by
  rw [guards, live_iff (c.tracks_realize _ _)]
  cases i <;> simp [pattern, c.active]

private theorem label (s : S) (i : d.Site) : Live (d.guards c (some s)) i ↔
    match i with | .label t => t = s | .point v => d.color v = s | _ => False := by
  classical
  rw [guards, live_iff (c.tracks_realize _ _)]
  cases i <;> simp [pattern] <;> split <;> simp_all [c.active]

private structure Clean (s : S) (x : d.Model c) : Prop where
  root : ¬ Live x .root
  label : ∀ t, ¬ Live x (.label t)
  color : ∀ v, Live x (.point v) → d.color v = s

private theorem restricted_iff {s : S} {x : d.Model c} :
    Restricted (d.guards c) s x ↔ Clean s x := by
  constructor
  · rintro ⟨hr, hs⟩
    refine ⟨fun h ↦ hr (meet.mpr ⟨_, h, (root _).mpr trivial⟩),
      fun t h ↦ hr (meet.mpr ⟨_, h, (root _).mpr trivial⟩), fun v hv ↦ ?_⟩
    by_contra h
    exact hs _ h (meet.mpr ⟨_, hv, (label _ _).mpr rfl⟩)
  · intro h
    constructor
    · rw [meet]
      rintro ⟨i, hi, hr⟩
      rw [root] at hr
      cases i with
      | root => exact h.root hi
      | label t => exact h.label t hi
      | _ => exact hr
    · intro t ht
      rw [meet]
      rintro ⟨i, hi, hs⟩
      rw [label] at hs
      cases i with
      | label u => exact h.label u hi
      | point v => exact ht (hs.symm.trans (h.color v hi))
      | _ => exact hs

private theorem Clean.pair {s : S} {x : d.Model c} (h : Clean s x) {u v} (e : d.edge u v) :
    Live x (.pair u v e) ↔ Live x (.point u) ∨ Live x (.point v) := by
  classical
  obtain ⟨p, hp⟩ := x.property
  have hr : c.a ^ p.1 ∈ Subgroup.center B := by
    simpa [live_iff hp, pattern] using h.root
  have hg (t : S) : c.a ^ p.2.1 t ∈ Subgroup.center B := by
    have ht := h.label t
    simpa [live_iff hp, pattern, zpow_add, Subgroup.mul_mem_cancel_left _ hr] using ht
  have pt (w : V) : Live x (.point w) ↔ c.a ^ p.2.2 w ∉ Subgroup.center B := by
    simp [live_iff hp, pattern, zpow_add, Subgroup.mul_mem_cancel_left _ (hg _)]
  have inactive (w : V) (hw : d.color w ≠ s) : c.a ^ p.2.2 w ∈ Subgroup.center B :=
    by_contra fun ha ↦ hw (h.color w ((pt w).mpr ha))
  rw [pt u, pt v, live_iff hp]
  change c.a ^ (p.2.2 u + p.2.2 v) ∉ _ ↔ _
  rw [zpow_add]
  by_cases hu : d.color u = s
  · have hv := inactive v (fun hv ↦ d.proper e (hu.trans hv.symm))
    simp [Subgroup.mul_mem_cancel_right _ hv, hv]
  · have ha := inactive u hu
    simp [Subgroup.mul_mem_cancel_left _ ha, ha]

private theorem same {s : S} {x y : d.Model c} (hx : Clean s x) (hy : Clean s y) :
    Overlap x y ↔ ∃ v, Live x (.point v) ∧ Live y (.point v) := by
  rw [meet]
  refine ⟨?_, fun ⟨v, h, k⟩ ↦ ⟨_, h, k⟩⟩
  rintro ⟨i, h, k⟩
  cases i with
  | root => exact (hx.root h).elim
  | label t => exact (hx.label t h).elim
  | point v => exact ⟨v, h, k⟩
  | pair u v e =>
    rcases (hx.pair e).mp h with a | a <;> rcases (hy.pair e).mp k with b | b
    · exact ⟨u, a, b⟩
    · exact (d.proper e ((hx.color u a).trans (hy.color v b).symm)).elim
    · exact (d.proper e ((hy.color u b).trans (hx.color v a).symm)).elim
    · exact ⟨v, a, b⟩

/-- Representation by a test whose only live private vertex site is `v`. -/
def Represents (x : d.Model c) (v : V) : Prop :=
  Restricted (d.guards c) (d.color v) x ∧ ∀ w, Live x (.point w) ↔ w = v

variable (d c) in
theorem exists_rep (v : V) : ∃ x : d.Model c, Represents x v := by
  classical
  let p : ℤ × (S → ℤ) × (V → ℤ) := (0, 0, fun w ↦ if w = v then 1 else 0)
  have hp := c.tracks_realize d.pattern p
  have pt (w : V) : Live (c.realize d.pattern p) (.point w) ↔ w = v := by
    rw [live_iff hp]
    by_cases hw : w = v <;> simp [p, pattern, hw, c.active]
  refine ⟨_, restricted_iff.mpr ⟨?_, ?_, fun w hw ↦ congrArg d.color ((pt w).mp hw)⟩, pt⟩
  · rw [live_iff hp]; simp [p, pattern]
  · intro t; rw [live_iff hp]; simp [p, pattern]

theorem atom_iff {x : d.Model c} {s : S} : Atom (d.guards c) s x ↔
    ∃ v, d.color v = s ∧ Represents x v := by
  constructor
  · rintro ⟨hx, h, ha⟩
    have cx := restricted_iff.mp hx
    obtain ⟨v, hv, -⟩ := (same cx cx).mp h
    refine ⟨v, cx.color v hv, (cx.color v hv).symm ▸ hx, fun w ↦ ⟨fun hw ↦ ?_, ?_⟩⟩
    · obtain ⟨y, hy, py⟩ := d.exists_rep c w
      obtain ⟨z, hz, pz⟩ := d.exists_rep c v
      rw [cx.color w hw] at hy
      rw [cx.color v hv] at hz
      have cy := restricted_iff.mp hy
      have cz := restricted_iff.mp hz
      have h' := ha y z hy hz ((same cx cy).mpr ⟨w, hw, (py w).mpr rfl⟩)
        ((same cx cz).mpr ⟨v, hv, (pz v).mpr rfl⟩)
      obtain ⟨i, hi, hj⟩ := (same cy cz).mp h'
      exact ((py i).mp hi).symm.trans ((pz i).mp hj)
    · rintro rfl; exact hv
  · rintro ⟨v, rfl, hx, px⟩
    have cx := restricted_iff.mp hx
    have hv := (px v).mpr rfl
    refine ⟨hx, (same cx cx).mpr ⟨v, hv, hv⟩, fun y z hy hz h k ↦ ?_⟩
    have cy := restricted_iff.mp hy
    have cz := restricted_iff.mp hz
    obtain ⟨u, hu, hyu⟩ := (same cx cy).mp h
    obtain ⟨w, hw, hzw⟩ := (same cx cz).mp k
    exact (same cy cz).mpr ⟨v, (px u).mp hu ▸ hyu, (px w).mp hw ▸ hzw⟩

/-- Overlap of representatives tests equality or adjacency in either orientation. -/
theorem Represents.overlap {x y : d.Model c} {u v : V}
    (hx : Represents x u) (hy : Represents y v) :
    Overlap x y ↔ u = v ∨ d.edge u v ∨ d.edge v u := by
  have cx := restricted_iff.mp hx.1
  have cy := restricted_iff.mp hy.1
  rw [meet]
  constructor
  · rintro ⟨i, h, k⟩
    cases i with
    | root => exact (cx.root h).elim
    | label t => exact (cx.label t h).elim
    | point w => exact Or.inl (((hx.2 w).mp h).symm.trans ((hy.2 w).mp k))
    | pair a b e =>
      rw [cx.pair e, hx.2, hx.2] at h
      rw [cy.pair e, hy.2, hy.2] at k
      rcases h with rfl | rfl <;> rcases k with rfl | rfl <;> tauto
  · rintro (rfl | e | e)
    · exact ⟨.point u, (hx.2 u).mpr rfl, (hy.2 u).mpr rfl⟩
    · exact ⟨.pair u v e, (cx.pair e).mpr (.inl ((hx.2 u).mpr rfl)),
        (cy.pair e).mpr (.inr ((hy.2 v).mpr rfl))⟩
    · exact ⟨.pair v u e, (cx.pair e).mpr (.inr ((hx.2 u).mpr rfl)),
        (cy.pair e).mpr (.inl ((hy.2 v).mpr rfl))⟩

end Colored

/-! ### Encoding relations of different arities by incidence -/

namespace Tables

variable {R : Type} {I : R → Type}

/-- One color for numbers, one per table, and one per argument position of each table. -/
abbrev Color (I : R → Type) := Option (R ⊕ Sigma I)

/-- Read a row by passing from its vertex through the appropriate ports to its arguments. -/
def Reads (g : Option (Color I) → G) (r : R) (x : I r → G) : Prop :=
  ∃ t, Atom g (some (.inl r)) t ∧ ∀ i, ∃ p, Atom g (some (.inr ⟨r, i⟩)) p ∧
    Overlap t p ∧ Overlap p (x i)

variable (T : ∀ r, (I r → ℕ) → Prop)

/-- A row vertex exists only for a tuple in the corresponding relation. -/
inductive Vertex where
  | number (n : ℕ)
  | row (r : R) (a : I r → ℕ) (h : T r a)
  | port (r : R) (i : I r) (n : ℕ)

/-- A port records one argument of a row, and points to its value. -/
inductive Link : Vertex T → Vertex T → Prop where
  | entry (r : R) (a : I r → ℕ) (h : T r a) (i : I r) :
    Link (.row r a h) (.port r i (a i))
  | value (r : R) (i : I r) (n : ℕ) : Link (.port r i n) (.number n)

/-- The incidence graph of the tables. -/
def graph : Colored (Color I) (Vertex T) where
  color
    | .number _ => none
    | .row r _ _ => some (.inl r)
    | .port r i _ => some (.inr ⟨r, i⟩)
  edge := Link T
  proper := by intro u v h; cases h <;> simp

variable {T} {c : Coeff B}

/-- The element represents the natural number `n` in the incidence model. -/
abbrev Number (x : (graph T).Model c) (n : ℕ) : Prop := Colored.Represents x (.number n)

theorem number_iff {x : (graph T).Model c} :
    Atom ((graph T).guards c) none x ↔ ∃ n, Number x n := by
  rw [Colored.atom_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    cases v with
    | number n => exact ⟨n, h⟩
    | _ => cases hv
  · rintro ⟨n, h⟩
    exact ⟨.number n, rfl, h⟩

theorem number_eq {x y : (graph T).Model c} {m n : ℕ} (hx : Number x m) (hy : Number y n) :
    Overlap x y ↔ m = n := by
  rw [hx.overlap hy]
  constructor
  · rintro (h | h | h)
    · exact Vertex.number.inj h
    · cases h
    · cases h
  · rintro rfl; exact .inl rfl

private theorem row_of_atom {x : (graph T).Model c} {r : R}
    (h : Atom ((graph T).guards c) (some (.inl r)) x) :
    ∃ a h, Colored.Represents x (.row r a h) := by
  obtain ⟨v, hv, hx⟩ := Colored.atom_iff.mp h
  cases v with
  | row s a ha =>
    change some (Sum.inl s : R ⊕ Sigma I) = some (.inl r) at hv
    cases hv
    exact ⟨a, ha, hx⟩
  | _ => simp [graph] at hv

private theorem port_of_atom {x : (graph T).Model c} {r : R} {i : I r}
    (h : Atom ((graph T).guards c) (some (.inr ⟨r, i⟩)) x) :
    ∃ n, Colored.Represents x (.port r i n) := by
  obtain ⟨v, hv, hx⟩ := Colored.atom_iff.mp h
  cases v with
  | port s j n =>
    change some (Sum.inr ⟨s, j⟩ : R ⊕ Sigma I) = some (.inr ⟨r, i⟩) at hv
    cases hv
    exact ⟨n, hx⟩
  | _ => simp [graph] at hv

/-- Ports distinguish argument positions even when some entries are equal. -/
theorem reads_iff {r : R} {x : I r → (graph T).Model c} {a : I r → ℕ}
    (hx : ∀ i, Number (x i) (a i)) : Reads ((graph T).guards c) r x ↔ T r a := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨b, hb, rt⟩ := row_of_atom ht
    suffices b = a by rwa [← this]
    funext i
    obtain ⟨p, hp, h₁, h₂⟩ := h i
    obtain ⟨n, rp⟩ := port_of_atom hp
    have he : b i = n := by
      rcases (rt.overlap rp).mp h₁ with h | h | h <;> cases h
      rfl
    rw [he]
    rcases (rp.overlap (hx i)).mp h₂ with h | h | h <;> cases h
    rfl
  · intro ha
    obtain ⟨t, ht⟩ := (graph T).exists_rep c (.row r a ha)
    refine ⟨t, Colored.atom_iff.mpr ⟨_, rfl, ht⟩, fun i ↦ ?_⟩
    obtain ⟨p, hp⟩ := (graph T).exists_rep c (.port r i (a i))
    exact ⟨p, Colored.atom_iff.mpr ⟨_, rfl, hp⟩,
      (ht.overlap hp).mpr (.inr (.inl (.entry r a ha i))),
      (hp.overlap (hx i)).mpr (.inr (.inl (.value r i _)))⟩

end Tables

end Cslib.GroupInterpretation
