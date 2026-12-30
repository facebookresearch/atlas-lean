/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation

/-!
# Drawings of graphs by vertical bars and horizontal segments

A bar drawing (`BarDrawing`) specifies a distinct abscissa for each vertex and a height
for each edge. Each edge passes above or below all contacts of each intervening bar.
Counting edges of a four-cycle above a bar modulo two gives the following restrictions:

* three distinct common neighbours of two distinct vertices cannot all be joined to a
  single vertex by paths avoiding those two vertices and the other two neighbours
  (`BarDrawing.no_three_linked`);
* in a finite graph, order the neighbours around a bar by `BarDrawing.pos`. If a four-cycle
  through the bar has contacts `a` and `b` there, then two neighbours linked outside the
  cycle cannot occur in the order `a, z, b, z'` (`BarDrawing.not_separated`).
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Internal

variable {V : Type*} {G : SimpleGraph V}

/-- Bar positions and symmetric edge heights separated from intervening bars' contacts. -/
structure BarDrawing (G : SimpleGraph V) where
  /-- The abscissa of a bar. -/
  x : V → ℕ
  /-- The height of an edge. -/
  h : V → V → ℝ
  /-- Distinct bars have distinct abscissae. -/
  x_inj : Function.Injective x
  /-- The height of an edge does not depend on its direction. -/
  h_comm : ∀ u v, h u v = h v u
  /-- An edge passes above or below all contacts of a bar between its ends. -/
  sep : ∀ ⦃u v w⦄, G.Adj u v → x u < x w → x w < x v →
    (∀ z, G.Adj w z → h w z < h u v) ∨ ∀ z, G.Adj w z → h u v < h w z

/-- The edge `uv` has both endpoints outside `S`. -/
@[expose] def Avoids (G : SimpleGraph V) (S : Set V) (u v : V) : Prop :=
  G.Adj u v ∧ u ∉ S ∧ v ∉ S

namespace BarDrawing

variable (D : BarDrawing G)

/-- The number `b` lies strictly between `a` and `c`. -/
private def Btw (a b c : ℕ) : Prop := a < b ∧ b < c ∨ c < b ∧ b < a

open Classical in
/-- One if `b` lies strictly between `a` and `c`, and zero otherwise. -/
private noncomputable def btw (a b c : ℕ) : ℕ := if Btw a b c then 1 else 0

/-- For pairs with no common endpoint the number of strict betweennesses is even. -/
private theorem btw_parity {a b c d : ℕ} (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    (btw a c b + btw a d b + btw c a d + btw c b d) % 2 = 0 := by
  unfold btw Btw
  split_ifs <;> omega

/-- The indicator `btw` vanishes or the number is strictly between. -/
private theorem btw_eq_zero_or (a b c : ℕ) : btw a b c = 0 ∨ Btw a b c := by
  by_cases h : Btw a b c
  · exact .inr h
  · exact .inl (ite_eq_right h)

/-- The right contacts in descending height order precede the left ones in ascending order. -/
private def Before (p a b : V) : Prop :=
  D.x p < D.x a ∧ (D.x p < D.x b → D.h p b < D.h p a) ∨
    D.x a < D.x p ∧ D.x b < D.x p ∧ D.h p a < D.h p b

/-- Number of contacts before `v` around `p`, or zero if infinitely many precede it. -/
noncomputable def pos (p v : V) : ℕ := {w | G.Adj p w ∧ D.Before p w v}.ncard

variable {D}

/-- Contacts of a bar between the ends of an edge are on the same side of that edge. -/
private theorem same_side {u v w y y' : V} (huv : G.Adj u v) (hw : Btw (D.x u) (D.x w) (D.x v))
    (hy : G.Adj w y) (hy' : G.Adj w y') : D.h u v < D.h w y ↔ D.h u v < D.h w y' := by
  rcases hw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have := D.sep huv h₁ h₂
    grind
  · rw [D.h_comm u v]
    have := D.sep huv.symm h₁ h₂
    grind

/-- The height of a contact of a bar differs from that of an edge passing the bar. -/
private theorem height_ne {u v w y : V} (huv : G.Adj u v) (hw : Btw (D.x u) (D.x w) (D.x v))
    (hy : G.Adj w y) : D.h w y ≠ D.h u v := by
  rcases hw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases D.sep huv h₁ h₂ with h | h
    · exact (h y hy).ne
    · exact (h y hy).ne'
  · rw [D.h_comm u v]
    rcases D.sep huv.symm h₁ h₂ with h | h
    · exact (h y hy).ne
    · exact (h y hy).ne'

open Classical in
/-- Two contacts of a bar inside an edge are on the same side of that edge. -/
private theorem side_congr {u v w y y' : V} (huv : G.Adj u v) (hy : G.Adj w y)
    (hy' : G.Adj w y') :
    (if D.h u v < D.h w y then btw (D.x u) (D.x w) (D.x v) else 0) =
      if D.h u v < D.h w y' then btw (D.x u) (D.x w) (D.x v) else 0 := by
  rcases btw_eq_zero_or (D.x u) (D.x w) (D.x v) with h | h
  · rw [h, ite_self, ite_self]
  · simp only [same_side huv h hy hy']

/-- Two contacts of a bar on the same side of it have distinct heights. -/
private theorem contact_height_ne {p a z : V} (hpa : G.Adj p a) (hz : G.Adj p z) (hza : z ≠ a)
    (hside : D.x p < D.x a ↔ D.x p < D.x z) : D.h p a ≠ D.h p z := fun heq => by
  have h₃ := D.x_inj.ne hz.ne
  have h₄ := D.x_inj.ne hpa.ne
  rcases lt_trichotomy (D.x a) (D.x z) with h₁ | h₁ | h₁
  · by_cases h₂ : D.x p < D.x a
    · exact height_ne hz (.inl ⟨h₂, h₁⟩) hpa.symm (by rw [D.h_comm a p, heq])
    · exact height_ne hpa (.inr ⟨h₁, by omega⟩) hz.symm (by rw [D.h_comm z p, heq])
  · exact hza (D.x_inj h₁).symm
  · by_cases h₂ : D.x p < D.x a
    · exact height_ne hpa (.inl ⟨hside.mp h₂, h₁⟩) hz.symm (by rw [D.h_comm z p, heq])
    · exact height_ne hz (.inr ⟨h₁, by omega⟩) hpa.symm (by rw [D.h_comm a p, heq])

open Classical in
/-- One if the edge `cd` passes above the bar of `z`, and zero otherwise. -/
private noncomputable def over (D : BarDrawing G) (z c d : V) : ℕ :=
  if ∀ y, G.Adj z y → D.h z y < D.h c d then btw (D.x c) (D.x z) (D.x d) else 0

open Classical in
/-- Whether an edge passes above a bar can be read off at any contact of the bar. -/
private theorem over_eq {z y c d : V} (hcd : G.Adj c d) (hzy : G.Adj z y) :
    D.over z c d = if D.h z y < D.h c d then btw (D.x c) (D.x z) (D.x d) else 0 := by
  unfold over
  by_cases h₁ : ∀ y, G.Adj z y → D.h z y < D.h c d
  · rw [ite_eq_left h₁, ite_eq_left (h₁ y hzy)]
  · rw [ite_eq_right h₁]
    rcases btw_eq_zero_or (D.x c) (D.x z) (D.x d) with h₂ | h₂
    · rw [h₂, ite_self]
    · refine (ite_eq_right fun h₃ => h₁ fun y' hy' => ?_).symm
      have h₄ := same_side hcd h₂ hzy hy'
      have h₅ := height_ne hcd h₂ hy'
      exact lt_of_le_of_ne (not_lt.mp fun h => (h₄.mpr h).not_gt h₃) h₅

open Classical in
/-- Across an edge avoiding `p a q`, only `p` and `q` can affect the crossing parity. -/
private theorem over_step {p q a z z' : V} (hpa : G.Adj p a) (hqa : G.Adj q a) (hz : G.Adj z z')
    (hp : z ≠ p ∧ z' ≠ p) (hq : z ≠ q ∧ z' ≠ q) (ha : z ≠ a ∧ z' ≠ a) :
    (D.over z p a + D.over z q a + D.over z' p a + D.over z' q a +
      (if D.h z z' < D.h p a then btw (D.x z) (D.x p) (D.x z') else 0) +
      if D.h z z' < D.h q a then btw (D.x z) (D.x q) (D.x z') else 0) % 2 = 0 := by
  have s : btw (D.x z) (D.x a) (D.x z') = 0 ∨ (D.h z z' < D.h p a ↔ D.h z z' < D.h q a) := by
    refine (btw_eq_zero_or _ _ _).imp_right fun hb => ?_
    rw [D.h_comm p a, D.h_comm q a]
    exact same_side hz hb hpa.symm hqa.symm
  have e₁ := btw_parity (D.x_inj.ne hp.1) (D.x_inj.ne ha.1) (D.x_inj.ne hp.2) (D.x_inj.ne ha.2)
  have e₂ := btw_parity (D.x_inj.ne hq.1) (D.x_inj.ne ha.1) (D.x_inj.ne hq.2) (D.x_inj.ne ha.2)
  rw [over_eq hpa hz, over_eq hqa hz, over_eq hpa hz.symm, over_eq hqa hz.symm, D.h_comm z' z]
  by_cases P : D.h z z' < D.h p a <;> by_cases Q : D.h z z' < D.h q a <;>
    simp only [P, Q, ite_true, ite_false, iff_false, not_true, iff_true, or_true,
      or_false] at s ⊢ <;> omega

open Classical in
/-- An edge avoiding `p a q b` preserves the parity of the cycle edges overhead. -/
private theorem over_edge {p q a b z z' : V} (hpa : G.Adj p a) (hqa : G.Adj q a)
    (hpb : G.Adj p b) (hqb : G.Adj q b) (hz : Avoids G {p, q, a, b} z z') :
    (D.over z p a + D.over z q a + (D.over z p b + D.over z q b)) % 2 =
      (D.over z' p a + D.over z' q a + (D.over z' p b + D.over z' q b)) % 2 := by
  obtain ⟨hadj, h₁, h₂⟩ := hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h₁ h₂
  have e₁ := over_step (D := D) hpa hqa hadj ⟨h₁.1, h₂.1⟩ ⟨h₁.2.1, h₂.2.1⟩ ⟨h₁.2.2.1, h₂.2.2.1⟩
  have e₂ := over_step (D := D) hpb hqb hadj ⟨h₁.1, h₂.1⟩ ⟨h₁.2.1, h₂.2.1⟩ ⟨h₁.2.2.2, h₂.2.2.2⟩
  rw [side_congr hadj hpa hpb, side_congr hadj hqa hqb] at e₁
  omega

/-- A path avoiding `p a q b` preserves the parity of the cycle edges overhead. -/
private theorem over_path {p q a b z z' : V} (hpa : G.Adj p a) (hqa : G.Adj q a)
    (hpb : G.Adj p b) (hqb : G.Adj q b)
    (hz : Relation.ReflTransGen (Avoids G {p, q, a, b}) z z') :
    (D.over z p a + D.over z q a + (D.over z p b + D.over z q b)) % 2 =
      (D.over z' p a + D.over z' q a + (D.over z' p b + D.over z' q b)) % 2 := by
  induction hz with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (over_edge hpa hqa hpb hqb hstep)

open Classical in
/-- Express the order of two distinct contacts modulo two using their sides and heights. -/
private theorem before_parity {p a z : V} (hpa : G.Adj p a) (hz : G.Adj p z) (hza : z ≠ a) :
    ((if D.h p z < D.h p a then
        btw (D.x p) (D.x z) (D.x a) + btw (D.x p) (D.x a) (D.x z) else 0) +
      (if D.Before p a z then 1 else 0) + if D.x z < D.x p then 1 else 0) % 2 = 0 := by
  have d := contact_height_ne (D := D) hpa hz hza
  have n₁ := D.x_inj.ne hz.ne
  have n₂ := D.x_inj.ne hza
  have n₃ := D.x_inj.ne hpa.ne
  -- Same-side contacts contribute one betweenness; opposite-side contacts contribute none.
  unfold Before btw Btw
  grind

open Classical in
/-- Relate the parity above `z` for `p a q` to the order of its contacts at `p`. -/
private theorem over_contact {p q a z : V} (hpa : G.Adj p a) (hqa : G.Adj q a) (hpq : p ≠ q)
    (hz : G.Adj p z) (hza : z ≠ a) (hzq : z ≠ q) :
    (D.over z p a + D.over z q a + D.over p q a + (if D.Before p a z then 1 else 0) +
      (if D.x z < D.x p then 1 else 0) +
      if D.h p z < D.h q a then btw (D.x p) (D.x q) (D.x z) else 0) % 2 = 0 := by
  have s : btw (D.x p) (D.x a) (D.x z) = 0 ∨ (D.h p z < D.h p a ↔ D.h p z < D.h q a) := by
    refine (btw_eq_zero_or _ _ _).imp_right fun hb => ?_
    rw [D.h_comm p a, D.h_comm q a]
    exact same_side hz hb hpa.symm hqa.symm
  have e₁ := btw_parity (D.x_inj.ne hpq) (D.x_inj.ne hpa.ne) (D.x_inj.ne hzq) (D.x_inj.ne hza)
  have e₂ := before_parity (D := D) hpa hz hza
  rw [over_eq hpa hz.symm, over_eq hqa hz.symm, over_eq hqa hz, D.h_comm z p]
  generalize (if D.Before p a z then 1 else 0) = t at e₂ ⊢
  generalize (if D.x z < D.x p then 1 else 0) = t' at e₂ ⊢
  by_cases P : D.h p z < D.h p a <;> by_cases Q : D.h p z < D.h q a <;>
    simp only [P, Q, ite_true, ite_false, iff_false, not_true, iff_true, or_true,
      or_false] at s e₂ ⊢ <;> omega

open Classical in
/-- The contact order at `p` determines the parity change for `p a q b` at `z`. -/
private theorem over_contacts {p q a b z : V} (hpa : G.Adj p a) (hqa : G.Adj q a)
    (hpb : G.Adj p b) (hqb : G.Adj q b) (hpq : p ≠ q) (hz : G.Adj p z) (hza : z ≠ a)
    (hzb : z ≠ b) (hzq : z ≠ q) :
    (D.over z p a + D.over z q a + (D.over z p b + D.over z q b) + D.over p q a + D.over p q b +
      (if D.Before p a z then 1 else 0) + if D.Before p b z then 1 else 0) % 2 = 0 := by
  have e₁ := over_contact (D := D) hpa hqa hpq hz hza hzq
  have e₂ := over_contact (D := D) hpb hqb hpq hz hzb hzq
  rw [side_congr hz hqa hqb] at e₁
  omega

/-- No contact comes before itself. -/
private theorem before_irrefl (p a : V) : ¬ D.Before p a a := by
  simp [Before]

/-- The order of the contacts around a bar is transitive. -/
private theorem before_trans {p a b c : V} (hab : D.Before p a b) (hbc : D.Before p b c) :
    D.Before p a c := by
  unfold Before at *
  grind

/-- Of two contacts of a bar, one comes before the other. -/
private theorem before_total {p a b : V} (ha : G.Adj p a) (hb : G.Adj p b) (hab : b ≠ a) :
    D.Before p a b ∨ D.Before p b a := by
  have h₁ := contact_height_ne (D := D) ha hb hab
  have h₂ := D.x_inj.ne ha.ne
  have h₃ := D.x_inj.ne hb.ne
  unfold Before
  grind

/-- Positions around a bar follow the order of its contacts. -/
private theorem pos_lt_iff [Finite V] {p a b : V} (ha : G.Adj p a) (hb : G.Adj p b) :
    D.pos p a < D.pos p b ↔ D.Before p a b := by
  have key {a b : V} (ha : G.Adj p a) (h : D.Before p a b) : D.pos p a < D.pos p b := by
    refine Set.ncard_lt_ncard ⟨fun w hw => ⟨hw.1, before_trans hw.2 h⟩, fun hsub => ?_⟩
      (Set.toFinite _)
    exact before_irrefl p a (hsub ⟨ha, h⟩ : a ∈ {w | G.Adj p w ∧ D.Before p w a}).2
  refine ⟨fun h => ?_, key ha⟩
  by_cases hab : b = a
  · rw [hab] at h
    exact absurd h (lt_irrefl _)
  · exact (before_total ha hb hab).resolve_right fun h' => (key hb h').not_gt h

/-- In a finite bar drawing distinct neighbours of `p` have distinct positions around it. -/
theorem pos_ne [Finite V] (D : BarDrawing G) {p a b : V} (ha : G.Adj p a) (hb : G.Adj p b)
    (hab : a ≠ b) : D.pos p a ≠ D.pos p b := by
  rcases before_total (D := D) ha hb hab.symm with h | h
  · exact ((pos_lt_iff ha hb).mpr h).ne
  · exact ((pos_lt_iff hb ha).mpr h).ne'

/-- Three distinct common neighbours of `p ≠ q` cannot be linked as above in a bar drawing. -/
theorem no_three_linked (D : BarDrawing G) {p q a b c r : V} (hpq : p ≠ q) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hpa : G.Adj p a) (hpb : G.Adj p b) (hpc : G.Adj p c)
    (hqa : G.Adj q a) (hqb : G.Adj q b) (hqc : G.Adj q c)
    (ha : Relation.ReflTransGen (Avoids G {p, q, b, c}) r a)
    (hb : Relation.ReflTransGen (Avoids G {p, q, a, c}) r b)
    (hc : Relation.ReflTransGen (Avoids G {p, q, a, b}) r c) : False := by
  classical
  have e₁ := over_path (D := D) hpb hqb hpc hqc ha
  have e₂ := over_path (D := D) hpa hqa hpc hqc hb
  have e₃ := over_path (D := D) hpa hqa hpb hqb hc
  have f₁ := over_contacts (D := D) hpb hqb hpc hqc hpq hpa hab hac hqa.ne'
  have f₂ := over_contacts (D := D) hpa hqa hpc hqc hpq hpb hab.symm hbc hqb.ne'
  have f₃ := over_contacts (D := D) hpa hqa hpb hqb hpq hpc hac.symm hbc.symm hqc.ne'
  have g {a b : V} (ha : G.Adj p a) (hb : G.Adj p b) (hab : a ≠ b) :
      (if D.Before p a b then 1 else 0) + (if D.Before p b a then 1 else 0) = 1 := by
    by_cases h : D.Before p a b
    · rw [ite_eq_left h, ite_eq_right fun h' => before_irrefl p a (before_trans h h')]
    · rw [ite_eq_right h, ite_eq_left ((before_total ha hb hab.symm).resolve_left h)]
  have g₁ := g hpa hpb hab
  have g₂ := g hpa hpc hac
  have g₃ := g hpb hpc hbc
  omega

/-- In finite bar drawings a link off `p a q b` rules out contact order `a, z, b, z'` at `p`. -/
theorem not_separated [Finite V] (D : BarDrawing G) {p q a b z z' : V} (hpq : p ≠ q)
    (hpa : G.Adj p a) (hpb : G.Adj p b) (hqa : G.Adj q a) (hqb : G.Adj q b) (hz : G.Adj p z)
    (hz' : G.Adj p z') (hzq : z ≠ q) (hzq' : z' ≠ q)
    (h : Relation.ReflTransGen (Avoids G {p, q, a, b}) z z') (h₁ : D.pos p a < D.pos p z)
    (h₂ : D.pos p z < D.pos p b) (h₃ : D.pos p b < D.pos p z') : False := by
  classical
  have ne {v w : V} (h : D.pos p v < D.pos p w) : w ≠ v := fun e => by
    rw [e] at h
    exact lt_irrefl _ h
  have e := over_path (D := D) hpa hqa hpb hqb h
  have f₁ := over_contacts (D := D) hpa hqa hpb hqb hpq hz (ne h₁) (ne h₂).symm hzq
  have f₂ := over_contacts (D := D) hpa hqa hpb hqb hpq hz' (ne (h₁.trans (h₂.trans h₃))) (ne h₃)
    hzq'
  rw [ite_eq_left ((pos_lt_iff hpa hz).mp h₁),
    ite_eq_right fun h => h₂.not_gt ((pos_lt_iff hpb hz).mpr h)] at f₁
  rw [ite_eq_left ((pos_lt_iff hpa hz').mp (h₁.trans (h₂.trans h₃))),
    ite_eq_left ((pos_lt_iff hpb hz').mp h₃)] at f₂
  omega

end BarDrawing

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Internal
