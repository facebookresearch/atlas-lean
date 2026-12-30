/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitMultiTrackIntervalRecognitionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Hardness of recognizing unit multi-track interval graphs

Reduce from 3-COLOR via nonconstant words on `d` colors. Two adjacent anchors with `2d - 1`
private leaves each force all their common neighbors onto one track, between the anchors.
A clause center must therefore reach each of its ports on a track other than its anchor track.
There are two slots per track. With `2d - 1` independent ports this excludes exactly constant
words. We use several copies of each symbol to get independent ports even for repeated symbols.

For each graph edge we include every word obeyed by every proper coloring of that edge. This
forces a common palette and three Boolean flags per nonisolated vertex: not all three are false,
and adjacent vertices have no true flag in common. The set of word templates depends only on `d`.

The bit conversion follows `CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverHardness`, using
`GraphColoring.Transducer.convF` and padding the converted graph with isolated vertices.

Source for the result: M. Jiang, *Recognizing d-interval graphs and d-track interval graphs*,
Algorithmica 66 (2013), 541–563, doi:10.1007/s00453-012-9651-5 (not read; unverified);
V. Ardévol Martínez, R. Rizzi, F. Sikora and S. Vialette, *Recognizing unit multiple interval
graphs is hard*, Discrete Applied Mathematics 360 (2025), 258–274, doi:10.1016/j.dam.2024.09.011,
Section 1 (arXiv:2309.11908) (not read; unverified). The construction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiTrackIntervalRecognition

open TrackIntervalGraphRecognition (WellFormed Graph TrackIntervalGraphRecognitionInstance)
open Cslib.Complexity.Karp
open Finset

noncomputable section

private abbrev Index (d : ℕ) := Fin (2 * d - 1)
private abbrev Slot (d : ℕ) := Fin d × Bool

private inductive Node (X Y I : Type) where
  | pole (x : X) (b : Bool)
  | leaf (x : X) (b : Bool) (i : I)
  | hub (y : Y)
  | port (y : Y) (i : I)
  deriving DecidableEq, Fintype

open Node

variable {d : ℕ} {X Y I : Type}

-- For every symbol the two anchors and all its ports form a clique. An inactive
-- clause has an isolated center, so the vertex set does not depend on the input edges.
private def links (f : Y → I → X) (active : Y → Prop) : Node X Y I → Node X Y I → Prop
  | pole x _, pole z _ => x = z
  | pole x b, leaf z a _ | leaf z a _, pole x b => x = z ∧ b = a
  | pole x _, port y i | port y i, pole x _ => x = f y i
  | hub y, port z _ | port z _, hub y => y = z ∧ active y
  | port y i, port z k => f y i = f z k
  | _, _ => False

private def near (a b : ℝ) : Prop := a ≤ b + 1 ∧ b ≤ a + 1

private theorem near_inter (a b : ℝ) :
    (Set.Icc a (a + 1) ∩ Set.Icc b (b + 1)).Nonempty ↔ near a b := by
  constructor
  · rintro ⟨z, ⟨h, h'⟩, k, k'⟩
    exact ⟨h.trans k', k.trans h'⟩
  · rintro ⟨h, k⟩
    exact ⟨max a b, ⟨le_max_left _ _, max_le (by linarith) k⟩,
      le_max_right _ _, max_le h (by linarith)⟩

private def Model (d : ℕ) (r : X → X → Prop) : Prop :=
  ∃ l : X → Fin d → ℝ, ∀ a b, a ≠ b → (r a b ↔ ∃ j, near (l a j) (l b j))

private def side (a b : ℝ) : Bool := decide (a ≤ b)

private theorem same_side {a b c : ℝ} (hb : near a b) (hc : near a c)
    (h : side a b = side a c) : near b c := by
  simp only [side, decide_eq_decide] at h
  unfold near at *
  rcases hb with ⟨_, _⟩
  rcases hc with ⟨_, _⟩
  by_cases e : a ≤ b
  · have := h.mp e
    constructor <;> linarith
  · have := mt h.mpr e
    constructor <;> linarith

private theorem slots_injective {l : I → Fin d → ℝ} {a : Fin d → ℝ} {t : I → Fin d}
    {b : ℝ → ℝ → Bool} (hb : ∀ {x y z}, near x y → near x z → b x y = b x z → near y z)
    (h : ∀ i, near (a (t i)) (l i (t i)))
    (ind : ∀ i k, i ≠ k → ∀ j, ¬near (l i j) (l k j)) :
    Function.Injective (fun i => (t i, b (a (t i)) (l i (t i)))) := by
  intro i k e
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  rw [← e₁] at e₂
  by_contra ne
  exact ind i k ne _ (hb (h i) (e₁.symm ▸ h k) e₂)

-- Count the mate as one more leaf. Replacing it by a port cannot change the
-- occupied slot, since the original assignment used every slot exactly once.
private theorem last_slot (hd : 2 ≤ d) {a p : Fin d → ℝ} {l : Option (Index d) → Fin d → ℝ}
    (h : ∀ i, ∃ j, near (a j) (l i j))
    (ind : ∀ i k, i ≠ k → ∀ j, ¬near (l i j) (l k j))
    (avoid : ∀ i j, ¬near (l (some i) j) (p j))
    {j k : Fin d} (hj : near (a j) (l none j)) (hk : near (a k) (p k)) :
    j = k ∧ (a j ≤ l none j → a j ≤ p j) ∧ (l none j ≤ a j → p j ≤ a j) := by
  choose t ht using h
  have unique (b : ℝ → ℝ → Bool) (hb : ∀ {x y z}, near x y → near x z → b x y = b x z → near y z) :
      j = k ∧ b (a j) (l none j) = b (a k) (p k) := by
    let u : Option (Index d) → Fin d := fun i => i.elim j (fun r => t (some r))
    have hu (i) : near (a (u i)) (l i (u i)) := by
      cases i
      · exact hj
      · exact ht _
    let g (i) := (u i, b (a (u i)) (l i (u i)))
    have hinj : Function.Injective g := slots_injective hb hu ind
    have hc : Fintype.card (Option (Index d)) = Fintype.card (Slot d) := by
      simp [Slot, Index]; omega
    obtain ⟨i, hi⟩ := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, hc⟩ |>.2
      (k, b (a k) (p k))
    cases i with
    | none => exact Prod.mk.inj hi
    | some i =>
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj hi
      rw [← e₁] at e₂ hk
      exact (avoid i _ (hb (hu _) hk e₂)).elim
  obtain ⟨rfl, h₁⟩ := unique side same_side
  have h₂ := (unique (fun x y => side (-x) (-y)) (by
    intro x y z hy hz he
    have := same_side (a := -x) (b := -y) (c := -z) (by unfold near at *; constructor <;> linarith)
      (by unfold near at *; constructor <;> linarith) he
    unfold near at *
    constructor <;> linarith)).2
  simp only [side, neg_le_neg_iff, decide_eq_decide] at h₁ h₂
  exact ⟨rfl, h₁.mp, h₂.mp⟩

private theorem other_slots (c : Fin d) :
    #{s : Slot d | s.1 ≠ c} = (d - 1) * 2 := by
  have he : ({s : Slot d | s.1 ≠ c} : Finset _) = (univ.erase c) ×ˢ (univ : Finset Bool) := by
    ext s
    simp
  rw [he]
  simp

private def Varies (w : I → X) : Prop := ∀ c, ∃ i, w i ≠ c

private theorem choose_slots (hd : 2 ≤ d) {w : Index d → Fin d} (hw : Varies w) :
    ∃ t : Index d → Slot d, Function.Injective t ∧ ∀ i, (t i).1 ≠ w i := by
  let can (i) : Finset (Slot d) := {s | s.1 ≠ w i}
  suffices ∀ u : Finset (Index d), #u ≤ #(u.biUnion can) by
    obtain ⟨t, ht, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' can).mp this
    exact ⟨t, ht, fun i => (mem_filter.mp (h i)).2⟩
  intro u
  by_cases hu : u = univ
  · subst u
    have he : univ.biUnion can = univ := by
      apply eq_univ_of_forall
      intro s
      obtain ⟨i, hi⟩ := hw s.1
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, Ne.symm hi⟩⟩
    rw [he]
    simp [Slot, Index]; omega
  by_cases hempty : u = ∅
  · simp [hempty]
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hempty
  refine le_trans ?_ (card_le_card (subset_biUnion_of_mem can hi))
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ u, hu⟩)
  simp only [card_univ, Index, Fintype.card_fin] at hlt
  rw [show #(can i) = _ from other_slots (w i)]
  omega

private theorem extract (hd : 2 ≤ d) {f : Y → Index d → X} {active : Y → Prop}
    (model : Model d (links f active)) :
    ∃ c : X → Fin d, ∀ y, active y → Function.Injective (f y) → Varies (c ∘ f y) := by
  obtain ⟨l, hl⟩ := model
  have pair (x : X) : ∃ j, near (l (pole x false) j) (l (pole x true) j) :=
    (hl _ _ (by simp)).mp (by simp [links])
  choose c hc using pair
  have trap (y : Y) (i : Index d) (b : Bool) :
      let x := f y i
      let j := c x
      let a := l (pole x b) j
      let z := l (pole x (!b)) j
      let p := l (port y i) j
      (a ≤ z → a ≤ p) ∧ (z ≤ a → p ≤ a) := by
    let x := f y i
    let v : Option (Index d) → Node X Y (Index d) := fun r => r.elim (pole x (!b)) (leaf x b)
    have hj : near (l (pole x b) (c x)) (l (v none) (c x)) := by
      cases b
      · exact hc x
      · exact (hc x).symm
    obtain ⟨k, hk⟩ := (hl (pole x b) (port y i) (by simp)).mp (by simp [links, x])
    refine (last_slot (l := l ∘ v) hd ?_ ?_ ?_ hj hk).2
    · intro r
      apply (hl (pole x b) (v r) (by cases r <;> simp [v])).mp
      cases r <;> simp [links, v]
    · intro r s hrs j e
      have ne : v r ≠ v s := by
        intro he
        apply hrs
        cases r <;> cases s <;> cases he <;> rfl
      have h := (hl _ _ ne).mpr ⟨j, e⟩
      cases r <;> cases s <;> simp [links, v] at h hrs
    · intro r j e
      have h := (hl (leaf x b r) (port y i) (by simp)).mpr ⟨j, e⟩
      exact h
  refine ⟨c, fun y hy inj t => ?_⟩
  by_contra! hall
  have arm (i : Index d) : ∃ j, near (l (hub y) j) (l (port y i) j) :=
    (hl _ _ (by simp)).mp (by simp [links, hy])
  choose u hu using arm
  have miss (i) : u i ≠ t := by
    intro e
    let j := c (f y i)
    have eq : u i = j := e.trans (hall i).symm
    have h := hu i
    rw [eq] at h
    have avoid (b) : ¬near (l (hub y) j) (l (pole (f y i) b) j) := fun he =>
      (hl (hub y) (pole (f y i) b) (by simp)).mpr ⟨j, he⟩
    have h₁ := avoid false
    have h₂ := avoid true
    have h₃ := hc (f y i)
    have h₄ := trap y i false
    have h₅ := trap y i true
    simp only [Bool.not_false, Bool.not_true, j, near] at h h₁ h₂ h₃ h₄ h₅
    grind
  have inj' := slots_injective (l := fun i => l (port y i)) same_side hu (by
    intro i k ne j h
    exact inj.ne ne ((hl (port y i) (port y k) (by simp [ne])).mpr ⟨j, h⟩))
  have hcard := card_le_card_of_injOn (s := univ) (t := {s : Slot d | s.1 ≠ t}) _
    (fun i _ => mem_filter.mpr ⟨mem_univ _, miss i⟩) inj'.injOn
  rw [other_slots, card_univ, Fintype.card_fin] at hcard
  omega

-- Coordinates in half units. Each block gets its own piece of the real line.
private abbrev Block (X Y I : Type) := (X × Bool) ⊕ Y ⊕ Node X Y I

private def touch (a b : X × Fin 7) : Prop :=
  a.1 = b.1 ∧ a.2.val ≤ b.2.val + 2 ∧ b.2.val ≤ a.2.val + 2

private theorem coordinate [Finite X] :
    ∃ g : X × Fin 7 → ℝ, ∀ a b, near (g a) (g b) ↔ touch a b := by
  let := Fintype.ofFinite X
  let n (x) := (Fintype.equivFin X x).val
  refine ⟨fun a => ((10 * n a.1 + a.2.val : ℕ) : ℝ) / 2, ?_⟩
  rintro ⟨x, i⟩ ⟨y, j⟩
  have h (a b : ℕ) : (a : ℝ) / 2 ≤ (b : ℝ) / 2 + 1 ↔ a ≤ b + 2 := by
    rw [show (b : ℝ) / 2 + 1 = (↑(b + 2 : ℕ) : ℝ) / 2 by push_cast; ring,
      div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast Iff.rfl
  have e : x = y ↔ n x = n y := by simp [n, Fin.val_inj]
  simp only [near, touch, h, e]
  omega

private def wing (c : X → Fin d) (x : X) (j : Fin d) (b : Bool) : X × Bool :=
  (x, if j = c x then false else b)

private def layout (f : Y → I → X) (c : X → Fin d) (s : X → Bool → I → Slot d)
    (t : Y → I → Slot d) (active : Y → Prop) [DecidablePred active] (j : Fin d) :
    Node X Y I → Block X Y I × Fin 7
  | pole x b => (.inl (wing c x j b), if b then 4 else 2)
  | leaf x b i => if (s x b i).1 = j then
      (.inl (wing c x j b), if b then (if (s x b i).2 then 6 else 2)
        else (if (s x b i).2 then 4 else 0))
    else (.inr (.inr (leaf x b i)), 0)
  | hub y => (.inr (.inl y), 2)
  | port y i => if j = c (f y i) then (.inl (f y i, false), 3)
    else if active y ∧ (t y i).1 = j then (.inr (.inl y), if (t y i).2 then 4 else 0)
    else (.inr (.inr (port y i)), 0)

-- Checking the layout one track at a time, distinct slots around the same
-- center put their leaves two units apart. On an anchor track only the two
-- outward slots may be used, leaving the midpoint free for the ports.
private theorem layout_sound {active : Y → Prop} [DecidablePred active]
    {f : Y → I → X} {c : X → Fin d} {s : X → Bool → I → Slot d} {t : Y → I → Slot d}
    (hs : ∀ x b, Function.Injective (s x b))
    (hside : ∀ x b i, (s x b i).1 = c x → (s x b i).2 = b)
    (ht : ∀ y, active y → Function.Injective (t y) ∧ ∀ i, (t y i).1 ≠ c (f y i))
    {a b : Node X Y I} (ne : a ≠ b) (j : Fin d)
    (h : touch (layout f c s t active j a) (layout f c s t active j b)) : links f active a b := by
  have same (x b i k) (h₁ : (s x b i).1 = j) (h₂ : (s x b k).1 = j)
      (h₃ : (s x b i).2 = (s x b k).2) : i = k := hs x b (Prod.ext (h₁.trans h₂.symm) h₃)
  have rival (y i k) (hy : active y) (h₁ : (t y i).1 = j) (h₂ : (t y k).1 = j)
      (h₃ : (t y i).2 = (t y k).2) : i = k := (ht y hy).1 (Prod.ext (h₁.trans h₂.symm) h₃)
  cases a <;> cases b <;> simp only [layout, touch, links, wing] at h ⊢ <;>
    (try split_ifs at h) <;> simp at h ne ⊢ <;> grind

private theorem realize [Finite X] [Finite Y] (hd : 2 ≤ d) {f : Y → Index d → X}
    {active : Y → Prop} (c : X → Fin d) (valid : ∀ y, active y → Varies (c ∘ f y)) :
    Model d (links f active) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have leaves (x : X) (b : Bool) : ∃ s : Index d → Slot d,
      Function.Injective s ∧ ∀ i, (s i).1 = c x → (s i).2 = b := by
    let a := (univ : Finset (Slot d)).erase (c x, !b)
    let e : Index d ≃ ↥a := Fintype.equivOfCardEq (by simp [a, Index, Slot, Nat.mul_comm])
    refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i hi => ?_⟩
    have hn := (mem_erase.mp (e i).property).1
    cases b <;> cases h : (e i).val.2 <;> first | rfl | exact (hn (Prod.ext hi h)).elim
  choose s hs hside using leaves
  have st (y : Y) : ∃ t : Index d → Slot d, active y →
      Function.Injective t ∧ ∀ i, (t i).1 ≠ c (f y i) := by
    by_cases h : active y
    · obtain ⟨t, ht⟩ := choose_slots hd (valid y h)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨fun _ => (⟨0, by omega⟩, false), fun hy => (h hy).elim⟩
  choose t ht using st
  obtain ⟨g, hg⟩ := coordinate (X := Block X Y (Index d))
  let p := layout f c s t active
  refine ⟨fun v j => g (p j v), ?_⟩
  intro a b ne
  simp only [hg]
  constructor
  · intro h
    cases a <;> cases b <;> simp only [links] at h
    case pole.pole x b z a => subst z; exact ⟨c x, by cases b <;> cases a <;>
      simp [p, layout, wing, touch]⟩
    case pole.leaf x b z a i =>
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨(s x b i).1, by cases h : (s x b i).2 <;> cases b <;> simp [p, layout, touch, h]⟩
    case leaf.pole z a i x b =>
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨(s x b i).1, by cases h : (s x b i).2 <;> cases b <;> simp [p, layout, touch, h]⟩
    case pole.port x b y i | port.pole y i x b =>
      subst x
      exact ⟨c (f y i), by cases b <;> simp [p, layout, wing, touch]⟩
    case hub.port y z i | port.hub z i y =>
      obtain ⟨rfl, hy⟩ := h
      exact ⟨(t y i).1, by cases h : (t y i).2 <;> simp [p, layout, touch, hy, (ht y hy).2 i, h]⟩
    case port.port y i z k => exact ⟨c (f z k), by simp [p, layout, touch, h]⟩
  · exact fun ⟨j, h⟩ => layout_sound hs hside ht ne j h

/-! ### Encoding a proper coloring by clauses -/

-- A role is either a global palette symbol or a flag at one end of the edge.
private abbrev Role (d : ℕ) := Fin d ⊕ Bool × Fin 3
private abbrev Name (d : ℕ) := Fin d ⊕ Fin 3
private abbrev Copy (d : ℕ) := Fin (d * (2 * d - 1))
private abbrev Label (d : ℕ) := Name d × Copy d

private def value (hd : 2 ≤ d) (a b : Fin 3) : Role d → Fin d
  | .inl p => p
  | .inr (r, i) => if (if r then b else a) = i then ⟨0, by omega⟩ else ⟨1, by omega⟩

-- All clauses satisfied by every proper coloring of one edge. This is a fixed
-- finite set, independent of both the input graph and its number of vertices.
private abbrev Test (hd : 2 ≤ d) :=
  {w : Index d → Role d // ∀ a b, a ≠ b → Varies (value hd a b ∘ w)} × (Index d → Copy d)

private def symbol [Zero X] (u v : X) : Role d → Name d × X × X
  | .inl p => (.inl p, 0, 0)
  | .inr (r, i) => (.inr i, if r then v else u, 0)

private def lookup [Zero X] {hd : 2 ≤ d} (y : Test hd × X × X) (i : Index d) :
    Label d × X × X :=
  let a := symbol y.2.1 y.2.2 (y.1.1.val i)
  ((a.1, y.1.2 i), a.2)

private def system [Zero X] (hd : 2 ≤ d) (E : X → X → Prop) :=
  links (lookup (X := X) (hd := hd)) (fun y => E y.2.1 y.2.2)

private theorem of_coloring [Zero X] [Finite X] (hd : 2 ≤ d) (E : X → X → Prop)
    (c : X → Fin 3) (hc : ∀ u v, E u v → c u ≠ c v) : Model d (system hd E) := by
  classical
  let col (z : Label d × X × X) : Fin d := match z.1.1 with
    | .inl p => p
    | .inr i => if c z.2.1 = i then ⟨0, by omega⟩ else ⟨1, by omega⟩
  apply realize hd col
  rintro ⟨⟨w, g⟩, u, v⟩ h p
  obtain ⟨i, hi⟩ := w.property (c u) (c v) (hc u v h) p
  refine ⟨i, ?_⟩
  simp only [Function.comp_apply, lookup] at hi ⊢
  rcases he : w.val i with j | ⟨b, j⟩
  · simpa [he, col, symbol, value] using hi
  · cases b <;> simpa [he, col, symbol, value] using hi

-- Extract a frequent color of each symbol and enough copies of that color to
-- witness any single clause using distinct ports with distinct labels.
private theorem frequent (hd : 2 ≤ d) (f : Copy d → Fin d) :
    ∃ c, ∃ g : Index d ↪ Copy d, ∀ i, f (g i) = c := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨c, hc⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f (n := 2 * d - 1)
    (by simp [Copy])
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Index d) ≤ Fintype.card ↥({i | f i = c} : Finset (Copy d)) by
      rw [Fintype.card_coe, Fintype.card_fin]; exact hc)
  exact ⟨c, g.trans (Function.Embedding.subtype _), fun i => (mem_filter.mp (g i).property).2⟩

private theorem constraints [Zero X] (hd : 2 ≤ d) {E : X → X → Prop}
    (model : Model d (system hd E)) :
    ∃ f : Name d × X × X → Fin d, ∀ u v, E u v → ∀ p q r : Role d,
      (∀ a b, a ≠ b → ∀ z, value hd a b p = z → value hd a b q = z → value hd a b r ≠ z) →
      ∀ z, f (symbol u v p) = z → f (symbol u v q) = z → f (symbol u v r) ≠ z := by
  obtain ⟨c, hc⟩ := extract hd model
  choose f g hg using fun x : Name d × X × X => frequent hd fun i => c ((x.1, i), x.2)
  refine ⟨f, fun u v huv p q r valid z hp hq hr => ?_⟩
  let w (i : Index d) := if i.val = 0 then p else if i.val = 1 then q else r
  have hw (a b : Fin 3) (h : a ≠ b) : Varies (value hd a b ∘ w) := by
    intro t
    by_contra! bad
    apply valid a b h t
    · exact bad ⟨0, by omega⟩
    · exact bad ⟨1, by omega⟩
    · exact bad ⟨2, by omega⟩
  let y : Test hd × X × X := (⟨⟨w, hw⟩, fun i => g (symbol u v (w i)) i⟩, u, v)
  have inj : Function.Injective (lookup y) := by
    intro i j he
    have he₁ := congrArg (fun t => (t.1.1, t.2)) he
    have he₂ := congrArg (fun t => t.1.2) he
    change symbol u v (w i) = symbol u v (w j) at he₁
    change g (symbol u v (w i)) i = g (symbol u v (w j)) j at he₂
    rw [he₁] at he₂
    exact (g _).injective he₂
  obtain ⟨i, hi⟩ := hc y huv inj z
  apply hi
  exact (hg (symbol u v (w i)) i).trans (by unfold w; split_ifs <;> assumption)

-- The global symbols exhaust the palette. A vertex's three flags then use
-- just the first two colors and are not all false. Adjacent vertices cannot
-- both have the same true flag, so choose any true flag as the vertex color.
private theorem to_coloring [Zero X] (hd : 2 ≤ d) {E : X → X → Prop}
    (model : Model d (system hd E)) : ∃ c : X → Fin 3, ∀ u v, E u v → c u ≠ c v := by
  classical
  obtain ⟨f, hf⟩ := constraints hd model
  let yes : Fin d := ⟨0, by omega⟩
  let no : Fin d := ⟨1, by omega⟩
  let pal (p : Fin d) := f (.inl p, 0, 0)
  let flag (x : X) (i : Fin 3) := f (.inr i, x, 0)
  let pick (x) := if h : ∃ i, flag x i = pal yes then h.choose else (0 : Fin 3)
  refine ⟨pick, fun u v huv => ?_⟩
  specialize hf u v huv
  have inj : Function.Injective pal := by
    intro i j e
    by_contra ne
    exact hf (.inl i) (.inl j) (.inl j) (fun _ _ _ _ h k =>
      (ne (h.trans k.symm)).elim) _ e rfl rfl
  have sur := (Finite.injective_iff_surjective.mp inj)
  have has (r : Bool) : ∃ i, flag (if r then v else u) i = pal yes := by
    by_contra! hn
    have allNo (i) : flag (if r then v else u) i = pal no := by
      obtain ⟨p, hp⟩ := sur (flag (if r then v else u) i)
      by_cases e : p = no
      · exact hp.symm.trans (congrArg pal e)
      have hy : p ≠ yes := fun h => hn i (hp.symm.trans (congrArg pal h))
      exfalso
      apply hf (.inr (r, i)) (.inl p) (.inl p) _ (pal p) hp.symm rfl rfl
      intro a b _ z h k _
      simp only [value] at h k
      rw [← k] at h
      split_ifs at h <;> first | exact hy h.symm | exact e h.symm
    apply hf (.inr (r, 0)) (.inr (r, 1)) (.inr (r, 2)) _ (pal no) (allNo 0) (allNo 1)
      (allNo 2)
    intro a b _ z h k m
    simp only [value] at h k m
    generalize (if r then b else a) = i at h k m
    fin_cases i <;> simp [Fin.ext_iff] at h k m <;> omega
  have selected (x) (h : ∃ i, flag x i = pal yes) : flag x (pick x) = pal yes := by
    simp only [pick, dite_eq_left h]
    exact h.choose_spec
  intro he
  have right := selected v (has true)
  rw [← he] at right
  apply hf (.inr (false, pick u)) (.inr (true, pick u)) (.inl yes) _ (pal yes)
    (selected u (has false)) right rfl
  intro a b hab z h k m
  simp only [value, Bool.false_eq_true, ↓reduceIte, yes] at h k m
  split_ifs at h k <;> simp only [Fin.ext_iff] at h k m <;> omega

/-! ### Writing simple graphs on a grid of fixed finite tags -/

private abbrev Cell (T A : Type) := T × A × A
private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

variable {T : Type} [Fintype T] {n : ℕ}

private def cells (T : Type) [Fintype T] (n : ℕ) : List (Cell T ℕ) :=
  (univ : Finset T).toList.product ((List.range n).product (List.range n))

private def number (n : ℕ) (p : Cell T ℕ) :=
  p.2.2 + n * p.2.1 + n * n * (Fintype.equivFin T p.1).val

private def index (T : Type) [Fintype T] (n : ℕ) :
    Cell T (Fin n) ≃ Fin (Fintype.card T * (n * n)) :=
  ((Fintype.equivFin T).prodCongr finProdFinEquiv).trans finProdFinEquiv

private def raw (p : Cell T (Fin n)) : Cell T ℕ := (p.1, p.2.1.val, p.2.2.val)

private theorem raw_mem (p : Cell T (Fin n)) : raw p ∈ cells T n := by simp [cells, raw]

private theorem of_mem {a : Cell T ℕ} (h : a ∈ cells T n) :
    ∃ p : Cell T (Fin n), a = raw p := by
  obtain ⟨x, u, v⟩ := a
  obtain ⟨hu, hv⟩ := List.mem_product.mp (List.mem_product.mp h).2
  exact ⟨(x, ⟨u, List.mem_range.mp hu⟩, ⟨v, List.mem_range.mp hv⟩), rfl⟩

open Classical in
private def edgeList (n : ℕ) (r : Cell T ℕ → Cell T ℕ → Prop) : Edges :=
  (((cells T n) ×ˢ (cells T n)).filter fun p =>
    decide (number n p.1 < number n p.2 ∧ r p.1 p.2)).map fun p => (number n p.1, number n p.2)

private def grid (n : ℕ) (r : Cell T ℕ → Cell T ℕ → Prop) : TrackIntervalGraphRecognitionInstance :=
  (Fintype.card T * (n * n), edgeList n r)

private theorem mem_grid {r : Cell T ℕ → Cell T ℕ → Prop} {a b : ℕ} :
    (a, b) ∈ edgeList n r ↔ a < b ∧ ∃ p q : Cell T (Fin n),
      (index T n p).val = a ∧ (index T n q).val = b ∧ r (raw p) (raw q) := by
  simp only [edgeList, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨h, lt, hr⟩, rfl, rfl⟩
    obtain ⟨hx, hy⟩ := List.mem_product.mp h
    obtain ⟨p, rfl⟩ := of_mem hx
    obtain ⟨q, rfl⟩ := of_mem hy
    exact ⟨lt, p, q, rfl, rfl, hr⟩
  · rintro ⟨lt, p, q, rfl, rfl, hr⟩
    exact ⟨(raw p, raw q), ⟨List.mem_product.mpr ⟨raw_mem _, raw_mem _⟩, lt, hr⟩, rfl, rfl⟩

private theorem grid_wf (n : ℕ) (r : Cell T ℕ → Cell T ℕ → Prop) : WellFormed (grid n r) := by
  have hn : (cells T n).Nodup := (nodup_toList _).product
    (List.nodup_range.product List.nodup_range)
  have hi (a b : Cell T ℕ) (ha : a ∈ cells T n) (hb : b ∈ cells T n)
      (h : number n a = number n b) : a = b := by
    obtain ⟨p, rfl⟩ := of_mem ha
    obtain ⟨q, rfl⟩ := of_mem hb
    exact congrArg raw ((index T n).injective (Fin.ext h))
  constructor
  · apply List.Nodup.map_on _ ((hn.product hn).filter _)
    intro x hx y hy he
    obtain ⟨h₁, h₂⟩ := List.mem_product.mp (List.mem_filter.mp hx).1
    obtain ⟨h₃, h₄⟩ := List.mem_product.mp (List.mem_filter.mp hy).1
    exact Prod.ext (hi _ _ h₁ h₃ (congrArg Prod.fst he)) (hi _ _ h₂ h₄ (congrArg Prod.snd he))
  · rintro ⟨a, b⟩ h
    obtain ⟨lt, p, q, rfl, rfl, _⟩ := mem_grid.mp h
    exact ⟨(index T n p).isLt, (index T n q).isLt, lt.ne, fun h => lt_asymm lt (mem_grid.mp h).1⟩

private theorem grid_model {r : Cell T ℕ → Cell T ℕ → Prop} {r' : X → X → Prop}
    (e : Cell T (Fin n) ≃ X) (hr : ∀ p q, r (raw p) (raw q) ↔ r' (e p) (e q))
    (hs : ∀ a b, r' a b → r' b a) :
    UnitMultiTrackIntervalRecognitionFeasible d (grid n r) ↔ Model d r' := by
  let g := index T n
  have mem (p q) : ((g p).val, (g q).val) ∈ edgeList n r ↔
      (g p).val < (g q).val ∧ r' (e p) (e q) := by
    rw [mem_grid]
    constructor
    · rintro ⟨lt, x, y, hx, hy, h⟩
      have : x = p := g.injective (Fin.ext hx)
      have : y = q := g.injective (Fin.ext hy)
      subst x y
      exact ⟨lt, (hr _ _).mp h⟩
    · exact fun h => ⟨h.1, p, q, rfl, rfl, (hr _ _).mpr h.2⟩
  let k := e.symm.trans g
  have adj (a b) (h : a ≠ b) : (Graph (grid n r)).Adj (k a) (k b) ↔ r' a b := by
    have ne := k.injective.ne h
    have nval := Fin.val_ne_of_ne ne
    change (k a ≠ k b ∧ (((k a).val, (k b).val) ∈ edgeList n r ∨
      ((k b).val, (k a).val) ∈ edgeList n r)) ↔ _
    rw [and_iff_right ne]
    simp only [k, Equiv.trans_apply, mem, e.apply_symm_apply]
    rcases lt_or_gt_of_ne nval with lt | lt
    · exact ⟨fun h => h.elim And.right (fun h => hs _ _ h.2), fun h => Or.inl ⟨lt, h⟩⟩
    · exact ⟨fun h => h.elim And.right (fun h => hs _ _ h.2), fun h => Or.inr ⟨lt, hs _ _ h⟩⟩
  unfold UnitMultiTrackIntervalRecognitionFeasible IsUnitMultiTrackIntervalGraph Model
  simp only [near_inter]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l ∘ k, fun a b h => (adj a b h).symm.trans (hl _ _ (k.injective.ne h))⟩
  · rintro ⟨l, hl⟩
    refine ⟨l ∘ k.symm, ?_⟩
    intro u v h
    obtain ⟨a, rfl⟩ := k.surjective u
    obtain ⟨b, rfl⟩ := k.surjective v
    have ne : a ≠ b := fun he => h (congrArg k he)
    change _ ↔ ∃ j, near (l (k.symm (k a)) j) (l (k.symm (k b)) j)
    rw [k.symm_apply_apply, k.symm_apply_apply]
    exact (adj a b ne).trans (hl a b ne)

open Classical in
private instance instTestFintype (hd : 2 ≤ d) : Fintype (Test hd) := by unfold Test; infer_instance

private abbrev Tag (hd : 2 ≤ d) := Node (Label d) (Test hd) (Index d)

private def locate (hd : 2 ≤ d) (A : Type) :
    Cell (Tag hd) A ≃ Node (Cell (Label d) A) (Cell (Test hd) A) (Index d) where
  toFun
    | (pole x b, a) => pole (x, a) b
    | (leaf x b i, a) => leaf (x, a) b i
    | (hub y, a) => hub (y, a)
    | (port y i, a) => port (y, a) i
  invFun
    | pole x b => (pole x.1 b, x.2)
    | leaf x b i => (leaf x.1 b i, x.2)
    | hub y => (hub y.1, y.2)
    | port y i => (port y.1 i, y.2)
  left_inv := by rintro ⟨p, a⟩; cases p <;> rfl
  right_inv := by intro p; cases p <;> rfl

private def chart (hd : 2 ≤ d) (E : ℕ → ℕ → Prop) (p q : Cell (Tag hd) ℕ) :=
  system hd E (locate hd ℕ p) (locate hd ℕ q)

omit [Fintype T] in
private theorem raw_inj {p q : Cell T (Fin n)} : raw p = raw q ↔ p = q := by
  simp [raw, Prod.ext_iff, Fin.val_inj]

private theorem raw_lookup [NeZero n] {hd : 2 ≤ d} (y : Cell (Test hd) (Fin n)) (i : Index d) :
    lookup (raw y) i = raw (lookup y i) := by
  simp only [lookup, raw]
  rcases y.1.1.val i with p | ⟨b, k⟩
  · rfl
  · cases b <;> rfl

private theorem grid_system [NeZero n] (hd : 2 ≤ d) (E : ℕ → ℕ → Prop) :
    UnitMultiTrackIntervalRecognitionFeasible d (grid n (chart hd E)) ↔
      Model d (system hd (fun a b : Fin n => E a.val b.val)) := by
  classical
  apply grid_model (locate hd (Fin n))
  · rintro ⟨p, a⟩ ⟨q, b⟩
    have point {U : Type} (u : U) (a : Fin n × Fin n) :
        (u, a.1.val, a.2.val) = raw (u, a) := rfl
    cases p <;> cases q <;>
      simp only [chart, system, raw, locate, Equiv.coe_fn_mk, links] <;>
      simp only [point, raw_lookup, raw_inj]
  · intro a b
    cases a <;> cases b <;> simp [system, links] <;> grind

/-! ### Polynomial time on bit strings -/

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

-- Scan the edge-list field of the graph-coloring converter. Only its behavior
-- on canonical fields matters for correctness, not for the running-time bound.
private def samePair (a b : Bits) :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

private def present (es : Bits) (u v : ℕ) : Prop :=
  anyF samePair (delimit (bitEncode u) ++ bitEncode v) es = true

private theorem present_encode (es : Edges) (u v : ℕ) : present (bitEncode es) u v ↔
    (u, v) ∈ es := by
  unfold present
  rw [anyF_decode (Q := fun p => decide ((u, v) = p)) (bitDecode_bitEncode es)]
  · simp
  · rintro w ⟨x, y⟩ h
    obtain ⟨hx, hy⟩ := decode_pair_fields h
    have he : decodeNat (firstFrame w) = x := Option.some.inj hx
    have he' : decodeNat (afterFrame w) = y := Option.some.inj hy
    simp [samePair, he, he', decode_encodeNat]

open Classical in
private def fast (p : Bits → Prop) := IsPolyTime fun s => decide (p s)

private theorem fast_iff {p : Bits → Prop} [DecidablePred p] :
    fast p ↔ IsPolyTime fun s => decide (p s) := by
  unfold fast
  apply iff_of_eq
  congr 1
  funext s
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem fast_and {p q : Bits → Prop} (hp : fast p) (hq : fast q) :
    fast (fun s => p s ∧ q s) := by
  classical
  rw [fast_iff] at hp hq ⊢
  simpa only [Bool.decide_and] using hp.combine Bool.and hq

private theorem fast_const (p : Prop) : fast (fun _ => p) := by
  classical
  rw [fast_iff]
  simpa using polyHead (polyConst [decide p])

private theorem fast_present {es : Bits → Bits} {u v : Bits → ℕ} (hes : IsPolyTime es)
    (hu : PolyCount u) (hv : PolyCount v) : fast (fun s => present (es s) (u s) (v s)) := by
  have ht : IsPolyTime (fun s => samePair (firstFrame s) (afterFrame s)) :=
    IsPolyTime.combine Bool.and
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
  unfold present
  rw [fast_iff]
  convert polyAnyF ht (polyPack hu.binary hv.binary) hes using 2 with s
  exact Bool.eq_iff_iff.mpr decide_eq_true_iff

-- Tags are fixed within each loop. Only the two coordinates vary with the input.
private def small {U : Type} (p : Bits → Cell U ℕ) :=
  (∃ t, ∀ s, (p s).1 = t) ∧ PolyCount (fun s => (p s).2.1) ∧ PolyCount (fun s => (p s).2.2)

private theorem small_mk {U : Type} (t : U) {u v : Bits → ℕ} (hu : PolyCount u)
    (hv : PolyCount v) : small (fun s => (t, u s, v s)) := ⟨⟨t, fun _ => rfl⟩, hu, hv⟩

private theorem fast_eq {U : Type} {p q : Bits → Cell U ℕ} (hp : small p) (hq : small q) :
    fast (fun s => p s = q s) := by
  obtain ⟨⟨t, ht⟩, hu, hv⟩ := hp
  obtain ⟨⟨w, hw⟩, ha, hb⟩ := hq
  simp only [Prod.ext_iff, ht, hw]
  exact fast_and (fast_const _) (fast_and (fast_iff.mpr (hu.eq ha)) (fast_iff.mpr (hv.eq hb)))

private theorem small_lookup {hd : 2 ≤ d} (y : Test hd) (i : Index d)
    {u v : Bits → ℕ} (hu : PolyCount u) (hv : PolyCount v) :
    small (fun s => lookup (y, u s, v s) i) := by
  simp only [lookup]
  rcases y.1.val i with p | ⟨b, k⟩
  · exact small_mk ((.inl p, y.2 i) : Label d) (PolyCount.const 0) (PolyCount.const 0)
  · cases b
    · exact small_mk ((.inr k, y.2 i) : Label d) hu (PolyCount.const 0)
    · exact small_mk ((.inr k, y.2 i) : Label d) hv (PolyCount.const 0)

private theorem fast_chart (hd : 2 ≤ d) (p q : Tag hd) {es : Bits → Bits}
    {u v a b : Bits → ℕ} (hes : IsPolyTime es) (hu : PolyCount u) (hv : PolyCount v)
    (ha : PolyCount a) (hb : PolyCount b) :
    fast (fun s => chart hd (present (es s)) (p, u s, v s) (q, a s, b s)) := by
  cases p <;> cases q <;> simp only [chart, system, locate, Equiv.coe_fn_mk, links]
  all_goals
    repeat' first
      | exact fast_const _
      | apply fast_and
      | apply fast_eq
      | apply small_lookup
      | apply small_mk
      | apply fast_present
      | assumption

private theorem poly_number {m u v : Bits → ℕ} (hm : PolyCount m) (t : T)
    (hu : PolyCount u) (hv : PolyCount v) :
    PolyCount (fun s => number (m s) (t, u s, v s)) :=
  (hv.add (hm.mul hu)).add ((hm.mul hm).mul (PolyCount.const (Fintype.equivFin T t).val))

private theorem poly_cells {m : Bits → ℕ} (hm : PolyCount m)
    (g : Bits → Cell T ℕ → Bits) (h : ∀ (z : Bits → Bits) (t : T) (u v : Bits → ℕ),
      IsPolyTime z → PolyCount u → PolyCount v → IsPolyTime fun s => g (z s) (t, u s, v s)) :
    IsPolyTime fun s => (cells T (m s)).flatMap (g s) := by
  simp only [cells, List.product, List.flatMap_assoc, List.flatMap_map]
  induction (univ : Finset T).toList with
  | nil => exact polyConst []
  | cons t ts ih =>
    simp only [List.flatMap_cons]
    apply polyAppend _ ih
    apply Cslib.Complexity.PolynomialEncoding.polyFlatMapRange hm
    apply Cslib.Complexity.PolynomialEncoding.polyFlatMapRange
      (n := fun s => m (afterFrame s)) (polyAfterFrame.comp hm)
    exact h _ _ _ _ (polyAfterFrame.comp polyAfterFrame)
      (PolyCount.length (polyAfterFrame.comp polyFirstFrame)) (PolyCount.length polyFirstFrame)

open Classical in
private def block (n : ℕ) (r : Cell T ℕ → Cell T ℕ → Prop) (p q : Cell T ℕ) : Bits :=
  if number n p < number n q ∧ r p q then
    delimit (delimit (bitEncode (number n p)) ++ bitEncode (number n q)) else []

private theorem encode_edges (n : ℕ) (r : Cell T ℕ → Cell T ℕ → Prop) :
    bitEncode (edgeList n r) =
      (cells T n).flatMap fun p => (cells T n).flatMap (block n r p) := by
  classical
  have h (xs : List (Cell T ℕ × Cell T ℕ)) :
      bitEncode ((xs.filter fun p => decide (number n p.1 < number n p.2 ∧ r p.1 p.2)).map
        fun p => (number n p.1, number n p.2)) = xs.flatMap fun p => block n r p.1 p.2 := by
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      simp only [List.filter_cons, decide_eq_true_eq, List.flatMap_cons, block]
      split <;> simp only [List.map_cons, List.flatMap_cons, ih, List.nil_append] <;> rfl
  rw [edgeList, h]
  change (((cells T n).product (cells T n)).flatMap _) = _
  simp only [List.product, List.flatMap_assoc, List.flatMap_map]

private theorem poly_edges (hd : 2 ≤ d) {m : Bits → ℕ} {es : Bits → Bits}
    (hm : PolyCount m) (hes : IsPolyTime es) :
    IsPolyTime fun s => bitEncode (edgeList (m s) (chart hd (present (es s)))) := by
  classical
  simp only [encode_edges]
  apply poly_cells hm
  intro z p u v hz hu hv
  apply poly_cells (m := fun s => m (z s)) (hz.comp hm)
  intro w q a b hw ha hb
  have hn : PolyCount (fun s => m (z (w s))) := hw.comp (hz.comp hm)
  have h₁ : PolyCount (fun s => u (w s)) := hw.comp hu
  have h₂ : PolyCount (fun s => v (w s)) := hw.comp hv
  have hp := poly_number hn p h₁ h₂
  have hq := poly_number hn q ha hb
  have hlt : fast (fun s => number (m (z (w s))) (p, u (w s), v (w s)) <
      number (m (z (w s))) (q, a s, b s)) := by
    rw [fast_iff]
    exact (hp.add (PolyCount.const 1)).le hq
  have h := fast_and hlt (fast_chart hd p q (hw.comp (hz.comp hes)) h₁ h₂ ha hb)
  unfold fast at h
  convert polyIte h ((polyPack hp.binary hq.binary).comp polyDelimit) (polyConst []) using 2 with s
  simp only [block, decide_eq_true_eq, Function.comp_apply]

-- The unary graph encoding has length at least `n + 2|E|`. Padding the
-- converted graph with isolated vertices gives a bound computable in unary.
private def size (x : Bits) := x.length * 2 + 1
private def field (x : Bits) := firstFrame (afterFrame (GraphColoring.Transducer.convF x))
private def reduce (hd : 2 ≤ d) (x : Bits) :=
  bitEncode (grid (size x) (chart hd (present (field x))))

private theorem poly_reduce (hd : 2 ≤ d) : IsPolyTime (reduce hd) := by
  have hm : PolyCount size := ((PolyCount.length (f := fun x : Bits => x)
    (polyDecode polyEncode)).mul (PolyCount.const 2)).add (PolyCount.const 1)
  have he : IsPolyTime field :=
    (GraphColoring.Transducer.isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame
  exact polyPack ((PolyCount.const (Fintype.card (Tag hd))).mul (hm.mul hm)).binary
    (poly_edges hd hm he)

private theorem correct (hd : 2 ≤ d) {es : Edges} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = unitMultiTrackIntervalRecognitionDec d (reduce hd (encodeE n es)) := by
  let gs := GraphColoring.Hardness.gad n es
  let m := size (encodeE n es)
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  have bound : n + 3 * es.length ≤ m := by
    have len (xs : Edges) : 2 * xs.length ≤ (edgeBits xs).length := by
      induction xs with
      | nil => simp
      | cons e xs ih =>
        simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
        omega
    specialize len es
    simp only [m, size, encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have hgs : ∀ e ∈ gs, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨_, lt, lt', ne, _⟩ := (GraphColoring.Hardness.gad_good n es n le_rfl hr).2 e he
    exact ⟨lt, lt', ne⟩
  have he : field (encodeE n es) = bitEncode gs := by
    rw [field, GraphColoring.Hardness.convF_encodeE]
    change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode gs) ++ bitEncode (3 : ℕ)))) = _
    simp
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr,
    ← GraphColoring.Hardness.colorable_target_iff hb]
  change (edgeGraph (n + 3 * es.length) gs).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hgs, reduce, he]
  simp only [unitMultiTrackIntervalRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq, grid_wf,
    true_and]
  rw [grid_system (n := m)]
  constructor
  · rintro ⟨c, hc⟩
    exact of_coloring hd _ (fun v => c v.val) fun u v h => hc (u.val, v.val)
      ((present_encode _ _ _).mp h)
  · intro h
    obtain ⟨c, hc⟩ := to_coloring hd h
    refine ⟨fun i => if h : i < m then c ⟨i, h⟩ else 0, ?_⟩
    rintro ⟨u, v⟩ huv
    obtain ⟨hu, hv, _⟩ := hgs _ huv
    simp only [dite_eq_left (hu.trans_le bound), dite_eq_left (hv.trans_le bound)]
    exact hc ⟨u, hu.trans_le bound⟩ ⟨v, hv.trans_le bound⟩ ((present_encode _ _ _).mpr huv)

end

/-- **SAT reduces to UNIT d-TRACK INTERVAL GRAPH RECOGNITION for every fixed `d ≥ 2`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Jiang (2013); Ardévol Martínez, Rizzi, Sikora and Vialette
(2025), Section 1. -/
public theorem satDec_polyManyOneRed_unitMultiTrackIntervalRecognition (d : ℕ)
    (_hd : 2 ≤ d) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (unitMultiTrackIntervalRecognitionDec d) := by
  refine ⟨reduce _hd ∘ reduceCol, isPolyTime_reduceCol.comp (poly_reduce _hd), fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he]
  exact correct _hd hb

end MetaMathlibExt.Complexity.NPComplete.UnitMultiTrackIntervalRecognition
