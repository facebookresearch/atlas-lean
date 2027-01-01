/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma

/-!
# Pasting square tilings

Use a successor function with four-element orbits. It need only be specified on the
vertices the piece is to cover. This permits pasting along a set of common terminals
provided exactly one piece covers each of them.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar

open Finset

@[expose] public section

/-- Four-step rotation along edges within a given active set of vertices. The function
is unconstrained outside the active set. -/
def Rotates {V : Type} (G : SimpleGraph V) (A : V → Prop) (f : V → V) : Prop :=
  ∀ x, A x → A (f x) ∧ G.Adj x (f x) ∧ f (f x) ≠ x ∧ f (f (f (f x))) = x

/-- A partial square tiling of the active vertices, not necessarily by induced cycles. -/
def tiled {V : Type} (G : SimpleGraph V) (active : V → Prop) : Prop :=
  ∃ next : V → V, Rotates G active next

variable {V : Type} {G : SimpleGraph V} {A : V → Prop} {f : V → V}

/-- A four-step rotation is injective on its active vertices. -/
theorem Rotates.inj (h : Rotates G A f) {u v : V} (hu : A u) (hv : A v)
    (he : f u = f v) : u = v := by
  rw [← (h _ hu).2.2.2, ← (h _ hv).2.2.2, he]

/-- Transport a tiling forward along an injection. It is enough that the image of every
used edge is an edge of the target graph. -/
theorem tiled.image {X : Type} (ι : X → V) (hi : Function.Injective ι)
    {S : X → Prop} (g : X → X)
    (h : ∀ x, S x → S (g x) ∧ G.Adj (ι x) (ι (g x)) ∧
      g (g x) ≠ x ∧ g (g (g (g x))) = x) : tiled G (fun y => ∃ x, S x ∧ ι x = y) := by
  refine ⟨Function.extend ι (ι ∘ g) id, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  simp only [hi.extend_apply, Function.comp_apply, ne_eq, hi.eq_iff]
  exact ⟨⟨_, (h x hx).1, rfl⟩, (h x hx).2⟩

/-- Paste tilings when the constituent active sets cover exactly the target and
no point is active in two different pieces. -/
theorem tiled.glue {I : Type} (s : I → V → Prop) (localTiles : ∀ i, tiled G (s i))
    (cover : ∀ x, A x ↔ ∃ i, s i x)
    (apart : ∀ i j x, s i x → s j x → i = j) : tiled G A := by
  classical
  choose next step using localTiles
  let g (x : V) := if h : ∃ i, s i x then next h.choose x else x
  have eq (i : I) (x : V) (hx : s i x) : g x = next i x := by
    have he : ∃ j, s j x := ⟨i, hx⟩
    rw [show g x = next he.choose x from dite_eq_left he, apart _ i _ he.choose_spec hx]
  refine ⟨g, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := (cover x).mp hx
  have h₁ := step i x hi
  have h₂ := step i _ h₁.1
  have h₃ := step i _ h₂.1
  rw [eq i x hi, eq i _ h₁.1, eq i _ h₂.1, eq i _ h₃.1]
  exact ⟨(cover _).mpr ⟨i, h₁.1⟩, h₁.2⟩

/-- A closed active subset of a tiling can be viewed on a smaller graph whose injection
reflects all the successor edges used by this subset. -/
theorem Rotates.pull {X : Type} (h : Rotates G A f) {H : SimpleGraph X}
    (ι : X → V) (hi : Function.Injective ι) (S : X → Prop) (ha : ∀ x, S x → A (ι x))
    (step : ∀ x, S x → ∃ y, S y ∧ H.Adj x y ∧ ι y = f (ι x)) : tiled H S := by
  classical
  have he (x : X) : ∃ y, S x → S y ∧ H.Adj x y ∧ ι y = f (ι x) := by
    by_cases hx : S x
    · obtain ⟨y, hy⟩ := step x hx; exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun hh => (hx hh).elim⟩
  choose g hg using he
  refine ⟨g, fun x hx => ?_⟩
  have h₁ := hg _ hx
  have h₂ := hg _ h₁.1
  have h₃ := hg _ h₂.1
  have h₄ := hg _ h₃.1
  refine ⟨h₁.1, h₁.2.1, ?_, hi ?_⟩
  · intro e
    have hq := h₂.2.2
    rw [h₁.2.2, e] at hq
    exact (h _ (ha x hx)).2.2.1 hq.symm
  · rw [h₄.2.2, h₃.2.2, h₂.2.2, h₁.2.2, (h _ (ha x hx)).2.2.2]

/-- The active cardinality of a square tiling of a finite graph is a multiple of four. -/
theorem tiled.four_dvd [Fintype V] [DecidablePred A] (h : tiled G A) :
    4 ∣ (univ.filter A).card := by
  classical
  obtain ⟨f, hf⟩ := h
  let B := fun x => ({x, f x, f (f x), f (f (f x))} : Finset V)
  let s := univ.filter A
  have turn (x) (hx : A x) : B (f x) = B x := by
    unfold B
    rw [(hf x hx).2.2.2]
    ext y; simp only [mem_insert, mem_singleton]; tauto
  have hc (x) (hx : A x) : (s.filter (fun y => B y = B x)) = B x := by
    have h₁ := (hf x hx).1
    have h₂ := (hf _ h₁).1
    have h₃ := (hf _ h₂).1
    ext y
    rw [mem_filter]
    constructor
    · intro h
      rw [← h.2]; exact mem_insert_self _ _
    · intro hy
      simp only [B, mem_insert, mem_singleton] at hy
      simp only [s, mem_filter, mem_univ, true_and]
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨hx, rfl⟩
      · exact ⟨h₁, turn _ hx⟩
      · exact ⟨h₂, (turn _ h₁).trans (turn _ hx)⟩
      · exact ⟨h₃, (turn _ h₂).trans ((turn _ h₁).trans (turn _ hx))⟩
  have hmap : Set.MapsTo B (s : Set V) (↑(s.image B) : Set (Finset V)) :=
    fun x hx => mem_image_of_mem B hx
  rw [card_eq_sum_card_fiberwise hmap]
  apply dvd_sum
  intro u hu
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  have h₀ := (mem_filter.mp hx).2
  have h₁ := (hf _ h₀).1
  have h₂ := (hf _ h₁).1
  have h₃ := hf _ (hf _ h₂).1
  change 4 ∣ (s.filter _).card
  rw [hc x h₀]
  have hlast := h₃.2.1.ne
  rw [(hf x h₀).2.2.2] at hlast
  have eq : (B x).card = 4 := card_eq_four.mpr
    ⟨_, _, _, _, (hf _ h₀).2.1.ne, (hf _ h₀).2.2.1.symm, hlast.symm,
      (hf _ h₁).2.1.ne, (hf _ h₁).2.2.1.symm, (hf _ h₂).2.1.ne, rfl⟩
  rw [eq]

/-- Gluing data for graphs with terminals. Distinct pieces overlap only at terminals;
two terminals of a piece cannot be adjacent or have a common neighbor. -/
structure Family (G : SimpleGraph V) (I C : Type) (X : I → Type) where
  localGraph : (i : I) → SimpleGraph (X i ⊕ C)
  put : (i : I) → X i ⊕ C → V
  inj : ∀ i, Function.Injective (put i)
  cover : ∀ x, ∃ i u, put i u = x
  separate : ∀ i j, i ≠ j → ∀ u v, put i u = put j v →
    (∃ c, u = .inr c) ∧ ∃ d, v = .inr d
  edges : ∀ x y, G.Adj x y ↔ ∃ i u v, put i u = x ∧ put i v = y ∧ (localGraph i).Adj u v
  noEdge : ∀ i c d, ¬(localGraph i).Adj (.inr c) (.inr d)
  noFork : ∀ i c d u, (localGraph i).Adj (.inr c) u → (localGraph i).Adj (.inr d) u → c = d

namespace Family

variable {I C : Type} {X : I → Type} (F : Family G I C X)

/-- Exactly one of the pieces containing each terminal claims that terminal. -/
def Matched (b : I → C → Bool) : Prop :=
  (∀ i c, ∃ j d, F.put i (.inr c) = F.put j (.inr d) ∧ b j d = true) ∧
    ∀ i c j d, F.put i (.inr c) = F.put j (.inr d) → b i c = true → b j d = true → i = j

/-- All internal vertices and the terminals assigned to piece `i`. -/
def Claims (b : I → C → Bool) (i : I) : X i ⊕ C → Prop :=
  Sum.elim (fun _ : X i => True) (fun c => b i c = true)

private theorem interior_edge {i : I} {u v : X i ⊕ C} (he : (F.localGraph i).Adj u v)
    {c} (hu : u = .inr c) {j : I} {w} (hv : F.put i v = F.put j w) : i = j := by
  by_contra h
  obtain ⟨d, hd⟩ := (F.separate i j h v w hv).1
  subst u v
  exact F.noEdge _ _ _ he

private theorem same_actor (g : V → V) (h : Rotates G (fun _ => True) g)
    (act : V → I) (u v : (x : V) → X (act x) ⊕ C)
    (hu : ∀ x, F.put (act x) (u x) = x) (hv : ∀ x, F.put (act x) (v x) = g x)
    (he : ∀ x, (F.localGraph (act x)).Adj (u x) (v x)) (x : V) : act x = act (g x) := by
  by_contra e
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := F.separate _ _ e _ _ ((hv x).trans (hu _).symm)
  have e₁ := F.interior_edge (he x).symm ha
    ((hu x).trans (((hv (g (g (g x)))).trans (h x trivial).2.2.2).symm))
  have e₂ := F.interior_edge (he (g x)) hb ((hv (g x)).trans (hu _).symm)
  have e₃ : act (g (g (g x))) ≠ act (g (g x)) := fun eq => e (e₁.trans (eq.trans e₂.symm))
  obtain ⟨⟨d, hd⟩, _⟩ := F.separate _ _ e₃ _ _ ((hu _).trans (hv (g (g x))).symm)
  have fork : (F.localGraph (act x)).Adj (.inr d) (u x) := by
    have aux (i : I) (p q : X i ⊕ C) (ei : i = act x) (ep : p = .inr d)
        (eq : F.put i q = x) (hed : (F.localGraph i).Adj p q) :
        (F.localGraph (act x)).Adj (.inr d) (u x) := by
      subst i p
      rwa [F.inj _ (eq.trans (hu x).symm)] at hed
    exact aux _ _ _ e₁.symm hd ((hv _).trans (h x trivial).2.2.2) (he _)
  have hg : (F.localGraph (act x)).Adj (.inr a) (u x) := by rw [← ha]; exact (he x).symm
  have ad := F.noFork _ _ _ _ hg fork
  have eq : g (g (g x)) = g x := by
    rw [← hu (g (g (g x))), hd, ← ad]
    exact (congrArg (fun i => F.put i (.inr a)) e₁.symm).trans (by rw [← ha, hv])
  exact (h _ trivial).2.2.1 eq

/-- Every square of a tiling stays in one piece, so a global tiling is equivalent to
local ones that agree on which piece covers each common terminal. -/
theorem tiled_iff : tiled G (fun _ => True) ↔
    ∃ b : I → C → Bool, F.Matched b ∧ ∀ i, tiled (F.localGraph i) (Claims (X := X) b i) := by
  classical
  constructor
  · rintro ⟨g, h⟩
    choose act u v hu hv he using fun x => (F.edges x (g x)).mp (h _ trivial).2.1
    have hs := F.same_actor g h act u v hu hv he
    let b := fun i c => decide (act (F.put i (.inr c)) = i)
    have hc (i) (a : X i ⊕ C) : Claims (X := X) b i a ↔ act (F.put i a) = i := by
      rcases a with a | a
      · refine iff_of_true trivial ?_
        by_contra hn
        obtain ⟨_, ⟨c, eq⟩⟩ := F.separate _ _ hn _ _ (hu (F.put i (.inl a)))
        cases eq
      · exact decide_eq_true_iff
    refine ⟨b, ⟨?_, ?_⟩, ?_⟩
    · intro i c
      let x := F.put i (.inr c)
      by_cases hi : act x = i
      · exact ⟨i, c, rfl, decide_eq_true hi⟩
      obtain ⟨⟨d, hd⟩, _⟩ := F.separate _ _ hi _ _ (hu x)
      refine ⟨act x, d, ?_, ?_⟩
      · rw [← hd, hu]
      · apply decide_eq_true
        rw [← hd, hu]
    · intro i c j d heq hi hj
      exact (of_decide_eq_true hi).symm.trans ((congrArg act heq).trans (of_decide_eq_true hj))
    · intro i
      apply h.pull (F.put i) (F.inj i) _ (fun _ _ => trivial)
      intro a ha
      let x := F.put i a
      have eq : act x = i := (hc _ _).mp ha
      have aux (j : I) (p q : X j ⊕ C) (ej : j = i) (ep : F.put j p = x)
          (eq' : F.put j q = g x) (had : (F.localGraph j).Adj p q) :
          ∃ y, Claims (X := X) b i y ∧ (F.localGraph i).Adj a y ∧ F.put i y = g x := by
        subst j
        refine ⟨q, (hc _ _).mpr ?_, ?_, eq'⟩
        · rw [eq', ← hs, eq]
        · rwa [← F.inj _ ep]
      exact aux _ _ _ eq (hu x) (hv x) (he x)
  · rintro ⟨b, ⟨hc, hs⟩, ht⟩
    let own (i : I) (x : V) := ∃ u, Claims (X := X) b i u ∧ F.put i u = x
    refine tiled.glue own ?_ ?_ ?_
    · intro i
      obtain ⟨g, hg⟩ := ht i
      refine tiled.image _ (F.inj i) g (fun x hx => ⟨(hg _ hx).1, ?_, (hg _ hx).2.2⟩)
      exact (F.edges _ _).mpr ⟨i, x, g x, rfl, rfl, (hg x hx).2.1⟩
    · intro x
      refine iff_of_true trivial ?_
      obtain ⟨i, u, rfl⟩ := F.cover x
      rcases u with v | c
      · exact ⟨i, .inl v, trivial, rfl⟩
      obtain ⟨j, d, heq, hb⟩ := hc i c
      exact ⟨j, .inr d, hb, heq.symm⟩
    · rintro i j x ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
      by_contra hn
      obtain ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩ := F.separate _ _ hn _ _ heq.symm
      exact hn (hs _ _ _ _ heq.symm hu hv)

end Family

end

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar
