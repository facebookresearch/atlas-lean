/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueWidth.Internal.Chains
import Mathlib.Basic.Finite.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# From chains to expressions

Internal module for the reduction from SAT to CLIQUE-WIDTH. `generated_of_hasChain`: when two
cliques have a chain of width `K` and the first has at least one and at most `K` vertices, their
tripled graph is the value of a `(K + 3)`-expression.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueWidth.Internal

open Finset SimpleGraph Relation

/-! ### Expressions inside a fixed graph -/

section Builds

variable {U Γ : Type} {k : ℕ} {e : Γ ≃ Fin k} {T T' : SimpleGraph U} {X Y : Set U} {L L' : U → Γ}

-- The part of `T` on `X`, labelled by `L`, is empty or the value of an expression.
private def Builds (e : Γ ≃ Fin k) (T : SimpleGraph U) (X : Set U) (L : U → Γ) : Prop :=
  X = ∅ ∨ ∃ (W : Type) (H : SimpleGraph W) (l : W → Fin k) (f : W → U), Generated k W H l ∧
    Function.Injective f ∧ Set.range f = X ∧ (∀ x y, H.Adj x y ↔ T.Adj (f x) (f y)) ∧
    ∀ x, l x = e (L (f x))

private theorem Builds.congr (h : Builds e T X L)
    (hT : ∀ x ∈ X, ∀ y ∈ X, T.Adj x y ↔ T'.Adj x y) (hL : ∀ x ∈ X, L x = L' x) :
    Builds e T' X L' := by
  obtain h | ⟨W, H, l, f, hg, hf, rfl, hH, hl⟩ := h
  · exact .inl h
  · exact .inr ⟨W, H, l, f, hg, hf, rfl,
      fun x y => (hH x y).trans (hT _ ⟨x, rfl⟩ _ ⟨y, rfl⟩), fun x => by rw [hl, hL _ ⟨x, rfl⟩]⟩

private theorem builds_single (x : U) : Builds e T {x} L :=
  .inr ⟨Unit, ⊥, fun _ => e (L x), fun _ => x, .vertex _, Function.injective_of_subsingleton _,
    by simp, by simp, fun _ => rfl⟩

private theorem Builds.union (h : Builds e T X L) (h' : Builds e T Y L)
    (hd : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y) (hn : ∀ x ∈ X, ∀ y ∈ Y, ¬ T.Adj x y) :
    Builds e T (X ∪ Y) L := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simpa using h'
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simpa using h
  obtain ⟨W, H, l, f, hg, hf, rfl, hH, hl⟩ := h.resolve_left hX.ne_empty
  obtain ⟨W', H', l', f', hg', hf', rfl, hH', hl'⟩ := h'.resolve_left hY.ne_empty
  refine .inr ⟨_, _, _, Sum.elim f f', .union hg hg', ?_, Set.Sum.elim_range f f', ?_, ?_⟩
  · rintro (x | x) (y | y) hxy
    · exact congrArg Sum.inl (hf hxy)
    · exact (hd _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy).elim
    · exact (hd _ ⟨y, rfl⟩ _ ⟨x, rfl⟩ hxy.symm).elim
    · exact congrArg Sum.inr (hf' hxy)
  · rintro (x | x) (y | y)
    · simpa using hH x y
    · simpa using hn _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    · simpa using fun a => hn _ ⟨y, rfl⟩ _ ⟨x, rfl⟩ a.symm
    · simpa using hH' x y
  · rintro (x | x)
    · exact hl x
    · exact hl' x

private theorem Builds.join (h : Builds e T X L) {i j : Γ} (hij : i ≠ j) :
    Builds e (T ⊔ fromRel fun x y => L x = i ∧ L y = j) X L := by
  obtain h | ⟨W, H, l, f, hg, hf, rfl, hH, hl⟩ := h
  · exact .inl h
  refine .inr ⟨W, _, l, f, .join (e i) (e j) (e.injective.ne hij) hg, hf, rfl, fun x y => ?_, hl⟩
  simp only [sup_adj, fromRel_adj, hH, hl, e.injective.eq_iff, hf.ne_iff]

private theorem Builds.relabel [DecidableEq Γ] (h : Builds e T X L) (i j : Γ) :
    Builds e T X fun x => if L x = i then j else L x := by
  obtain h | ⟨W, H, l, f, hg, hf, rfl, hH, hl⟩ := h
  · exact .inl h
  refine .inr ⟨W, H, _, f, .relabel (e i) (e j) hg, hf, rfl, hH, fun x => ?_⟩
  rw [apply_ite e, hl]
  simp only [e.injective.eq_iff]

-- Add a vertex with a new label whose neighbours are the vertices labelled `i` or `i'`.
private theorem Builds.add [DecidableEq U] (h : Builds e T X L) {p : U} (hp : p ∉ X)
    {m i i' : Γ} (hm : ∀ x ∈ X, L x ≠ m) (hi : i ≠ m) (hi' : i' ≠ m)
    (hN : ∀ x ∈ X, T.Adj p x ↔ L x = i ∨ L x = i') :
    Builds e T (insert p X) (Function.update L p m) := by
  let T₀ : SimpleGraph U :=
    { Adj := fun x y => T.Adj x y ∧ x ≠ p ∧ y ≠ p
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have ne {x} (hx : x ∈ X) : x ≠ p := fun h => hp (h ▸ hx)
  have old {x} (hx : x ∈ X) : Function.update L p m x = L x := Function.update_of_ne (ne hx) _ _
  have new : Function.update L p m p = m := Function.update_self _ _ _
  have h₁ : Builds e T₀ X (Function.update L p m) := h.congr
    (fun x hx y hy => ⟨fun a => ⟨a, ne hx, ne hy⟩, fun a => a.1⟩) fun x hx => (old hx).symm
  have h₂ := h₁.union (builds_single p) (fun x hx y (hy : y = p) => hy ▸ ne hx)
    fun x _ y hy a => a.2.2 hy
  rw [Set.union_singleton] at h₂
  refine ((h₂.join hi).join hi').congr (fun x hx y hy => ?_) fun _ _ => rfl
  change ((T.Adj x y ∧ x ≠ p ∧ y ≠ p) ∨ _) ∨ _ ↔ _
  simp only [fromRel_adj]
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · simp
  · have := hN y hy
    simp only [new, old hy, hi.symm, hi'.symm, hm y hy, (ne hy).symm, ne_eq, not_true_eq_false,
      not_false_eq_true, false_and, and_false, true_and, and_true, false_or, this]
  · have := hN x hx
    simp only [new, old hx, hi.symm, hi'.symm, hm x hx, ne hx, ne_eq, not_true_eq_false,
      not_false_eq_true, and_false, true_and, and_true, false_or, or_false, T.adj_comm x, this]
  · simp only [old hx, old hy, hm x hx, hm y hy, ne hx, ne hy, ne_eq, not_false_eq_true, and_true,
      and_false, or_false]

end Builds

/-! ### Building the tripled graph vertex by vertex -/

section Placed

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {K k : ℕ}
  {e : Fin K ⊕ Fin 3 ≃ Fin k} {c : V → Fin K} {M Act : Finset V} {u v : V}

-- An active center carries a label of its own. Everything else carries the first spare label.
private def lab (c : V → Fin K) (Act : Finset V) : V ⊕ V × V × Fin 3 → Fin K ⊕ Fin 3
  | .inl u => if u ∈ Act then .inl (c u) else .inr 0
  | .inr _ => .inr 0

-- The centers in `M` with their leaves, except the leaves towards neighbours outside `M`.
private def placed (G : SimpleGraph V) (M : Finset V) : Set (V ⊕ V × V × Fin 3) :=
  {x | x.elim (· ∈ M) fun p => p.1 ∈ M ∧ (p.2.1 ∈ M ∨ ¬ G.Adj p.1 p.2.1)}

-- The placed part together with `u`, its leaves numbered by `J`, and the leaves joined to those.
private def partly (G : SimpleGraph V) (M : Finset V) (u : V) (J : Finset (V × Fin 3)) :
    Set (V ⊕ V × V × Fin 3) :=
  {x | x.elim (fun w => w ∈ M ∨ w = u) fun p =>
    (p.1 ∈ M ∧ (p.2.1 ∈ M ∨ ¬ G.Adj p.1 p.2.1)) ∨
      (p.1 = u ∧ p.2 ∈ J ∧ (p.2.1 ∈ M ∨ ¬ G.Adj u p.2.1)) ∨
      (p.2.1 = u ∧ (p.1, p.2.2) ∈ J ∧ p.1 ∈ M ∧ G.Adj u p.1)}

omit [DecidableEq V] in
private theorem placed_inl {w : V} : .inl w ∈ placed G M ↔ w ∈ M := Iff.rfl

omit [DecidableEq V] in
private theorem placed_inr {a b : V} {i : Fin 3} :
    .inr (a, b, i) ∈ placed G M ↔ a ∈ M ∧ (b ∈ M ∨ ¬ G.Adj a b) := Iff.rfl

omit [DecidableEq V] in
private theorem partly_inl {J : Finset (V × Fin 3)} {w : V} :
    .inl w ∈ partly G M u J ↔ w ∈ M ∨ w = u := Iff.rfl

omit [DecidableEq V] in
private theorem partly_inr {J : Finset (V × Fin 3)} {a b : V} {i : Fin 3} :
    .inr (a, b, i) ∈ partly G M u J ↔ (a ∈ M ∧ (b ∈ M ∨ ¬ G.Adj a b)) ∨
      (a = u ∧ (b, i) ∈ J ∧ (b ∈ M ∨ ¬ G.Adj u b)) ∨ (b = u ∧ (a, i) ∈ J ∧ a ∈ M ∧ G.Adj u a) :=
  Iff.rfl

private theorem lab_eq_inl {x : V ⊕ V × V × Fin 3} (hc : Set.InjOn c Act) (hu : u ∈ Act) :
    lab c Act x = .inl (c u) ↔ x = .inl u := by
  rcases x with w | p
  · by_cases hw : w ∈ Act
    · simp only [lab, hw, ite_true, Sum.inl.injEq]
      exact ⟨fun h => hc hw hu h, congrArg c⟩
    · simp only [lab, hw, ite_false, reduceCtorEq, Sum.inl.injEq, false_iff]
      rintro rfl
      exact hw hu
  · simp [lab]

private theorem lab_ne_inr {x : V ⊕ V × V × Fin 3} {i : Fin 3} (hi : i ≠ 0) :
    lab c Act x ≠ .inr i := by
  rcases x with w | p
  · simp only [lab]
    split <;> simp [hi.symm]
  · simpa [lab] using hi.symm

variable {X : Set (V ⊕ V × V × Fin 3)}

-- Add a leaf of `u` with no other neighbour so far, and give it the second spare label.
private theorem Builds.leaf (h : Builds e (triple G) X (lab c Act)) (hu : u ∈ Act)
    (hc : Set.InjOn c Act) {i : Fin 3} (hX : .inr (u, v, i) ∉ X)
    (hX' : G.Adj u v → .inr (v, u, i) ∉ X) :
    Builds e (triple G) (insert (.inr (u, v, i)) X)
      (Function.update (lab c Act) (.inr (u, v, i)) (.inr 1)) := by
  refine h.add (i := .inl (c u)) (i' := .inl (c u)) hX (fun _ _ => lab_ne_inr (by decide))
    (by simp) (by simp) fun x hx => ?_
  rw [or_self, lab_eq_inl hc hu]
  rcases x with w | p
  · exact ⟨fun h => congrArg Sum.inl (show u = w from h).symm, fun h => (Sum.inl.inj h).symm⟩
  · refine ⟨fun h => ?_, fun h => by simp at h⟩
    have hp : p = (v, u, i) := h.1
    exact (hX' h.2 (hp ▸ hx)).elim

-- Add a leaf of `u` whose only neighbour is `u`.
private theorem Builds.pendant (h : Builds e (triple G) X (lab c Act)) (hu : u ∈ Act)
    (hc : Set.InjOn c Act) {i : Fin 3} (hX : .inr (u, v, i) ∉ X) (hn : ¬ G.Adj u v) :
    Builds e (triple G) (insert (.inr (u, v, i)) X) (lab c Act) := by
  refine ((h.leaf hu hc hX fun a => (hn a).elim).relabel (.inr 1) (.inr 0)).congr
    (fun _ _ _ _ => Iff.rfl) fun x hx => ?_
  by_cases hp : x = .inr (u, v, i)
  · subst hp
    simp [lab]
  · rw [Function.update_of_ne hp, ite_eq_right (lab_ne_inr (by decide))]

-- Add one of the three paths between the centers `u` and `v`.
private theorem Builds.path (h : Builds e (triple G) X (lab c Act)) (hu : u ∈ Act) (hv : v ∈ Act)
    (hc : Set.InjOn c Act) {i : Fin 3} (hX : .inr (u, v, i) ∉ X) (hX' : .inr (v, u, i) ∉ X)
    (a : G.Adj u v) :
    Builds e (triple G) (insert (.inr (v, u, i)) (insert (.inr (u, v, i)) X)) (lab c Act) := by
  have hne : (.inr (v, u, i) : V ⊕ V × V × Fin 3) ≠ .inr (u, v, i) := by simp [a.ne']
  have h₂ := (h.leaf hu hc hX fun _ => hX').add (p := .inr (v, u, i)) (m := .inr 2)
    (i := .inl (c v)) (i' := .inr 1) (by
      rintro (hx | hx)
      · exact hne hx
      · exact hX' hx) (by
      intro x _
      by_cases hp : x = .inr (u, v, i)
      · subst hp
        rw [Function.update_self]
        simp
      · rw [Function.update_of_ne hp]
        exact lab_ne_inr (by decide)) (by simp) (by simp) (by
      intro x _
      by_cases hp : x = .inr (u, v, i)
      · subst hp
        rw [Function.update_self]
        simpa using show (triple G).Adj (.inr (v, u, i)) (.inr (u, v, i)) from ⟨rfl, a.symm⟩
      · rw [Function.update_of_ne hp, lab_eq_inl hc hv, or_iff_left (lab_ne_inr (by decide))]
        rcases x with w | p
        · exact ⟨fun h => congrArg Sum.inl (show v = w from h).symm,
            fun h => (Sum.inl.inj h).symm⟩
        · refine ⟨fun h => ?_, fun h => by simp at h⟩
          exact (hp (congrArg Sum.inr (show p = (u, v, i) from h.1))).elim)
  refine ((h₂.relabel (.inr 1) (.inr 0)).relabel (.inr 2) (.inr 0)).congr
    (fun _ _ _ _ => Iff.rfl) fun x hx => ?_
  by_cases hp : x = .inr (v, u, i)
  · subst hp
    simp [lab]
  by_cases hp' : x = .inr (u, v, i)
  · subst hp'
    simp [lab, Function.update_of_ne hne.symm]
  · rw [Function.update_of_ne hp, Function.update_of_ne hp',
      ite_eq_right (lab_ne_inr (by decide)), ite_eq_right (lab_ne_inr (by decide))]

-- Introduce `u` when its neighbours met so far are all active.
private theorem Builds.intro [Finite V] (h : Builds e (triple G) (placed G M) (lab c Act))
    (hu : u ∉ M) (hM : Act ⊆ M) (hn : ∀ v ∈ M, G.Adj u v → v ∈ Act)
    (hc : Set.InjOn c ↑(insert u Act)) :
    Builds e (triple G) (placed G (insert u M)) (lab c (insert u Act)) := by
  have := Fintype.ofFinite V
  have hu' : u ∉ Act := fun h => hu (hM h)
  have start : Builds e (triple G) (partly G M u ∅) (lab c (insert u Act)) := by
    have old (x) (hx : x ≠ .inl u) : lab c Act x = lab c (insert u Act) x := by
      rcases x with w | p
      · have : w ≠ u := fun h => hx (congrArg Sum.inl h)
        simp [lab, this]
      · rfl
    have h₁ := h.add (p := .inl u) (m := .inl (c u)) (i := .inr 1) (i' := .inr 1) hu
      (fun x hx hl => by
        have hxu : x ≠ .inl u := fun h => hu (placed_inl.mp (h ▸ hx))
        rw [old x hxu, lab_eq_inl hc (mem_insert_self _ _)] at hl
        exact hxu hl) (by simp) (by simp) fun x hx => by
          rw [or_self, iff_false_right (lab_ne_inr (by decide))]
          rcases x with w | ⟨a, b, i⟩
          · exact fun h => h
          · rintro (rfl : a = u)
            exact hu (placed_inr.mp hx).1
    have hs : insert (.inl u) (placed G M) = partly G M u ∅ := by
      ext x
      rcases x with w | ⟨a, b, i⟩
      · simp [placed_inl, partly_inl, or_comm]
      · simp [placed_inr, partly_inr]
    rw [← hs]
    refine h₁.congr (fun _ _ _ _ => Iff.rfl) fun x _ => ?_
    by_cases hx : x = .inl u
    · subst hx
      simp [lab]
    · rw [Function.update_of_ne hx, old x hx]
  have go (J : Finset (V × Fin 3)) :
      Builds e (triple G) (partly G M u J) (lab c (insert u Act)) := by
    induction J using Finset.induction_on with
    | empty => exact start
    | insert q J hq ih =>
      obtain ⟨v, i⟩ := q
      by_cases a : G.Adj u v
      · have a' := a.symm
        have hne := a.ne
        by_cases hv : v ∈ M
        · convert ih.path (i := i) (by simp) (mem_insert_of_mem (hn v hv a)) hc
            (by rw [partly_inr]; grind) (by rw [partly_inr]; grind) a using 1
          ext x
          rcases x with w | ⟨x, y, j⟩
          · simp [partly_inl]
          · simp only [Set.mem_insert_iff, Sum.inr.injEq, Prod.mk.injEq, partly_inr, mem_insert]
            grind
        · convert ih using 1
          ext x
          rcases x with w | ⟨x, y, j⟩
          · simp [partly_inl]
          · simp only [partly_inr, mem_insert, Prod.mk.injEq]
            grind
      · convert ih.pendant (v := v) (i := i) (by simp) hc (by rw [partly_inr]; grind) a using 1
        ext x
        rcases x with w | ⟨x, y, j⟩
        · simp [partly_inl]
        · simp only [Set.mem_insert_iff, Sum.inr.injEq, Prod.mk.injEq, partly_inr, mem_insert]
          grind
  convert go univ using 1
  ext x
  rcases x with w | ⟨x, y, j⟩
  · simp [placed_inl, partly_inl, or_comm]
  · simp only [placed_inr, partly_inr, mem_insert, mem_univ, true_and]
    have h₁ : ¬ G.Adj u u := G.irrefl
    have h₂ := G.adj_comm x y
    grind

-- Give up the labels of the active vertices in `D`.
private theorem Builds.forget (h : Builds e (triple G) X (lab c Act)) (hc : Set.InjOn c Act)
    (D : Finset V) : Builds e (triple G) X (lab c (Act \ D)) := by
  induction D using Finset.induction_on with
  | empty => simpa using h
  | insert u D _ ih =>
    by_cases hu : u ∈ Act \ D
    · have hc' : Set.InjOn c ↑(Act \ D) := hc.mono (coe_subset.mpr sdiff_subset)
      refine (ih.relabel (.inl (c u)) (.inr 0)).congr (fun _ _ _ _ => Iff.rfl) fun x _ => ?_
      by_cases hx : x = .inl u
      · subst hx
        simp only [lab_eq_inl hc' hu, ite_true]
        simp [lab]
      · rw [ite_eq_right (mt (lab_eq_inl hc' hu).mp hx)]
        rcases x with w | p
        · have hw : w ≠ u := fun h => hx (congrArg Sum.inl h)
          simp [lab, hw]
        · rfl
    · rwa [sdiff_insert, erase_eq_of_notMem hu]

end Placed

/-! ### Following a chain -/

section Chain

-- The part met so far is built with `K` own labels, all but the active vertices having given
-- theirs up.
private def Reached {V : Type} [DecidableEq V] (K : ℕ) (G : SimpleGraph V) (M Act : Finset V) :
    Prop :=
  ∃ c : V → Fin K, Set.InjOn c Act ∧
    Builds (finSumFinEquiv (m := K) (n := 3)) (triple G) (placed G M) (lab c Act)

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {K : ℕ} {M Act : Finset V}

private theorem Reached.forget (h : Reached K G M Act) {Act' : Finset V} (hs : Act' ⊆ Act) :
    Reached K G M Act' := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc.mono hs, ?_⟩
  simpa [inter_eq_right.mpr hs] using h.forget hc (Act \ Act')

private theorem Reached.intro [Finite V] (h : Reached K G M Act) (hM : Act ⊆ M) {u : V}
    (hu : u ∉ M) (hn : ∀ v ∈ M, G.Adj u v → v ∈ Act) (hk : Act.card < K) :
    Reached K G (insert u M) (insert u Act) := by
  obtain ⟨c, hc, h⟩ := h
  have hlt : (Act.image c).card < (univ : Finset (Fin K)).card := by
    simpa using card_image_le.trans_lt hk
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hlt
  have old {w : V} (hw : w ∈ Act) : Function.update c u i w = c w :=
    Function.update_of_ne (fun h : w = u => hu (h ▸ hM hw)) _ _
  have hc' : Set.InjOn (Function.update c u i) ↑(insert u Act) := by
    rw [coe_insert, Set.injOn_insert (fun h => hu (hM h))]
    refine ⟨fun w hw w' hw' he => hc hw hw' (by rwa [old hw, old hw'] at he), ?_⟩
    rintro ⟨w, hw, he⟩
    rw [Function.update_self, old hw] at he
    exact hi (he ▸ mem_image_of_mem c hw)
  refine ⟨_, hc', (h.congr (fun _ _ _ _ => Iff.rfl) fun x _ => ?_).intro hu hM hn hc'⟩
  rcases x with w | p
  · by_cases hw : w ∈ Act
    · simp [lab, hw, old hw]
    · simp [lab, hw]
  · rfl

private theorem Reached.introAll [Finite V] (h : Reached K G M Act) (hM : Act ⊆ M) (D : Finset V)
    (hD : ∀ u ∈ D, u ∉ M) (hn : ∀ u ∈ D, ∀ v ∈ M, G.Adj u v → v ∈ Act)
    (hk : D.card + Act.card ≤ K) : Reached K G (D ∪ M) (D ∪ Act) := by
  induction D using Finset.induction_on with
  | empty => simpa using h
  | insert u D hu ih =>
    rw [card_insert_of_notMem hu] at hk
    rw [insert_union, insert_union]
    refine (ih (fun v hv => hD v (mem_insert_of_mem hv)) (fun v hv => hn v (mem_insert_of_mem hv))
      (by omega)).intro (union_subset_union_right hM) ?_ (fun v hv a => ?_) ?_
    · rw [mem_union, not_or]
      exact ⟨hu, hD u (mem_insert_self _ _)⟩
    · exact (mem_union.mp hv).elim (mem_union_left _) fun hv =>
        mem_union_right _ (hn u (mem_insert_self _ _) v hv a)
    · have := card_union_le D Act
      omega

variable {A B : Type} [Fintype A] {r : A → B → Prop}

private theorem reached_chain [Nonempty A] [Finite B] [DecidableEq A] [DecidableEq B]
    (hA : Fintype.card A ≤ K) {S : Finset B} (h : ReflTransGen (Step r K) ∅ S) :
    Reached K (twoCliques r) ((univ : Finset A).disjSum S) ((outer r S).disjSum S) := by
  induction h with
  | refl =>
    have h₀ : Reached K (twoCliques r) ∅ ∅ := by
      refine ⟨fun _ => ⟨0, Fintype.card_pos.trans_le hA⟩, by simp, .inl ?_⟩
      ext x
      rcases x with w | ⟨a, b, i⟩
      · simp [placed_inl]
      · simp [placed_inr]
    have := h₀.introAll Subset.rfl (univ.disjSum ∅) (by simp) (by simp) (by simpa using hA)
    rw [union_empty] at this
    exact this.forget (disjSum_mono_left _ (subset_univ _))
  | @tail S S' _ hs ih =>
    obtain ⟨hs, hk⟩ := hs
    have h₁ := ih.introAll (disjSum_mono_left _ (subset_univ _))
      ((∅ : Finset A).disjSum (S' \ S)) (by
        rintro (a | b) hb
        · simp at hb
        · simpa using (mem_sdiff.mp (inr_mem_disjSum.mp hb)).2) (by
        rintro (a | b) hb v hv ad
        · simp at hb
        rcases v with a | b'
        · exact inl_mem_disjSum.mpr (mem_outer.mpr
            ⟨b, (mem_sdiff.mp (inr_mem_disjSum.mp hb)).2, ad⟩)
        · exact inr_mem_disjSum.mpr (inr_mem_disjSum.mp hv)) (by
        rw [card_disjSum, card_disjSum, card_empty, card_sdiff_of_subset hs]
        have := card_le_card hs
        omega)
    have grow (Q : Finset A) : (∅ : Finset A).disjSum (S' \ S) ∪ Q.disjSum S = Q.disjSum S' := by
      ext x
      rcases x with a | b
      · simp
      · have := @hs b
        rw [mem_union, inr_mem_disjSum, inr_mem_disjSum, inr_mem_disjSum, mem_sdiff]
        tauto
    rw [grow, grow] at h₁
    refine h₁.forget (disjSum_mono_left _ fun a ha => ?_)
    obtain ⟨b, hb, hr⟩ := mem_outer.mp ha
    exact mem_outer.mpr ⟨b, fun h => hb (hs h), hr⟩

theorem generated_of_hasChain [Nonempty A] [Fintype B] (hA : Fintype.card A ≤ K)
    (h : HasChain r K) : ∃ (W : Type) (H : SimpleGraph W) (l : W → Fin (K + 3)),
      Generated (K + 3) W H l ∧ Nonempty (triple (twoCliques r) ≃g H) := by
  classical
  obtain ⟨c, _, hc⟩ := reached_chain hA h
  have full : placed (twoCliques r) ((univ : Finset A).disjSum (univ : Finset B)) = Set.univ := by
    ext x
    rcases x with (w | w) | ⟨a | a, b | b, i⟩ <;> simp [placed_inl, placed_inr]
  rw [full] at hc
  obtain ⟨a⟩ := ‹Nonempty A›
  have ne : (Set.univ : Set ((A ⊕ B) ⊕ (A ⊕ B) × (A ⊕ B) × Fin 3)) ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨.inl (.inl a), trivial⟩
  obtain ⟨W, H, l, f, hg, hf, hr, hH, _⟩ := hc.resolve_left ne
  let e := Equiv.ofBijective f ⟨hf, Set.range_eq_univ.mp hr⟩
  refine ⟨W, H, l, hg, ⟨⟨e.symm, fun {x y} => ?_⟩⟩⟩
  rw [hH]
  change (triple (twoCliques r)).Adj (e (e.symm x)) (e (e.symm y)) ↔ _
  rw [e.apply_symm_apply, e.apply_symm_apply]

end Chain

end MetaMathlibExt.Complexity.NPComplete.CliqueWidth.Internal
