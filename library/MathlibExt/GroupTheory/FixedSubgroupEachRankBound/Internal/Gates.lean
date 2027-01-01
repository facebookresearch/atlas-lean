/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Representative
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Least stretch gives train tracks

Suppose that a representative with finitely many orbits of edges stretches every edge at most by the
factor `c > 1`, for positive lengths, and that no representative with finitely many orbits of edges,
at least one, stretches every edge at most by a smaller factor, for any positive lengths. Then no
positive iterate of its derivative identifies all the edges at a vertex with trivial stabiliser, if
there is an edge at this vertex.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

variable {G : Type} [Group G]

namespace Tree

variable {V J : Type} [MulAction G V] {T : Tree G V J}

-- An edge has only one other end.
public theorem Joins.right_unique {e : G × J} {x y y' : V} (h : T.Joins e x y)
    (h' : T.Joins e x y') : y = y' := by
  have hne := h.ne
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact h2.symm.trans h4
  · exact absurd (h3.symm.trans h2) hne
  · exact absurd (h3.symm.trans h2) hne
  · exact h2.symm.trans h4

-- A translated edge is at the translated vertex.
public theorem At.smul {e : G × J} {x : V} (h : T.At e x) (g : G) :
    T.At (g * e.1, e.2) (g • x) :=
  h.elim (fun h => Or.inl (by rw [src_smul, h])) fun h => Or.inr (by rw [tgt_smul, h])

-- The first edge towards `y` is the first edge towards every other vertex of the path to `y`.
public theorem first_of_subset {a : G × J} {x x' y : V} (ha : T.At a x) (hay : a ∈ T.sep x y)
    (hne : x' ≠ x) (h : T.sep x x' ⊆ T.sep x y) : a ∈ T.sep x x' := by
  obtain ⟨b, hb, hb'⟩ := T.exists_first hne.symm
  rwa [T.first_unique ha hb hay (h hb')]

end Tree

namespace Rep

variable {α : G ≃* G} {J J' J'' : Type}

/-- The edge `e₁` at `f x` is the first edge of the image of the edge `e` at `x`. -/
@[expose] public def Der (r : Rep α J) (x : r.V) (e e₁ : G × J) : Prop :=
  ∃ y, r.T.Joins e x y ∧ r.T.At e₁ (r.f x) ∧ e₁ ∈ r.T.sep (r.f x) (r.f y)

/-- The `k`-th iterate of the derivative takes at most one value on the edges in `I` at `x`. -/
@[expose] public def Merge (r : Rep α J) : ℕ → r.V → Set (G × J) → Prop
  | 0, _, I => ∀ e ∈ I, ∀ e' ∈ I, e = e'
  | k + 1, x, I => ∃ I', (∀ e ∈ I', r.T.At e (r.f x)) ∧ r.Merge k (r.f x) I' ∧
      ∀ e ∈ I, ∃ e' ∈ I', r.Der x e e'

-- The `k`-th iterate of the derivative sends the edges in `I₀` at `x` to edges in `I` at `w`.
private def Chain (r : Rep α J) : ℕ → r.V → Set (G × J) → r.V → Set (G × J) → Prop
  | 0, x, I₀, w, I => x = w ∧ I₀ ⊆ I
  | k + 1, x, I₀, w, I => ∃ I', (∀ e ∈ I', r.T.At e (r.f x)) ∧ r.Chain k (r.f x) I' w I ∧
      ∀ e ∈ I₀, ∃ e' ∈ I', r.Der x e e'

-- Merging of the edges at a vertex passes to subsets.
public theorem Merge.mono {r : Rep α J} {k : ℕ} {x : r.V} {I I' : Set (G × J)}
    (h : r.Merge k x I) (hI : I' ⊆ I) : r.Merge k x I' := by
  cases k with
  | zero => exact fun e he e' he' => h e (hI he) e' (hI he')
  | succ k =>
    obtain ⟨K, h1, h2, h3⟩ := h
    exact ⟨K, h1, h2, fun e he => h3 e (hI he)⟩

private theorem Chain.merge {r : Rep α J} {k : ℕ} {x w : r.V} {I₀ I : Set (G × J)}
    (h : r.Chain k x I₀ w I) (hI : ∀ e ∈ I, ∀ e' ∈ I, e = e') : r.Merge k x I₀ := by
  induction k generalizing x I₀ with
  | zero => exact fun e he e' he' => hI e (h.2 he) e' (h.2 he')
  | succ k ih =>
    obtain ⟨K, h1, h2, h3⟩ := h
    exact ⟨K, h1, ih h2, h3⟩

-- Let `I₀` be a nonempty set of edges at `x`. If the `(k + 1)`-th iterate of the derivative merges
-- them, then the `k`-th iterate sends them to edges at a vertex `w` whose images all start with the
-- same edge.
private theorem Merge.exists_chain {r : Rep α J} {k : ℕ} {x : r.V} {I₀ : Set (G × J)}
    (h : r.Merge (k + 1) x I₀) (hI : ∀ e ∈ I₀, r.T.At e x) (hne : I₀.Nonempty) :
    ∃ w I a, I.Nonempty ∧ (∀ e ∈ I, r.T.At e w) ∧ r.Chain k x I₀ w I ∧
      ∀ e ∈ I, r.Der w e a := by
  induction k generalizing x I₀ with
  | zero =>
    obtain ⟨K, h1, h2, h3⟩ := h
    obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨a, ha, -⟩ := h3 e₀ he₀
    refine ⟨x, I₀, a, ⟨e₀, he₀⟩, hI, ⟨rfl, subset_rfl⟩, fun e he => ?_⟩
    obtain ⟨a', ha', hd⟩ := h3 e he
    rwa [h2 a ha a' ha']
  | succ k ih =>
    obtain ⟨K, h1, h2, h3⟩ := h
    obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨a, ha, -⟩ := h3 e₀ he₀
    obtain ⟨w, I, b, h4, h5, h6, h7⟩ := ih h2 h1 ⟨a, ha⟩
    exact ⟨w, I, b, h4, h5, ⟨K, h1, h6, h3⟩, h7⟩

-- Edges at one vertex with the same first image edge lie in different orbits of oriented edges,
-- when they are oriented away from this vertex.
private theorem star_of_der {r : Rep α J} {w : r.V} {I : Set (G × J)} {a : G × J}
    (hI : ∀ e ∈ I, r.T.At e w) (ha : ∀ e ∈ I, r.Der w e a) : r.T.Star w I := by
  have key : ∀ (e : G × J) (k : G), k • w = w → e ∈ I → (k * e.1, e.2) ∈ I → k = 1 := by
    intro e k hk he hke
    obtain ⟨y, hy, ha1, ha2⟩ := ha e he
    obtain ⟨y', hy', -, ha3⟩ := ha _ hke
    have h1 := hy.smul k
    rw [hk] at h1
    have h2 := h1.right_unique hy'
    subst h2
    have h3 : α k • r.f w = r.f w := by rw [← r.f_smul, hk]
    rw [r.f_smul] at ha3
    have h4 : a ∈ r.T.sep (α k • r.f w) (α k • r.f y) := by rwa [h3]
    rw [Tree.mem_sep_smul] at h4
    have h5 : r.T.At ((α k)⁻¹ * a.1, a.2) (r.f w) := by
      have := ha1.smul (α k)⁻¹
      rwa [inv_smul_eq_iff.2 h3.symm] at this
    have h6 := r.T.first_unique h5 ha1 h4 ha2
    rw [Prod.ext_iff] at h6
    have h7 : (α k)⁻¹ = 1 := by simpa using h6.1
    rw [inv_eq_one] at h7
    exact (map_eq_one_iff α α.injective).1 h7
  refine ⟨hI, fun g g' j hg hg' h1 h2 => ?_, fun g g' j hg hg' h1 h2 => ?_⟩
  all_goals
    have h3 := key (g, j) (g' * g⁻¹) (by rw [mul_smul]; conv_lhs => rw [← h1]
                                         rw [inv_smul_smul, h2]) hg (by simpa using hg')
    exact (mul_inv_eq_one.1 h3).symm

/-- The tree of `r'` refines the tree of `r`, compatibly with the two maps. -/
public structure Refines (r : Rep α J) (r' : Rep α J') where
  /-- The map of vertices. -/
  i : r.V → r'.V
  /-- The map of the edges at a vertex. -/
  ρ : r.V → G × J → G × J' → Prop
  i_smul : ∀ (g : G) x, i (g • x) = g • i x
  i_inj : Function.Injective i
  f_i : ∀ x, r'.f (i x) = i (r.f x)
  ex : ∀ e x, r.T.At e x → ∃ e', ρ x e e'
  at_ : ∀ e x e', ρ x e e' → r.T.At e x ∧ r'.T.At e' (i x)
  uniq : ∀ e x e' e'', ρ x e e' → ρ x e e'' → e' = e''
  surj : ∀ x e', r'.T.At e' (i x) → ∃ e, ρ x e e'
  der : ∀ x e e₁ e', r.Der x e e₁ → ρ x e e' → ∃ e₁', ρ (r.f x) e₁ e₁' ∧ r'.Der (i x) e' e₁'

-- Refinements can be composed.
private def Refines.trans {r : Rep α J} {r' : Rep α J'} {r'' : Rep α J''}
    (R : r.Refines r') (R' : r'.Refines r'') : r.Refines r'' where
  i := R'.i ∘ R.i
  ρ x e e'' := ∃ e', R.ρ x e e' ∧ R'.ρ (R.i x) e' e''
  i_smul g x := by simp [R.i_smul, R'.i_smul]
  i_inj := R'.i_inj.comp R.i_inj
  f_i x := by simp [R.f_i, R'.f_i]
  ex e x h := by
    obtain ⟨e', he'⟩ := R.ex e x h
    obtain ⟨e'', he''⟩ := R'.ex e' _ (R.at_ _ _ _ he').2
    exact ⟨e'', e', he', he''⟩
  at_ := by
    rintro e x e'' ⟨e', h1, h2⟩
    exact ⟨(R.at_ _ _ _ h1).1, (R'.at_ _ _ _ h2).2⟩
  uniq := by
    rintro e x a b ⟨a', h1, h2⟩ ⟨b', h3, h4⟩
    obtain rfl := R.uniq _ _ _ _ h1 h3
    exact R'.uniq _ _ _ _ h2 h4
  surj x e'' h := by
    obtain ⟨e', h1⟩ := R'.surj _ _ h
    obtain ⟨e, h2⟩ := R.surj _ _ (R'.at_ _ _ _ h1).1
    exact ⟨e, e', h2, h1⟩
  der := by
    rintro x e e₁ e'' hd ⟨e', h1, h2⟩
    obtain ⟨e₁', h3, h4⟩ := R.der _ _ _ _ hd h1
    obtain ⟨e₁'', h5, h6⟩ := R'.der _ _ _ _ h4 h2
    rw [R.f_i] at h5
    exact ⟨e₁'', ⟨e₁', h3, h5⟩, h6⟩

/-- The images of the edges in `I` at `x`. -/
@[expose] public def Refines.im {r : Rep α J} {r' : Rep α J'} (R : r.Refines r') (x : r.V)
    (I : Set (G × J)) : Set (G × J') := {e' | ∃ e ∈ I, R.ρ x e e'}

-- Merging of the edges at a vertex passes to refinements.
public theorem Refines.merge {r : Rep α J} {r' : Rep α J'} (R : r.Refines r') {k : ℕ}
    {x : r.V} {I : Set (G × J)} (h : r.Merge k x I) : r'.Merge k (R.i x) (R.im x I) := by
  induction k generalizing x I with
  | zero =>
    rintro e' ⟨e, he, h1⟩ d' ⟨d, hd, h2⟩
    rw [h e he d hd] at h1
    exact R.uniq _ _ _ _ h1 h2
  | succ k ih =>
    obtain ⟨K, h1, h2, h3⟩ := h
    refine ⟨R.im (r.f x) K, ?_, ?_, ?_⟩
    · rintro e' ⟨e, -, he⟩
      rw [R.f_i]; exact (R.at_ _ _ _ he).2
    · rw [R.f_i]; exact ih h2
    · rintro e' ⟨e, he, hee⟩
      obtain ⟨e₁, he₁, hd⟩ := h3 e he
      obtain ⟨e₁', h4, h5⟩ := R.der _ _ _ _ hd hee
      exact ⟨e₁', ⟨e₁, he₁, h4⟩, h5⟩

private theorem Refines.chain {r : Rep α J} {r' : Rep α J'} (R : r.Refines r') {k : ℕ}
    {x w : r.V} {I₀ I : Set (G × J)} (h : r.Chain k x I₀ w I) :
    r'.Chain k (R.i x) (R.im x I₀) (R.i w) (R.im w I) := by
  induction k generalizing x I₀ with
  | zero =>
    obtain ⟨rfl, h2⟩ := h
    exact ⟨rfl, fun e' ⟨e, he, h3⟩ => ⟨e, h2 he, h3⟩⟩
  | succ k ih =>
    obtain ⟨K, h1, h2, h3⟩ := h
    refine ⟨R.im (r.f x) K, ?_, ?_, ?_⟩
    · rintro e' ⟨e, -, he⟩
      rw [R.f_i]; exact (R.at_ _ _ _ he).2
    · rw [R.f_i]; exact ih h2
    · rintro e' ⟨e, he, hee⟩
      obtain ⟨e₁, he₁, hd⟩ := h3 e he
      obtain ⟨e₁', h4, h5⟩ := R.der _ _ _ _ hd hee
      exact ⟨e₁', ⟨e₁, he₁, h4⟩, h5⟩

section Insertion

variable {r : Rep α J} {w : r.V} {I : Set (G × J)} {z : r.V}

/-- How the edges at an old vertex change in an insertion. -/
@[expose] public def insMap (r : Rep α J) (w : r.V) (I : Set (G × J)) (u : r.V) (e : G × J)
    (e' : G × Option J) : Prop :=
  r.T.At e u ∧ ((e' = (e.1, some e.2) ∧ ∀ g : G, u = g • w → (g⁻¹ * e.1, e.2) ∉ I) ∨
    ∃ g : G, u = g • w ∧ (g⁻¹ * e.1, e.2) ∈ I ∧ e' = (g, none))

private theorem insMap_ex (r : Rep α J) (w : r.V) (I : Set (G × J)) {u : r.V} {e : G × J}
    (h : r.T.At e u) : ∃ e', insMap r w I u e e' := by
  by_cases h' : ∃ g : G, u = g • w ∧ (g⁻¹ * e.1, e.2) ∈ I
  · obtain ⟨g, h1, h2⟩ := h'
    exact ⟨_, h, Or.inr ⟨g, h1, h2, rfl⟩⟩
  · push Not at h'
    exact ⟨_, h, Or.inl ⟨rfl, h'⟩⟩

private theorem At.eq_of_star {T : Tree G r.V J} (hI : T.Star w I) {g g' : G} {e : G × J}
    {u : r.V} (h : T.At e u) (h1 : u = g • w) (h2 : u = g' • w) (h3 : (g⁻¹ * e.1, e.2) ∈ I)
    (h4 : (g'⁻¹ * e.1, e.2) ∈ I) : g = g' := by
  have e1 : g⁻¹ • u = w := by rw [h1, inv_smul_smul]
  have e2 : g'⁻¹ • u = w := by rw [h2, inv_smul_smul]
  rcases h with h | h
  · have h5 : e.1 • T.o e.2 = u := h
    have := hI.uniq_o _ _ _ h3 h4 (by rw [mul_smul, h5, e1]) (by rw [mul_smul, h5, e2])
    simpa using this
  · have h5 : e.1 • T.t e.2 = u := h
    have := hI.uniq_t _ _ _ h3 h4 (by rw [mul_smul, h5, e1]) (by rw [mul_smul, h5, e2])
    simpa using this

private theorem insMap_uniq (hI : r.T.Star w I) {u : r.V} {e : G × J} {e' e'' : G × Option J}
    (h : insMap r w I u e e') (h' : insMap r w I u e e'') : e' = e'' := by
  obtain ⟨ha, ⟨rfl, h1⟩ | ⟨g, h1, h2, rfl⟩⟩ := h <;>
    obtain ⟨-, ⟨rfl, h3⟩ | ⟨g', h3, h4, rfl⟩⟩ := h'
  · rfl
  · exact absurd h4 (h1 g' h3)
  · exact absurd h2 (h3 g h1)
  · rw [At.eq_of_star hI ha h1 h3 h2 h4]

private theorem ins_newEnd_of_unmoved {u x : r.V} {g : G} {j : J} (hu : g • x = u)
    (h : ∀ g', u = g' • w → (g'⁻¹ * g, j) ∉ I) :
    g • Tree.newEnd w I x j = (Sum.inl u : r.V ⊕ G) := by
  rw [Tree.newEnd_eq_inl, Sum.smul_inl, hu]
  intro g₀ hg₀ hw
  refine h (g * g₀⁻¹) ?_ ?_
  · rw [← hw, ← mul_smul, inv_mul_cancel_right, hu]
  · simpa using hg₀

private theorem insMap_at (hI : r.T.Star w I) {u : r.V} {e : G × J} {e' : G × Option J}
    (h : insMap r w I u e e') : (Tree.insert hI).At e' (Sum.inl u) := by
  obtain ⟨ha, ⟨rfl, h1⟩ | ⟨g, h1, h2, rfl⟩⟩ := h
  · rcases ha with ha | ha
    · exact Or.inl (ins_newEnd_of_unmoved (u := u) (x := r.T.o e.2) ha h1)
    · exact Or.inr (ins_newEnd_of_unmoved (u := u) (x := r.T.t e.2) ha h1)
  · left
    change g • (Sum.inl w : r.V ⊕ G) = Sum.inl u
    rw [h1]; rfl

private theorem insMap_surj (hI : r.T.Star w I) (hne : I.Nonempty) {u : r.V} {e' : G × Option J}
    (h : (Tree.insert hI).At e' (Sum.inl u)) : ∃ e, insMap r w I u e e' := by
  obtain ⟨g, _ | j⟩ := e'
  · have h1 : u = g • w := by
      rcases h with h | h
      · have h' : (Sum.inl (g • w) : r.V ⊕ G) = Sum.inl u := h
        exact (Sum.inl_injective h').symm
      · have h' : g • (Sum.inr 1 : r.V ⊕ G) = Sum.inl u := h
        simp at h'
    obtain ⟨a, ha⟩ := hne
    refine ⟨(g * a.1, a.2), ?_, Or.inr ⟨g, h1, by simpa using ha, rfl⟩⟩
    rw [h1]; exact (hI.at_ a ha).smul g
  · have key : ∀ x, g • Tree.newEnd w I x j = (Sum.inl u : r.V ⊕ G) →
        g • x = u ∧ ∀ g', u = g' • w → (g'⁻¹ * g, j) ∉ I := by
      intro x hx
      have h1 := congrArg (Tree.proj (G := G) w) hx
      rw [Tree.proj_smul, Tree.proj_newEnd] at h1
      have h1 : g • x = u := h1
      refine ⟨h1, fun g' hg' hI' => ?_⟩
      have h2 : ∃ g, (g, j) ∈ I ∧ g • x = w :=
        ⟨g'⁻¹ * g, hI', by rw [mul_smul, h1, hg', inv_smul_smul]⟩
      unfold Tree.newEnd at hx
      rw [dite_eq_left h2] at hx
      simp at hx
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := key _ h
      exact ⟨(g, j), Or.inl h1, Or.inl ⟨rfl, h2⟩⟩
    · obtain ⟨h1, h2⟩ := key _ h
      exact ⟨(g, j), Or.inr h1, Or.inl ⟨rfl, h2⟩⟩

-- The new form of the first edge towards an old vertex is the first edge towards it.
public theorem insMap_sep (hI : r.T.Star w I) {u x : r.V} {e : G × J} {e' : G × Option J}
    (h : insMap r w I u e e') (hx : e ∈ r.T.sep u x) :
    e' ∈ (Tree.insert hI).sep (Sum.inl u) (Sum.inl x) := by
  obtain ⟨ha, ⟨rfl, h1⟩ | ⟨g, h1, h2, rfl⟩⟩ := h
  · rw [Tree.mem_sep_insert_some]; exact hx
  · rw [Tree.mem_sep_insert_none]
    have h3 : ¬ r.T.BeyondNew w I (g⁻¹ • (Sum.inl u : r.V ⊕ G)) := by
      rintro ⟨a, -, ha'⟩
      have h5 : g⁻¹ • u = w := by rw [h1, inv_smul_smul]
      have h6 : a ∈ r.T.sep w (g⁻¹ • u) := ha'
      rw [h5, Tree.sep_self] at h6
      exact h6
    have h4 : r.T.BeyondNew w I (g⁻¹ • (Sum.inl x : r.V ⊕ G)) := by
      refine ⟨_, h2, ?_⟩
      have h5 : w = g⁻¹ • u := by rw [h1, inv_smul_smul]
      have h6 : (g⁻¹ * e.1, e.2) ∈ r.T.sep (g⁻¹ • u) (g⁻¹ • x) := by
        rw [Tree.mem_sep_smul]; simpa using hx
      rwa [← h5] at h6
    exact fun h5 => h3 (h5.2 h4)

-- An insertion that fits is a refinement.
public theorem Fits.exists_refines (hF : r.Fits w I z) :
    ∃ R : r.Refines (r.ins hF.star hF.nonempty hF.other z),
      (∀ x, R.i x = Sum.inl x) ∧ R.ρ = insMap r w I := by
  refine ⟨{
  i := Sum.inl
  ρ := insMap r w I
  i_smul g x := rfl
  i_inj := Sum.inl_injective
  f_i x := rfl
  ex e x h := insMap_ex r w I h
  at_ e x e' h := ⟨h.1, insMap_at hF.star h⟩
  uniq e x e' e'' h h' := insMap_uniq hF.star h h'
  surj x e' h := insMap_surj hF.star hF.nonempty h
  der := by
    rintro u e e₁ e' ⟨y, hy, he₁, hs⟩ h
    obtain ⟨e₁', h₁⟩ := insMap_ex r w I he₁
    refine ⟨e₁', h₁, ?_⟩
    -- it is enough to find the other end and where it goes
    suffices H : ∃ y' : r.V ⊕ G, (Tree.insert hF.star).Joins e' (Sum.inl u) y' ∧
        ∃ x, (r.ins hF.star hF.nonempty hF.other z).f y' = Sum.inl x ∧ e₁ ∈ r.T.sep (r.f u) x by
      obtain ⟨y', h2, x, h3, h4⟩ := H
      refine ⟨y', h2, insMap_at hF.star h₁, ?_⟩
      rw [h3]
      exact insMap_sep hF.star h₁ h4
    have hat := insMap_at hF.star h
    obtain ⟨y', hy'⟩ := hat.exists_joins
    refine ⟨y', hy', ?_⟩
    obtain ⟨ha, ⟨rfl, h1⟩ | ⟨g, h1, h2, rfl⟩⟩ := h
    · -- the edge was not moved at this end
      have hproj : Tree.proj w y' = y := by
        have h3 : r.T.Joins e u (Tree.proj w y') := by
          rcases hy' with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · have e3 := congrArg (Tree.proj (G := G) w) h3
            have e4 := congrArg (Tree.proj (G := G) w) h4
            have e3' : e.1 • Tree.proj w (Tree.newEnd w I (r.T.o e.2) e.2) = u := by
              rw [← Tree.proj_smul]; exact e3
            have e4' : e.1 • Tree.proj w (Tree.newEnd w I (r.T.t e.2) e.2) = Tree.proj w y' := by
              rw [← Tree.proj_smul]; exact e4
            rw [Tree.proj_newEnd] at e3' e4'
            exact Or.inl ⟨e3', e4'⟩
          · have e3 := congrArg (Tree.proj (G := G) w) h3
            have e4 := congrArg (Tree.proj (G := G) w) h4
            have e3' : e.1 • Tree.proj w (Tree.newEnd w I (r.T.t e.2) e.2) = u := by
              rw [← Tree.proj_smul]; exact e3
            have e4' : e.1 • Tree.proj w (Tree.newEnd w I (r.T.o e.2) e.2) = Tree.proj w y' := by
              rw [← Tree.proj_smul]; exact e4
            rw [Tree.proj_newEnd] at e3' e4'
            exact Or.inr ⟨e3', e4'⟩
        exact h3.right_unique hy
      rcases y' with y' | k
      · have : y' = y := hproj
        subst this
        exact ⟨r.f y', rfl, hs⟩
      · -- the other end was moved
        have hk : k • w = y := hproj
        refine ⟨α k • z, rfl, ?_⟩
        have hmem : (k⁻¹ * e.1, e.2) ∈ I := by
          -- the end `inr k` of the edge comes from a moved end
          have key : ∀ x, e.1 • Tree.newEnd w I x e.2 = (Sum.inr k : r.V ⊕ G) →
              (k⁻¹ * e.1, e.2) ∈ I := by
            intro x hx
            by_cases h' : ∃ g, (g, e.2) ∈ I ∧ g • x = w
            · unfold Tree.newEnd at hx
              rw [dite_eq_left h'] at hx
              have h3 : e.1 * h'.choose⁻¹ = k := Sum.inr_injective hx
              have h4 := h'.choose_spec.1
              have h5 : k⁻¹ * e.1 = h'.choose := by rw [← h3]; group
              rwa [h5]
            · push Not at h'
              rw [Tree.newEnd_eq_inl h'] at hx
              simp at hx
          rcases hy' with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact key _ h4
          · exact key _ h4
        have hj := hy.symm.smul k⁻¹
        rw [← hk, inv_smul_smul] at hj
        have h5 := hF.sub _ hmem _ hj
        have h6 := hF.ne_far _ hmem _ hj
        have e1 : r.f y = α k • r.f w := by rw [← hk, r.f_smul]
        have e2 : r.f u = α k • r.f (k⁻¹ • u) := by rw [← r.f_smul, smul_inv_smul]
        have h7 : r.T.sep (r.f y) (α k • z) ⊆ r.T.sep (r.f y) (r.f u) := by
          rw [e1, e2]
          intro a ha'
          rw [Tree.mem_sep_smul] at ha' ⊢
          exact h5 ha'
        refine Tree.first_of_subset he₁ hs ?_ ?_
        · rw [e2]; exact fun h => h6 (smul_left_cancel _ h)
        · rw [r.T.sep_comm (r.f u) (α k • z), r.T.sep_of_subset h7, r.T.sep_comm (r.f y)]
          exact Set.sdiff_subset
    · -- the edge was moved at this end
      have hy'' : y' = Sum.inr g := by
        have h3 : (Tree.insert hF.star).Joins (g, none) (Sum.inl u) (Sum.inr g) := by
          left
          refine ⟨?_, ?_⟩
          · change g • (Sum.inl w : r.V ⊕ G) = Sum.inl u
            rw [h1]; rfl
          · change g • (Sum.inr 1 : r.V ⊕ G) = Sum.inr g
            simp
        exact hy'.right_unique h3
      subst hy''
      refine ⟨α g • z, rfl, ?_⟩
      have hj := hy.smul g⁻¹
      rw [h1, inv_smul_smul] at hj
      have h5 := hF.sub _ h2 _ hj
      have e1 : r.f u = α g • r.f w := by rw [h1, r.f_smul]
      have e2 : r.f y = α g • r.f (g⁻¹ • y) := by rw [← r.f_smul, smul_inv_smul]
      refine Tree.first_of_subset he₁ hs ?_ ?_
      · rw [e1]; exact fun h => hF.ne_near (smul_left_cancel _ h)
      · rw [e1, e2]
        intro a ha'
        rw [Tree.mem_sep_smul] at ha' ⊢
        exact h5 ha' }, fun _ => rfl, rfl⟩

end Insertion

/-- No representative with finitely many orbits of edges, at least one, stretches every edge at most
by a factor less than `c`, for any positive lengths of the edges. -/
@[expose] public def _root_.MetaMathlibExt.FreeSplitting.Internal.Minimal (α : G ≃* G) (c : ℝ) :
    Prop :=
  ∀ c' < c, ∀ N, ¬ HasRep α N c'

section Minimal

-- In this section `Minimal α c` holds.
variable {c : ℝ} (hmin : Minimal α c)
include hmin

-- If a representative with finitely many orbits of edges stretches every edge at most by the factor
-- `c`, for nonnegative lengths, then it stretches every edge exactly by this factor.
public theorem stretch_eq [Finite J] (r : Rep α J) {l : J → ℝ} (hl : ∀ j, 0 ≤ l j)
    (h : r.Lip l c) (j : J) : r.stretch l j = c * l j := by
  have := Fintype.ofFinite J
  refine le_antisymm (h j) (not_lt.1 fun hlt => ?_)
  obtain ⟨c', hc', H⟩ := r.exists_lt_of_strict hl h ⟨j, hlt⟩
  exact hmin c' hc' _ H

-- If a representative with finitely many orbits of edges stretches every edge at most by the factor
-- `c > 0`, for positive lengths, then it does not identify the ends of any edge.
public theorem f_ne [Finite J] (r : Rep α J) {l : J → ℝ} (hl : ∀ j, 0 < l j) (hc : 0 < c)
    (h : r.Lip l c) {e : G × J} {x y : r.V} (hxy : r.T.Joins e x y) : r.f x ≠ r.f y := by
  intro h0
  have h1 := r.len_joins l hxy
  rw [h0, Tree.len_self, stretch_eq hmin r (fun j => (hl j).le) h] at h1
  exact (mul_pos hc (hl _)).ne h1

omit hmin in
-- A vertex inside the image of an edge can be the image of a vertex inserted on this edge.
public theorem fits_singleton {r : Rep α J} {x y z : r.V} {a : G × J} (hxy : r.T.Joins a x y)
    (h1 : r.T.sep (r.f x) z ⊆ r.T.sep (r.f x) (r.f y)) (h2 : z ≠ r.f y) (h3 : z ≠ r.f x) :
    r.Fits x {a} z where
  star :=
    { at_ := by rintro e rfl; exact hxy.at_left
      uniq_o := by
        intro g g' j hg hg' _ _
        rw [Set.mem_singleton_iff] at hg hg'
        rw [← hg'] at hg
        exact congrArg Prod.fst hg
      uniq_t := by
        intro g g' j hg hg' _ _
        rw [Set.mem_singleton_iff] at hg hg'
        rw [← hg'] at hg
        exact congrArg Prod.fst hg }
  sub := by
    rintro e he y' hy'
    rw [Set.mem_singleton_iff] at he
    subst he
    rwa [hy'.right_unique hxy]
  ne_far := by
    rintro e he y' hy'
    rw [Set.mem_singleton_iff] at he
    subst he
    rwa [hy'.right_unique hxy]
  ne_near := h3
  disj := by
    intro g h j hg hh hne
    rw [Set.mem_singleton_iff] at hg hh
    rw [← hh] at hg
    exact absurd (congrArg Prod.fst hg) hne
  free := by
    intro g h j hg hh hne
    rw [Set.mem_singleton_iff] at hg hh
    rw [← hh] at hg
    exact absurd (congrArg Prod.fst hg) hne
  nonempty := Set.singleton_nonempty a
  other := by
    obtain ⟨e, h4, h5⟩ := r.thick.exists_other hxy.at_left
    exact ⟨e, h4, h5⟩

omit hmin in
-- The inserted edge joins the old vertex to the new end.
public theorem joins_new {r : Rep α J} {w z : r.V} {I : Set (G × J)} (hF : r.Fits w I z) :
    (r.ins hF.star hF.nonempty hF.other z).T.Joins (1, none) (Sum.inl w) (Sum.inr 1) :=
  Or.inl ⟨one_smul G (Sum.inl w : r.V ⊕ G), one_smul G (Sum.inr 1 : r.V ⊕ G)⟩

omit hmin in
private theorem f_ne_new {r : Rep α J} {w z : r.V} {I : Set (G × J)} (hF : r.Fits w I z)
    (y : (r.ins hF.star hF.nonempty hF.other z).V) : (r.ins hF.star hF.nonempty hF.other z).f y ≠
        Sum.inr 1 := by
  rcases y with y | g
  · exact Sum.inl_ne_inr
  · exact Sum.inl_ne_inr

-- Let `c > 1`, and let a representative with finitely many orbits of edges stretch every edge at
-- most by the factor `c`, for positive lengths. If every edge is shorter than `c ^ m` times the
-- edge `a` at `x`, then in some refinement with the same properties the edge that replaces `a` at
-- `x` ends at a vertex with trivial stabiliser which is not in the image of the map.
private theorem exists_subdivide [Finite J] (hc : 1 < c) (r : Rep α J) {l : J → ℝ}
    (hl : ∀ j, 0 < l j) (h : r.Lip l c) (m : ℕ) (x : r.V) (a : G × J) (ha : r.T.At a x)
    (hm : ∀ j, l j < c ^ m * l a.2) :
    ∃ (J' : Type) (_ : Fintype J') (r' : Rep α J') (l' : J' → ℝ) (R : r.Refines r')
      (a' : G × J') (p : r'.V), (∀ j, 0 < l' j) ∧ r'.Lip l' c ∧ R.ρ x a a' ∧
      r'.T.Joins a' (R.i x) p ∧ (∀ y, r'.f y ≠ p) ∧ ∀ g : G, g • p = p → g = 1 := by
  have := Fintype.ofFinite J
  have hc0 : 0 < c := one_pos.trans hc
  induction m generalizing x a with
  | zero => exact absurd (hm a.2) (by simp)
  | succ m ih =>
    obtain ⟨y, hy⟩ := ha.exists_joins
    have hne := f_ne hmin r hl hc0 h hy
    obtain ⟨b, hb, hby⟩ := r.T.exists_first hne
    obtain ⟨z, hz⟩ := hb.exists_joins
    -- an insertion that fits subdivides the edge
    have fin : ∀ (J₁ : Type) (_ : Fintype J₁) (r₁ : Rep α J₁) (l₁ : J₁ → ℝ) (R₁ : r.Refines r₁)
        (a₁ : G × J₁) (y₁ z₁ : r₁.V), (∀ j, 0 < l₁ j) → r₁.Lip l₁ c → R₁.ρ x a a₁ →
        r₁.T.Joins a₁ (R₁.i x) y₁ →
        r₁.T.sep (r₁.f (R₁.i x)) z₁ ⊆ r₁.T.sep (r₁.f (R₁.i x)) (r₁.f y₁) → z₁ ≠ r₁.f y₁ →
        z₁ ≠ r₁.f (R₁.i x) → ∃ (J' : Type) (_ : Fintype J') (r' : Rep α J') (l' : J' → ℝ)
        (R : r.Refines r') (a' : G × J') (p : r'.V), (∀ j, 0 < l' j) ∧ r'.Lip l' c ∧ R.ρ x a a' ∧
        r'.T.Joins a' (R.i x) p ∧ (∀ y, r'.f y ≠ p) ∧ ∀ g : G, g • p = p → g = 1 := by
      intro J₁ _ r₁ l₁ R₁ a₁ y₁ z₁ hl₁ h₁ hρ hj h2 h3 h4
      have hF := fits_singleton hj h2 h3 h4
      obtain ⟨R₂, hi, hρ₂⟩ := hF.exists_refines
      refine ⟨Option J₁, inferInstance, r₁.ins hF.star hF.nonempty hF.other z₁, _, R₁.trans R₂,
          (1, none), Sum.inr 1,
        hF.pos hl₁ hc0 h₁ fun j => f_ne hmin r₁ hl₁ hc0 h₁ (e := (1, j)) (Or.inl ⟨by
          simp [Tree.src], by simp [Tree.tgt]⟩), hF.lip (fun j => (hl₁ j).le) hc0 h₁, ⟨a₁, hρ, ?_⟩,
        ?_, f_ne_new hF, ?_⟩
      · rw [hρ₂]
        exact ⟨hj.at_left, Or.inr ⟨1, (one_smul _ _).symm, by simp, rfl⟩⟩
      · have : (R₁.trans R₂).i x = Sum.inl (R₁.i x) := hi _
        rw [this]
        exact joins_new hF
      · intro g hg
        have h5 : (Sum.inr (g * 1) : r₁.V ⊕ G) = Sum.inr 1 := hg
        simpa using h5
    by_cases hzy : z = r.f y
    · -- the image is a single edge: subdivide that edge first
      subst hzy
      have hlb : l b.2 = c * l a.2 := by
        rw [← stretch_eq hmin r (fun j => (hl j).le) h, ← r.len_joins l hy, hz.len]
      obtain ⟨J₁, hJ₁, r₁, l₁, R₁, b₁, p, hl₁, h₁, hρ, hj, hp, -⟩ := ih (r.f x) b hb fun j => by
        rw [hlb, ← mul_assoc, ← pow_succ]; exact hm j
      obtain ⟨a₁, ha₁⟩ := R₁.ex a x ha
      obtain ⟨b₁', hb₁', y₁, hy₁, -, hs⟩ := R₁.der x a b a₁ ⟨_, hy, hb, hby⟩ ha₁
      obtain rfl := R₁.uniq _ _ _ _ hρ hb₁'
      rw [← R₁.f_i] at hj
      refine fin J₁ hJ₁ r₁ l₁ R₁ a₁ y₁ p hl₁ h₁ ha₁ hy₁ ?_ (hp _).symm hj.ne.symm
      rw [hj.sep, Set.singleton_subset_iff]
      exact hs
    · refine fin J ‹Fintype J› r l
        { i := id, ρ := fun x e e' => r.T.At e x ∧ e = e', i_smul := fun _ _ => rfl,
          i_inj := Function.injective_id, f_i := fun _ => rfl, ex := fun e x h => ⟨e, h, rfl⟩,
          at_ := by rintro e x e' ⟨h, rfl⟩; exact ⟨h, h⟩,
          uniq := by rintro e x e' e'' ⟨-, rfl⟩ ⟨-, rfl⟩; rfl,
          surj := fun x e' h => ⟨e', h, rfl⟩,
          der := by rintro x e e₁ e' hd ⟨-, rfl⟩; exact ⟨e₁, ⟨hd.choose_spec.2.1, rfl⟩, hd⟩ }
        a y z hl h ⟨ha, rfl⟩ hy ?_ hzy hz.ne.symm
      change r.T.sep (r.f x) z ⊆ r.T.sep (r.f x) (r.f y)
      rw [hz.sep, Set.singleton_subset_iff]
      exact hby

omit hmin in
open Classical in
/-- Map a vertex `v` with trivial stabiliser to `z`, and the other vertices of its orbit
accordingly. -/
@[expose] public noncomputable def slide (r : Rep α J) (v z : r.V)
    (hv : ∀ g : G, g • v = v → g = 1) :
    Rep α J where
  V := r.V
  T := r.T
  f x := if h : ∃ g : G, x = g • v then α h.choose • z else r.f x
  f_smul := by
    intro g x
    by_cases h : ∃ g : G, x = g • v
    · have h' : ∃ k : G, g • x = k • v := ⟨g * h.choose, by rw [mul_smul, ← h.choose_spec]⟩
      rw [dite_eq_left h, dite_eq_left h', ← mul_smul, ← map_mul]
      congr 2
      have h1 := h'.choose_spec
      conv_lhs at h1 => rw [h.choose_spec]
      rw [← mul_smul, eq_comm, ← inv_smul_eq_iff, ← mul_smul] at h1
      exact (inv_mul_eq_one.1 (hv _ h1)).symm
    · have h' : ¬ ∃ k : G, g • x = k • v := by
        rintro ⟨k, hk⟩
        exact h ⟨g⁻¹ * k, by rw [mul_smul, ← hk, inv_smul_smul]⟩
      rw [dite_eq_right h, dite_eq_right h', r.f_smul]
  thick := r.thick

omit hmin in
-- The slid map sends the orbit of `v` to the orbit of `z`.
public theorem slide_f_orbit (r : Rep α J) (v z : r.V) (hv : ∀ g : G, g • v = v → g = 1) (g : G) :
    (slide r v z hv).f (g • v) = α g • z := by
  have h : ∃ k : G, g • v = k • v := ⟨g, rfl⟩
  unfold slide
  dsimp only
  rw [dite_eq_left h]
  congr 2
  have h1 := h.choose_spec
  rw [eq_comm, ← inv_smul_eq_iff, ← mul_smul] at h1
  exact (inv_mul_eq_one.1 (hv _ h1)).symm

omit hmin in
-- The slid map agrees with the old one outside the orbit of `v`.
public theorem slide_f_other (r : Rep α J) (v z : r.V) (hv : ∀ g : G, g • v = v → g = 1)
    {x : r.V} (hx : ¬ ∃ g : G, x = g • v) : (slide r v z hv).f x = r.f x := dite_eq_right hx

-- Let a representative with finitely many orbits of edges stretch every edge at most by the factor
-- `c`, for positive lengths. If there is an edge at a vertex with trivial stabiliser, then the
-- images of the edges at this vertex do not all start with the same edge.
private theorem not_der [Finite J] (r : Rep α J) {l : J → ℝ} (hl : ∀ j, 0 < l j)
    (h : r.Lip l c) (v : r.V) (hv : ∀ g : G, g • v = v → g = 1) (e₀ : G × J)
    (he₀ : r.T.At e₀ v) (a : G × J) (ha : ∀ e, r.T.At e v → r.Der v e a) : False := by
  have := Fintype.ofFinite J
  obtain ⟨-, -, haat, -⟩ := ha e₀ he₀
  obtain ⟨z, hz⟩ := haat.exists_joins
  -- sliding shortens the image of an edge at each end in the orbit of `v`
  have key : ∀ (e : G × J) (g : G) (y : r.V), r.T.Joins e (g • v) y →
      (α g * a.1, a.2) ∈ r.T.sep (r.f (g • v)) (r.f y) := by
    intro e g y hy
    have h1 := hy.smul g⁻¹
    rw [inv_smul_smul] at h1
    obtain ⟨y', hy', -, h2⟩ := ha _ h1.at_left
    rw [hy'.right_unique h1] at h2
    have h3 : (α g * a.1, a.2) ∈ r.T.sep (α g • r.f v) (α g • r.f (g⁻¹ • y)) := by
      rw [Tree.mem_sep_smul]; simpa using h2
    rwa [← r.f_smul, ← r.f_smul, smul_inv_smul] at h3
  have hzg : ∀ g : G, r.T.Joins (α g * a.1, a.2) (r.f (g • v)) (α g • z) := by
    intro g
    rw [r.f_smul]; exact hz.smul (α g)
  have hJ : ∀ j, r.T.Joins (1, j) (r.T.o j) (r.T.t j) := fun j =>
    Or.inl ⟨by simp [Tree.src], by simp [Tree.tgt]⟩
  have hst : ∀ j, (slide r v z hv).stretch l j ≤ r.stretch l j ∧
      ((∃ g : G, r.T.o j = g • v) ∨ (∃ g : G, r.T.t j = g • v) →
        (slide r v z hv).stretch l j < r.stretch l j) := by
    intro j
    have hla := hl a.2
    change r.T.len l ((slide r v z hv).f (r.T.o j)) ((slide r v z hv).f (r.T.t j)) ≤
      r.T.len l (r.f (r.T.o j)) (r.f (r.T.t j)) ∧ (_ →
      r.T.len l ((slide r v z hv).f (r.T.o j)) ((slide r v z hv).f (r.T.t j)) <
      r.T.len l (r.f (r.T.o j)) (r.f (r.T.t j)))
    by_cases ho : ∃ g : G, r.T.o j = g • v <;> by_cases ht : ∃ g : G, r.T.t j = g • v
    · obtain ⟨g, hg⟩ := ho
      obtain ⟨k, hk⟩ := ht
      have hj := hJ j
      rw [hg, hk] at hj ⊢
      rw [slide_f_orbit, slide_f_orbit]
      have h1 := key _ g _ hj
      have h2 := key _ k _ hj.symm
      have h3 := (hzg g).len_eq l h1
      have hgk : g ≠ k := by rintro rfl; exact hj.ne rfl
      have h4 : (α k * a.1, a.2) ∈ r.T.sep (r.f (k • v)) (α g • z) := by
        rw [r.T.sep_comm, (hzg g).sep_eq h1]
        refine ⟨by rw [r.T.sep_comm]; exact h2, fun h5 => hgk ?_⟩
        rw [Set.mem_singleton_iff, Prod.mk.injEq] at h5
        exact (α.injective (mul_right_cancel h5.1)).symm
      have h5 := (hzg k).len_eq l h4
      rw [r.T.len_comm l (α k • z) (α g • z), r.T.len_comm l (r.f (k • v)) (α g • z)] at h5
      dsimp only at h3 h5
      constructor
      · linarith
      · intro _; linarith
    · obtain ⟨g, hg⟩ := ho
      have hj := hJ j
      rw [slide_f_other r v z hv ht]
      rw [hg] at hj ⊢
      rw [slide_f_orbit]
      have h3 := (hzg g).len_eq l (key _ g _ hj)
      dsimp only at h3
      constructor
      · linarith
      · intro _; linarith
    · obtain ⟨k, hk⟩ := ht
      have hj := hJ j
      rw [slide_f_other r v z hv ho]
      rw [hk] at hj ⊢
      rw [slide_f_orbit]
      have h3 := (hzg k).len_eq l (key _ k _ hj.symm)
      rw [r.T.len_comm l (r.f (k • v)), r.T.len_comm l (α k • z)] at h3
      dsimp only at h3
      constructor
      · linarith
      · intro _; linarith
    · rw [slide_f_other r v z hv ho, slide_f_other r v z hv ht]
      exact ⟨le_rfl, fun h => (h.elim ho ht).elim⟩
  have hlip : (slide r v z hv).Lip l c := fun j => (hst j).1.trans (h j)
  have hstrict : (slide r v z hv).stretch l e₀.2 < c * l e₀.2 := by
    refine lt_of_lt_of_le ((hst e₀.2).2 ?_) (h _)
    rcases he₀ with h0 | h0
    · exact Or.inl ⟨e₀.1⁻¹, by rw [← h0]; simp [Tree.src]⟩
    · exact Or.inr ⟨e₀.1⁻¹, by rw [← h0]; simp [Tree.tgt]⟩
  exact absurd (stretch_eq hmin (slide r v z hv) (fun j => (hl j).le) hlip e₀.2) hstrict.ne

-- Let `c > 1`, and let a representative with finitely many orbits of edges stretch every edge at
-- most by the factor `c`, for positive lengths. No positive iterate of its derivative merges all
-- the edges at a vertex with trivial stabiliser, if there is an edge at this vertex.
public theorem not_merge (hc : 1 < c) (k : ℕ) : ∀ {J : Type} [Finite J] (r : Rep α J)
    {l : J → ℝ}, (∀ j, 0 < l j) → r.Lip l c → ∀ v : r.V, (∀ g : G, g • v = v → g = 1) →
    (∃ e, r.T.At e v) → ¬ r.Merge (k + 1) v {e | r.T.At e v} := by
  have hc0 : 0 < c := one_pos.trans hc
  induction k with
  | zero =>
    rintro J _ r l hl h v hv ⟨e₀, he₀⟩ ⟨K, -, h2, h3⟩
    obtain ⟨a, ha, -⟩ := h3 e₀ he₀
    refine not_der hmin r hl h v hv e₀ he₀ a fun e he => ?_
    obtain ⟨a', ha', hd⟩ := h3 e he
    rwa [h2 a ha a' ha']
  | succ k ih =>
    rintro J _ r l hl h v hv ⟨e₀, he₀⟩ hM
    have := Fintype.ofFinite J
    obtain ⟨w, I, a, hIne, hI, hch, hder⟩ := hM.exists_chain (fun e he => he) ⟨e₀, he₀⟩
    obtain ⟨e₁, he₁⟩ := hIne
    obtain ⟨-, -, haat, -⟩ := hder e₁ he₁
    -- subdivide the common first edge
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ j, l j < c ^ m * l a.2 := by
      have hbd : ∃ M, ∀ j, l j ≤ M := by
        refine ⟨∑ j, l j, fun j => Finset.single_le_sum (fun j _ => (hl j).le) (Finset.mem_univ j)⟩
      obtain ⟨M, hM⟩ := hbd
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (M / l a.2) hc
      refine ⟨m, fun j => (hM j).trans_lt ?_⟩
      rwa [div_lt_iff₀ (hl _)] at hm
    obtain ⟨J₂, hJ₂, r₂, l₂, R, a₂, p, hl₂, h₂, hρ, hj, hp, hpstab⟩ :=
      exists_subdivide hmin hc r hl h m (r.f w) a haat hm
    rw [← R.f_i] at hj
    have hI₂ : ∀ e ∈ R.im w I, r₂.T.At e (R.i w) := by
      rintro e' ⟨e, -, he⟩; exact (R.at_ _ _ _ he).2
    have hder₂ : ∀ e ∈ R.im w I, r₂.Der (R.i w) e a₂ := by
      rintro e' ⟨e, he, hee⟩
      obtain ⟨a', ha', hd⟩ := R.der _ _ _ _ (hder e he) hee
      rwa [R.uniq _ _ _ _ hρ ha']
    have hstar := star_of_der hI₂ hder₂
    have hne₂ : (R.im w I).Nonempty := by
      obtain ⟨e', he'⟩ := R.ex e₁ w (hI e₁ he₁)
      exact ⟨e', e₁, he₁, he'⟩
    -- fold the edges in question
    have hF : r₂.Fits (R.i w) (R.im w I) p :=
      { star := hstar
        sub := by
          intro e he y hy
          rw [hj.sep, Set.singleton_subset_iff]
          obtain ⟨y', hy', -, h3⟩ := hder₂ e he
          rwa [hy.right_unique hy']
        ne_far := fun e _ y _ => (hp y).symm
        ne_near := hj.ne.symm
        disj := by
          intro g g' j _ _ hne e he he'
          rw [hj.sep, Set.mem_singleton_iff] at he he'
          subst he
          have h3 := congrArg Prod.fst he'
          have h4 : α (g' * g⁻¹) = 1 := by simpa using h3
          have h5 := (map_eq_one_iff α α.injective).1 h4
          exact hne (mul_inv_eq_one.1 h5).symm
        free := by
          intro g g' j _ _ hne h3
          have h5 := (map_eq_one_iff α α.injective).1 (hpstab _ h3)
          exact hne (mul_inv_eq_one.1 h5).symm
        nonempty := hne₂
        other := by
          by_contra hcon
          have hall : ∀ e, r₂.T.At e (R.i w) → e ∈ R.im w I := fun e he => by
            by_contra h
            exact hcon ⟨e, he, h⟩
          obtain ⟨e₂, he₂⟩ := hne₂
          have hat₂ := hI₂ e₂ he₂
          -- the stabiliser is trivial, since the edges, oriented away from the vertex, lie in
          -- different orbits
          have hstab : ∀ g : G, g • R.i w = R.i w → g = 1 := by
            intro g hg
            have h3 := hat₂.smul g
            rw [hg] at h3
            have h4 := hall _ h3
            rcases hat₂ with h5 | h5
            · have := hstar.uniq_o _ _ _ h4 he₂ (by
                rw [mul_smul]; exact (congrArg (g • ·) h5).trans hg) h5
              simpa using this
            · have := hstar.uniq_t _ _ _ h4 he₂ (by
                rw [mul_smul]; exact (congrArg (g • ·) h5).trans hg) h5
              simpa using this
          exact not_der hmin r₂ hl₂ h₂ (R.i w) hstab e₂ hat₂ a₂ fun e he => hder₂ e (hall e he) }
    obtain ⟨R₃, hi₃, hρ₃⟩ := hF.exists_refines
    have hch₃ := R₃.chain (R.chain hch)
    have hone : ∀ e' ∈ R₃.im (R.i w) (R.im w I), e' = (1, none) := by
      rintro e' ⟨e, he, hee⟩
      rw [hρ₃] at hee
      obtain ⟨hat, ⟨-, h3⟩ | ⟨g, h3, h4, rfl⟩⟩ := hee
      · exact absurd (by simpa using he) (h3 1 (one_smul _ _).symm)
      · have h5 := At.eq_of_star hstar hat h3 (one_smul G _).symm h4 (by simpa using he)
        rw [h5]
    have hM₃ := hch₃.merge fun e he e' he' => (hone e he).trans (hone e' he').symm
    refine ih (r₂.ins hF.star hF.nonempty hF.other p)
      (hF.pos hl₂ hc0 h₂ fun j => f_ne hmin r₂ hl₂ hc0 h₂ (e := (1, j)) (Or.inl ⟨by
        simp [Tree.src], by simp [Tree.tgt]⟩)) (hF.lip (fun j => (hl₂ j).le) hc0 h₂)
      (R₃.i (R.i v)) ?_ ?_ (hM₃.mono ?_)
    · intro g hg
      rw [← R₃.i_smul, ← R.i_smul] at hg
      exact hv g (R.i_inj (R₃.i_inj hg))
    · obtain ⟨e', he'⟩ := R.ex e₀ v he₀
      obtain ⟨e'', he''⟩ := R₃.ex e' _ (R.at_ _ _ _ he').2
      exact ⟨e'', (R₃.at_ _ _ _ he'').2⟩
    · intro e'' he''
      obtain ⟨e', h3⟩ := R₃.surj _ _ he''
      obtain ⟨e, h4⟩ := R.surj _ _ (R₃.at_ _ _ _ h3).1
      exact ⟨e', ⟨e, (R.at_ _ _ _ h4).1, h4⟩, h3⟩

end Minimal

end Rep

end MetaMathlibExt.FreeSplitting.Internal
