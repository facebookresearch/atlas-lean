/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Data.Set.Card
public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Tree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Collapsing edges of a tree and inserting an edge at a vertex
-/

namespace MetaMathlibExt.FreeSplitting.Internal

namespace Tree

variable {G V J : Type} [Group G] [MulAction G V] (T : Tree G V J)

section Collapse

variable (S : J → Prop)

/-- Two vertices are identified when only collapsed edges separate them. -/
@[expose] public def colSetoid : Setoid V where
  r x y := ∀ e ∈ T.sep x y, S e.2
  iseqv :=
    { refl := fun x e he => by simp [sep_self] at he
      symm := fun {x y} h e he => h e (T.sep_comm x y ▸ he)
      trans := fun {x y z} h h' e he => (T.sep_subset x y z he).elim (h e) (h' e) }

/-- The vertices after collapsing the edges in the orbits `S`. -/
@[expose] public def Col : Type := Quotient (T.colSetoid S)

/-- The class of a vertex after a collapse. -/
@[expose] public def toCol (x : V) : T.Col S := Quotient.mk (T.colSetoid S) x

private theorem toCol_eq {x y : V} : T.toCol S x = T.toCol S y ↔ ∀ e ∈ T.sep x y, S e.2 :=
  Quotient.eq (r := T.colSetoid S)

private theorem toCol_surjective : Function.Surjective (T.toCol S) := Quotient.exists_rep

-- The group acts on the vertices after a collapse.
public instance colAction : MulAction G (T.Col S) where
  smul g := Quotient.map (sa := T.colSetoid S) (sb := T.colSetoid S) (g • ·) fun x y h e he =>
    h (g⁻¹ * e.1, e.2) ((T.mem_sep_smul g e x y).1 he)
  one_smul := by
    rintro ⟨x⟩
    exact congrArg (T.toCol S) (one_smul G x)
  mul_smul := by
    rintro g h ⟨x⟩
    exact congrArg (T.toCol S) (mul_smul g h x)

/-- The tree obtained by collapsing the edges in the orbits `S`. -/
@[expose] public def collapse : Tree G (T.Col S) {j : J // ¬ S j} where
  o j := T.toCol S (T.o j.1)
  t j := T.toCol S (T.t j.1)
  side j := Quotient.lift (s := T.colSetoid S) (T.side j.1) fun x y h => by
    by_contra hne
    refine j.2 (h (1, j.1) ?_)
    simpa [mem_sep, sd] using hne
  side_o j := T.side_o j.1
  side_t j := T.side_t j.1
  side_eq j i g h := T.side_eq j.1 i.1 g fun h' => h (by
    rw [Prod.mk.injEq] at h' ⊢
    exact ⟨h'.1, Subtype.ext h'.2⟩)
  conn h hh x y hx := by
    obtain ⟨x, rfl⟩ := T.toCol_surjective S x
    obtain ⟨y, rfl⟩ := T.toCol_surjective S y
    refine T.conn (fun z => h (T.toCol S z)) (fun g j => ?_) x y hx
    by_cases hj : S j
    · have : T.toCol S (g • T.o j) = T.toCol S (g • T.t j) := by
        rw [toCol_eq]
        intro e he
        have h1 := T.sep_edge (g, j)
        rw [show T.src (g, j) = g • T.o j from rfl, show T.tgt (g, j) = g • T.t j from rfl] at h1
        rw [h1, Set.mem_singleton_iff] at he
        rwa [he]
      rw [this]
    · exact hh g ⟨j, hj⟩

private theorem mem_sep_collapse {x y : V} {e : G × {j : J // ¬ S j}} :
    e ∈ (T.collapse S).sep (T.toCol S x) (T.toCol S y) ↔ (e.1, e.2.1) ∈ T.sep x y := Iff.rfl

-- Collapsing edges of length zero does not change lengths.
public theorem len_collapse (l : J → ℝ) (hl : ∀ j, S j → l j = 0) (x y : V) :
    (T.collapse S).len (fun j => l j.1) (T.toCol S x) (T.toCol S y) = T.len l x y := by
  classical
  unfold len
  rw [← Finset.sum_filter_add_sum_filter_not (T.sep_finite x y).toFinset (fun e => S e.2)
    (fun e => l e.2), Finset.sum_eq_zero (s := Finset.filter _ _), zero_add]
  · refine Finset.sum_bij (fun e _ => (e.1, e.2.1)) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Set.Finite.mem_toFinset, mem_sep_collapse] at he
      simpa using ⟨he, e.2.2⟩
    · intro e _ e' _ h
      rw [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Subtype.ext h.2)
    · intro e he
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at he
      exact ⟨(e.1, ⟨e.2, he.2⟩), by simpa [mem_sep_collapse] using he.1, rfl⟩
    · intro e _; rfl
  · intro e he
    exact hl _ (Finset.mem_filter.1 he).2

end Collapse

section Insert

/-- Edges at the vertex `w`, with at most one in each orbit of oriented edges. -/
public structure Star (w : V) (I : Set (G × J)) : Prop where
  at_ : ∀ e ∈ I, T.At e w
  uniq_o : ∀ g g' j, (g, j) ∈ I → (g', j) ∈ I → g • T.o j = w → g' • T.o j = w → g = g'
  uniq_t : ∀ g g' j, (g, j) ∈ I → (g', j) ∈ I → g • T.t j = w → g' • T.t j = w → g = g'

variable (w : V) (I : Set (G × J))

/-- The vertex of the old tree under a vertex of the new one. -/
@[expose] public def proj : V ⊕ G → V := Sum.elim id (· • w)

-- The projection of the new vertices to the old ones is equivariant.
public theorem proj_smul (g : G) (x : V ⊕ G) : proj w (g • x) = g • proj w x := by
  rcases x with x | h
  · rfl
  · simp [proj, mul_smul]

open Classical in
/-- The new place of the end `x` of a representative of the orbit `j`. -/
@[expose] public noncomputable def newEnd (x : V) (j : J) : V ⊕ G :=
  if h : ∃ g, (g, j) ∈ I ∧ g • x = w then Sum.inr h.choose⁻¹ else Sum.inl x

/-- The vertex lies beyond one of the edges in `I`. -/
@[expose] public def Beyond (x : V) : Prop := ∃ a ∈ I, a ∈ T.sep w x

/-- The vertex of the new tree lies beyond the new edge. -/
@[expose] public def BeyondNew : V ⊕ G → Prop :=
  Sum.elim (T.Beyond w I) fun h => h = 1 ∨ T.Beyond w I (h • w)

variable {w I}

-- The new place of an end projects to the old end.
public theorem proj_newEnd (x : V) (j : J) : proj w (newEnd w I x j) = x := by
  unfold newEnd
  split_ifs with h
  · obtain ⟨-, h2⟩ := h.choose_spec
    change h.choose⁻¹ • w = x
    rw [inv_smul_eq_iff, h2]
  · rfl

-- An end that no moved edge has at `w` stays an old vertex.
public theorem newEnd_eq_inl {x : V} {j : J} (h : ∀ g, (g, j) ∈ I → g • x ≠ w) :
    newEnd w I x j = Sum.inl x := by
  unfold newEnd
  rw [dite_eq_right]
  rintro ⟨g, h1, h2⟩
  exact h g h1 h2

-- The initial end of a moved edge becomes a new vertex, if it is at `w`.
public theorem newEnd_o {T : Tree G V J} (hI : T.Star w I) {g : G} {j : J} (h : (g, j) ∈ I)
    (hw : g • T.o j = w) : newEnd w I (T.o j) j = Sum.inr g⁻¹ := by
  have h' : ∃ g, (g, j) ∈ I ∧ g • T.o j = w := ⟨g, h, hw⟩
  unfold newEnd
  rw [dite_eq_left h', hI.uniq_o _ _ j h'.choose_spec.1 h h'.choose_spec.2 hw]

-- The terminal end of a moved edge becomes a new vertex, if it is at `w`.
public theorem newEnd_t {T : Tree G V J} (hI : T.Star w I) {g : G} {j : J} (h : (g, j) ∈ I)
    (hw : g • T.t j = w) : newEnd w I (T.t j) j = Sum.inr g⁻¹ := by
  have h' : ∃ g, (g, j) ∈ I ∧ g • T.t j = w := ⟨g, h, hw⟩
  unfold newEnd
  rw [dite_eq_left h', hI.uniq_t _ _ j h'.choose_spec.1 h h'.choose_spec.2 hw]

private theorem newEnd_eq_inr {x : V} {j : J} {g : G} (h : g • newEnd w I x j = Sum.inr 1) :
    (g, j) ∈ I ∧ g • x = w := by
  unfold newEnd at h
  split_ifs at h with h'
  · have h2 : g * h'.choose⁻¹ = 1 := Sum.inr_injective h
    rw [mul_inv_eq_one] at h2
    rw [h2]; exact h'.choose_spec
  · exact absurd h (by simp)

-- Beyond the new edge lie its new end and the vertices beyond the moved edges.
public theorem beyondNew_iff (y : V ⊕ G) :
    T.BeyondNew w I y ↔ y = Sum.inr 1 ∨ T.Beyond w I (proj w y) := by
  rcases y with x | h
  · simp [BeyondNew, proj]
  · simp [BeyondNew, proj]

private theorem beyond_congr {x y : V} (h : ∀ a ∈ I, a ∉ T.sep x y) : T.Beyond w I x ↔ T.Beyond w I
    y := by
  unfold Beyond
  refine exists_congr fun a => and_congr_right fun ha => ?_
  have := h a ha
  rw [mem_sep, not_not] at this
  rw [mem_sep, mem_sep, this]

open Classical in
/-- Insert a new edge at the vertex `w`, and move the edges in `I` to its new end. -/
@[expose] public noncomputable def insert {T : Tree G V J} (hI : T.Star w I) :
    Tree G (V ⊕ G) (Option J) where
  o j := j.elim (Sum.inl w) fun j => newEnd w I (T.o j) j
  t j := j.elim (Sum.inr 1) fun j => newEnd w I (T.t j) j
  side j y := j.elim (decide (T.BeyondNew w I y)) fun j => T.side j (proj w y)
  side_o j := by
    cases j with
    | none =>
      refine decide_eq_false fun h => ?_
      rw [Option.elim_none, beyondNew_iff] at h
      rcases h with h | ⟨a, -, ha⟩
      · exact absurd h (by simp)
      · simp [proj, sep_self] at ha
    | some j => simp only [Option.elim_some, proj_newEnd, T.side_o]
  side_t j := by
    cases j with
    | none => simp [BeyondNew]
    | some j => simp only [Option.elim_some, proj_newEnd, T.side_t]
  side_eq j i g hne := by
    cases j with
    | some j =>
      simp only [Option.elim_some, proj_smul]
      cases i with
      | none => simp [proj]
      | some i =>
        simp only [Option.elim_some, proj_newEnd]
        exact T.side_eq j i g fun h => hne (by
          rw [Prod.mk.injEq] at h ⊢; exact ⟨h.1, congrArg some h.2⟩)
    | none =>
      simp only [Option.elim_none, decide_eq_decide]
      cases i with
      | none =>
        have hg : g ≠ 1 := fun h => hne (by rw [h])
        simp only [Option.elim_none]
        rw [beyondNew_iff, beyondNew_iff]
        have h1 : g • (Sum.inl w : V ⊕ G) ≠ Sum.inr 1 := by simp
        have h2 : g • (Sum.inr 1 : V ⊕ G) ≠ Sum.inr 1 := by simp [hg]
        simp only [h1, h2, false_or, proj_smul]
        simp [proj]
      | some i =>
        simp only [Option.elim_some]
        rw [beyondNew_iff, beyondNew_iff]
        simp only [proj_smul, proj_newEnd]
        by_cases hi : (g, i) ∈ I
        · -- both ends are beyond the new edge
          have hsep := T.sep_edge (g, i)
          rw [show T.src (g, i) = g • T.o i from rfl, show T.tgt (g, i) = g • T.t i from rfl]
            at hsep
          rcases hI.at_ _ hi with h | h
          · have h' : g • T.o i = w := h
            refine iff_of_true (Or.inl ?_) (Or.inr ⟨(g, i), hi, by rw [← h', hsep]; rfl⟩)
            rw [newEnd_o hI hi h']; simp
          · have h' : g • T.t i = w := h
            refine iff_of_true (Or.inr ⟨(g, i), hi, by rw [← h', T.sep_comm, hsep]; rfl⟩)
              (Or.inl ?_)
            rw [newEnd_t hI hi h']; simp
        · have h1 : ∀ x, g • newEnd w I x i ≠ Sum.inr 1 := fun x h => hi (newEnd_eq_inr h).1
          simp only [h1, false_or]
          refine beyond_congr T fun a ha h => hi ?_
          have hsep := T.sep_edge (g, i)
          rw [show T.src (g, i) = g • T.o i from rfl, show T.tgt (g, i) = g • T.t i from rfl]
            at hsep
          rw [hsep, Set.mem_singleton_iff] at h
          rwa [← h]
  conn h hh := by
    have h1 : ∀ g : G, h (Sum.inl (g • w)) ↔ h (Sum.inr g) := by
      intro g
      have := hh g none
      simp only [Option.elim_none, Sum.smul_inl, Sum.smul_inr, smul_eq_mul, mul_one] at this
      exact this
    have h2 : ∀ (x : V) (j : J) (g : G), h (g • newEnd w I x j) ↔ h (Sum.inl (g • x)) := by
      intro x j g
      unfold newEnd
      split_ifs with h'
      · have h3 := h1 (g * h'.choose⁻¹)
        have h4 : (g * h'.choose⁻¹) • w = g • x := by
          rw [mul_smul]; congr 1
          rw [inv_smul_eq_iff, h'.choose_spec.2]
        rw [h4] at h3
        rw [h3]; rfl
      · rfl
    have h3 : ∀ x y, h (Sum.inl x) → h (Sum.inl y) := by
      refine T.conn (fun x => h (Sum.inl x)) fun g j => ?_
      have := hh g (some j)
      simp only [Option.elim_some] at this
      rwa [h2, h2] at this
    have h4 : ∀ y : V ⊕ G, h y ↔ h (Sum.inl (proj w y)) := by
      rintro (x | g)
      · rfl
      · exact (h1 g).symm
    intro x y hx
    rw [h4] at hx ⊢
    exact h3 _ _ hx

-- The side of the new edge tells whether a vertex lies beyond it.
public theorem side_insert_none {T : Tree G V J} (hI : T.Star w I) (y : V ⊕ G) :
    (insert hI).side none y = true ↔ T.BeyondNew w I y := by
  simp only [insert, Option.elim_none, decide_eq_true_eq]

-- An old edge separates two vertices exactly when it separates their projections.
public theorem mem_sep_insert_some {T : Tree G V J} (hI : T.Star w I) {x y : V ⊕ G} {g : G}
    {j : J} :
    (g, some j) ∈ (insert hI).sep x y ↔ (g, j) ∈ T.sep (proj w x) (proj w y) := by
  simp only [mem_sep, sd, insert, Option.elim_some, proj_smul]

-- A new edge separates two vertices exactly when just one of them lies beyond it.
public theorem mem_sep_insert_none {T : Tree G V J} (hI : T.Star w I) {x y : V ⊕ G} {g : G} :
    (g, none) ∈ (insert hI).sep x y ↔
      ¬ (T.BeyondNew w I (g⁻¹ • x) ↔ T.BeyondNew w I (g⁻¹ • y)) := by
  simp only [mem_sep, sd, insert, Option.elim_none, ne_eq, decide_eq_decide]

-- Finitely many edges of each orbit are moved.
public theorem Star.finite {T : Tree G V J} (hI : T.Star w I) (j : J) :
    {g : G | (g, j) ∈ I}.Finite := by
  have h1 : {g : G | (g, j) ∈ I} ⊆ {g | (g, j) ∈ I ∧ g • T.o j = w} ∪
      {g | (g, j) ∈ I ∧ g • T.t j = w} := by
    intro g hg
    rcases hI.at_ _ hg with h | h
    · exact Or.inl ⟨hg, h⟩
    · exact Or.inr ⟨hg, h⟩
  refine Set.Finite.subset (Set.Finite.union ?_ ?_) h1
  · exact Set.Subsingleton.finite fun g hg g' hg' => hI.uniq_o g g' j hg.1 hg'.1 hg.2 hg'.2
  · exact Set.Subsingleton.finite fun g hg g' hg' => hI.uniq_t g g' j hg.1 hg'.1 hg.2 hg'.2

-- Inserting an edge of nonnegative length does not increase the distances between old vertices, if
-- this length is taken off every old edge once for each of its ends that is moved.
public theorem len_insert_le {T : Tree G V J} (hI : T.Star w I) (l' : Option J → ℝ)
    (h0 : 0 ≤ l' none) (l : J → ℝ)
    (hl : ∀ j, l j = l' (some j) + l' none * ({g : G | (g, j) ∈ I}.ncard : ℝ)) (x y : V) :
    (insert hI).len l' (Sum.inl x) (Sum.inl y) ≤ T.len l x y := by
  classical
  set s := (T.sep_finite x y).toFinset with hs
  set s' := ((insert hI).sep_finite (Sum.inl x) (Sum.inl y)).toFinset with hs'
  have hmem : ∀ g j, (g, some j) ∈ s' ↔ (g, j) ∈ s := by
    intro g j
    simp only [hs, hs', Set.Finite.mem_toFinset, mem_sep_insert_some]
    rfl
  -- the old edges
  have hold : ∑ e ∈ s' with e.2 ≠ none, l' e.2 = ∑ e ∈ s, l' (some e.2) := by
    symm
    refine Finset.sum_bij (fun e _ => (e.1, some e.2)) ?_ ?_ ?_ ?_
    · intro e he
      exact Finset.mem_filter.2 ⟨(hmem _ _).2 he, by simp⟩
    · intro e _ e' _ h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      exact Prod.ext h.1 h.2
    · rintro ⟨g, j⟩ he
      cases j with
      | none => simp at he
      | some j => exact ⟨(g, j), (hmem _ _).1 (Finset.mem_filter.1 he).1, rfl⟩
    · intro e _; rfl
  -- the new edges
  have hnew : ((s'.filter fun e => ¬ e.2 ≠ none).card : ℝ) ≤
      ∑ e ∈ s, ({g : G | (g, e.2) ∈ I}.ncard : ℝ) := by
    have key : ∀ g : G, (g, none) ∈ s' → ∃ a ∈ I, (g * a.1, a.2) ∈ s := by
      intro g hg
      simp only [hs', Set.Finite.mem_toFinset, mem_sep_insert_none] at hg
      have h1 : ¬ (T.Beyond w I (g⁻¹ • x) ↔ T.Beyond w I (g⁻¹ • y)) := by
        simpa [BeyondNew] using hg
      have h2 : ∃ a ∈ I, a ∈ T.sep (g⁻¹ • x) (g⁻¹ • y) := by
        by_contra h
        push Not at h
        exact h1 (beyond_congr T h)
      obtain ⟨a, ha, ha2⟩ := h2
      refine ⟨a, ha, ?_⟩
      rw [mem_sep_smul, inv_inv] at ha2
      simpa [hs] using ha2
    rcases (s'.filter fun e => ¬ e.2 ≠ none).eq_empty_or_nonempty with hemp | ⟨⟨g₀, j₀⟩, hne⟩
    · rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hne := Finset.mem_filter.1 hne
    have hj₀ : j₀ = none := by simpa using hne.2
    subst hj₀
    have : Nonempty (G × J) := ⟨(key g₀ hne.1).choose⟩
    choose! φ hφ hφ' using key
    have h1 : (s'.filter fun e => ¬ e.2 ≠ none).card ≤
        (s.sigma fun e => (hI.finite e.2).toFinset).card := by
      refine Finset.card_le_card_of_injOn
        (fun e => (⟨(e.1 * (φ e.1).1, (φ e.1).2), (φ e.1).1⟩ : Σ _ : G × J, G)) ?_ ?_
      · rintro ⟨g, j⟩ he
        have he := Finset.mem_filter.1 (Finset.mem_coe.1 he)
        have hj : j = none := by simpa using he.2
        subst hj
        refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨hφ' g he.1, ?_⟩)
        simpa using hφ g he.1
      · rintro ⟨g, j⟩ he ⟨g', j'⟩ he' h
        have he := Finset.mem_filter.1 (Finset.mem_coe.1 he)
        have he' := Finset.mem_filter.1 (Finset.mem_coe.1 he')
        have hj : j = none := by simpa using he.2
        have hj' : j' = none := by simpa using he'.2
        subst hj hj'
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
        have h2 := h.1.1
        rw [h.2] at h2
        rw [mul_right_cancel h2]
    rw [Finset.card_sigma] at h1
    refine le_trans (Nat.cast_le.2 h1) ?_
    rw [Nat.cast_sum]
    refine le_of_eq (Finset.sum_congr rfl fun e _ => ?_)
    rw [Set.ncard_eq_toFinset_card _ (hI.finite e.2)]
  unfold len
  rw [← hs', ← hs, ← Finset.sum_filter_add_sum_filter_not s' (fun e => e.2 ≠ none)
    (fun e => l' e.2), hold]
  have h3 : ∑ e ∈ s' with ¬ e.2 ≠ none, l' e.2 =
      ((s'.filter fun e => ¬ e.2 ≠ none).card : ℝ) * l' none := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he => ?_
    have : e.2 = none := by simpa using (Finset.mem_filter.1 he).2
    rw [this]
  rw [h3]
  have h4 : ∑ e ∈ s, l e.2 = ∑ e ∈ s, l' (some e.2) +
      (∑ e ∈ s, ({g : G | (g, e.2) ∈ I}.ncard : ℝ)) * l' none := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hl, mul_comm]
  rw [h4]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hnew h0) _

end Insert

end Tree

end MetaMathlibExt.FreeSplitting.Internal
