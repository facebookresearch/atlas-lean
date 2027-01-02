/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.TreeMoves
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Equivariant maps of trees and their stretch

A representative of an automorphism `α` of the group is a thick tree with a map of its vertices that
is equivariant up to `α`. Suppose that a representative has finitely many orbits of edges and that,
for nonnegative lengths, it stretches every edge at most by the factor `c` and some edge strictly
less. Then some representative with finitely many orbits of edges, at least one, stretches every
edge at most by a factor less than `c`, for positive lengths.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

variable {G : Type} [Group G]

/-- A thick tree with edge orbits `J` and a map of its vertices that is equivariant up to `α`. -/
public structure Rep (α : G ≃* G) (J : Type) where
  /-- The vertices. -/
  V : Type
  /-- The action. -/
  [act : MulAction G V]
  /-- The tree. -/
  T : Tree G V J
  /-- The map. -/
  f : V → V
  f_smul : ∀ g x, f (g • x) = α g • f x
  thick : T.Thick

attribute [instance] Rep.act

namespace Rep

variable {α : G ≃* G} {J : Type} (r : Rep α J)

/-- The image of an edge of the orbit `j` crosses an edge of the orbit `i`. -/
@[expose] public def Crosses (j i : J) : Prop :=
  ∃ g, (g, i) ∈ r.T.sep (r.f (r.T.o j)) (r.f (r.T.t j))

/-- The length of the image of a representative of an orbit of edges. -/
@[expose] public noncomputable def stretch (l : J → ℝ) (j : J) : ℝ :=
  r.T.len l (r.f (r.T.o j)) (r.f (r.T.t j))

/-- The map stretches every edge at most by the factor `c`. -/
@[expose] public def Lip (l : J → ℝ) (c : ℝ) : Prop := ∀ j, r.stretch l j ≤ c * l j

-- The image of an edge is a translate of the image of the representative of its orbit.
public theorem f_joins {e : G × J} {x y : r.V} (h : r.T.Joins e x y) :
    r.T.sep (r.f x) (r.f y) =
      r.T.sep (α e.1 • r.f (r.T.o e.2)) (α e.1 • r.f (r.T.t e.2)) := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · rw [← r.f_smul, ← r.f_smul]; rfl
  · rw [← r.f_smul, ← r.f_smul, r.T.sep_comm]; rfl

-- The length of the image of an edge is the stretch of its orbit.
public theorem len_joins (l : J → ℝ) {e : G × J} {x y : r.V} (h : r.T.Joins e x y) :
    r.T.len l (r.f x) (r.f y) = r.stretch l e.2 := by
  have h1 : r.T.len l (r.f x) (r.f y) =
      r.T.len l (α e.1 • r.f (r.T.o e.2)) (α e.1 • r.f (r.T.t e.2)) := by
    unfold Tree.len
    congr 1
    ext a
    simp [r.f_joins h]
  rw [h1, Tree.len_smul]
  rfl

-- Induction along the path from `x` to `y`.
public theorem path_induction (T : Tree G r.V J) (y : r.V) (P : r.V → Prop) (h0 : P y)
    (h1 : ∀ x x' a, T.Joins a x x' → a ∈ T.sep x y → P x' → P x) (x : r.V) : P x := by
  classical
  generalize hn : (T.sep_finite x y).toFinset.card = n
  induction n generalizing x with
  | zero =>
    have : T.sep x y = ∅ := by
      rw [Finset.card_eq_zero] at hn
      simpa using hn
    rw [T.eq_of_sep_eq_empty this]; exact h0
  | succ n ih =>
    have hxy : x ≠ y := by
      rintro rfl
      simp [Tree.sep_self] at hn
    obtain ⟨a, ha, hay⟩ := T.exists_first hxy
    obtain ⟨x', hx'⟩ := ha.exists_joins
    refine h1 x x' a hx' hay (ih x' ?_)
    have h2 : (T.sep_finite x' y).toFinset = (T.sep_finite x y).toFinset.erase a := by
      ext e; simp [hx'.sep_eq hay, and_comm]
    rw [h2, Finset.card_erase_of_mem (by simpa using hay), hn, Nat.add_sub_cancel]

-- If the image of a path crosses the edge `e`, then for some edge `a` of the path the image of an
-- edge of the orbit of `a` crosses an edge of the orbit of `e`.
private theorem exists_crosses {x y : r.V} {e : G × J} (he : e ∈ r.T.sep (r.f x) (r.f y)) :
    ∃ a ∈ r.T.sep x y, r.Crosses a.2 e.2 := by
  revert he
  refine r.path_induction r.T y (fun x => e ∈ r.T.sep (r.f x) (r.f y) →
    ∃ a ∈ r.T.sep x y, r.Crosses a.2 e.2) ?_ ?_ x
  · intro he; simp [Tree.sep_self] at he
  · intro x x' a hx ha ih he
    rcases r.T.sep_subset _ (r.f x') _ he with h | h
    · refine ⟨a, ha, (α a.1)⁻¹ * e.1, ?_⟩
      rw [r.f_joins hx, Tree.mem_sep_smul] at h
      exact h
    · obtain ⟨b, hb, hb'⟩ := ih h
      rw [hx.sep_eq ha] at hb
      exact ⟨b, hb.1, hb'⟩

section Collapse

variable (S : J → Prop)

/-- The representative after collapsing an invariant family of orbits of edges. -/
@[expose] public def col (hS : ∀ j i, S j → r.Crosses j i → S i) : Rep α {j : J // ¬ S j} where
  V := r.T.Col S
  T := r.T.collapse S
  f := Quotient.map (sa := r.T.colSetoid S) (sb := r.T.colSetoid S) r.f fun x y h e he => by
    obtain ⟨a, ha, hae⟩ := r.exists_crosses he
    exact hS _ _ (h a ha) hae
  f_smul := by
    rintro g ⟨x⟩
    exact congrArg (r.T.toCol S) (r.f_smul g x)
  thick := by
    rintro ⟨x⟩ a s
    obtain ⟨g, hg⟩ := r.thick x (a.1, a.2.1) s
    exact ⟨g, hg⟩

open Classical in
-- For nonnegative lengths, collapsing an invariant family of orbits of edges does not increase the
-- stretch of the other edges.
public theorem stretch_col_le (hS : ∀ j i, S j → r.Crosses j i → S i) {l : J → ℝ}
    (hl : ∀ j, 0 ≤ l j) (j : {j : J // ¬ S j}) :
    (r.col S hS).stretch (fun j => l j.1) j ≤ r.stretch l j.1 := by
  have h1 := r.T.len_collapse S (fun j => if S j then 0 else l j) (fun j hj => ite_eq_left hj)
    (r.f (r.T.o j.1)) (r.f (r.T.t j.1))
  have h2 : (fun j : {j : J // ¬ S j} => (if S j.1 then 0 else l j.1)) = fun j => l j.1 := by
    funext i; exact ite_eq_right i.2
  rw [h2] at h1
  unfold stretch
  refine (le_of_eq h1).trans ?_
  refine Finset.sum_le_sum fun e _ => ?_
  dsimp only
  split_ifs
  · exact hl _
  · exact le_rfl

end Collapse

/-- Some representative with at least one and at most `N` orbits of edges stretches every edge at
most by the factor `c`, for suitable positive lengths. -/
@[expose] public def _root_.MetaMathlibExt.FreeSplitting.Internal.HasRep (α : G ≃* G) (N : ℕ)
    (c : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (r : Rep α J) (l : J → ℝ),
    Fintype.card J ≤ N ∧ (∀ j, 0 < l j) ∧ r.Lip l c

-- Let there be finitely many orbits of edges. Suppose that, for nonnegative lengths, every edge is
-- stretched at most by the factor `c` and some edge strictly less. Then the same holds for some
-- nonnegative lengths for which the orbits stretched exactly by `c` form an invariant family.
private theorem exists_strict [Finite J] {l : J → ℝ} (hl : ∀ j, 0 ≤ l j) {c : ℝ}
    (h : r.Lip l c) (hs : ∃ j, r.stretch l j < c * l j) :
    ∃ l' : J → ℝ, (∀ j, 0 ≤ l' j) ∧ r.Lip l' c ∧ (∃ j, r.stretch l' j < c * l' j) ∧
      ∀ j i, r.stretch l' i < c * l' i → r.Crosses j i → r.stretch l' j < c * l' j := by
  classical
  have := Fintype.ofFinite J
  generalize hn : (Finset.univ.filter fun j => ¬ r.stretch l j < c * l j).card = n
  induction n using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  by_cases hcl : ∀ j i, r.stretch l i < c * l i → r.Crosses j i → r.stretch l j < c * l j
  · exact ⟨l, hl, h, hs, hcl⟩
  · push Not at hcl
    obtain ⟨j, i, hi, hji, hj⟩ := hcl
    have hst0 : 0 ≤ r.stretch l i := Tree.len_nonneg _ hl _ _
    have hcli : 0 < c * l i := lt_of_le_of_lt hst0 hi
    have hli : 0 < l i := lt_of_le_of_ne (hl i) fun h0 => by
      rw [← h0, mul_zero] at hcli; exact lt_irrefl _ hcli
    have hc : 0 < c := by
      by_contra hc
      exact absurd hcli (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (hl i)))
    -- shorten the edge `i` a little
    obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, 0 ≤ m ∧ m < l i ∧ r.stretch l i < c * m := by
      have h1 : r.stretch l i / c < l i := by rw [div_lt_iff₀ hc, mul_comm]; exact hi
      obtain ⟨m, h2, h3⟩ := exists_between h1
      refine ⟨m, (div_nonneg hst0 hc.le).trans h2.le, h3, ?_⟩
      rw [div_lt_iff₀ hc, mul_comm] at h2; exact h2
    set l₁ : J → ℝ := Function.update l i m with hl₁
    have hle : ∀ k, l₁ k ≤ l k := by
      intro k
      by_cases hk : k = i
      · subst hk; simp [hl₁, hm2.le]
      · simp [hl₁, Function.update_of_ne hk]
    have hst : ∀ k, r.stretch l₁ k ≤ r.stretch l k := fun k => Finset.sum_le_sum fun e _ => hle e.2
    have hl₁0 : ∀ k, 0 ≤ l₁ k := by
      intro k
      by_cases hk : k = i
      · subst hk; simpa [hl₁] using hm1
      · simpa [hl₁, Function.update_of_ne hk] using hl k
    have hstrict : ∀ k, r.stretch l k < c * l k → r.stretch l₁ k < c * l₁ k := by
      intro k hk
      by_cases hki : k = i
      · subst hki
        refine lt_of_le_of_lt (hst k) ?_
        simpa [hl₁] using hm3
      · refine lt_of_le_of_lt (hst k) ?_
        simpa [hl₁, Function.update_of_ne hki] using hk
    have hij : j ≠ i := by rintro rfl; exact (not_lt.2 hj) hi
    have hj' : r.stretch l₁ j < c * l₁ j := by
      have h1 : r.stretch l₁ j < r.stretch l j := by
        obtain ⟨g, hg⟩ := hji
        refine Finset.sum_lt_sum (fun e _ => hle e.2) ⟨(g, i), by simpa using hg, ?_⟩
        simpa [hl₁] using hm2
      refine lt_of_lt_of_le h1 ?_
      simpa [hl₁, Function.update_of_ne hij] using h j
    have hlip : r.Lip l₁ c := by
      intro k
      by_cases hk : r.stretch l k < c * l k
      · exact (hstrict k hk).le
      · have hki : k ≠ i := by rintro rfl; exact hk hi
        refine (hst k).trans ?_
        simpa [hl₁, Function.update_of_ne hki] using h k
    refine ih _ ?_ hl₁0 hlip ⟨j, hj'⟩ rfl
    rw [← hn]
    refine Finset.card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact fun h2 => hk (hstrict k h2)
    · have h2 := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ j, not_lt.2 hj⟩)
      exact (Finset.mem_filter.1 h2).2 hj'

-- Let there be finitely many orbits of edges. Suppose that, for nonnegative lengths, every edge is
-- stretched at most by the factor `c` and some edge strictly less. Then some representative, with
-- at least one and at most as many orbits of edges, stretches every edge at most by a factor
-- `c' < c`, for suitable positive lengths.
public theorem exists_lt_of_strict [Fintype J] {l : J → ℝ} (hl : ∀ j, 0 ≤ l j) {c : ℝ}
    (h : r.Lip l c) (hs : ∃ j, r.stretch l j < c * l j) :
    ∃ c' < c, HasRep α (Fintype.card J) c' := by
  classical
  obtain ⟨l', hl', hlip, ⟨j₀, hj₀⟩, hcl⟩ := r.exists_strict hl h hs
  set S : J → Prop := fun j => ¬ r.stretch l' j < c * l' j with hS
  have hSinv : ∀ j i, S j → r.Crosses j i → S i := fun j i hj hji hi => hj (hcl j i hi hji)
  have hst0 : ∀ j, 0 ≤ r.stretch l' j := fun j => Tree.len_nonneg _ hl' _ _
  have hpos : ∀ j, ¬ S j → 0 < l' j := by
    intro j hj
    rw [hS, not_not] at hj
    refine lt_of_le_of_ne (hl' j) fun h0 => ?_
    rw [← h0, mul_zero] at hj
    exact absurd hj (not_lt.2 (hst0 j))
  have : Nonempty {j : J // ¬ S j} := ⟨⟨j₀, not_not.2 hj₀⟩⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image (Finset.univ : Finset {j : J // ¬ S j})
    (fun j => r.stretch l' j.1 / l' j.1) Finset.univ_nonempty
  refine ⟨r.stretch l' k.1 / l' k.1, ?_, {j : J // ¬ S j}, inferInstance, inferInstance,
    r.col S hSinv, fun j => l' j.1, Fintype.card_subtype_le _, fun j => hpos j.1 j.2, fun j => ?_⟩
  · rw [div_lt_iff₀ (hpos k.1 k.2)]
    exact not_not.1 k.2
  · refine (r.stretch_col_le S hSinv hl' j).trans ?_
    have h1 := hk j (Finset.mem_univ j)
    rwa [div_le_iff₀ (hpos j.1 j.2)] at h1

section Insert

variable {w : r.V} {I : Set (G × J)}

/-- The representative after inserting an edge at `w` whose new end is mapped to `z`. -/
@[expose] public noncomputable def ins (hI : r.T.Star w I) (hne : I.Nonempty)
    (ho : ∃ e, r.T.At e w ∧ e ∉ I) (z : r.V) : Rep α (Option J) where
  V := r.V ⊕ G
  T := Tree.insert hI
  f := Sum.elim (fun x => Sum.inl (r.f x)) fun h => Sum.inl (α h • z)
  f_smul := by
    rintro g (x | h)
    · exact congrArg Sum.inl (r.f_smul g x)
    · simp [mul_smul]
  thick := by
    -- an edge at `w` separates `w` from a point of each orbit
    have key : ∀ (v : r.V) (a : G × J), ∃ g : G, a ∈ r.T.sep w (g • v) := by
      intro v a
      obtain ⟨g, hg⟩ := r.thick v a (!r.T.sd a w)
      refine ⟨g, ?_⟩
      rw [Tree.mem_sep, hg]
      cases r.T.sd a w <;> simp
    rintro v ⟨h, _ | j⟩ s
    · have hsd : ∀ g : G, (Tree.insert hI).sd (h, none) ((h * g) • v) =
          (Tree.insert hI).side none (g • v) := by
        intro g
        simp [Tree.sd, mul_smul]
      cases s with
      | true =>
        obtain ⟨a, ha⟩ := hne
        obtain ⟨g, hg⟩ := key (Tree.proj w v) a
        refine ⟨h * g, (hsd g).trans ?_⟩
        refine (Tree.side_insert_none hI _).2 ((Tree.beyondNew_iff r.T _).2 (Or.inr ⟨a, ha, ?_⟩))
        rwa [Tree.proj_smul]
      | false =>
        obtain ⟨e, he, heI⟩ := ho
        obtain ⟨g, hg⟩ := key (Tree.proj w v) e
        refine ⟨h * g, (hsd g).trans ?_⟩
        refine Bool.eq_false_iff.2 fun hB => ?_
        rcases (Tree.beyondNew_iff r.T _).1 ((Tree.side_insert_none hI _).1 hB) with h1 |
            ⟨a, ha, h1⟩
        · have h2 := congrArg (Tree.proj (G := G) w) h1
          rw [Tree.proj_smul] at h2
          have h3 : Tree.proj w (Sum.inr 1 : r.V ⊕ G) = w := one_smul G w
          rw [h2, h3, Tree.sep_self] at hg
          exact hg
        · rw [Tree.proj_smul] at h1
          exact heI (r.T.first_unique he (hI.at_ a ha) hg h1 ▸ ha)
    · obtain ⟨g, hg⟩ := r.thick (Tree.proj w v) (h, j) s
      refine ⟨g, ?_⟩
      rw [← hg]
      simp only [Tree.sd, Tree.insert, Option.elim_some, Tree.proj_smul]

/-- The lengths of the edges after the insertion of an edge of length `t`, if `t` is taken off every
old edge once for each edge of its orbit in `I`. -/
@[expose] public noncomputable def insLen (I : Set (G × J)) (l : J → ℝ) (t : ℝ) : Option J → ℝ :=
  fun o => o.elim t fun j => l j - t * ({g : G | (g, j) ∈ I}.ncard : ℝ)

/-- The conditions for placing the image of the new end at `z`. -/
public structure Fits (w : r.V) (I : Set (G × J)) (z : r.V) : Prop where
  star : r.T.Star w I
  sub : ∀ e ∈ I, ∀ y, r.T.Joins e w y → r.T.sep (r.f w) z ⊆ r.T.sep (r.f w) (r.f y)
  ne_far : ∀ e ∈ I, ∀ y, r.T.Joins e w y → z ≠ r.f y
  ne_near : z ≠ r.f w
  disj : ∀ g h j, (g, j) ∈ I → (h, j) ∈ I → g ≠ h → ∀ e ∈ r.T.sep (r.f w) z,
    (α (h * g⁻¹) * e.1, e.2) ∉ r.T.sep (r.f w) z
  free : ∀ g h j, (g, j) ∈ I → (h, j) ∈ I → g ≠ h → α (h * g⁻¹) • z ≠ z
  nonempty : I.Nonempty
  other : ∃ e, r.T.At e w ∧ e ∉ I

variable {r}

-- The new image of the end `x` of a representative of the orbit `j`.
private theorem ins_f_newEnd (hI : r.T.Star w I) (hne : I.Nonempty)
    (ho : ∃ e, r.T.At e w ∧ e ∉ I) (z : r.V) (x : r.V) (j : J) :
    (∃ g, (g, j) ∈ I ∧ g • x = w ∧
      (r.ins hI hne ho z).f (Tree.newEnd w I x j) = Sum.inl (α g⁻¹ • z)) ∨
    ((∀ g, (g, j) ∈ I → g • x ≠ w) ∧
      (r.ins hI hne ho z).f (Tree.newEnd w I x j) = Sum.inl (r.f x)) := by
  by_cases h : ∃ g, (g, j) ∈ I ∧ g • x = w
  · left
    refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
    unfold Tree.newEnd
    rw [dite_eq_left h]; rfl
  · right
    push Not at h
    exact ⟨h, by rw [Tree.newEnd_eq_inl h]; rfl⟩

private theorem smul_sep_subset (T : Tree G r.V J) {g : G} {x y z : r.V}
    (h : T.sep (g • x) (g • y) ⊆ T.sep (g • x) (g • z)) : T.sep x y ⊆ T.sep x z := by
  intro e he
  have h1 : (g * e.1, e.2) ∈ T.sep (g • x) (g • y) := by
    rw [Tree.mem_sep_smul]; simpa using he
  have h2 := h h1
  rw [Tree.mem_sep_smul] at h2
  simpa using h2

-- The number of moved ends of a representative of the orbit `j`.
private theorem ncard_moved (hI : r.T.Star w I) (j : J) :
    (({g : G | (g, j) ∈ I}.ncard : ℝ)) =
      ({g : G | (g, j) ∈ I ∧ g • r.T.o j = w}.ncard : ℝ) +
      ({g : G | (g, j) ∈ I ∧ g • r.T.t j = w}.ncard : ℝ) := by
  have h1 : {g : G | (g, j) ∈ I} = {g : G | (g, j) ∈ I ∧ g • r.T.o j = w} ∪
      {g : G | (g, j) ∈ I ∧ g • r.T.t j = w} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_union, ← and_or_left]
    exact ⟨fun h => ⟨h, hI.at_ _ h⟩, fun h => h.1⟩
  have hd : Disjoint {g : G | (g, j) ∈ I ∧ g • r.T.o j = w}
      {g : G | (g, j) ∈ I ∧ g • r.T.t j = w} := by
    rw [Set.disjoint_left]
    rintro g ⟨-, h2⟩ ⟨-, h3⟩
    exact (Tree.Joins.ne (T := r.T) (e := (g, j)) (Or.inl ⟨rfl, rfl⟩)) (h2.trans h3.symm)
  rw [h1, Set.ncard_union_eq hd ((hI.finite j).subset fun g hg => hg.1)
    ((hI.finite j).subset fun g hg => hg.1), Nat.cast_add]

private theorem ncard_eq_one {g : G} {j : J} {x : r.V}
    (hu : ∀ g g', (g, j) ∈ I → (g', j) ∈ I → g • x = w → g' • x = w → g = g')
    (hg : (g, j) ∈ I) (hgx : g • x = w) :
    ({g : G | (g, j) ∈ I ∧ g • x = w}.ncard : ℝ) = 1 := by
  have : {g : G | (g, j) ∈ I ∧ g • x = w} = {g} := by
    ext g'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => hu _ _ h.1 hg h.2 hgx, by rintro rfl; exact ⟨hg, hgx⟩⟩
  rw [this, Set.ncard_singleton, Nat.cast_one]

private theorem ncard_eq_zero {j : J} {x : r.V} (h : ∀ g, (g, j) ∈ I → g • x ≠ w) :
    ({g : G | (g, j) ∈ I ∧ g • x = w}.ncard : ℝ) = 0 := by
  have : {g : G | (g, j) ∈ I ∧ g • x = w} = ∅ := by
    ext g'
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h' => h _ h'.1 h'.2
  rw [this, Set.ncard_empty, Nat.cast_zero]

-- Let every edge be stretched at most by the factor `c > 0`, and let an insertion fit. The images
-- of the new ends of an old edge are old vertices. Their old distance is at most `c` times the new
-- length of the edge, when the inserted edge has length `r.T.len l (r.f w) z / c`. They are
-- different if the map does not identify the old ends.
private theorem Fits.core {z : r.V} (hF : r.Fits w I z) {l : J → ℝ} {c : ℝ}
    (hc : 0 < c) (h : r.Lip l c) (j : J) : ∃ x y,
    (r.ins hF.star hF.nonempty hF.other z).f (Tree.newEnd w I (r.T.o j) j) = Sum.inl x ∧
    (r.ins hF.star hF.nonempty hF.other z).f (Tree.newEnd w I (r.T.t j) j) = Sum.inl y ∧
    r.T.len l x y ≤ c * insLen I l (r.T.len l (r.f w) z / c) (some j) ∧
    (r.f (r.T.o j) ≠ r.f (r.T.t j) → x ≠ y) := by
  set t := r.T.len l (r.f w) z / c with ht
  have hct : c * t = r.T.len l (r.f w) z := mul_div_cancel₀ _ hc.ne'
  -- the part cut off at a moved end
  have hcut : ∀ (g : G) (j : J) (x y : r.V), (g, j) ∈ I → g • x = w → r.T.Joins (1, j) x y →
      r.T.sep (r.f x) (α g⁻¹ • z) ⊆ r.T.sep (r.f x) (r.f y) ∧
      r.T.len l (r.f x) (α g⁻¹ • z) = c * t ∧ α g⁻¹ • z ≠ r.f y := by
    intro g j x y hg hgx hxy
    have hx : r.f x = α g⁻¹ • r.f w := by rw [← hgx, r.f_smul, ← mul_smul, ← map_mul]; simp
    have hj := hxy.smul g
    rw [hgx, mul_one] at hj
    refine ⟨smul_sep_subset r.T (g := α g) ?_, ?_, ?_⟩
    · have h1 := hF.sub _ hg _ hj
      rw [r.f_smul] at h1
      have h2 : α g • r.f x = r.f w := by rw [← r.f_smul, hgx]
      rw [h2]
      simpa [← mul_smul, ← map_mul] using h1
    · rw [hx, Tree.len_smul, hct]
    · intro h1
      refine hF.ne_far _ hg _ hj ?_
      rw [r.f_smul, ← h1, ← mul_smul, ← map_mul]; simp
  have hJ : r.T.Joins (1, j) (r.T.o j) (r.T.t j) :=
    Or.inl ⟨by simp [Tree.src], by simp [Tree.tgt]⟩
  have hs := h j
  unfold stretch at hs
  have hin : insLen I l t (some j) = l j - t * (
      ({g : G | (g, j) ∈ I ∧ g • r.T.o j = w}.ncard : ℝ) +
      ({g : G | (g, j) ∈ I ∧ g • r.T.t j = w}.ncard : ℝ)) := by
    rw [← ncard_moved hF.star]; rfl
  rw [hin]
  rcases ins_f_newEnd hF.star hF.nonempty hF.other z (r.T.o j) j with ⟨g, hg, hgo, e1⟩ | ⟨ho, e1⟩
      <;>
    rcases ins_f_newEnd hF.star hF.nonempty hF.other z (r.T.t j) j with ⟨g', hg', hgt, e2⟩ |
        ⟨ht', e2⟩ <;>
    refine ⟨_, _, e1, e2, ?_⟩
  · -- both ends are moved
    rw [ncard_eq_one (fun a b => hF.star.uniq_o a b j) hg hgo,
      ncard_eq_one (fun a b => hF.star.uniq_t a b j) hg' hgt]
    obtain ⟨h1, h2, -⟩ := hcut g j _ _ hg hgo hJ
    obtain ⟨h3, h4, -⟩ := hcut g' j _ _ hg' hgt hJ.symm
    have hne : g ≠ g' := by
      rintro rfl
      exact (hJ.smul g).ne (hgo.trans hgt.symm)
    refine ⟨?_, fun _ h0 => hF.free g g' j hg hg' hne ?_⟩
    · have h5 := r.T.len_of_subset l h1
      have h6 : r.T.sep (r.f (r.T.t j)) (α g'⁻¹ • z) ⊆
          r.T.sep (r.f (r.T.t j)) (α g⁻¹ • z) := by
        rw [r.T.sep_comm (r.f (r.T.t j)) (α g⁻¹ • z), r.T.sep_of_subset h1]
        intro e he
        refine ⟨by rw [r.T.sep_comm]; exact h3 he, fun he2 => ?_⟩
        have e3 : r.f (r.T.o j) = α g⁻¹ • r.f w := by
          rw [← hgo, r.f_smul, ← mul_smul, ← map_mul]; simp
        have e4 : r.f (r.T.t j) = α g'⁻¹ • r.f w := by
          rw [← hgt, r.f_smul, ← mul_smul, ← map_mul]; simp
        rw [e4, Tree.mem_sep_smul] at he
        rw [e3, Tree.mem_sep_smul] at he2
        refine hF.disj g g' j hg hg' hne _ he2 ?_
        convert he using 2
        simp [mul_assoc]
      have h7 := r.T.len_of_subset l h6
      rw [r.T.len_comm l (r.f (r.T.t j)) (α g⁻¹ • z)] at h7
      rw [r.T.len_comm l (α g⁻¹ • z) (α g'⁻¹ • z)]
      nlinarith
    · rw [map_mul, mul_smul, h0, ← mul_smul, ← map_mul]; simp
  · rw [ncard_eq_one (fun a b => hF.star.uniq_o a b j) hg hgo, ncard_eq_zero ht']
    obtain ⟨h1, h2, h3⟩ := hcut g j _ _ hg hgo hJ
    have h5 := r.T.len_of_subset l h1
    exact ⟨by nlinarith, fun _ => h3⟩
  · rw [ncard_eq_one (fun a b => hF.star.uniq_t a b j) hg' hgt, ncard_eq_zero ho]
    obtain ⟨h3, h4, h6⟩ := hcut g' j _ _ hg' hgt hJ.symm
    have h5 := r.T.len_of_subset l h3
    rw [r.T.len_comm l (r.f (r.T.t j)) (r.f (r.T.o j)),
      r.T.len_comm l (α g'⁻¹ • z) (r.f (r.T.o j))] at h5
    exact ⟨by nlinarith, fun _ => h6.symm⟩
  · rw [ncard_eq_zero ho, ncard_eq_zero ht']
    exact ⟨by nlinarith, id⟩

-- Let the lengths be nonnegative and let every edge be stretched at most by the factor `c > 0`.
-- This also holds after an insertion that fits, for the lengths given by `insLen` when the inserted
-- edge has length `r.T.len l (r.f w) z / c`.
public theorem Fits.lip {z : r.V} (hF : r.Fits w I z) {l : J → ℝ} (hl : ∀ j, 0 ≤ l j) {c : ℝ}
    (hc : 0 < c) (h : r.Lip l c) :
    (r.ins hF.star hF.nonempty hF.other z).Lip (insLen I l (r.T.len l (r.f w) z / c)) c := by
  have ht0 : 0 ≤ r.T.len l (r.f w) z / c := div_nonneg (Tree.len_nonneg _ hl _ _) hc.le
  have hle : ∀ x y, (r.ins hF.star hF.nonempty hF.other z).T.len
      (insLen I l (r.T.len l (r.f w) z / c))
      (Sum.inl x) (Sum.inl y) ≤ r.T.len l x y :=
    Tree.len_insert_le hF.star _ ht0 l fun j => by simp [insLen]
  intro o
  cases o with
  | none =>
    refine (hle _ _).trans (le_of_eq ?_)
    simp [insLen, mul_div_cancel₀ _ hc.ne']
  | some j =>
    obtain ⟨x, y, e1, e2, h1, -⟩ := hF.core hc h j
    change (r.ins hF.star hF.nonempty hF.other z).T.len _
        ((r.ins hF.star hF.nonempty hF.other z).f (Tree.newEnd w I (r.T.o j) j))
      ((r.ins hF.star hF.nonempty hF.other z).f (Tree.newEnd w I (r.T.t j) j)) ≤ _
    rw [e1, e2]
    exact (hle _ _).trans h1

-- If the lengths of the edges are positive, different vertices have positive distance.
public theorem _root_.MetaMathlibExt.FreeSplitting.Internal.Tree.len_pos {V : Type} [MulAction G V]
    (T : Tree G V J) {l : J → ℝ} (hl : ∀ j, 0 < l j) {x y : V} (h : x ≠ y) : 0 < T.len l x y := by
  obtain ⟨a, -, ha⟩ := T.exists_first h
  exact lt_of_lt_of_le (hl a.2) (T.le_len (fun j => (hl j).le) ha)

-- Let the lengths be positive, let every edge be stretched at most by the factor `c > 0`, and let
-- the map not identify the ends of any edge. After an insertion that fits, the lengths used in
-- `Fits.lip` are positive.
public theorem Fits.pos {z : r.V} (hF : r.Fits w I z) {l : J → ℝ} (hl : ∀ j, 0 < l j) {c : ℝ}
    (hc : 0 < c) (h : r.Lip l c) (hf : ∀ j, r.f (r.T.o j) ≠ r.f (r.T.t j)) (o : Option J) :
    0 < insLen I l (r.T.len l (r.f w) z / c) o := by
  cases o with
  | none => exact div_pos (r.T.len_pos hl hF.ne_near.symm) hc
  | some j =>
    obtain ⟨x, y, -, -, h1, h2⟩ := hF.core hc h j
    have h3 := r.T.len_pos hl (h2 (hf j))
    exact (mul_pos_iff_of_pos_left hc).1 (lt_of_lt_of_le h3 h1)

end Insert

end Rep

end MetaMathlibExt.FreeSplitting.Internal
