/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.GroupAction.Defs
public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Tree

/-!
# Trees of free groups and blowing up the vertices of a tree

The tree of a free group for a free basis, and the tree with free action on vertices obtained from
a tree by replacing each vertex by a tree for its stabiliser.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

open FreeGroup

-- The word of a product with a generator on the right.
private theorem toWord_mul_of {B : Type} [DecidableEq B] (g : FreeGroup B) (i : B) :
    (g * of i).toWord = g.toWord ++ [(i, true)] ∨ g.toWord = (g * of i).toWord ++ [(i, false)] := by
  have h : (g * of i).toWord = _ := toWord_mul_mk_eq i true g
  split_ifs at h with h1
  · exact Or.inr (by rw [h]; exact (List.dropLast_append_getLast? _ h1).symm)
  · exact Or.inl (by rw [h, List.concat_eq_append])

/-- The tree of a free group for its free basis. -/
@[expose] public def cayley (B : Type) [DecidableEq B] : Tree (FreeGroup B) (FreeGroup B) B where
  o _ := 1
  t b := of b
  side b g := decide (g.toWord.head? = some (b, true))
  side_o b := by simp
  side_t b := by simp
  side_eq j i g h := by
    simp only [smul_eq_mul, mul_one, decide_eq_decide]
    rcases toWord_mul_of g i with h1 | h1
    · rw [h1]
      cases h2 : g.toWord with
      | nil =>
        have hg : g = 1 := toWord_eq_nil_iff.1 h2
        have hij : i ≠ j := fun hij => h (by rw [hg, hij])
        simp [hij]
      | cons x u => simp
    · rw [h1]
      cases h2 : (g * of i).toWord with
      | nil => simp
      | cons x u => simp
  conn h hh x y hx := by
    have h1 : ∀ g b, h g ↔ h (g * of b) := fun g b => by
      have := hh g b
      simpa using this
    have h2 : ∀ z g, h g ↔ h (g * z) := by
      intro z
      induction z using FreeGroup.induction_on with
      | one => simp
      | of b => exact fun g => h1 g b
      | inv_of b _ => exact fun g => by rw [h1 (g * (of b)⁻¹) b, inv_mul_cancel_right]
      | mul a b ha hb => exact fun g => by rw [ha, hb, mul_assoc]
    have := (h2 (x⁻¹ * y) x).1 hx
    rwa [mul_inv_cancel_left] at this

section Transport

variable {A : Type} [Group A] {B : Type} [DecidableEq B]

/-- The tree of a free group, seen through an isomorphism. -/
@[expose] public def cayleyOf (e : A ≃* FreeGroup B) : Tree A A B where
  o _ := 1
  t b := e.symm (of b)
  side b a := (cayley B).side b (e a)
  side_o b := by rw [_root_.map_one]; exact (cayley B).side_o b
  side_t b := by rw [MulEquiv.apply_symm_apply]; exact (cayley B).side_t b
  side_eq j i g h := by
    have := (cayley B).side_eq j i (e g) fun h' => h (by
      rw [Prod.mk.injEq] at h' ⊢
      exact ⟨(map_eq_one_iff e e.injective).1 h'.1, h'.2⟩)
    simpa [cayley] using this
  conn h hh x y hx := by
    have := (cayley B).conn (fun g => h (e.symm g)) (fun g j => by
      have := hh (e.symm g) j
      simpa [cayley] using this) (e x) (e y) (by simpa using hx)
    simpa using this

end Transport

section BlowUp

variable {G V J : Type} [Group G] [MulAction G V]

/-- Representatives of the orbits of vertices, with trees for their stabilisers. -/
public structure Data (T : Tree G V J) (K : Type) (B : K → Type) where
  /-- The representatives. -/
  x : K → V
  /-- The orbit of the initial vertex of an edge. -/
  ko : J → K
  /-- An element carrying the representative to the initial vertex of an edge. -/
  lo : J → G
  /-- The orbit of the terminal vertex of an edge. -/
  kt : J → K
  /-- An element carrying the representative to the terminal vertex of an edge. -/
  lt : J → G
  /-- The trees of the stabilisers. -/
  C : ∀ k, Tree (MulAction.stabilizer G (x k)) (MulAction.stabilizer G (x k)) (B k)
  x_surj : ∀ v, ∃ (g : G) (k : K), v = g • x k
  x_inj : ∀ (g : G) k k', g • x k = x k' → k = k'
  o_eq : ∀ j, T.o j = lo j • x (ko j)
  t_eq : ∀ j, T.t j = lt j • x (kt j)

variable {T : Tree G V J} {K : Type} {B : K → Type} (D : Data T K B)

/-- The vertices of the blown up tree. -/
@[expose] public def Blow (G K : Type) : Type := G × K

/-- A vertex of the blown up tree. -/
@[expose] public def Blow.mk {G K : Type} (g : G) (k : K) : Blow G K := (g, k)

-- The group acts on the vertices of a blown up tree by multiplication on the first component.
public instance instMulActionBlow (G K : Type) [Group G] : MulAction G (Blow G K) where
  smul g y := (g * y.1, y.2)
  one_smul _ := Prod.ext (one_mul _) rfl
  mul_smul _ _ _ := Prod.ext (mul_assoc _ _ _) rfl

namespace Data

-- The vertex of the old tree under a vertex of the blown up tree.
private def pr (y : Blow G K) : V := y.1 • D.x y.2

private theorem pr_smul (g : G) (y : Blow G K) : D.pr (g • y) = g • D.pr y := mul_smul _ _ _

open Classical in
-- The element at which an edge at the vertex `x k` is attached.
private noncomputable def att (k : K) (a : G × J) : G :=
  if T.src a = D.x k then a.1 * D.lo a.2 else a.1 * D.lt a.2

open Classical in
-- The retraction to the tree over the vertex `x k`.
private noncomputable def ret (k : K) (y : Blow G K) : G :=
  if h : D.x k ≠ D.pr y then D.att k (T.exists_first h).choose else y.1

private theorem att_mem {k : K} {a : G × J} (ha : T.At a (D.x k)) :
    D.att k a • D.x k = D.x k := by
  unfold att
  split_ifs with h
  · have h1 : (a.1 * D.lo a.2) • D.x (D.ko a.2) = D.x k := by
      rw [mul_smul, ← D.o_eq]; exact h
    have h2 := D.x_inj _ _ _ h1
    rwa [h2] at h1
  · have h1 : (a.1 * D.lt a.2) • D.x (D.kt a.2) = D.x k := by
      rw [mul_smul, ← D.t_eq]; exact ha.resolve_left h
    have h2 := D.x_inj _ _ _ h1
    rwa [h2] at h1

private theorem ret_over {k : K} {y : Blow G K} (h : D.pr y = D.x k) :
    D.ret k y = y.1 ∧ y.2 = k := by
  refine ⟨?_, D.x_inj _ _ _ h⟩
  unfold ret
  rw [dite_eq_right]
  exact not_not.2 h.symm

private theorem ret_eq {k : K} {y : Blow G K} {a : G × J} (ha : T.At a (D.x k))
    (hy : a ∈ T.sep (D.x k) (D.pr y)) : D.ret k y = D.att k a := by
  have h : D.x k ≠ D.pr y := by
    intro h
    rw [← h, Tree.sep_self] at hy
    exact hy
  unfold ret
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := (T.exists_first h).choose_spec
  rw [T.first_unique h1 ha h2 hy]

private theorem ret_mem (k : K) (y : Blow G K) : D.ret k y • D.x k = D.x k := by
  by_cases h : D.pr y = D.x k
  · obtain ⟨h1, h2⟩ := D.ret_over h
    rw [h1]
    subst h2
    exact h
  · obtain ⟨a, ha, hay⟩ := T.exists_first (Ne.symm h)
    rw [D.ret_eq ha hay]
    exact D.att_mem ha

private theorem ret_congr {k : K} {y y' : Blow G K} (h : D.pr y = D.pr y')
    (hk : D.pr y ≠ D.x k) : D.ret k y = D.ret k y' := by
  obtain ⟨a, ha, hay⟩ := T.exists_first (Ne.symm hk)
  rw [D.ret_eq ha hay, D.ret_eq ha (h ▸ hay)]

-- The projections of the two ends of an edge of the first kind are joined by an edge of the old
-- tree.
private theorem joins_top (g : G) (j : J) :
    T.Joins (g, j) (D.pr (g • (Blow.mk (D.lo j) (D.ko j))))
      (D.pr (g • (Blow.mk (D.lt j) (D.kt j)))) := by
  left
  rw [pr_smul, pr_smul]
  exact ⟨congrArg (g • ·) (D.o_eq j), congrArg (g • ·) (D.t_eq j)⟩

private theorem ret_top (k : K) (g : G) (j : J) :
    D.ret k (g • (Blow.mk (D.lo j) (D.ko j))) = D.ret k (g • (Blow.mk (D.lt j) (D.kt j))) := by
  have hj := D.joins_top g j
  have hsrc : T.src (g, j) = D.pr (g • (Blow.mk (D.lo j) (D.ko j))) := by
    rw [pr_smul]; exact congrArg (g • ·) (D.o_eq j)
  have htgt : T.tgt (g, j) = D.pr (g • (Blow.mk (D.lt j) (D.kt j))) := by
    rw [pr_smul]; exact congrArg (g • ·) (D.t_eq j)
  by_cases h1 : D.pr (g • (Blow.mk (D.lo j) (D.ko j))) = D.x k
  · rw [(D.ret_over h1).1]
    have h2 : (g, j) ∈ T.sep (D.x k) (D.pr (g • (Blow.mk (D.lt j) (D.kt j)))) := by
      rw [← h1, hj.sep]; rfl
    rw [D.ret_eq (a := (g, j)) (Or.inl (hsrc.trans h1)) h2]
    unfold att
    rw [ite_eq_left (hsrc.trans h1)]
    rfl
  · by_cases h2 : D.pr (g • (Blow.mk (D.lt j) (D.kt j))) = D.x k
    · rw [(D.ret_over h2).1]
      have h3 : (g, j) ∈ T.sep (D.x k) (D.pr (g • (Blow.mk (D.lo j) (D.ko j)))) := by
        rw [← h2, hj.symm.sep]; rfl
      rw [D.ret_eq (a := (g, j)) (Or.inr (htgt.trans h2)) h3]
      unfold att
      rw [ite_eq_right fun h => h1 (hsrc.symm.trans h)]
      rfl
    · obtain ⟨a, ha, hay⟩ := T.exists_first (Ne.symm h1)
      have hne : a ≠ (g, j) := by
        rintro rfl
        rcases ha with h | h
        · exact h1 (hsrc.symm.trans h)
        · exact h2 (htgt.symm.trans h)
      rw [D.ret_eq ha hay, D.ret_eq ha]
      rw [Tree.mem_sep] at hay ⊢
      rwa [← hj.sd.2 hne]

private theorem ret_stab {k : K} (g : G) (c : MulAction.stabilizer G (D.x k))
    (hg : g ∈ MulAction.stabilizer G (D.x k)) :
    D.ret k (g • (Blow.mk (c : G) k)) = g * c := by
  have : D.pr (g • (Blow.mk (c : G) k)) = D.x k := by
    rw [pr_smul]
    have h1 : (c : G) • D.x k = D.x k := c.2
    change g • ((c : G) • D.x k) = D.x k
    rw [h1]; exact hg
  rw [(D.ret_over this).1]; rfl

-- The tree obtained by replacing the vertices by the trees of their stabilisers.
private noncomputable def blowUp : Tree G (Blow G K) (J ⊕ Σ k, B k) where
  o := Sum.elim (fun j => Blow.mk (D.lo j) (D.ko j)) fun b => Blow.mk ((D.C b.1).o b.2 : G) b.1
  t := Sum.elim (fun j => Blow.mk (D.lt j) (D.kt j)) fun b => Blow.mk ((D.C b.1).t b.2 : G) b.1
  side := Sum.elim (fun j y => T.side j (D.pr y))
    fun b y => (D.C b.1).side b.2 ⟨D.ret b.1 y, D.ret_mem b.1 y⟩
  side_o := by
    rintro (j | ⟨k, b⟩)
    · change T.side j (D.lo j • D.x (D.ko j)) = false
      rw [← D.o_eq, T.side_o]
    · refine Eq.trans ?_ ((D.C k).side_o b)
      change (D.C k).side b _ = (D.C k).side b _
      congr 1
      refine Subtype.ext ?_
      have := D.ret_stab 1 ((D.C k).o b) (one_mem _)
      rw [one_smul, one_mul] at this
      exact this
  side_t := by
    rintro (j | ⟨k, b⟩)
    · change T.side j (D.lt j • D.x (D.kt j)) = true
      rw [← D.t_eq, T.side_t]
    · refine Eq.trans ?_ ((D.C k).side_t b)
      change (D.C k).side b _ = (D.C k).side b _
      congr 1
      refine Subtype.ext ?_
      have := D.ret_stab 1 ((D.C k).t b) (one_mem _)
      rw [one_smul, one_mul] at this
      exact this
  side_eq := by
    rintro (j | ⟨k₀, b₀⟩) (i | ⟨k, b⟩) g hne
    · change T.side j (D.pr (g • (Blow.mk (D.lo i) (D.ko i)))) =
        T.side j (D.pr (g • (Blow.mk (D.lt i) (D.kt i))))
      have h1 := D.joins_top g i
      have h2 := T.side_eq j i g fun h => hne (by
        rw [Prod.mk.injEq] at h ⊢; exact ⟨h.1, congrArg Sum.inl h.2⟩)
      rwa [pr_smul, pr_smul, show D.pr (Blow.mk (D.lo i) (D.ko i)) = T.o i from (D.o_eq i).symm,
        show D.pr (Blow.mk (D.lt i) (D.kt i)) = T.t i from (D.t_eq i).symm]
    · change T.side j (D.pr (g • (Blow.mk ((D.C k).o b : G) k))) =
        T.side j (D.pr (g • (Blow.mk ((D.C k).t b : G) k)))
      rw [pr_smul, pr_smul]
      have h1 : ∀ c : MulAction.stabilizer G (D.x k), D.pr (Blow.mk (c : G) k) = D.x k :=
        fun c => c.2
      rw [h1, h1]
    · change (D.C k₀).side b₀ ⟨D.ret k₀ _, _⟩ = (D.C k₀).side b₀ ⟨D.ret k₀ _, _⟩
      congr 1
      exact Subtype.ext (D.ret_top k₀ g i)
    · change (D.C k₀).side b₀ ⟨D.ret k₀ _, _⟩ = (D.C k₀).side b₀ ⟨D.ret k₀ _, _⟩
      have h1 : ∀ c : MulAction.stabilizer G (D.x k), D.pr (Blow.mk (c : G) k) = D.x k :=
        fun c => c.2
      by_cases hk : g • D.x k = D.x k₀
      · obtain rfl := D.x_inj _ _ _ hk
        have hg : g ∈ MulAction.stabilizer G (D.x k) := hk
        have h2 := (D.C k).side_eq b₀ b ⟨g, hg⟩ fun h => hne (by
          rw [Prod.mk.injEq] at h
          have h3 : g = 1 := congrArg Subtype.val h.1
          rw [h3, h.2])
        have e1 : (⟨D.ret k (g • (Blow.mk ((D.C k).o b : G) k)), D.ret_mem k _⟩ :
            MulAction.stabilizer G (D.x k)) =
              (⟨g, hg⟩ : MulAction.stabilizer G (D.x k)) • (D.C k).o b :=
          Subtype.ext (D.ret_stab g _ hg)
        have e2 : (⟨D.ret k (g • (Blow.mk ((D.C k).t b : G) k)), D.ret_mem k _⟩ :
            MulAction.stabilizer G (D.x k)) =
              (⟨g, hg⟩ : MulAction.stabilizer G (D.x k)) • (D.C k).t b :=
          Subtype.ext (D.ret_stab g _ hg)
        rw [← e1, ← e2] at h2
        exact h2
      · congr 1
        refine Subtype.ext (D.ret_congr ?_ ?_)
        · rw [pr_smul, pr_smul]
          exact (congrArg (g • ·) (h1 _)).trans (congrArg (g • ·) (h1 _)).symm
        · rw [pr_smul]
          exact fun h => hk ((congrArg (g • ·) (h1 _)).symm.trans h)
  conn h hh := by
    -- the property is constant on the vertices over one vertex
    have h1 : ∀ (g : G) (k : K) (a : MulAction.stabilizer G (D.x k)),
        h (Blow.mk g k) → h (Blow.mk (g * a) k) := by
      intro g k a hg
      have := (D.C k).conn (fun c => h (Blow.mk (g * c) k)) (fun c b => by
        have h2 := hh (g * c) (Sum.inr ⟨k, b⟩)
        change h (Blow.mk (g * c * ((D.C k).o b : G)) k) ↔
          h (Blow.mk (g * c * ((D.C k).t b : G)) k) at h2
        rw [mul_assoc, mul_assoc] at h2
        exact h2) 1 a (by simpa using hg)
      exact this
    have h2 : ∀ y y' : Blow G K, D.pr y = D.pr y' → h y → h y' := by
      rintro ⟨g, k⟩ ⟨g', k'⟩ hy h3
      have hy' : g • D.x k = g' • D.x k' := hy
      have h4 : (g'⁻¹ * g) • D.x k = D.x k' := by rw [mul_smul, hy', inv_smul_smul]
      obtain rfl := D.x_inj _ _ _ h4
      have h5 : (g⁻¹ * g') • D.x k = D.x k := by rw [mul_smul, ← hy', inv_smul_smul]
      have := h1 g k ⟨g⁻¹ * g', h5⟩ h3
      change h (Blow.mk g' k)
      simpa using this
    have h3 : ∀ v v', (∃ y : Blow G K, D.pr y = v ∧ h y) → ∃ y : Blow G K, D.pr y = v' ∧ h y := by
      refine T.conn _ fun g j => ?_
      have h4 := hh g (Sum.inl j)
      change h (g • (Blow.mk (D.lo j) (D.ko j))) ↔ h (g • (Blow.mk (D.lt j) (D.kt j))) at h4
      have h5 : D.pr (g • (Blow.mk (D.lo j) (D.ko j))) = g • T.o j := by
        rw [pr_smul]; exact congrArg (g • ·) (D.o_eq j).symm
      have h6 : D.pr (g • (Blow.mk (D.lt j) (D.kt j))) = g • T.t j := by
        rw [pr_smul]; exact congrArg (g • ·) (D.t_eq j).symm
      constructor
      · rintro ⟨y, hy, hy'⟩
        exact ⟨_, h6, h4.1 (h2 _ _ (hy.trans h5.symm) hy')⟩
      · rintro ⟨y, hy, hy'⟩
        exact ⟨_, h5, h4.2 (h2 _ _ (hy.trans h6.symm) hy')⟩
    intro y y' hy
    obtain ⟨z, hz, hz'⟩ := h3 (D.pr y) (D.pr y') ⟨y, rfl, hy⟩
    exact h2 _ _ hz hz'

-- Replacing the vertices by the trees of their stabilisers gives a tree.
public theorem exists_blowUp : ∃ X : Tree G (Blow G K) (J ⊕ Σ k, B k),
    (∀ j, X.o (Sum.inl j) = Blow.mk (D.lo j) (D.ko j) ∧
      X.t (Sum.inl j) = Blow.mk (D.lt j) (D.kt j)) ∧
    ∀ k b, X.o (Sum.inr ⟨k, b⟩) = Blow.mk ((D.C k).o b : G) k ∧
      X.t (Sum.inr ⟨k, b⟩) = Blow.mk ((D.C k).t b : G) k :=
  ⟨D.blowUp, fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

end Data

end BlowUp

end MetaMathlibExt.FreeSplitting.Internal
