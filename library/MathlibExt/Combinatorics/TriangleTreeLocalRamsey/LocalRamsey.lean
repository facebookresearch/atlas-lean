/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Ramsey hosts locally given by trees of triangles

`AIM-COMBINATORICS-0056` (AIM Graph Ramsey theory, Local trees of
triangles, Rodl): for every `ℓ`, does there exist `G →₂ K₃` which on
every `ℓ` vertices induces a subgraph of a tree of triangles?
UnsolvedMath record `AIM-COMBINATORICS-0056`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic
public import MathlibExt.Combinatorics.TriangleTreeLocalRamsey.Blocks
public import MathlibExt.Combinatorics.TriangleTreeLocalRamsey.Halving
import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace MathlibExt.Combinatorics.TriangleTreeLocalRamseyWanted

/-- **Trees of triangles.** The trees of triangles on a vertex set $V$ are the graphs on $V$
built recursively as follows. A graph whose edges are exactly the three edges of a triangle on
distinct vertices $a, b, c$ is a tree of triangles. If $H_0$ is a tree of triangles, $xy$ is an
edge of $H_0$, and $z$ is a vertex different from $x$ and $y$ with no neighbours in $H_0$, then
the graph obtained from $H_0$ by joining $z$ to $x$ and to $y$ is a tree of triangles.

Source: AIM-COMBINATORICS-0056, aim-combinatorics-notes.json notes[55]:
any graph built recursively by starting with a triangle, and then adding two
edges at a time that forms a single new triangle with an existing edge. -/
inductive IsTriangleTree {V : Type*} : SimpleGraph V → Prop where
  | base : ∀ (H : SimpleGraph V) (a b c : V),
      a ≠ b → b ≠ c → a ≠ c →
      H.Adj a b → H.Adj b c → H.Adj a c →
      (∀ x y : V, H.Adj x y →
        (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c)) →
      (∀ x y : V, (x = a ∨ x = b ∨ x = c) →
        (y = a ∨ y = b ∨ y = c) → x ≠ y → H.Adj x y) →
      IsTriangleTree H
  | step : ∀ (H₀ H : SimpleGraph V) (z x y : V),
      IsTriangleTree H₀ →
      H₀.Adj x y → x ≠ y → z ≠ x → z ≠ y →
      (¬ ∃ w : V, H₀.Adj z w) →
      H.Adj x z → H.Adj y z →
      (∀ w : V, H.Adj z w → w = x ∨ w = y) →
      (∀ u v : V, u ≠ z → v ≠ z → (H.Adj u v ↔ H₀.Adj u v)) →
      IsTriangleTree H

/-- **Graphs that arrow the triangle.** A graph $G$ arrows the triangle in two colours, written
$G \to_2 K_3$, if every colouring of the edges of $G$ with two colours contains a monochromatic
triangle: three distinct pairwise adjacent vertices whose three edges all have the same colour.

Source: AIM-COMBINATORICS-0056, aim-combinatorics-notes.json notes[55]:
`G` with `2` colors arrows `K₃`, i.e. every 2-coloring of the edges of `G`
contains a monochromatic triangle. -/
def Ramseys2Triangle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ χ : ∀ (x y : V), G.Adj x y → Fin 2,
    (∀ (x y : V) (h₁ : G.Adj x y) (h₂ : G.Adj y x), χ x y h₁ = χ y x h₂) →
    ∃ a b c : V, ∃ (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c),
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ χ a b hab = χ b c hbc ∧ χ a b hab = χ a c hac

/-- **Graphs that are locally trees of triangles.** A graph $G$ on a vertex set $V$ is locally a
tree of triangles on $\ell$ vertices if for every set $S$ of exactly $\ell$ vertices there is a
tree of triangles on $V$ that contains every edge of $G$ with both endpoints in $S$.

Source: AIM-COMBINATORICS-0056, aim-combinatorics-notes.json notes[55]:
on every `ℓ` vertices `G` induces a subgraph of a tree of triangles. -/
@[nolint unusedArguments]
def IsLocallyTriangleTree {V : Type*} [DecidableEq V] (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ∀ S : Finset V, S.card = ℓ →
    ∃ H' : SimpleGraph V, IsTriangleTree H' ∧
      ∀ x y : V, x ∈ S → y ∈ S → G.Adj x y → H'.Adj x y

/-- **Rödl's question on Ramsey graphs that are locally trees of triangles.** This is the
statement that for every natural number $\ell$ there is a finite graph $G$ with at least $\ell$
vertices such that $G \to_2 K_3$ (every colouring of the edges of $G$ with two colours contains
a monochromatic triangle) and $G$ is locally a tree of triangles on $\ell$ vertices: for every
set $S$ of exactly $\ell$ vertices of $G$, some tree of triangles on the vertex set of $G$
contains every edge of $G$ with both endpoints in $S$.

Posed as an open question, it has been answered in the affirmative.

Source: AIM-COMBINATORICS-0056, aim-combinatorics-notes.json notes[55]:
for every `ℓ`, does there exist a graph `G →₂ K₃` which on every `ℓ` vertices
induces a subgraph of a tree of triangles. -/
def conjecture : Prop :=
  ∀ ℓ : ℕ, ∃ (V : Type), ∃ (_ : DecidableEq V), ∃ (_ : Fintype V),
    ∃ G : SimpleGraph V, ℓ ≤ Fintype.card V ∧ Ramseys2Triangle G ∧ IsLocallyTriangleTree G ℓ

open Finset SimpleGraph MathlibExt.Combinatorics.TriangleTreeLocalRamsey

section

variable {V : Type} [DecidableEq V] {U : Finset V} {E : Finset (Sym2 V)}
    {C : Finset (Finset (Sym2 V))} {F : Finset (Sym2 V) → Finset (Sym2 V)}

private theorem seeded_tree (h : Seeded U E) (hu : 3 ≤ U.card) :
    IsTriangleTree (fromEdgeSet (E : Set (Sym2 V))) := by
  obtain ⟨a, b, hab, p⟩ := h
  have alt : E = {s(a, b)} ∨ IsTriangleTree (fromEdgeSet (E : Set (Sym2 V))) := by
    clear hu
    induction p with
    | seed => exact .inl rfl
    | @step B F x y z r he hx hy xy hz ih =>
      right
      have xz : x ≠ z := fun h => hz (h ▸ hx)
      have yz : y ≠ z := fun h => hz (h ▸ hy)
      have old : Seeded B F := ⟨a, b, hab, r⟩
      have iso : ¬ ∃ w, (fromEdgeSet (F : Set (Sym2 V))).Adj z w := by
        rintro ⟨w, hw⟩
        exact hz (old.facts.1 _ _ ((fromEdgeSet_adj _).mp hw).1).1
      rcases ih with hseed | tree
      · have eq : F = {s(x, y)} := by
          rw [hseed] at he ⊢
          rw [mem_singleton.mp he]
        rw [eq]
        apply IsTriangleTree.base _ x y z xy yz xz
        all_goals simp only [fromEdgeSet_adj, mem_coe, mem_insert, mem_singleton, Sym2.eq_iff]
        all_goals grind
      · refine .step _ _ z x y tree ((fromEdgeSet_adj _).mpr ⟨he, xy⟩) xy xz.symm yz.symm
          iso ((fromEdgeSet_adj _).mpr ⟨mem_insert_self _ _, xz⟩)
          ((fromEdgeSet_adj _).mpr ⟨mem_insert_of_mem (mem_insert_self _ _), yz⟩) ?_ ?_
        · intro w hw
          rcases mem_insert.mp ((fromEdgeSet_adj _).mp hw).1 with h | h
          · exact .inl ((Sym2.eq_iff.mp h).resolve_left fun h => xz h.1.symm).2
          rcases mem_insert.mp h with h | h
          · exact .inr ((Sym2.eq_iff.mp h).resolve_left fun h => yz h.1.symm).2
          exact (hz (old.facts.1 _ _ h).1).elim
        · intro u v hu hv
          simp only [fromEdgeSet_adj, mem_coe, mem_insert, Sym2.eq_iff]
          grind
  rcases alt with he | ht
  · have sub : U ⊆ {a, b} := by
      intro u hu
      obtain ⟨v, hv⟩ := (show Seeded U E from ⟨a, b, hab, p⟩).facts.2 u hu
      rw [he, mem_singleton, Sym2.eq_iff] at hv
      simp only [mem_insert, mem_singleton]
      grind
    have := (card_le_card sub).trans_eq (card_pair hab)
    omega
  exact ht

private theorem assemble (h : Forest C) (hc : C.Nonempty) (hf : ∀ A ∈ C, Triangulates A (F A)) :
    ∃ E, Seeded (ends (C.biUnion id)) E ∧ C.biUnion F ⊆ E := by
  induction h with
  | empty => simp at hc
  | @add S A _ _ join ih =>
    have ha := hf A (mem_insert_self _ _)
    by_cases hn : S.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hn, insert_empty_eq, singleton_biUnion, id_eq,
        singleton_biUnion]
      exact ⟨_, ha.1, subset_rfl⟩
    have hs (X) (hx : X ∈ S) := hf X (mem_insert_of_mem hx)
    obtain ⟨G, hg, old⟩ := ih hn hs
    have prev : S.biUnion id ⊆ G := (biUnion_mono fun X hx => (hs X hx).2.1).trans old
    obtain ⟨H, hH, all⟩ := hg.glue ha.1 (by
      rcases join with h | ⟨e, he, he', hx⟩
      · exact .inl h
      · exact .inr ⟨e, ha.2.1 he, prev he', hx⟩)
    rw [biUnion_insert, id_eq, show ends (A ∪ S.biUnion id) = ends A ∪ ends (S.biUnion id)
      from union_biUnion, biUnion_insert]
    exact ⟨H, hH, (union_subset_union subset_rfl old).trans all⟩

private theorem supports (hc : C.Nonempty) (F : Finset (Sym2 V) → Finset (Sym2 V))
    (S : Finset V) : ∃ T ⊆ C, T.Nonempty ∧ T.card ≤ max 2 (S.card ^ 2) ∧
      ∀ x y, x ∈ S → y ∈ S → s(x, y) ∈ C.biUnion F → s(x, y) ∈ T.biUnion F := by
  classical
  let Z := ((S ×ˢ S).image fun p => s(p.1, p.2)) ∩ C.biUnion F
  have mem {x y} (hx : x ∈ S) (hy : y ∈ S) (he : s(x, y) ∈ C.biUnion F) : s(x, y) ∈ Z :=
    mem_inter.mpr ⟨mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩, he⟩
  by_cases hz : Z.Nonempty
  · have pick (e) (he : e ∈ Z) : ∃ A ∈ C, e ∈ F A := mem_biUnion.mp (mem_inter.mp he).2
    choose! f h₁ h₂ using pick
    refine ⟨Z.image f, image_subset_iff.mpr h₁, hz.image _, ?_, ?_⟩
    · have le : Z.card ≤ (S ×ˢ S).card := (card_le_card inter_subset_left).trans card_image_le
      rw [card_product, ← sq] at le
      exact card_image_le.trans (le.trans (le_max_right _ _))
    · intro x y hx hy he
      have h := mem hx hy he
      exact mem_biUnion.mpr ⟨_, mem_image_of_mem _ h, h₂ _ h⟩
  obtain ⟨A, ha⟩ := hc
  exact ⟨{A}, singleton_subset_iff.mpr ha, singleton_nonempty _, by simp,
    fun _ _ hx hy he => (hz ⟨_, mem hx hy he⟩).elim⟩

private theorem local_tree {L ℓ m a b h : ℕ} (hL : 4 * m + 6 ≤ L) (hm : m = max 2 (ℓ ^ 2))
    (hh : h = 2 * m * L) (ha : a = (L - 1) * h) (hb : b = h + 1)
    {H : Finset (Sym2 V)} (hc : C.Nonempty) (hr : ∀ A ∈ C, A ⊆ H ∧ IsRing L A)
    (hl : ∀ S ⊆ H, S.Nonempty → S.card ≤ m * L → (ends S).card ≤ m * L →
      (a : ℤ) + b ≤ score a b (ends S).card S.card)
    (hf : ∀ A ∈ C, Triangulates A (F A)) :
    IsLocallyTriangleTree (fromEdgeSet (C.biUnion F : Set (Sym2 V))) ℓ := by
  intro S hs
  obtain ⟨T, ht, hn, bound, cov⟩ := supports hc F S
  rw [hs, ← hm] at bound
  have rings (A) (ha : A ∈ T) := (hr A (ht ha)).2
  have forest : Forest T := by
    apply forest_of_score (by omega : 1 ≤ m) hL hh ha hb bound rings
    intro Q hq hnq
    have hsize := (card_le_card hq).trans bound
    refine hl _ (biUnion_subset.mpr fun A hA => (hr A (ht (hq hA))).1) ?_ ?_ ?_
    · obtain ⟨X, hx⟩ := hnq
      have pos : 0 < X.card := by rw [(rings X (hq hx)).card]; omega
      obtain ⟨e, he⟩ := card_pos.mp pos
      exact ⟨e, mem_biUnion.mpr ⟨X, hx, he⟩⟩
    · exact (card_biUnion_le_card_mul Q id L fun X hx => (rings X (hq hx)).card.le).trans
        (Nat.mul_le_mul_right _ hsize)
    · rw [ends, biUnion_biUnion]
      exact (card_biUnion_le_card_mul _ _ L fun X hx => (rings X (hq hx)).vertices.le).trans
        (Nat.mul_le_mul_right _ hsize)
  obtain ⟨E, seed, hE⟩ := assemble forest hn (fun A hA => hf A (ht hA))
  have hsize : 3 ≤ (ends (T.biUnion id)).card := by
    obtain ⟨X, hx⟩ := hn
    have hsub : X ⊆ T.biUnion id := fun _ he => mem_biUnion.mpr ⟨X, hx, he⟩
    exact (rings X hx).1.trans ((rings X hx).vertices.ge.trans
      (card_le_card (biUnion_subset_biUnion_of_subset_left _ hsub)))
  refine ⟨_, seeded_tree seed hsize, ?_⟩
  intro x y hx hy he
  exact (fromEdgeSet_adj _).mpr ⟨hE (cov x y hx hy ((fromEdgeSet_adj _).mp he).1), he.ne⟩

private theorem arrow (hf : ∀ A ∈ C, Triangulates A (F A))
    (hr : ∀ χ : Sym2 V → Fin 2, ∃ A ∈ C, ∃ c, ∀ e ∈ A, χ e = c) :
    Ramseys2Triangle (fromEdgeSet (C.biUnion F : Set (Sym2 V))) := by
  classical
  let G := fromEdgeSet (C.biUnion F : Set (Sym2 V))
  intro χ sym
  let color (x y : V) := if h : G.Adj x y then χ x y h else 0
  have swap (x y) : color x y = color y x := by
    by_cases h : G.Adj x y
    · simpa [color, h, h.symm] using sym x y h h.symm
    · simp [color, h, show ¬ G.Adj y x from fun he => h he.symm]
  let c := Sym2.lift ⟨color, swap⟩
  have eq (x y) (h : G.Adj x y) : c s(x, y) = χ x y h := by
    simp [c, Sym2.lift_mk, color, h]
  obtain ⟨A, ha, k, mono⟩ := hr c
  obtain ⟨a, b, z, ab, bz, az, e₁, e₂⟩ := (hf A ha).2.2 c k mono
  have adj (x y) (h : s(x, y) ∈ F A) : G.Adj x y :=
    (fromEdgeSet_adj _).mpr ⟨mem_biUnion.mpr ⟨A, ha, h⟩, ((hf A ha).1.facts.1 x y h).2.2⟩
  have hab := adj a b ab
  have hbz := adj b z bz
  have haz := adj a z az
  exact ⟨a, b, z, hab, hbz, haz, hab.ne, hbz.ne, haz.ne,
    (eq _ _ hab).symm.trans (e₁.trans (eq _ _ hbz)),
    (eq _ _ hab).symm.trans (e₂.trans (eq _ _ haz))⟩

end

/--
**Ramsey graphs for the triangle that are locally trees of triangles.** For every natural number
$\ell$ there is a finite graph $G$ with at least $\ell$ vertices such that $G \to_2 K_3$, that is,
every colouring of the edges of $G$ with two colours contains a monochromatic triangle, and such
that for every set $S$ of exactly $\ell$ vertices of $G$, some tree of triangles on the vertex set
of $G$ contains every edge of $G$ with both endpoints in $S$.

This follows from Reiher and Rödl's girth Ramsey theorem (Theorem 1.6 with $F = K_3$, $r = 2$,
$n = \ell$), which gives a graph $H$ with $H \to_2 K_3$ in which every set of at most $\ell$
vertices induces a partial $K_3$-forest; such graphs have treewidth at most $2$, hence lie in
trees of triangles ($2$-trees).

Source: C. Reiher and V. Rödl, The girth Ramsey theorem,
arXiv:2308.15589, https://arxiv.org/abs/2308.15589. Moved from
`OpenConjectures/Combinatorics/TriangleTreeLocalRamsey`.
-/
public theorem conjecture_holds : conjecture := by
  classical
  intro ℓ
  let m := max 2 (ℓ ^ 2)
  let k := 4 * m + 6
  let d := 3 * 2 ^ k
  have hL : 4 * m + 6 ≤ 2 * d := by
    have ht := Nat.lt_pow_self (n := k) (by decide : 1 < 2)
    unfold d k at *
    omega
  let h := 2 * m * (2 * d)
  let a := (2 * d - 1) * h
  let b := h + 1
  have hh : 0 < h := Nat.mul_pos (Nat.mul_pos (by decide) (by unfold m; omega)) (by omega)
  obtain ⟨V, eq, fin, H, size, sparse, ramsey⟩ :=
    sparse_host d h a b (m * (2 * d)) ℓ (by omega) hh rfl rfl
  let C := H.powerset.filter (IsRing (2 * d))
  have hr (A) (ha : A ∈ C) : A ⊆ H ∧ IsRing (2 * d) A :=
    ⟨mem_powerset.mp (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  have rings (χ : Sym2 V → Fin 2) : ∃ A ∈ C, ∃ c, ∀ e ∈ A, χ e = c := by
    obtain ⟨A, ha, hA, mono⟩ := ramsey χ
    exact ⟨A, mem_filter.mpr ⟨mem_powerset.mpr ha, hA⟩, mono⟩
  have choices (A) (ha : A ∈ C) : ∃ E, Triangulates A E := by
    apply triangulate (k + 1)
    rw [show 3 * 2 ^ (k + 1) = 2 * d by unfold d; rw [pow_succ]; ring]
    exact (hr A ha).2
  choose! F hf using choices
  obtain ⟨A, ha, _⟩ := rings (fun _ => 0)
  exact ⟨V, eq, fin, _, size, arrow hf rings,
    local_tree hL rfl rfl rfl rfl ⟨A, ha⟩ hr sparse hf⟩

end MathlibExt.Combinatorics.TriangleTreeLocalRamseyWanted
