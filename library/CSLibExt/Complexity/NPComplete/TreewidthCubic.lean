/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TreewidthCubicDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.UnaryGraph
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import MathlibExt.Combinatorics.SimpleGraph.TreeHelly
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality
import Mathlib.Data.Fin.Tuple.Sort

/-!
# SAT reduces to TREEWIDTH OF CUBIC GRAPHS

`MetaMathlibExt.Complexity.NPComplete.TreewidthCubic.satDec_polyManyOneRed_treewidthCubic`
composes Karp's reduction from SAT to CLIQUE (`Cslib.Complexity.Karp.reduceClique`) with a
reduction from CLIQUE to TREEWIDTH OF CUBIC GRAPHS. A malformed CLIQUE input, or one asking for
more vertices than its graph has, goes to the empty bit string, a no-instance. After rejecting
malformed and oversized requests, a request for `κ ≤ 1` vertices goes to the empty graph, a
yes-instance. Otherwise the clique size
`κ ≥ 2` is kept and the graph is padded with isolated vertices to `N = 2n + 8` blocks.

The cubic graph models two cliques joined by blocks, as in the reduction to TREEWIDTH OF
CO-BIPARTITE GRAPHS. Each block has `t = M (2κ - 1)` twins and each ordered pair of blocks has
`M = 2N²` witnesses; the last witness of a pair of distinct blocks that are not adjacent is
inactive. The bound is `K = t + W + M κ (κ - 1) - 1`, where `W` counts the active witnesses.

* Two walls with `P = 2 (K + 2)` columns have one row per twin and one row per witness. Each row
  is a path. In the first column each row is joined to the next and to the previous row of its
  wall, cyclically, and in every other column to one of them, alternately.
* Each twin has a cycle of `2 N M + 1` vertices whose first vertex ends its wall row. Each other
  vertex of the cycle stands for an end of a witness at the twin's block.
* Each witness has a root ending its wall row and two spines, cycles of `t + 1` vertices whose
  first vertices are joined to the root. For an active witness, position `r ≥ 1` of the spine of
  an end is joined to the vertex of that end on the cycle of twin `r - 1` of its block. The spine
  vertices of an inactive witness, and the matching vertices of the twin cycles, are joined to
  partners instead.

Every vertex has exactly three neighbours.

A tree decomposition of width `K` gives one of the graph whose twins form one clique and whose
witnesses form another, an active witness being joined to the twins of its two blocks: brambles
lift along branch sets (a wall row with its cycle, or with its root and spines), and the pairs of
columns of a wall meet every row of that wall
(`MetaMathlibExt.hasTreewidthAtMost_iff_forall_bramble`). In that graph some bag contains the
twins of a set of `κ` blocks and of one more block, and every active witness touching a block
outside the set; counting the active witnesses shows that the set is a clique.

Conversely, order the blocks with a clique first and use ranked bags
(`MetaMathlibExt.Complexity.NPComplete.Treewidth.treewidthAtMost_of_rankedBags`). Each root keeps
the earlier roots. The first vertex of each twin cycle keeps the earlier ones, block by block, and
the roots of the active witnesses touching its block or a later one. Every other vertex keeps a
window of earlier vertices of its piece (a wall with the vertices ending its rows, the cycles and
active spines of one block, or the spines of one inactive witness) and, in a block, the first
vertices of its twin cycles and the roots of its active witnesses, or, for an inactive witness,
its root.

The polynomial-time map reads the unary parameters with `Cslib.Complexity.Karp.UnaryGraph`,
computes the three neighbours of a vertex in binary arithmetic and enumerates the vertex pairs
over unary ranges.

## Main results

* `MetaMathlibExt.Complexity.NPComplete.TreewidthCubic.satDec_polyManyOneRed_treewidthCubic`: SAT
  reduces to TREEWIDTH OF CUBIC GRAPHS in polynomial time.

## References

H. L. Bodlaender, É. Bonnet, L. Jaffke, D. Knop, P. T. Lima, M. Milanič, S. Ordyniak, S. Pandey
and O. Suchý, "Treewidth is NP-complete on cubic graphs", Electronic Journal of Combinatorics
32(3) (2025), #P3.36, doi:10.37236/13205 (arXiv:2301.10031, "Treewidth is NP-complete on cubic
graphs (and related results)", Theorem 4.1; not read; unverified). Proof derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCubic

open MetaMathlibExt.Complexity.NPComplete.Treewidth

/-! ### Connected vertex sets -/

section Connect

variable {W : Type} {H : SimpleGraph W}

private theorem connected_singleton (x : W) : (H.induce {x}).Connected := by
  rw [SimpleGraph.induce_singleton_eq_top]
  have : Nonempty ({x} : Set W) := ⟨⟨x, rfl⟩⟩
  exact SimpleGraph.connected_top

-- The vertices `f 0, …, f L` of a sequence whose consecutive entries are adjacent.
private theorem connected_chain {n : ℕ} {G : SimpleGraph (Fin n)} (f : ℕ → ℕ) (L : ℕ)
    (hf : ∀ m ≤ L, f m < n)
    (h : ∀ m < L, ∀ h₁ h₂, G.Adj ⟨f m, h₁⟩ ⟨f (m + 1), h₂⟩) :
    (G.induce {x | ∃ m ≤ L, f m = x.val}).Connected := by
  induction L with
  | zero =>
    have hs : {x : Fin n | ∃ m ≤ 0, f m = x.val} = {⟨f 0, hf 0 le_rfl⟩} := by
      ext x
      simp only [Set.mem_singleton_iff, Fin.ext_iff, nonpos_iff_eq_zero, exists_eq_left]
      exact eq_comm
    rw [hs]
    exact connected_singleton _
  | succ L ih =>
    have hs : {x : Fin n | ∃ m ≤ L + 1, f m = x.val} =
        {x | ∃ m ≤ L, f m = x.val} ∪ {⟨f (L + 1), hf _ le_rfl⟩} := by
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Fin.ext_iff]
      constructor
      · rintro ⟨m, hm, hx⟩
        rcases Nat.lt_or_ge m (L + 1) with h' | h'
        · exact Or.inl ⟨m, by omega, hx⟩
        · exact Or.inr (by rw [← hx, show m = L + 1 by omega])
      · rintro (⟨m, hm, hx⟩ | hx)
        · exact ⟨m, by omega, hx⟩
        · exact ⟨L + 1, le_rfl, hx.symm⟩
    rw [hs]
    exact SimpleGraph.connected_induce_union (v := ⟨f L, hf L (by omega)⟩)
      (ih (fun m hm => hf m (by omega)) (fun m hm => h m (by omega))).preconnected
      (connected_singleton _).preconnected ⟨L, le_rfl, rfl⟩ rfl
      (h L (by omega) (hf L (by omega)) (hf (L + 1) le_rfl))

private theorem reachable_of_subset {S T : Set W} (hTS : T ⊆ S) (hT : (H.induce T).Connected)
    {x y : W} (hx : x ∈ T) (hy : y ∈ T) :
    (H.induce S).Reachable ⟨x, hTS hx⟩ ⟨y, hTS hy⟩ :=
  (hT.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map (SimpleGraph.induceHomOfLE H hTS).toHom

end Connect

/-! ### Lifting brambles along branch sets -/

-- Each vertex of `G` has a connected branch set in `H`, and the vertices of each class have
-- `k + 2` disjoint connected columns meeting all their branch sets. Adjacent vertices of
-- different classes have adjacent branch sets. A bramble of `G` lifts to `H`: replace each
-- member by the union of its branch sets and of one column per class it meets.
private theorem hasTreewidthAtMost_of_lift {V W : Type} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (cls : V → Bool) (br : V → Set W)
    (col : Bool → ℕ → Set W) (hbr : ∀ v, (H.induce (br v)).Connected)
    (hdisj : ∀ u v, u ≠ v → Disjoint (br u) (br v))
    (hcol : ∀ b j, j < k + 2 → (H.induce (col b j)).Connected)
    (hcold : ∀ b i j, i < k + 2 → j < k + 2 → i ≠ j → Disjoint (col b i) (col b j))
    (hmeet : ∀ v j, j < k + 2 → (col (cls v) j ∩ br v).Nonempty)
    (hadj : ∀ u v, G.Adj u v → cls u = cls v ∨ ∃ x ∈ br u, ∃ y ∈ br v, H.Adj x y)
    (hH : H.HasTreewidthAtMost k) : G.HasTreewidthAtMost k := by
  classical
  have := Fintype.ofFinite V
  rw [MetaMathlibExt.hasTreewidthAtMost_iff_forall_bramble] at hH ⊢
  intro B hB hgt
  let lift : Set V → (Bool → ℕ) → Set W := fun X j =>
    {x | ∃ v ∈ X, x ∈ br v ∨ x ∈ col (cls v) (j (cls v))}
  have hconn (X : Set V) (hX : X ∈ B) (j : Bool → ℕ) (hj : ∀ b, j b < k + 2) :
      (H.induce (lift X j)).Connected := by
    obtain ⟨⟨v₀, hv₀⟩⟩ := (hB.1 X hX).nonempty
    obtain ⟨⟨x₀, hx₀⟩⟩ := (hbr v₀).nonempty
    have hbrL (v) (hv : v ∈ X) : br v ⊆ lift X j := fun x hx => ⟨v, hv, Or.inl hx⟩
    have hcolL (v) (hv : v ∈ X) : col (cls v) (j (cls v)) ⊆ lift X j :=
      fun x hx => ⟨v, hv, Or.inr hx⟩
    let R : W → W → Prop := fun x y => ∃ (hx : x ∈ lift X j) (hy : y ∈ lift X j),
      (H.induce (lift X j)).Reachable ⟨x, hx⟩ ⟨y, hy⟩
    have Rtrans {x y z : W} (h₁ : R x y) (h₂ : R y z) : R x z := by
      obtain ⟨hx, hy, h₁⟩ := h₁
      obtain ⟨hy', hz, h₂⟩ := h₂
      exact ⟨hx, hz, h₁.trans h₂⟩
    have Rsub {T : Set W} (hT : T ⊆ lift X j) (hc : (H.induce T).Connected) {x y : W}
        (hx : x ∈ T) (hy : y ∈ T) : R x y := ⟨hT hx, hT hy, reachable_of_subset hT hc hx hy⟩
    have hstep (u v : V) (hu : u ∈ X) (hv : v ∈ X) (huv : G.Adj u v) (x y : W) (hx : x ∈ br u)
        (hy : y ∈ br v) : R x y := by
      rcases hadj u v huv with hc | ⟨x', hx', y', hy', hxy⟩
      · obtain ⟨x', hxc, hxb⟩ := hmeet u (j (cls u)) (hj _)
        have hm := hmeet v (j (cls u)) (hj _)
        rw [← hc] at hm
        obtain ⟨y', hyc, hyb⟩ := hm
        exact Rtrans (Rsub (hbrL u hu) (hbr u) hx hxb)
          (Rtrans (Rsub (hcolL u hu) (hcol _ _ (hj _)) hxc hyc) (Rsub (hbrL v hv) (hbr v) hyb hy))
      · have hpair : ({x', y'} : Set W) ⊆ lift X j := by
          rintro z (rfl | rfl)
          exacts [hbrL u hu hx', hbrL v hv hy']
        exact Rtrans (Rsub (hbrL u hu) (hbr u) hx hx')
          (Rtrans (Rsub hpair (SimpleGraph.induce_pair_connected_of_adj hxy) (Or.inl rfl)
            (Or.inr rfl)) (Rsub (hbrL v hv) (hbr v) hy' hy))
    have hgen (c : X) (hc : Relation.ReflTransGen (G.induce X).Adj ⟨v₀, hv₀⟩ c) :
        ∀ x ∈ br c.1, R x₀ x := by
      induction hc with
      | refl => exact fun x hx => Rsub (hbrL v₀ hv₀) (hbr v₀) hx₀ hx
      | @tail b c _ hbc ih =>
        intro x hx
        obtain ⟨⟨y, hy⟩⟩ := (hbr b.1).nonempty
        exact Rtrans (ih y hy) (hstep b.1 c.1 b.2 c.2 hbc y x hy hx)
    have hwalk (v : V) (hv : v ∈ X) (x : W) (hx : x ∈ br v) : R x₀ x := by
      have hr := (hB.1 X hX).preconnected ⟨v₀, hv₀⟩ ⟨v, hv⟩
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      exact hgen ⟨v, hv⟩ hr x hx
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨⟨x₀, hbrL v₀ hv₀ hx₀⟩, ?_⟩
    rintro ⟨z, v, hv, hz | hz⟩
    · obtain ⟨_, _, h⟩ := hwalk v hv z hz
      exact h
    · obtain ⟨y, hyc, hyb⟩ := hmeet v (j (cls v)) (hj _)
      obtain ⟨_, _, h⟩ := Rtrans (hwalk v hv y hyb) (Rsub (hcolL v hv) (hcol _ _ (hj _)) hyc hz)
      exact h
  let B' : Set (Set W) := {L | ∃ X ∈ B, ∃ j : Bool → ℕ, (∀ b, j b < k + 2) ∧ L = lift X j}
  have hB' : H.IsBramble B' := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨X, hX, j, hj, rfl⟩
      exact hconn X hX j hj
    · rintro _ ⟨X, hX, j, hj, rfl⟩ _ ⟨Y, hY, j', -, rfl⟩
      rcases hB.2 X hX Y hY with ⟨v, hvX, hvY⟩ | ⟨u, huX, v, hvY, huv⟩
      · obtain ⟨⟨x, hx⟩⟩ := (hbr v).nonempty
        exact Or.inl ⟨x, ⟨v, hvX, Or.inl hx⟩, ⟨v, hvY, Or.inl hx⟩⟩
      · rcases hadj u v huv with hc | ⟨x, hx, y, hy, hxy⟩
        · have hm := hmeet v (j (cls u)) (hj _)
          rw [← hc] at hm
          obtain ⟨y, hyc, hyb⟩ := hm
          exact Or.inl ⟨y, ⟨u, huX, Or.inr hyc⟩, ⟨v, hvY, Or.inl hyb⟩⟩
        · exact Or.inr ⟨x, ⟨u, huX, Or.inl hx⟩, y, ⟨v, hvY, Or.inl hy⟩, hxy⟩
  refine hH B' hB' fun S hS => ?_
  have hfree (b : Bool) : ∃ j < k + 2, ∀ x ∈ col b j, x ∉ S := by
    by_contra hne
    simp only [not_exists, not_and, not_forall, not_not] at hne
    have : Nonempty W := ⟨(hne 0 (by omega)).choose⟩
    choose! g hg using hne
    have hinj : Set.InjOn g (Finset.range (k + 2) : Set ℕ) := by
      intro i hi i' hi' h
      by_contra hii
      have hi₁ : i < k + 2 := by simpa using hi
      have hi₂ : i' < k + 2 := by simpa using hi'
      have h₁ := (hg i hi₁).1
      have h₂ := (hg i' hi₂).1
      rw [← h] at h₂
      exact Set.disjoint_left.mp (hcold b i i' hi₁ hi₂ hii) h₁ h₂
    have := Finset.card_le_card_of_injOn g (fun i hi => (hg i (by simpa using hi)).2) hinj
    simp only [Finset.card_range] at this
    omega
  choose j hj hjS using hfree
  let S' : Finset V := Finset.univ.filter fun v => ∃ x ∈ S, x ∈ br v
  have hS' : S'.card ≤ k + 1 := by
    have hmem (v : V) (hv : v ∈ S') : ∃ x ∈ S, x ∈ br v := (Finset.mem_filter.mp hv).2
    rcases isEmpty_or_nonempty W with hW | hW
    · have : S' = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
        obtain ⟨x, -⟩ := hmem v hv
        exact hW.false x
      simp [this]
    choose! g hg using hmem
    refine le_trans (Finset.card_le_card_of_injOn g (fun v hv => (hg v hv).1) ?_) hS
    intro u hu v hv h
    by_contra huv
    have h₂ := (hg v hv).2
    rw [← h] at h₂
    exact Set.disjoint_left.mp (hdisj u v huv) (hg u hu).2 h₂
  obtain ⟨X, hX, hXS⟩ := hgt S' hS'
  refine ⟨lift X j, ⟨X, hX, j, hj, rfl⟩, ?_⟩
  rintro x ⟨v, hv, hx | hx⟩ hxS
  · exact hXS v hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxS, hx⟩)
  · exact hjS (cls v) x hx hxS

/-! ### Decompositions of the instance graph -/

private theorem hasTreewidthAtMost_of_treewidthAtMost {n K : ℕ} {G : SimpleGraph (Fin n)}
    (h : TreewidthAtMost G K) : G.HasTreewidthAtMost K := by
  obtain ⟨N, T, β, ⟨hT, hv, he, hc⟩, hw⟩ := h
  let D : G.TreeDecomposition :=
    { ι := Fin N
      T := T
      isTree := hT
      bag := fun x => (β x : Set (Fin n))
      cover := hv
      edge_mem := he
      coherent := fun _ _ _ p hp ht v hv =>
        SimpleGraph.mem_of_path_of_connected_induce (S := {x | v ∈ β x}) hT.isAcyclic (hc v)
          (Finset.mem_coe.mp hv.1) (Finset.mem_coe.mp hv.2) hp ht }
  refine ⟨D, fun x => ?_⟩
  change (β x : Set (Fin n)).encard ≤ _
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hw x

/-! ### Two cliques joined by blocks -/

section TwoCliques

variable {N t : ℕ} {S : Type} [Fintype S]

-- The twins `(u, r)` of block `u` form one clique, the witnesses another, and a witness `w` is
-- joined to the twins of the blocks it touches.
private def twoClique (touch : S → Fin N → Prop) : SimpleGraph ((Fin N × Fin t) ⊕ S) where
  Adj p q := match p, q with
    | .inl a, .inl b => a ≠ b
    | .inr w, .inr w' => w ≠ w'
    | .inl a, .inr w => touch w a.1
    | .inr w, .inl a => touch w a.1
  symm := ⟨by rintro (a | w) (b | w') h <;> simp_all [ne_comm]⟩
  loopless := ⟨by rintro (a | w) h <;> simp_all⟩

-- A bag that contains a set of `κ` blocks, one more block and every witness touching another
-- block.
private theorem exists_heavy_bag (touch : S → Fin N → Prop) [∀ w u, Decidable (touch w u)]
    {K κ : ℕ} (hκ : κ < N) (h : (twoClique (t := t) touch).HasTreewidthAtMost K) :
    ∃ U : Finset (Fin N), U.card = κ ∧
      t * (κ + 1) + (Finset.univ.filter fun w => ∃ u ∉ U, touch w u).card ≤ K + 1 := by
  classical
  obtain ⟨D, hD⟩ := h
  have := D.finite
  obtain ⟨x, hx⟩ := D.exists_bag_superset (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩)
    (by simp [twoClique])
  obtain ⟨y, hy⟩ := D.exists_bag_superset (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
    (by simp [twoClique])
  replace hx (w : S) : Sum.inr w ∈ D.bag x := hx (by simp)
  replace hy (a : Fin N × Fin t) : Sum.inl a ∈ D.bag y := hy (by simp)
  obtain ⟨p, hp⟩ := D.isTree.connected.exists_isPath x y
  let γ : ℕ → Set ((Fin N × Fin t) ⊕ S) := fun i => D.bag (p.getVert i)
  have hA (a : Fin N × Fin t) (i j : ℕ) (hij : i ≤ j) (ha : Sum.inl a ∈ γ i) :
      Sum.inl a ∈ γ j := by
    refine D.coherent _ _ _ (p.drop i) (hp.drop i) ?_ ⟨ha, hy a⟩
    rw [← Nat.add_sub_of_le hij, ← SimpleGraph.Walk.drop_getVert]
    exact SimpleGraph.Walk.getVert_mem_support _ _
  have hB (w : S) (i j : ℕ) (hij : i ≤ j) (hw : Sum.inr w ∈ γ j) : Sum.inr w ∈ γ i := by
    refine D.coherent _ _ _ (p.take j) (hp.take j) ?_ ⟨hx w, hw⟩
    rw [← Nat.min_eq_right hij, ← SimpleGraph.Walk.take_getVert]
    exact SimpleGraph.Walk.getVert_mem_support _ _
  have hconn (v) (t₀ : D.ι) (h₀ : v ∈ D.bag t₀) : (D.T.induce {z | v ∈ D.bag z}).Connected := by
    refine SimpleGraph.induce_connected_of_patches t₀ h₀ fun {z} hz => ?_
    obtain ⟨q, hq⟩ := D.isTree.connected.exists_isPath t₀ z
    refine ⟨{z | z ∈ q.support}, fun z' hz' => D.coherent _ _ _ q hq hz' ⟨h₀, hz⟩,
      q.start_mem_support, q.end_mem_support, ?_⟩
    exact q.connected_induce_support.preconnected _ _
  have hcross (a : Fin N × Fin t) (w : S) (hw : touch w a.1) :
      ∃ i, Sum.inl a ∈ γ i ∧ Sum.inr w ∈ γ i := by
    obtain ⟨z₀, ha, hb⟩ := D.edge_mem (Sum.inl a) (Sum.inr w) hw
    obtain ⟨z, hz⟩ := D.isTree.exists_forall_mem_of_pairwise_inter_nonempty
      {{z | Sum.inl a ∈ D.bag z}, {z | Sum.inr w ∈ D.bag z}, {z | z ∈ p.support}}
      (by simpa using ⟨hconn _ _ ha, hconn _ _ hb, p.connected_induce_support⟩) (by
        have h₁ : ({z | Sum.inl a ∈ D.bag z} ∩ {z | Sum.inr w ∈ D.bag z}).Nonempty := ⟨z₀, ha, hb⟩
        have h₂ : ({z | Sum.inl a ∈ D.bag z} ∩ {z | z ∈ p.support}).Nonempty :=
          ⟨y, hy a, p.end_mem_support⟩
        have h₃ : ({z | Sum.inr w ∈ D.bag z} ∩ {z | z ∈ p.support}).Nonempty :=
          ⟨x, hx w, p.start_mem_support⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
          Set.inter_self]
        exact ⟨⟨h₁.left, h₁, h₂⟩, ⟨Set.inter_comm _ _ ▸ h₁, h₁.right, h₃⟩,
          Set.inter_comm _ _ ▸ h₂, Set.inter_comm _ _ ▸ h₃, h₃.right⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hz
    obtain ⟨i, rfl, -⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz.2.2
    exact ⟨i, hz.1, hz.2.1⟩
  -- The first index at which all twins of a block have appeared.
  have hex (u : Fin N) : ∃ i, ∀ r : Fin t, Sum.inl (u, r) ∈ γ i :=
    ⟨p.length, fun r => by simpa [γ, SimpleGraph.Walk.getVert_length] using hy (u, r)⟩
  let f : Fin N → ℕ := fun u => Nat.find (hex u)
  obtain ⟨σ, hmono⟩ : ∃ σ : Equiv.Perm (Fin N), Monotone (f ∘ σ) := ⟨_, Tuple.monotone_sort f⟩
  let U : Finset (Fin N) := Finset.univ.map ((Fin.castLEEmb hκ.le).trans σ.toEmbedding)
  let v : Fin N := σ ⟨κ, hκ⟩
  have hU : U.card = κ := by simp [U]
  have hfU (u : Fin N) (hu : u ∈ U) : f u ≤ f v := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hu
    exact hmono (show Fin.castLE hκ.le i ≤ ⟨κ, hκ⟩ from Fin.mk_le_mk.mpr i.isLt.le)
  have hfV (z : Fin N) (hz : z ∉ U) : f v ≤ f z := by
    have hk : κ ≤ (σ.symm z).val := by
      by_contra hlt
      exact hz (Finset.mem_map.mpr ⟨⟨(σ.symm z).val, by omega⟩, Finset.mem_univ _,
        by simp [Fin.castLEEmb]⟩)
    have := hmono (show (⟨κ, hκ⟩ : Fin N) ≤ σ.symm z from Fin.mk_le_mk.mpr hk)
    simpa [v] using this
  let bag : Finset ((Fin N × Fin t) ⊕ S) :=
    ((insert v U) ×ˢ Finset.univ).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ.filter fun w => ∃ u ∉ U, touch w u).map ⟨Sum.inr, Sum.inr_injective⟩
  have hsub : (bag : Set _) ⊆ γ (f v) := by
    intro z hz
    simp only [bag, Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image,
      Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and, Function.Embedding.coeFn_mk] at hz
    rcases hz with ⟨⟨u, r⟩, hu, rfl⟩ | ⟨w, ⟨z, hz, hw⟩, rfl⟩
    · have hle : f u ≤ f v := by
        rcases hu with rfl | hu
        · exact le_rfl
        · exact hfU u hu
      exact hA _ _ _ hle (Nat.find_spec (hex u) r)
    · have hzv := hfV z hz
      rcases Nat.eq_zero_or_pos (f z) with h0 | hpos
      · exact hB w (f v) 0 (by omega) (by simpa [γ, SimpleGraph.Walk.getVert_zero] using hx w)
      · have hlt : ¬∀ r : Fin t, Sum.inl (z, r) ∈ γ (f z - 1) :=
          Nat.find_min (hex z) (Nat.sub_lt hpos one_pos)
        simp only [not_forall] at hlt
        obtain ⟨r, hr⟩ := hlt
        obtain ⟨i, hi, hwi⟩ := hcross (z, r) w hw
        have : f z ≤ i := by
          by_contra hlt
          exact hr (hA _ _ _ (by omega) hi)
        exact hB w _ _ (by omega) hwi
  have hcard : bag.card = t * (κ + 1) +
      (Finset.univ.filter fun w => ∃ u ∉ U, touch w u).card := by
    rw [Finset.card_union_of_disjoint]
    · simp [Finset.card_insert_of_notMem (show v ∉ U from fun h => by
        obtain ⟨i, -, hi⟩ := Finset.mem_map.mp h
        have := σ.injective hi
        simp [Fin.castLEEmb, Fin.ext_iff] at this
        omega), hU, mul_comm]
    · rw [Finset.disjoint_left]
      simp
  refine ⟨U, hU, ?_⟩
  rw [← hcard]
  have := (Set.encard_le_encard hsub).trans (hD (p.getVert (f v)))
  rw [Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

end TwoCliques

/-! ### Arithmetic of mixed radices -/

private theorem div_mod_mk {a b m : ℕ} (hb : b < m) :
    (a * m + b) / m = a ∧ (a * m + b) % m = b := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < m), Nat.div_eq_of_lt hb, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem lt_mul_mk {a b c m : ℕ} (ha : a < c) (hb : b < m) : a * m + b < c * m :=
  calc a * m + b < a * m + m := by omega
    _ = (a + 1) * m := by ring
    _ ≤ c * m := Nat.mul_le_mul_right m ha

private theorem eq_mul_mk {v m c : ℕ} (hv : v < c * m) :
    v / m < c ∧ v % m < m ∧ v = v / m * m + v % m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
  exact ⟨(Nat.div_lt_iff_lt_mul hm).mpr hv, Nat.mod_lt _ hm, (Nat.div_add_mod' v m).symm⟩

/-! ### The cubic graph -/

-- The data of the construction: the number `N` of blocks, the clique size `κ` and the edges of the
-- graph on the blocks.
private structure Prm where
  N : ℕ
  κ : ℕ
  es : List (ℕ × ℕ)

namespace Prm

variable (q : Prm)

-- Witnesses per ordered pair of blocks, twins per block, rows of the two walls, and positions on
-- the cycle of a twin.
private def M : ℕ := 2 * (q.N * q.N)
private def t : ℕ := q.M * (2 * q.κ - 1)
private def RA : ℕ := q.N * q.t
private def RB : ℕ := q.N * q.N * q.M
private def D : ℕ := 2 * (q.N * q.M)

-- The witness `slot x y c` sits on blocks `x` and `y`.
private def slot (x y c : ℕ) : ℕ := (x * q.N + y) * q.M + c
private def sx (w : ℕ) : ℕ := w / (q.N * q.M)
private def sy (w : ℕ) : ℕ := w / q.M % q.N
private def sc (w : ℕ) : ℕ := w % q.M

private def edgeB (x y : ℕ) : Bool := decide ((x, y) ∈ q.es ∨ (y, x) ∈ q.es)

-- A witness is active unless it is the last one of an ordered pair of distinct blocks that are
-- not joined.
private def active (w : ℕ) : Bool :=
  decide (q.sx w = q.sy w) || decide (q.sc w + 1 < q.M) || q.edgeB (q.sx w) (q.sy w)

private def W : ℕ := ((List.range q.RB).filter q.active).length
private def K : ℕ := q.t + q.W + q.M * q.κ * (q.κ - 1) - 1
private def P : ℕ := 2 * (q.K + 2)

private def wsz : ℕ := (q.RA + q.RB) * q.P
private def tsz : ℕ := q.RA * (q.D + 1)
private def nH : ℕ := q.wsz + q.tsz + q.RB + 2 * q.RB * (q.t + 1)

-- Wall rows below `RA` belong to the twins, the others to the witnesses.
private def wallV (g p : ℕ) : ℕ := g * q.P + p
private def twinV (a k : ℕ) : ℕ := q.wsz + a * (q.D + 1) + k
private def rootV (w : ℕ) : ℕ := q.wsz + q.tsz + w
private def spineV (j r : ℕ) : ℕ := q.wsz + q.tsz + q.RB + j * (q.t + 1) + r

-- The kind of a vertex (wall, twin cycle, root, spine) and its two coordinates.
private def dec (v : ℕ) : ℕ × ℕ × ℕ :=
  if v < q.wsz then (0, v / q.P, v % q.P)
  else if v < q.wsz + q.tsz then (1, (v - q.wsz) / (q.D + 1), (v - q.wsz) % (q.D + 1))
  else if v < q.wsz + q.tsz + q.RB then (2, v - q.wsz - q.tsz, 0)
  else (3, (v - q.wsz - q.tsz - q.RB) / (q.t + 1), (v - q.wsz - q.tsz - q.RB) % (q.t + 1))

-- The next and the previous row of a wall, cyclically within each of the two walls.
private def up (g : ℕ) : ℕ :=
  if g + 1 = q.RA then 0 else if g + 1 = q.RA + q.RB then q.RA else g + 1
private def dn (g : ℕ) : ℕ :=
  if g = 0 then q.RA - 1 else if g = q.RA then q.RA + q.RB - 1 else g - 1
private def hub (g : ℕ) : ℕ := if g < q.RA then q.twinV g 0 else q.rootV (g - q.RA)

private def partner (a : ℕ) : ℕ := if a % q.t < q.t / 2 then a + q.t / 2 else a - q.t / 2
private def partnerS (r : ℕ) : ℕ := if r ≤ q.t / 2 then r + q.t / 2 else r - q.t / 2

-- Position `k ≥ 1` on a twin cycle of block `u` stands for an end of a witness.
private def endAt (k : ℕ) : ℕ := (k - 1) / (q.N * q.M)
private def slotAt (u k : ℕ) : ℕ :=
  if q.endAt k = 0 then q.slot u ((k - 1) / q.M % q.N) ((k - 1) % q.M)
  else q.slot ((k - 1) / q.M % q.N) u ((k - 1) % q.M)
private def blockOf (w e : ℕ) : ℕ := if e = 0 then q.sx w else q.sy w
private def posOf (w e : ℕ) : ℕ :=
  1 + (e * q.N + (if e = 0 then q.sy w else q.sx w)) * q.M + q.sc w

private def crossT (a k : ℕ) : ℕ :=
  if q.active (q.slotAt (a / q.t) k) then
    q.spineV (2 * q.slotAt (a / q.t) k + q.endAt k) (a % q.t + 1)
  else q.twinV (q.partner a) k
private def crossS (j r : ℕ) : ℕ :=
  if q.active (j / 2) then
    q.twinV (q.blockOf (j / 2) (j % 2) * q.t + (r - 1)) (q.posOf (j / 2) (j % 2))
  else q.spineV j (q.partnerS r)

private def wallNbr (g p i : ℕ) : ℕ :=
  if i = 0 then (if p = 0 then q.wallV (q.dn g) 0 else q.wallV g (p - 1))
  else if i = 1 then (if p + 1 = q.P then q.hub g else q.wallV g (p + 1))
  else if p = 0 then q.wallV (q.up g) 0
  else if p % 2 = g % 2 then q.wallV (q.up g) p else q.wallV (q.dn g) p
private def twinNbr (a k i : ℕ) : ℕ :=
  if i = 0 then (if k = 0 then q.wallV a (q.P - 1) else q.twinV a (k - 1))
  else if i = 1 then (if k = q.D then q.twinV a 0 else q.twinV a (k + 1))
  else if k = 0 then q.twinV a q.D else q.crossT a k
private def rootNbr (w i : ℕ) : ℕ :=
  if i = 0 then q.wallV (q.RA + w) (q.P - 1)
  else if i = 1 then q.spineV (2 * w) 0 else q.spineV (2 * w + 1) 0
private def spineNbr (j r i : ℕ) : ℕ :=
  if i = 0 then (if r = 0 then q.rootV (j / 2) else q.spineV j (r - 1))
  else if i = 1 then (if r = q.t then q.spineV j 0 else q.spineV j (r + 1))
  else if r = 0 then q.spineV j q.t else q.crossS j r

-- The neighbours `0`, `1` and `2` of a vertex.
private def nbr (v i : ℕ) : ℕ :=
  if (q.dec v).1 = 0 then q.wallNbr (q.dec v).2.1 (q.dec v).2.2 i
  else if (q.dec v).1 = 1 then q.twinNbr (q.dec v).2.1 (q.dec v).2.2 i
  else if (q.dec v).1 = 2 then q.rootNbr (q.dec v).2.1 i
  else q.spineNbr (q.dec v).2.1 (q.dec v).2.2 i

private def Ok : Prop := 8 ≤ q.N ∧ 1 ≤ q.κ ∧ 2 * q.κ + 1 ≤ q.N

variable {q}

private theorem mod_two_mul {a b : ℕ} (ha : a % 2 = 0) : a * b % 2 = 0 := by
  rw [Nat.mul_mod, ha, zero_mul, Nat.zero_mod]

private theorem Ok.facts (h : q.Ok) : 8 ≤ q.M ∧ q.M % 2 = 0 ∧ q.M ≤ q.t ∧ q.t % 2 = 0 ∧
    4 ≤ q.RA ∧ q.RA % 2 = 0 ∧ 4 ≤ q.RB ∧ q.RB % 2 = 0 ∧ 2 ≤ q.D ∧ 4 ≤ q.P ∧ q.N ≤ q.M := by
  obtain ⟨h1, h2, h3⟩ := h
  have hNN : 8 * q.N ≤ q.N * q.N := Nat.mul_le_mul_right _ h1
  have hM : q.M = 2 * (q.N * q.N) := rfl
  have hMt : q.M ≤ q.t := Nat.le_mul_of_pos_right _ (by omega)
  have hte : q.t % 2 = 0 := mod_two_mul (by omega)
  have hRA : q.RA = q.N * q.t := rfl
  have hRB : q.RB = q.N * q.N * q.M := rfl
  have hD : q.D = 2 * (q.N * q.M) := rfl
  have hP : q.P = 2 * (q.K + 2) := rfl
  have h4 : 1 * q.t ≤ q.N * q.t := Nat.mul_le_mul_right _ (by omega)
  have h5 : 1 * q.M ≤ q.N * q.N * q.M := Nat.mul_le_mul_right _ (by omega)
  have h6 : 1 * q.M ≤ q.N * q.M := Nat.mul_le_mul_right _ (by omega)
  refine ⟨by omega, by omega, hMt, hte, by omega, ?_, by omega, ?_, by omega, by omega, by omega⟩
  · rw [hRA, Nat.mul_comm]; exact mod_two_mul hte
  · rw [hRB, Nat.mul_comm]; exact mod_two_mul (by omega)

/-! #### Decoding -/

private theorem dec_wall {g p : ℕ} (hg : g < q.RA + q.RB) (hp : p < q.P) :
    q.dec (q.wallV g p) = (0, g, p) := by
  have h1 : q.wallV g p < q.wsz := lt_mul_mk hg hp
  have h2 : q.wallV g p / q.P = g := (div_mod_mk (a := g) hp).1
  have h3 : q.wallV g p % q.P = p := (div_mod_mk (a := g) hp).2
  simp only [dec, h1, ↓reduceIte, h2, h3]

private theorem dec_twin {a k : ℕ} (ha : a < q.RA) (hk : k ≤ q.D) :
    q.dec (q.twinV a k) = (1, a, k) := by
  have hk' : k < q.D + 1 := by omega
  have h1 := lt_mul_mk ha hk'
  have e1 : q.twinV a k = q.wsz + (a * (q.D + 1) + k) := by
    rw [twinV, Nat.add_assoc]
  have e2 : q.tsz = q.RA * (q.D + 1) := rfl
  have h2 : q.twinV a k - q.wsz = a * (q.D + 1) + k := by omega
  have h5 : ¬q.twinV a k < q.wsz := by omega
  have h6 : q.twinV a k < q.wsz + q.tsz := by omega
  simp only [dec, h5, h6, ↓reduceIte, h2, (div_mod_mk (a := a) hk').1, (div_mod_mk (a := a) hk').2]

private theorem dec_root {w : ℕ} (hw : w < q.RB) : q.dec (q.rootV w) = (2, w, 0) := by
  have e1 : q.rootV w = q.wsz + q.tsz + w := rfl
  have h5 : ¬q.rootV w < q.wsz := by omega
  have h6 : ¬q.rootV w < q.wsz + q.tsz := by omega
  have h7 : q.rootV w < q.wsz + q.tsz + q.RB := by omega
  have h8 : q.rootV w - q.wsz - q.tsz = w := by omega
  simp only [dec, h5, h6, h7, ↓reduceIte, h8]

private theorem dec_spine {j r : ℕ} (hr : r ≤ q.t) : q.dec (q.spineV j r) = (3, j, r) := by
  have hr' : r < q.t + 1 := by omega
  have e1 : q.spineV j r = q.wsz + q.tsz + q.RB + (j * (q.t + 1) + r) := by
    rw [spineV, Nat.add_assoc]
  have h5 : ¬q.spineV j r < q.wsz := by omega
  have h6 : ¬q.spineV j r < q.wsz + q.tsz := by omega
  have h7 : ¬q.spineV j r < q.wsz + q.tsz + q.RB := by omega
  have h8 : q.spineV j r - q.wsz - q.tsz - q.RB = j * (q.t + 1) + r := by omega
  simp only [dec, h5, h6, h7, ↓reduceIte, h8, (div_mod_mk (a := j) hr').1,
    (div_mod_mk (a := j) hr').2]

private theorem ne_of_dec {a b : ℕ} (h : q.dec a ≠ q.dec b) : a ≠ b := fun e => h (e ▸ rfl)

private theorem cases_vertex {v : ℕ} (hv : v < q.nH) :
    (∃ g p, g < q.RA + q.RB ∧ p < q.P ∧ v = q.wallV g p) ∨
    (∃ a k, a < q.RA ∧ k ≤ q.D ∧ v = q.twinV a k) ∨
    (∃ w, w < q.RB ∧ v = q.rootV w) ∨
    (∃ j r, j < 2 * q.RB ∧ r ≤ q.t ∧ v = q.spineV j r) := by
  have e1 : q.nH = q.wsz + q.tsz + q.RB + 2 * q.RB * (q.t + 1) := rfl
  have e2 : q.tsz = q.RA * (q.D + 1) := rfl
  by_cases h1 : v < q.wsz
  · obtain ⟨hg, hp, he⟩ := eq_mul_mk h1
    exact Or.inl ⟨_, _, hg, hp, he⟩
  by_cases h2 : v < q.wsz + q.tsz
  · obtain ⟨hg, hp, he⟩ := eq_mul_mk (show v - q.wsz < q.RA * (q.D + 1) by omega)
    refine Or.inr (Or.inl ⟨(v - q.wsz) / (q.D + 1), (v - q.wsz) % (q.D + 1), hg, by omega, ?_⟩)
    rw [twinV]
    omega
  by_cases h3 : v < q.wsz + q.tsz + q.RB
  · exact Or.inr (Or.inr (Or.inl ⟨v - q.wsz - q.tsz, by omega, by rw [rootV]; omega⟩))
  · obtain ⟨hg, hp, he⟩ := eq_mul_mk
      (show v - q.wsz - q.tsz - q.RB < (2 * q.RB) * (q.t + 1) by omega)
    refine Or.inr (Or.inr (Or.inr ⟨(v - q.wsz - q.tsz - q.RB) / (q.t + 1),
      (v - q.wsz - q.tsz - q.RB) % (q.t + 1), hg, by omega, ?_⟩))
    rw [spineV]
    omega

private theorem wallV_lt {g p : ℕ} (hg : g < q.RA + q.RB) (hp : p < q.P) : q.wallV g p < q.nH := by
  have := lt_mul_mk hg hp
  have e1 : q.nH = (q.RA + q.RB) * q.P + q.tsz + q.RB + 2 * q.RB * (q.t + 1) := rfl
  have e2 : q.wallV g p = g * q.P + p := rfl
  omega

private theorem twinV_lt {a k : ℕ} (ha : a < q.RA) (hk : k ≤ q.D) : q.twinV a k < q.nH := by
  have := lt_mul_mk ha (show k < q.D + 1 by omega)
  have e1 : q.nH = q.wsz + q.RA * (q.D + 1) + q.RB + 2 * q.RB * (q.t + 1) := rfl
  have e2 : q.twinV a k = q.wsz + a * (q.D + 1) + k := rfl
  omega

private theorem rootV_lt {w : ℕ} (hw : w < q.RB) : q.rootV w < q.nH := by
  have e1 : q.nH = q.wsz + q.tsz + q.RB + 2 * q.RB * (q.t + 1) := rfl
  have e2 : q.rootV w = q.wsz + q.tsz + w := rfl
  omega

private theorem spineV_lt {j r : ℕ} (hj : j < 2 * q.RB) (hr : r ≤ q.t) : q.spineV j r < q.nH := by
  have := lt_mul_mk hj (show r < q.t + 1 by omega)
  have e1 : q.nH = q.wsz + q.tsz + q.RB + 2 * q.RB * (q.t + 1) := rfl
  have e2 : q.spineV j r = q.wsz + q.tsz + q.RB + j * (q.t + 1) + r := rfl
  omega

private theorem nbr_wall {g p : ℕ} (hg : g < q.RA + q.RB) (hp : p < q.P) (i : ℕ) :
    q.nbr (q.wallV g p) i = q.wallNbr g p i := by
  simp only [nbr, dec_wall hg hp, ↓reduceIte]

private theorem nbr_twin {a k : ℕ} (ha : a < q.RA) (hk : k ≤ q.D) (i : ℕ) :
    q.nbr (q.twinV a k) i = q.twinNbr a k i := by
  simp only [nbr, dec_twin ha hk, ↓reduceIte, one_ne_zero]

private theorem nbr_root {w : ℕ} (hw : w < q.RB) (i : ℕ) :
    q.nbr (q.rootV w) i = q.rootNbr w i := by
  simp only [nbr, dec_root hw, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]

private theorem nbr_spine {j r : ℕ} (hr : r ≤ q.t) (i : ℕ) :
    q.nbr (q.spineV j r) i = q.spineNbr j r i := by
  simp only [nbr, dec_spine hr, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
    Nat.reduceEqDiff]

/-! #### Rows, slots and positions -/

section Rows

variable {g : ℕ}

private theorem up_cases : (g + 1 = q.RA ∧ q.up g = 0) ∨ (g + 1 = q.RA + q.RB ∧ g + 1 ≠ q.RA ∧
    q.up g = q.RA) ∨ (g + 1 ≠ q.RA ∧ g + 1 ≠ q.RA + q.RB ∧ q.up g = g + 1) := by
  unfold up
  split_ifs with h1 h2
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨h2, h1, rfl⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, rfl⟩)

private theorem dn_cases : (g = 0 ∧ q.dn g = q.RA - 1) ∨ (g ≠ 0 ∧ g = q.RA ∧
    q.dn g = q.RA + q.RB - 1) ∨ (g ≠ 0 ∧ g ≠ q.RA ∧ q.dn g = g - 1) := by
  unfold dn
  split_ifs with h1 h2
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨h1, h2, rfl⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, rfl⟩)

variable (h : q.Ok) (hg : g < q.RA + q.RB)
include h hg

private theorem up_props : q.up g < q.RA + q.RB ∧ q.dn (q.up g) = g ∧ q.up g % 2 ≠ g % 2 ∧
    (q.up g < q.RA ↔ g < q.RA) := by
  have := h.facts
  rcases up_cases (q := q) (g := g) with ⟨h1, h2⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h1', h2⟩ <;>
    rw [h2] <;>
    rcases dn_cases (q := q) (g := q.up g) with ⟨h3, h4⟩ | ⟨h3, h3', h4⟩ | ⟨h3, h3', h4⟩ <;>
    rw [h2] at h3 h4 <;> omega

private theorem dn_props : q.dn g < q.RA + q.RB ∧ q.up (q.dn g) = g ∧ q.dn g % 2 ≠ g % 2 ∧
    (q.dn g < q.RA ↔ g < q.RA) ∧ q.up g ≠ q.dn g ∧ q.up g ≠ g ∧ q.dn g ≠ g := by
  have := h.facts
  rcases dn_cases (q := q) (g := g) with ⟨h1, h2⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h1', h2⟩ <;>
    rw [h2] <;>
    rcases up_cases (q := q) (g := q.dn g) with ⟨h3, h4⟩ | ⟨h3, h3', h4⟩ | ⟨h3, h3', h4⟩ <;>
    rw [h2] at h3 h4 <;>
    rcases up_cases (q := q) (g := g) with ⟨h5, h6⟩ | ⟨h5, h5', h6⟩ | ⟨h5, h5', h6⟩ <;>
    rw [h6] <;> omega

end Rows

section Slots

private theorem slot_lt {x y c : ℕ} (hx : x < q.N) (hy : y < q.N) (hc : c < q.M) :
    q.slot x y c < q.RB := by
  have h1 : x * q.N + y < q.N * q.N := lt_mul_mk hx hy
  exact lt_mul_mk h1 hc

private theorem slot_coords {x y c : ℕ} (hy : y < q.N) (hc : c < q.M) :
    q.sx (q.slot x y c) = x ∧ q.sy (q.slot x y c) = y ∧ q.sc (q.slot x y c) = c := by
  obtain ⟨h1, h2⟩ := div_mod_mk (a := x * q.N + y) hc
  obtain ⟨h3, h4⟩ := div_mod_mk (a := x) hy
  refine ⟨?_, ?_, h2⟩
  · rw [sx, slot, Nat.mul_comm q.N q.M, ← Nat.div_div_eq_div_mul, h1, h3]
  · rw [sy, slot, h1, h4]

private theorem twin_coords {a : ℕ} (ha : a < q.RA) :
    a / q.t < q.N ∧ a % q.t < q.t ∧ a = a / q.t * q.t + a % q.t :=
  eq_mul_mk (show a < q.N * q.t from ha)

private theorem twin_mk {u r : ℕ} (hu : u < q.N) (hr : r < q.t) :
    u * q.t + r < q.RA ∧ (u * q.t + r) / q.t = u ∧ (u * q.t + r) % q.t = r :=
  ⟨lt_mul_mk hu hr, div_mod_mk hr⟩

private theorem endAt_eq {e o c : ℕ} (ho : o < q.N) (hc : c < q.M) :
    q.endAt (1 + (e * q.N + o) * q.M + c) = e ∧
      (1 + (e * q.N + o) * q.M + c - 1) / q.M % q.N = o ∧
      (1 + (e * q.N + o) * q.M + c - 1) % q.M = c := by
  have h0 : 1 + (e * q.N + o) * q.M + c - 1 = (e * q.N + o) * q.M + c := by omega
  obtain ⟨h1, h2⟩ := div_mod_mk (a := e * q.N + o) hc
  obtain ⟨h3, h4⟩ := div_mod_mk (a := e) ho
  refine ⟨?_, ?_, ?_⟩
  · rw [endAt, h0, Nat.mul_comm q.N q.M, ← Nat.div_div_eq_div_mul, h1, h3]
  · rw [h0, h1, h4]
  · rw [h0, h2]

variable (h : q.Ok)
include h

private theorem coords_lt {w : ℕ} (hw : w < q.RB) : q.sx w < q.N ∧ q.sy w < q.N ∧ q.sc w < q.M := by
  have hM := h.facts.1
  refine ⟨?_, Nat.mod_lt _ (by have := h.1; omega), Nat.mod_lt _ (by omega)⟩
  rw [sx, Nat.div_lt_iff_lt_mul (Nat.mul_pos (by have := h.1; omega) (by omega))]
  unfold RB at hw
  calc w < q.N * q.N * q.M := hw
    _ = q.N * (q.N * q.M) := by ring

private theorem slot_eta {w : ℕ} : q.slot (q.sx w) (q.sy w) (q.sc w) = w := by
  have hM := h.facts.1
  have hN : 0 < q.N := by have := h.1; omega
  unfold slot sx sy sc
  have e1 := Nat.div_add_mod' w q.M
  have e2 := Nat.div_add_mod' (w / q.M) q.N
  rw [Nat.mul_comm q.N q.M, ← Nat.div_div_eq_div_mul]
  calc (w / q.M / q.N * q.N + w / q.M % q.N) * q.M + w % q.M = w / q.M * q.M + w % q.M := by
        rw [e2]
    _ = w := e1

-- Positions on a twin cycle encode the end, the other block and the copy.
private theorem pos_coords {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ q.D) :
    q.endAt k < 2 ∧ (k - 1) / q.M % q.N < q.N ∧ (k - 1) % q.M < q.M ∧
      k = 1 + (q.endAt k * q.N + (k - 1) / q.M % q.N) * q.M + (k - 1) % q.M := by
  have hM := h.facts.1
  have hN : 0 < q.N := by have := h.1; omega
  refine ⟨?_, Nat.mod_lt _ hN, Nat.mod_lt _ (by omega), ?_⟩
  · rw [endAt, Nat.div_lt_iff_lt_mul (Nat.mul_pos hN (by omega))]
    have e : q.D = 2 * (q.N * q.M) := rfl
    omega
  · unfold endAt
    have e1 := Nat.div_add_mod' (k - 1) q.M
    have e2 := Nat.div_add_mod' ((k - 1) / q.M) q.N
    rw [Nat.mul_comm q.N q.M, ← Nat.div_div_eq_div_mul]
    calc k = 1 + (k - 1) := by omega
      _ = 1 + ((k - 1) / q.M / q.N * q.N + (k - 1) / q.M % q.N) * q.M + (k - 1) % q.M := by
        rw [e2, Nat.add_assoc, e1]

private theorem slotAt_props {u k : ℕ} (hu : u < q.N) (hk1 : 1 ≤ k) (hk : k ≤ q.D) :
    q.slotAt u k < q.RB ∧ q.blockOf (q.slotAt u k) (q.endAt k) = u ∧
      q.posOf (q.slotAt u k) (q.endAt k) = k := by
  obtain ⟨he, ho, hc, hkk⟩ := pos_coords h hk1 hk
  rcases (show q.endAt k = 0 ∨ q.endAt k = 1 by omega) with he0 | he1
  · have hs := slot_coords (x := u) ho hc
    simp only [slotAt, blockOf, posOf, he0, ↓reduceIte, hs.1, hs.2.1, hs.2.2, zero_mul, zero_add]
    refine ⟨slot_lt hu ho hc, trivial, ?_⟩
    rw [he0] at hkk
    simpa using hkk.symm
  · have hs := slot_coords (x := (k - 1) / q.M % q.N) hu hc
    simp only [slotAt, blockOf, posOf, he1, one_ne_zero, ↓reduceIte, hs.1, hs.2.1, hs.2.2,
      one_mul]
    refine ⟨slot_lt ho hu hc, trivial, ?_⟩
    rw [he1, one_mul] at hkk
    exact hkk.symm

private theorem posOf_props {w e : ℕ} (hw : w < q.RB) (he : e < 2) :
    q.blockOf w e < q.N ∧ 1 ≤ q.posOf w e ∧ q.posOf w e ≤ q.D ∧
      q.endAt (q.posOf w e) = e ∧ q.slotAt (q.blockOf w e) (q.posOf w e) = w := by
  obtain ⟨hx, hy, hc⟩ := coords_lt h hw
  have ho : (if e = 0 then q.sy w else q.sx w) < q.N := by split_ifs <;> assumption
  obtain ⟨h1, h2, h3⟩ := endAt_eq (e := e) ho hc
  have e1 : q.posOf w e = 1 + (e * q.N + (if e = 0 then q.sy w else q.sx w)) * q.M + q.sc w := rfl
  rw [← e1] at h1 h2 h3
  have hpos : q.posOf w e ≤ q.D := by
    have := lt_mul_mk (lt_mul_mk he ho) hc
    have e2 : q.D = 2 * (q.N * q.M) := rfl
    have e3 : 2 * q.N * q.M = 2 * (q.N * q.M) := by ring
    omega
  refine ⟨by unfold blockOf; split_ifs <;> assumption, by omega, hpos, h1, ?_⟩
  unfold slotAt
  rw [h1, h2, h3]
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> simp [blockOf, slot_eta h]

private theorem partner_props {a : ℕ} (ha : a < q.RA) :
    q.partner a < q.RA ∧ q.partner (q.partner a) = a ∧ q.partner a / q.t = a / q.t ∧
      q.partner a ≠ a := by
  obtain ⟨hu, hr, he⟩ := twin_coords ha
  have ht := h.facts.2.2.2.1
  have ht8 : 8 ≤ q.t := le_trans h.facts.1 h.facts.2.2.1
  set u := a / q.t
  set r := a % q.t
  by_cases hlt : r < q.t / 2
  · have hp : q.partner a = u * q.t + (r + q.t / 2) := by
      simp only [partner, hlt, ↓reduceIte, r]; omega
    obtain ⟨h1, h2, h3⟩ := twin_mk hu (show r + q.t / 2 < q.t by omega)
    refine ⟨hp ▸ h1, ?_, hp ▸ h2, by omega⟩
    have hn : ¬(r + q.t / 2 < q.t / 2) := by omega
    rw [hp]
    simp only [partner, h3, hn, ↓reduceIte]
    omega
  · have hp : q.partner a = u * q.t + (r - q.t / 2) := by
      simp only [partner, hlt, ↓reduceIte, r]; omega
    obtain ⟨h1, h2, h3⟩ := twin_mk hu (show r - q.t / 2 < q.t by omega)
    refine ⟨hp ▸ h1, ?_, hp ▸ h2, by omega⟩
    have hn : r - q.t / 2 < q.t / 2 := by omega
    rw [hp]
    simp only [partner, h3, hn, ↓reduceIte]
    omega

private theorem partnerS_props {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ q.t) :
    1 ≤ q.partnerS r ∧ q.partnerS r ≤ q.t ∧ q.partnerS (q.partnerS r) = r ∧
      q.partnerS r ≠ r ∧ q.partnerS r + 1 ≠ r ∧ q.partnerS r ≠ r + 1 ∧
      (r = q.t → q.partnerS r ≠ 0) ∧ (r = q.t → q.partnerS r + 1 ≠ q.t) := by
  have ht := h.facts.2.2.2.1
  have ht8 : 8 ≤ q.t := le_trans h.facts.1 h.facts.2.2.1
  unfold partnerS
  split_ifs <;> omega

end Slots

end Prm

/-! #### Every vertex has three neighbours -/

namespace Prm

variable {q : Prm} {g p a k w j r : ℕ}

private theorem wallNbr_0 :
    q.wallNbr g p 0 = if p = 0 then q.wallV (q.dn g) 0 else q.wallV g (p - 1) := rfl
private theorem wallNbr_1 :
    q.wallNbr g p 1 = if p + 1 = q.P then q.hub g else q.wallV g (p + 1) := rfl
private theorem wallNbr_2 : q.wallNbr g p 2 = if p = 0 then q.wallV (q.up g) 0
    else if p % 2 = g % 2 then q.wallV (q.up g) p else q.wallV (q.dn g) p := rfl
private theorem twinNbr_0 :
    q.twinNbr a k 0 = if k = 0 then q.wallV a (q.P - 1) else q.twinV a (k - 1) := rfl
private theorem twinNbr_1 :
    q.twinNbr a k 1 = if k = q.D then q.twinV a 0 else q.twinV a (k + 1) := rfl
private theorem twinNbr_2 : q.twinNbr a k 2 = if k = 0 then q.twinV a q.D else q.crossT a k := rfl
private theorem rootNbr_0 : q.rootNbr w 0 = q.wallV (q.RA + w) (q.P - 1) := rfl
private theorem rootNbr_1 : q.rootNbr w 1 = q.spineV (2 * w) 0 := rfl
private theorem rootNbr_2 : q.rootNbr w 2 = q.spineV (2 * w + 1) 0 := rfl
private theorem spineNbr_0 :
    q.spineNbr j r 0 = if r = 0 then q.rootV (j / 2) else q.spineV j (r - 1) := rfl
private theorem spineNbr_1 :
    q.spineNbr j r 1 = if r = q.t then q.spineV j 0 else q.spineV j (r + 1) := rfl
private theorem spineNbr_2 : q.spineNbr j r 2 = if r = 0 then q.spineV j q.t else q.crossS j r :=
  rfl

private theorem nbr_mem (i : ℕ) (hi : 2 ≤ i) (v : ℕ) : q.nbr v i = q.nbr v 2 := by
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simp only [nbr, wallNbr, twinNbr, rootNbr, spineNbr, h0, h1, ↓reduceIte, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one]

private theorem hub_spec :
    (g < q.RA ∧ q.hub g = q.twinV g 0) ∨ (q.RA ≤ g ∧ q.hub g = q.rootV (g - q.RA)) := by
  unfold hub
  split_ifs with h1
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

private theorem crossT_spec :
    (q.active (q.slotAt (a / q.t) k) = true ∧
      q.crossT a k = q.spineV (2 * q.slotAt (a / q.t) k + q.endAt k) (a % q.t + 1)) ∨
    (q.active (q.slotAt (a / q.t) k) = false ∧ q.crossT a k = q.twinV (q.partner a) k) := by
  unfold crossT
  cases hact : q.active (q.slotAt (a / q.t) k)
  · exact Or.inr ⟨rfl, by simp⟩
  · exact Or.inl ⟨rfl, by simp⟩

private theorem crossS_spec :
    (q.active (j / 2) = true ∧
      q.crossS j r = q.twinV (q.blockOf (j / 2) (j % 2) * q.t + (r - 1)) (q.posOf (j / 2) (j % 2)))
    ∨ (q.active (j / 2) = false ∧ q.crossS j r = q.spineV j (q.partnerS r)) := by
  unfold crossS
  cases hact : q.active (j / 2)
  · exact Or.inr ⟨rfl, by simp⟩
  · exact Or.inl ⟨rfl, by simp⟩

variable (h : q.Ok)
include h

private theorem crossS_of_crossT (ha : a < q.RA) (hk1 : 1 ≤ k) (hk : k ≤ q.D)
    (hact : q.active (q.slotAt (a / q.t) k) = true) :
    q.crossS (2 * q.slotAt (a / q.t) k + q.endAt k) (a % q.t + 1) = q.twinV a k := by
  obtain ⟨hu, hr, he⟩ := twin_coords ha
  obtain ⟨hw, hb, hp⟩ := slotAt_props h hu hk1 hk
  have he2 := (pos_coords h hk1 hk).1
  have h1 : (2 * q.slotAt (a / q.t) k + q.endAt k) / 2 = q.slotAt (a / q.t) k := by omega
  have h2 : (2 * q.slotAt (a / q.t) k + q.endAt k) % 2 = q.endAt k := by omega
  simp only [crossS, h1, h2, hact, ↓reduceIte, hb, hp, Nat.add_sub_cancel]
  rw [← he]

private theorem crossT_of_crossS (hj : j < 2 * q.RB) (hr1 : 1 ≤ r) (hr : r ≤ q.t)
    (hact : q.active (j / 2) = true) :
    q.crossT (q.blockOf (j / 2) (j % 2) * q.t + (r - 1)) (q.posOf (j / 2) (j % 2)) =
      q.spineV j r := by
  obtain ⟨hb, -, -, hend, hslot⟩ := posOf_props h (show j / 2 < q.RB by omega)
    (show j % 2 < 2 by omega)
  obtain ⟨-, h1, h2⟩ := twin_mk hb (show r - 1 < q.t by omega)
  simp only [crossT, h1, h2, hslot, hact, ↓reduceIte, hend]
  congr 1 <;> omega

private theorem crossT_partner (ha : a < q.RA) (hact : q.active (q.slotAt (a / q.t) k) = false) :
    q.crossT (q.partner a) k = q.twinV a k := by
  obtain ⟨-, hpp, hpt, -⟩ := partner_props h ha
  simp only [crossT, hpt, hact, Bool.false_eq_true, ↓reduceIte, hpp]

private theorem crossS_partner (hr1 : 1 ≤ r) (hr : r ≤ q.t) (hact : q.active (j / 2) = false) :
    q.crossS j (q.partnerS r) = q.spineV j r := by
  simp only [crossS, hact, Bool.false_eq_true, ↓reduceIte, (partnerS_props h hr1 hr).2.2.1]

omit h in
private theorem hub_lt (hg : g < q.RA + q.RB) : q.hub g < q.nH := by
  rcases hub_spec (q := q) (g := g) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
  · exact twinV_lt h1 (by omega)
  · exact rootV_lt (by omega)

private theorem crossT_lt (ha : a < q.RA) (hk1 : 1 ≤ k) (hk : k ≤ q.D) : q.crossT a k < q.nH := by
  obtain ⟨hu, hr, -⟩ := twin_coords ha
  obtain ⟨hw, -, -⟩ := slotAt_props h hu hk1 hk
  have he := (pos_coords h hk1 hk).1
  rcases crossT_spec (q := q) (a := a) (k := k) with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
  · exact spineV_lt (by omega) (by omega)
  · exact twinV_lt (partner_props h ha).1 hk

private theorem crossS_lt (hj : j < 2 * q.RB) (hr1 : 1 ≤ r) (hr : r ≤ q.t) :
    q.crossS j r < q.nH := by
  obtain ⟨hb, hp1, hpD, -, -⟩ := posOf_props h (show j / 2 < q.RB by omega)
    (show j % 2 < 2 by omega)
  rcases crossS_spec (q := q) (j := j) (r := r) with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
  · exact twinV_lt (twin_mk hb (show r - 1 < q.t by omega)).1 hpD
  · exact spineV_lt hj (partnerS_props h hr1 hr).2.1

private theorem nbr_lt {v : ℕ} (hv : v < q.nH) (i : ℕ) : q.nbr v i < q.nH := by
  have hf := h.facts
  rcases cases_vertex hv with ⟨g, p, hg, hp, rfl⟩ | ⟨a, k, ha, hk, rfl⟩ | ⟨w, hw, rfl⟩ |
    ⟨j, r, hj, hr, rfl⟩
  · rw [nbr_wall hg hp]
    obtain ⟨hu1, -, -, -⟩ := up_props h hg
    obtain ⟨hd1, -⟩ := dn_props h hg
    unfold wallNbr
    split_ifs
    · exact wallV_lt hd1 (by omega)
    · exact wallV_lt hg (by omega)
    · exact hub_lt hg
    · exact wallV_lt hg (by omega)
    · exact wallV_lt hu1 (by omega)
    · exact wallV_lt hu1 hp
    · exact wallV_lt hd1 hp
  · rw [nbr_twin ha hk]
    unfold twinNbr
    split_ifs
    · exact wallV_lt (by omega) (by omega)
    · exact twinV_lt ha (by omega)
    · exact twinV_lt ha (by omega)
    · exact twinV_lt ha (by omega)
    · exact twinV_lt ha le_rfl
    · exact crossT_lt h ha (by omega) hk
  · rw [nbr_root hw]
    unfold rootNbr
    split_ifs
    · exact wallV_lt (by omega) (by omega)
    · exact spineV_lt (by omega) (by omega)
    · exact spineV_lt (by omega) (by omega)
  · rw [nbr_spine hr]
    unfold spineNbr
    split_ifs
    · exact rootV_lt (by omega)
    · exact spineV_lt hj (by omega)
    · exact spineV_lt hj (by omega)
    · exact spineV_lt hj (by omega)
    · exact spineV_lt hj le_rfl
    · exact crossS_lt h hj (by omega) hr

private theorem nbr_symm {v : ℕ} (hv : v < q.nH) {i : ℕ} (hi : i < 3) :
    ∃ j < 3, q.nbr (q.nbr v i) j = v := by
  have hf := h.facts
  rcases cases_vertex hv with ⟨g, p, hg, hp, rfl⟩ | ⟨a, k, ha, hk, rfl⟩ | ⟨w, hw, rfl⟩ |
    ⟨j, r, hj, hr, rfl⟩
  · obtain ⟨hu1, hu2, hu3, -⟩ := up_props h hg
    obtain ⟨hd1, hd2, hd3, -⟩ := dn_props h hg
    rw [nbr_wall hg hp]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [wallNbr_0]
      by_cases hp0 : p = 0
      · subst hp0
        refine ⟨2, by omega, ?_⟩
        rw [ite_eq_left rfl, nbr_wall hd1 (by omega), wallNbr_2, ite_eq_left rfl, hd2]
      · refine ⟨1, by omega, ?_⟩
        rw [ite_eq_right hp0, nbr_wall hg (by omega), wallNbr_1, ite_eq_right (by omega)]
        congr 1
        omega
    · rw [wallNbr_1]
      by_cases hp1 : p + 1 = q.P
      · refine ⟨0, by omega, ?_⟩
        rw [ite_eq_left hp1]
        rcases hub_spec (q := q) (g := g) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
        · rw [nbr_twin h1 (by omega), twinNbr_0, ite_eq_left rfl]
          congr 1
          omega
        · rw [nbr_root (by omega), rootNbr_0]
          congr 1 <;> omega
      · refine ⟨0, by omega, ?_⟩
        rw [ite_eq_right hp1, nbr_wall hg (by omega), wallNbr_0, ite_eq_right (by omega)]
        rfl
    · rw [wallNbr_2]
      by_cases hp0 : p = 0
      · subst hp0
        refine ⟨0, by omega, ?_⟩
        rw [ite_eq_left rfl, nbr_wall hu1 (by omega), wallNbr_0, ite_eq_left rfl, hu2]
      · refine ⟨2, by omega, ?_⟩
        rw [ite_eq_right hp0]
        by_cases hpar : p % 2 = g % 2
        · rw [ite_eq_left hpar, nbr_wall hu1 hp, wallNbr_2, ite_eq_right hp0,
            ite_eq_right (by omega), hu2]
        · rw [ite_eq_right hpar, nbr_wall hd1 hp, wallNbr_2, ite_eq_right hp0,
            ite_eq_left (by omega), hd2]
  · rw [nbr_twin ha hk]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [twinNbr_0]
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨1, by omega, ?_⟩
        rw [ite_eq_left rfl, nbr_wall (by omega) (by omega), wallNbr_1, ite_eq_left (by omega)]
        rcases hub_spec (q := q) (g := a) with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact h2
        · omega
      · refine ⟨1, by omega, ?_⟩
        rw [ite_eq_right hk0, nbr_twin ha (by omega), twinNbr_1, ite_eq_right (by omega)]
        congr 1
        omega
    · rw [twinNbr_1]
      by_cases hkD : k = q.D
      · subst hkD
        refine ⟨2, by omega, ?_⟩
        rw [ite_eq_left rfl, nbr_twin ha (by omega), twinNbr_2, ite_eq_left rfl]
      · refine ⟨0, by omega, ?_⟩
        rw [ite_eq_right hkD, nbr_twin ha (by omega), twinNbr_0, ite_eq_right (by omega)]
        rfl
    · rw [twinNbr_2]
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨1, by omega, ?_⟩
        rw [ite_eq_left rfl, nbr_twin ha le_rfl, twinNbr_1, ite_eq_left rfl]
      · rw [ite_eq_right hk0]
        refine ⟨2, by omega, ?_⟩
        obtain ⟨hu, hr, -⟩ := twin_coords ha
        rcases crossT_spec (q := q) (a := a) (k := k) with ⟨hact, h2⟩ | ⟨hact, h2⟩ <;> rw [h2]
        · rw [nbr_spine (by omega), spineNbr_2, ite_eq_right (by omega),
            crossS_of_crossT h ha (by omega) hk hact]
        · rw [nbr_twin (partner_props h ha).1 hk, twinNbr_2, ite_eq_right hk0, crossT_partner h ha]
          exact hact
  · rw [nbr_root hw]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · refine ⟨1, by omega, ?_⟩
      rw [rootNbr_0, nbr_wall (by omega) (by omega), wallNbr_1, ite_eq_left (by omega)]
      rcases hub_spec (q := q) (g := q.RA + w) with ⟨h1, -⟩ | ⟨-, h2⟩
      · omega
      · rw [h2]
        congr 1
        omega
    · refine ⟨0, by omega, ?_⟩
      rw [rootNbr_1, nbr_spine (by omega), spineNbr_0, ite_eq_left rfl]
      congr 1
      omega
    · refine ⟨0, by omega, ?_⟩
      rw [rootNbr_2, nbr_spine (by omega), spineNbr_0, ite_eq_left rfl]
      congr 1
      omega
  · rw [nbr_spine hr]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [spineNbr_0]
      by_cases hr0 : r = 0
      · subst hr0
        rw [ite_eq_left rfl]
        rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with he | he
        · refine ⟨1, by omega, ?_⟩
          rw [nbr_root (by omega), rootNbr_1]
          congr 1
          omega
        · refine ⟨2, by omega, ?_⟩
          rw [nbr_root (by omega), rootNbr_2]
          congr 1
          omega
      · refine ⟨1, by omega, ?_⟩
        rw [ite_eq_right hr0, nbr_spine (by omega), spineNbr_1, ite_eq_right (by omega)]
        congr 1
        omega
    · rw [spineNbr_1]
      by_cases hrt : r = q.t
      · subst hrt
        refine ⟨2, by omega, ?_⟩
        rw [ite_eq_left rfl, nbr_spine (by omega), spineNbr_2, ite_eq_left rfl]
      · refine ⟨0, by omega, ?_⟩
        rw [ite_eq_right hrt, nbr_spine (by omega), spineNbr_0, ite_eq_right (by omega)]
        rfl
    · rw [spineNbr_2]
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨1, by omega, ?_⟩
        rw [ite_eq_left rfl, nbr_spine le_rfl, spineNbr_1, ite_eq_left rfl]
      · rw [ite_eq_right hr0]
        refine ⟨2, by omega, ?_⟩
        obtain ⟨hb, hp1, hpD, -, -⟩ := posOf_props h (show j / 2 < q.RB by omega)
          (show j % 2 < 2 by omega)
        rcases crossS_spec (q := q) (j := j) (r := r) with ⟨hact, h2⟩ | ⟨hact, h2⟩ <;> rw [h2]
        · rw [nbr_twin (twin_mk hb (show r - 1 < q.t by omega)).1 hpD, twinNbr_2,
            ite_eq_right (by omega), crossT_of_crossS h hj (by omega) hr hact]
        · have hps := partnerS_props h (show 1 ≤ r by omega) hr
          rw [nbr_spine hps.2.1, spineNbr_2, ite_eq_right (by omega),
            crossS_partner h (by omega) hr hact]

end Prm

namespace Prm

variable {q : Prm} {g p a k w j r : ℕ}

private theorem ne_of_kind {x y : ℕ} (H : (q.dec x).1 ≠ (q.dec y).1) : x ≠ y :=
  fun e => H (e ▸ rfl)

variable (h : q.Ok)
include h

private theorem kind_hub (hg : g < q.RA + q.RB) :
    (q.dec (q.hub g)).1 = 1 ∨ (q.dec (q.hub g)).1 = 2 := by
  rcases hub_spec (q := q) (g := g) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
  · rw [dec_twin h1 (by have := h.facts; omega)]
    exact Or.inl rfl
  · rw [dec_root (by omega)]
    exact Or.inr rfl

private theorem kind_crossT (ha : a < q.RA) (hk : k ≤ q.D) :
    (q.dec (q.crossT a k)).1 = 3 ∨ q.dec (q.crossT a k) = (1, q.partner a, k) := by
  obtain ⟨-, hr, -⟩ := twin_coords ha
  rcases crossT_spec (q := q) (a := a) (k := k) with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
  · left
    rw [dec_spine (by omega)]
  · exact Or.inr (dec_twin (partner_props h ha).1 hk)

private theorem kind_crossS (hj : j < 2 * q.RB) (hr1 : 1 ≤ r) (hr : r ≤ q.t) :
    (q.dec (q.crossS j r)).1 = 1 ∨ q.dec (q.crossS j r) = (3, j, q.partnerS r) := by
  rcases crossS_spec (q := q) (j := j) (r := r) with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
  · left
    obtain ⟨hb, -, hpD, -, -⟩ := posOf_props h (show j / 2 < q.RB by omega)
      (show j % 2 < 2 by omega)
    rw [dec_twin (twin_mk hb (show r - 1 < q.t by omega)).1 hpD]
  · exact Or.inr (dec_spine (partnerS_props h hr1 hr).2.1)

private theorem nbr_ne {v : ℕ} (hv : v < q.nH) :
    q.nbr v 0 ≠ v ∧ q.nbr v 1 ≠ v ∧ q.nbr v 2 ≠ v ∧ q.nbr v 0 ≠ q.nbr v 1 ∧
      q.nbr v 0 ≠ q.nbr v 2 ∧ q.nbr v 1 ≠ q.nbr v 2 := by
  have hf := h.facts
  rcases cases_vertex hv with ⟨g, p, hg, hp, rfl⟩ | ⟨a, k, ha, hk, rfl⟩ | ⟨w, hw, rfl⟩ |
    ⟨j, r, hj, hr, rfl⟩
  · obtain ⟨hu1, -, hu3, -⟩ := up_props h hg
    obtain ⟨hd1, -, hd3, -, hud, hug, hdg⟩ := dn_props h hg
    have ev := dec_wall hg hp
    -- the vertical neighbour away from the left end
    obtain ⟨g2, hg2, hg2g, n2'⟩ : ∃ g2, g2 < q.RA + q.RB ∧ g2 ≠ g ∧
        (p ≠ 0 → q.nbr (q.wallV g p) 2 = q.wallV g2 p) := by
      by_cases hpar : p % 2 = g % 2
      · exact ⟨q.up g, hu1, hug, fun hp0 => by
          rw [nbr_wall hg hp, wallNbr_2, ite_eq_right hp0, ite_eq_left hpar]⟩
      · exact ⟨q.dn g, hd1, hdg, fun hp0 => by
          rw [nbr_wall hg hp, wallNbr_2, ite_eq_right hp0, ite_eq_right hpar]⟩
    by_cases hp0 : p = 0
    · subst hp0
      have n0 : q.nbr (q.wallV g 0) 0 = q.wallV (q.dn g) 0 := by
        rw [nbr_wall hg hp, wallNbr_0, ite_eq_left rfl]
      have n1 : q.nbr (q.wallV g 0) 1 = q.wallV g 1 := by
        rw [nbr_wall hg hp, wallNbr_1, ite_eq_right (by omega)]
      have n2 : q.nbr (q.wallV g 0) 2 = q.wallV (q.up g) 0 := by
        rw [nbr_wall hg hp, wallNbr_2, ite_eq_left rfl]
      have e0 := dec_wall hd1 hp
      have e1 := dec_wall hg (show 1 < q.P by omega)
      have e2 := dec_wall hu1 hp
      rw [n0, n1, n2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact ne_of_dec (q := q) (by simp only [e0, e1, e2, ev, ne_eq, Prod.mk.injEq]; omega)
    · have n0 : q.nbr (q.wallV g p) 0 = q.wallV g (p - 1) := by
        rw [nbr_wall hg hp, wallNbr_0, ite_eq_right hp0]
      have e0 := dec_wall hg (show p - 1 < q.P by omega)
      have e2 := dec_wall hg2 hp
      rw [n0, n2' hp0]
      by_cases hp1 : p + 1 = q.P
      · have n1 : q.nbr (q.wallV g p) 1 = q.hub g := by
          rw [nbr_wall hg hp, wallNbr_1, ite_eq_left hp1]
        have e1 := kind_hub h hg
        rw [n1]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals first
          | (apply ne_of_dec (q := q); simp only [e0, e2, ev, ne_eq, Prod.mk.injEq]; omega)
          | (apply ne_of_kind (q := q); simp only [e0, e2, ev]; omega)
      · have n1 : q.nbr (q.wallV g p) 1 = q.wallV g (p + 1) := by
          rw [nbr_wall hg hp, wallNbr_1, ite_eq_right hp1]
        have e1 := dec_wall hg (show p + 1 < q.P by omega)
        rw [n1]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          exact ne_of_dec (q := q) (by simp only [e0, e1, e2, ev, ne_eq, Prod.mk.injEq]; omega)
  · have ev := dec_twin ha hk
    by_cases hk0 : k = 0
    · subst hk0
      have n0 : q.nbr (q.twinV a 0) 0 = q.wallV a (q.P - 1) := by
        rw [nbr_twin ha hk, twinNbr_0, ite_eq_left rfl]
      have n1 : q.nbr (q.twinV a 0) 1 = q.twinV a 1 := by
        rw [nbr_twin ha hk, twinNbr_1, ite_eq_right (by omega)]
      have n2 : q.nbr (q.twinV a 0) 2 = q.twinV a q.D := by
        rw [nbr_twin ha hk, twinNbr_2, ite_eq_left rfl]
      have e0 := dec_wall (show a < q.RA + q.RB by omega) (show q.P - 1 < q.P by omega)
      have e1 := dec_twin ha (show 1 ≤ q.D by omega)
      have e2 := dec_twin ha (le_refl q.D)
      rw [n0, n1, n2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact ne_of_dec (q := q) (by simp only [e0, e1, e2, ev, ne_eq, Prod.mk.injEq]; omega)
    · have n0 : q.nbr (q.twinV a k) 0 = q.twinV a (k - 1) := by
        rw [nbr_twin ha hk, twinNbr_0, ite_eq_right hk0]
      have n2 : q.nbr (q.twinV a k) 2 = q.crossT a k := by
        rw [nbr_twin ha hk, twinNbr_2, ite_eq_right hk0]
      have e0 := dec_twin ha (show k - 1 ≤ q.D by omega)
      have hpa := (partner_props h ha).2.2.2
      obtain ⟨k1, hk1, n1⟩ : ∃ k1, k1 ≤ q.D ∧ k1 ≠ k ∧ k1 ≠ k - 1 ∧
          q.nbr (q.twinV a k) 1 = q.twinV a k1 := by
        by_cases hkD : k = q.D
        · exact ⟨0, by omega, by omega, by omega, by
            rw [nbr_twin ha hk, twinNbr_1, ite_eq_left hkD]⟩
        · exact ⟨k + 1, by omega, by omega, by omega, by
            rw [nbr_twin ha hk, twinNbr_1, ite_eq_right hkD]⟩
      obtain ⟨hk1k, hk1k', n1⟩ := n1
      have e1 := dec_twin ha hk1
      rw [n0, n1, n2]
      rcases kind_crossT h ha hk with e2 | e2
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals first
          | (apply ne_of_dec (q := q); simp only [e0, e1, ev, ne_eq, Prod.mk.injEq]; omega)
          | (apply ne_of_kind (q := q); simp only [e0, e1, ev]; omega)
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          exact ne_of_dec (q := q) (by simp only [e0, e1, e2, ev, ne_eq, Prod.mk.injEq]; omega)
  · have ev := dec_root hw
    have n0 : q.nbr (q.rootV w) 0 = q.wallV (q.RA + w) (q.P - 1) := by
      rw [nbr_root hw, rootNbr_0]
    have n1 : q.nbr (q.rootV w) 1 = q.spineV (2 * w) 0 := by rw [nbr_root hw, rootNbr_1]
    have n2 : q.nbr (q.rootV w) 2 = q.spineV (2 * w + 1) 0 := by rw [nbr_root hw, rootNbr_2]
    have e0 := dec_wall (show q.RA + w < q.RA + q.RB by omega) (show q.P - 1 < q.P by omega)
    have e1 := dec_spine (q := q) (j := 2 * w) (show 0 ≤ q.t by omega)
    have e2 := dec_spine (q := q) (j := 2 * w + 1) (show 0 ≤ q.t by omega)
    rw [n0, n1, n2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact ne_of_dec (q := q) (by simp only [e0, e1, e2, ev, ne_eq, Prod.mk.injEq]; omega)
  · have ev := dec_spine (q := q) (j := j) hr
    by_cases hr0 : r = 0
    · subst hr0
      have n0 : q.nbr (q.spineV j 0) 0 = q.rootV (j / 2) := by
        rw [nbr_spine hr, spineNbr_0, ite_eq_left rfl]
      have n1 : q.nbr (q.spineV j 0) 1 = q.spineV j 1 := by
        rw [nbr_spine hr, spineNbr_1, ite_eq_right (by omega)]
      have n2 : q.nbr (q.spineV j 0) 2 = q.spineV j q.t := by
        rw [nbr_spine hr, spineNbr_2, ite_eq_left rfl]
      have e0 := dec_root (q := q) (show j / 2 < q.RB by omega)
      have e1 := dec_spine (q := q) (j := j) (show 1 ≤ q.t by omega)
      have e2 := dec_spine (q := q) (j := j) (le_refl q.t)
      rw [n0, n1, n2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact ne_of_dec (q := q) (by simp only [e0, e1, e2, ev, ne_eq, Prod.mk.injEq]; omega)
    · have n0 : q.nbr (q.spineV j r) 0 = q.spineV j (r - 1) := by
        rw [nbr_spine hr, spineNbr_0, ite_eq_right hr0]
      have n2 : q.nbr (q.spineV j r) 2 = q.crossS j r := by
        rw [nbr_spine hr, spineNbr_2, ite_eq_right hr0]
      have e0 := dec_spine (q := q) (j := j) (show r - 1 ≤ q.t by omega)
      have hps := partnerS_props h (show 1 ≤ r by omega) hr
      obtain ⟨r1, hr1, hr1r, hr1r', n1⟩ : ∃ r1, r1 ≤ q.t ∧ r1 ≠ r ∧ r1 ≠ r - 1 ∧
          q.nbr (q.spineV j r) 1 = q.spineV j r1 ∧ q.partnerS r ≠ r1 := by
        by_cases hrt : r = q.t
        · exact ⟨0, by omega, by omega, by omega, by
            rw [nbr_spine hr, spineNbr_1, ite_eq_left hrt], by omega⟩
        · exact ⟨r + 1, by omega, by omega, by omega, by
            rw [nbr_spine hr, spineNbr_1, ite_eq_right hrt], by omega⟩
      obtain ⟨n1, hpr1⟩ := n1
      have e1 := dec_spine (q := q) (j := j) hr1
      rw [n0, n1, n2]
      rcases kind_crossS h hj (show 1 ≤ r by omega) hr with e2 | e2
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals first
          | (apply ne_of_dec (q := q); simp only [e0, e1, ev, ne_eq, Prod.mk.injEq]; omega)
          | (apply ne_of_kind (q := q); simp only [e0, e1, ev]; omega)
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          exact ne_of_dec (q := q) (by simp only [e0, e1, e2, ev, ne_eq, Prod.mk.injEq]; omega)

end Prm

/-! #### The instance -/

namespace Prm

variable (q : Prm)

-- Edges join each vertex to its three neighbours, listed once with the smaller end first.
private def link (a b : ℕ) : Bool :=
  decide (a < b) && (decide (b = q.nbr a 0) || decide (b = q.nbr a 1) || decide (b = q.nbr a 2))

private def inst : TreewidthInstance :=
  (q.nH, (List.range q.nH ×ˢ List.range q.nH).filter fun e => q.link e.1 e.2, q.K)

variable {q}

private theorem exists_lt_three {P : ℕ → Prop} : (∃ i < 3, P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨i, hi, hP⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp_all
  · rintro (hP | hP | hP) <;> exact ⟨_, by omega, hP⟩

private theorem link_iff {a b : ℕ} : q.link a b = true ↔ a < b ∧ ∃ i < 3, b = q.nbr a i := by
  simp only [link, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, exists_lt_three,
    or_assoc]

private theorem mem_inst {a b : ℕ} :
    (a, b) ∈ q.inst.2.1 ↔ a < q.nH ∧ b < q.nH ∧ q.link a b = true := by
  simp only [inst, List.mem_filter, List.mem_product, List.mem_range, and_assoc]

private theorem wellFormed_inst : WellFormed q.inst := by
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, fun e he => ?_⟩
  obtain ⟨a, b⟩ := e
  obtain ⟨ha, hb, hl⟩ := mem_inst.mp he
  have hlt := (link_iff.mp hl).1
  exact ⟨ha, hb, hlt.ne, fun hr => ((link_iff.mp (mem_inst.mp hr).2.2).1).not_gt hlt⟩

variable (h : q.Ok)
include h

private theorem adj_inst {x y : Fin q.nH} :
    (Graph q.inst).Adj x y ↔ ∃ i < 3, y.val = q.nbr x.val i := by
  have hmem (a b : Fin q.nH) : ((a : ℕ), (b : ℕ)) ∈ q.inst.2.1 ↔ q.link a b = true := by
    rw [mem_inst]
    exact ⟨fun h' => h'.2.2, fun h' => ⟨a.isLt, b.isLt, h'⟩⟩
  change x ≠ y ∧ (((x : ℕ), (y : ℕ)) ∈ q.inst.2.1 ∨ ((y : ℕ), (x : ℕ)) ∈ q.inst.2.1) ↔ _
  rw [hmem, hmem, link_iff, link_iff]
  have hne := nbr_ne h x.isLt
  constructor
  · rintro ⟨-, ⟨-, hy⟩ | ⟨-, i, hi, hx⟩⟩
    · exact hy
    · obtain ⟨j, hj, hji⟩ := nbr_symm h y.isLt hi
      exact ⟨j, hj, by rw [← hji, ← hx]⟩
  · rintro ⟨i, hi, hy⟩
    have hxy : x ≠ y := by
      rw [Ne, Fin.ext_iff, hy]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact hne.1.symm
      · exact hne.2.1.symm
      · exact hne.2.2.1.symm
    refine ⟨hxy, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hlt
    · exact Or.inl ⟨hlt, i, hi, hy⟩
    · obtain ⟨j, hj, hji⟩ := nbr_symm h x.isLt hi
      exact Or.inr ⟨hlt, j, hj, by rw [hy, hji]⟩

private theorem cubic_inst : CubicWellFormed q.inst := by
  refine ⟨wellFormed_inst, fun v => ?_⟩
  classical
  have hne := nbr_ne h v.isLt
  have e : Fintype.card ((Graph q.inst).neighborSet v) = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_eq_three]
    refine ⟨⟨q.nbr v 0, nbr_lt h v.isLt 0⟩, ⟨q.nbr v 1, nbr_lt h v.isLt 1⟩,
      ⟨q.nbr v 2, nbr_lt h v.isLt 2⟩, ?_, ?_, ?_, ?_⟩
    · simpa [Fin.ext_iff] using hne.2.2.2.1
    · simpa [Fin.ext_iff] using hne.2.2.2.2.1
    · simpa [Fin.ext_iff] using hne.2.2.2.2.2
    · ext y
      simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.ext_iff]
      exact (adj_inst h).trans exists_lt_three
  rw [← e]
  convert (SimpleGraph.card_neighborSet_eq_degree (G := Graph q.inst) (v := v)).symm

end Prm

/-! #### A small decomposition gives a clique -/

namespace Prm

variable {q : Prm}

-- The vertex of the twin `a` or of the witness `RA + w` owning a vertex of the cubic graph.
private def owner (v : ℕ) : ℕ :=
  if (q.dec v).1 ≤ 1 then (q.dec v).2.1
  else if (q.dec v).1 = 2 then q.RA + (q.dec v).2.1 else q.RA + (q.dec v).2.1 / 2

-- Row `a` of the first wall followed by the cycle of the twin `a`.
private def chainA (a m : ℕ) : ℕ := if m < q.P then q.wallV a m else q.twinV a (m - q.P)
-- Row `RA + w` of the second wall, the root of `w` and its first spine; then its second spine.
private def chainB (w m : ℕ) : ℕ :=
  if m < q.P then q.wallV (q.RA + w) m else if m = q.P then q.rootV w
  else q.spineV (2 * w) (m - q.P - 1)
private def chainC (w m : ℕ) : ℕ := if m = 0 then q.rootV w else q.spineV (2 * w + 1) (m - 1)
-- Column pair `j` of the wall rows from `b` on, visited row by row.
private def snake (b j m : ℕ) : ℕ :=
  q.wallV (b + m / 2) (2 * j + if m / 2 % 2 = 0 then 1 - m % 2 else m % 2)

variable (h : q.Ok)
include h

private theorem adj_of {a b : ℕ} (ha : a < q.nH) (hb : b < q.nH) {i : ℕ} (hi : i < 3)
    (hab : b = q.nbr a i) : (Graph q.inst).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
  (adj_inst h).mpr ⟨i, hi, hab⟩

private theorem chainA_props {a : ℕ} (ha : a < q.RA) :
    (∀ m ≤ q.P + q.D, q.chainA a m < q.nH ∧ q.owner (q.chainA a m) = a) ∧
    ∀ m < q.P + q.D, ∃ i < 3, q.chainA a (m + 1) = q.nbr (q.chainA a m) i := by
  have hf := h.facts
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · unfold chainA
    split_ifs with h1
    · refine ⟨wallV_lt (by omega) h1, ?_⟩
      simp [owner, dec_wall (show a < q.RA + q.RB by omega) h1]
    · refine ⟨twinV_lt ha (by omega), ?_⟩
      simp [owner, dec_twin ha (show m - q.P ≤ q.D by omega)]
  · refine ⟨1, by omega, ?_⟩
    unfold chainA
    by_cases h1 : m + 1 < q.P
    · rw [ite_eq_left h1, ite_eq_left (by omega), nbr_wall (by omega) (by omega), wallNbr_1,
        ite_eq_right (by omega)]
    by_cases h2 : m + 1 = q.P
    · rw [ite_eq_right h1, ite_eq_left (by omega), nbr_wall (by omega) (by omega), wallNbr_1,
        ite_eq_left h2]
      rcases hub_spec (q := q) (g := a) with ⟨-, h3⟩ | ⟨h3, -⟩
      · rw [h3]
        congr 1
        omega
      · omega
    · rw [ite_eq_right h1, ite_eq_right (by omega), nbr_twin ha (by omega), twinNbr_1,
        ite_eq_right (by omega)]
      congr 1
      omega

private theorem chainB_props {w : ℕ} (hw : w < q.RB) :
    (∀ m ≤ q.P + 1 + q.t, q.chainB w m < q.nH ∧ q.owner (q.chainB w m) = q.RA + w) ∧
    ∀ m < q.P + 1 + q.t, ∃ i < 3, q.chainB w (m + 1) = q.nbr (q.chainB w m) i := by
  have hf := h.facts
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · unfold chainB
    split_ifs with h1 h2
    · refine ⟨wallV_lt (by omega) h1, ?_⟩
      simp [owner, dec_wall (show q.RA + w < q.RA + q.RB by omega) h1]
    · exact ⟨rootV_lt hw, by simp [owner, dec_root hw]⟩
    · refine ⟨spineV_lt (by omega) (by omega), ?_⟩
      simp only [owner, dec_spine (show m - q.P - 1 ≤ q.t by omega)]
      split_ifs <;> omega
  · unfold chainB
    by_cases h1 : m + 1 < q.P
    · refine ⟨1, by omega, ?_⟩
      rw [ite_eq_left h1, ite_eq_left (by omega), nbr_wall (by omega) (by omega), wallNbr_1,
        ite_eq_right (by omega)]
    by_cases h2 : m + 1 = q.P
    · refine ⟨1, by omega, ?_⟩
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega), nbr_wall (by omega) (by omega),
        wallNbr_1, ite_eq_left h2]
      rcases hub_spec (q := q) (g := q.RA + w) with ⟨h3, -⟩ | ⟨-, h3⟩
      · omega
      · rw [h3]
        congr 1
        omega
    by_cases h3 : m = q.P
    · subst h3
      refine ⟨1, by omega, ?_⟩
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), ite_eq_left rfl, nbr_root hw,
        rootNbr_1]
      congr 1
      omega
    · refine ⟨1, by omega, ?_⟩
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), ite_eq_right h3,
        nbr_spine (by omega), spineNbr_1, ite_eq_right (by omega)]
      congr 1
      omega

private theorem chainC_props {w : ℕ} (hw : w < q.RB) :
    (∀ m ≤ q.t + 1, q.chainC w m < q.nH ∧ q.owner (q.chainC w m) = q.RA + w) ∧
    ∀ m < q.t + 1, ∃ i < 3, q.chainC w (m + 1) = q.nbr (q.chainC w m) i := by
  have hf := h.facts
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · unfold chainC
    split_ifs with h1
    · exact ⟨rootV_lt hw, by simp [owner, dec_root hw]⟩
    · refine ⟨spineV_lt (by omega) (by omega), ?_⟩
      simp only [owner, dec_spine (show m - 1 ≤ q.t by omega)]
      split_ifs <;> omega
  · unfold chainC
    by_cases h1 : m = 0
    · subst h1
      refine ⟨2, by omega, ?_⟩
      rw [ite_eq_right (by omega), ite_eq_left rfl, nbr_root hw, rootNbr_2]
    · refine ⟨1, by omega, ?_⟩
      rw [ite_eq_right (by omega), ite_eq_right h1, nbr_spine (by omega), spineNbr_1,
        ite_eq_right (by omega)]
      congr 1
      omega

private theorem snake_props {b R j : ℕ} (hbR : b = 0 ∧ R = q.RA ∨ b = q.RA ∧ R = q.RB)
    (hj : j < q.K + 2) :
    (∀ m ≤ 2 * R - 1, q.snake b j m < q.nH ∧ (q.dec (q.snake b j m)).1 = 0 ∧
      (q.dec (q.snake b j m)).2.2 / 2 = j) ∧
    ∀ m < 2 * R - 1, ∃ i < 3, q.snake b j (m + 1) = q.nbr (q.snake b j m) i := by
  have hf := h.facts
  have hP : q.P = 2 * (q.K + 2) := rfl
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · have hp : 2 * j + (if m / 2 % 2 = 0 then 1 - m % 2 else m % 2) < q.P := by
      split_ifs <;> omega
    have hg : b + m / 2 < q.RA + q.RB := by omega
    refine ⟨wallV_lt hg hp, ?_, ?_⟩
    · rw [snake, dec_wall hg hp]
    · rw [snake, dec_wall hg hp]
      dsimp only
      split_ifs <;> omega
  · unfold snake
    have hg : b + m / 2 < q.RA + q.RB := by omega
    rcases Nat.even_or_odd m with ⟨c, hc⟩ | ⟨c, hc⟩
    · have e1 : (m + 1) / 2 = m / 2 := by omega
      have e2 : m % 2 = 0 := by omega
      have e3 : (m + 1) % 2 = 1 := by omega
      rw [e1, e2, e3]
      by_cases hpar : m / 2 % 2 = 0
      · refine ⟨0, by omega, ?_⟩
        rw [ite_eq_left hpar, ite_eq_left hpar, nbr_wall hg (by omega), wallNbr_0,
          ite_eq_right (by omega)]
        congr 1
      · refine ⟨1, by omega, ?_⟩
        rw [ite_eq_right hpar, ite_eq_right hpar, nbr_wall hg (by omega), wallNbr_1,
          ite_eq_right (by omega)]
    · have e1 : (m + 1) / 2 = m / 2 + 1 := by omega
      have e2 : m % 2 = 1 := by omega
      have e3 : (m + 1) % 2 = 0 := by omega
      have hup : q.up (b + m / 2) = b + m / 2 + 1 := by
        rcases up_cases (q := q) (g := b + m / 2) with ⟨h1, -⟩ | ⟨h1, -, -⟩ | ⟨-, -, h1⟩
        · omega
        · omega
        · exact h1
      refine ⟨2, by omega, ?_⟩
      rw [e1, e2, e3, nbr_wall hg (by split_ifs <;> omega), wallNbr_2]
      by_cases hpar : m / 2 % 2 = 0
      · have e4 : ¬(m / 2 + 1) % 2 = 0 := by omega
        rw [ite_eq_left hpar, ite_eq_right e4]
        by_cases hj0 : j = 0
        · subst hj0
          rw [ite_eq_left (by omega), hup]
          congr 1
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), hup]
          congr 1
      · have e4 : (m / 2 + 1) % 2 = 0 := by omega
        rw [ite_eq_right hpar, ite_eq_left e4, ite_eq_right (by omega), ite_eq_left (by omega),
          hup]
        congr 1

end Prm

namespace Prm

variable (q : Prm)

private def slotS (s : Fin q.N × Fin q.N × Fin q.M) : ℕ := q.slot s.1 s.2.1 s.2.2

-- The witness `s` touches block `u`: it is active and `u` is one of its two blocks.
private def touch (s : Fin q.N × Fin q.N × Fin q.M) (u : Fin q.N) : Prop :=
  q.active (q.slotS s) = true ∧ (s.1 = u ∨ s.2.1 = u)

-- Branch sets of the twins and of the witnesses, and the columns of the two walls.
private def br : (Fin q.N × Fin q.t) ⊕ (Fin q.N × Fin q.N × Fin q.M) → Set (Fin q.inst.1)
  | .inl a => {x | ∃ m ≤ q.P + q.D, q.chainA (a.1 * q.t + a.2) m = x.val}
  | .inr s => {x | ∃ m ≤ q.P + 1 + q.t, q.chainB (q.slotS s) m = x.val} ∪
      {x | ∃ m ≤ q.t + 1, q.chainC (q.slotS s) m = x.val}

private def col : Bool → ℕ → Set (Fin q.inst.1)
  | false, j => {x | ∃ m ≤ 2 * q.RA - 1, q.snake 0 j m = x.val}
  | true, j => {x | ∃ m ≤ 2 * q.RB - 1, q.snake q.RA j m = x.val}

private def ownG : (Fin q.N × Fin q.t) ⊕ (Fin q.N × Fin q.N × Fin q.M) → ℕ
  | .inl a => a.1 * q.t + a.2
  | .inr s => q.RA + q.slotS s

variable {q}

private theorem slotS_lt (s : Fin q.N × Fin q.N × Fin q.M) : q.slotS s < q.RB :=
  slot_lt s.1.isLt s.2.1.isLt s.2.2.isLt

private theorem slotS_coords (s : Fin q.N × Fin q.N × Fin q.M) :
    q.sx (q.slotS s) = s.1 ∧ q.sy (q.slotS s) = s.2.1 ∧ q.sc (q.slotS s) = s.2.2 :=
  slot_coords s.2.1.isLt s.2.2.isLt

private theorem slotS_inj : Function.Injective q.slotS := by
  intro s s' e
  have h1 := slotS_coords s
  have h2 := slotS_coords s'
  rw [e] at h1
  ext <;> omega

private theorem ownG_inj : Function.Injective q.ownG := by
  rintro (⟨u, r⟩ | s) (⟨u', r'⟩ | s') e <;> simp only [ownG] at e
  · obtain ⟨-, h1, h2⟩ := twin_mk u.isLt r.isLt
    obtain ⟨-, h3, h4⟩ := twin_mk u'.isLt r'.isLt
    rw [e] at h1 h2
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
    omega
  · have := (twin_mk u.isLt r.isLt).1
    omega
  · have := (twin_mk u'.isLt r'.isLt).1
    omega
  · rw [slotS_inj (by omega : q.slotS s = q.slotS s')]

variable (h : q.Ok)
include h

private theorem owner_br {v : (Fin q.N × Fin q.t) ⊕ (Fin q.N × Fin q.N × Fin q.M)}
    {x : Fin q.inst.1} (hx : x ∈ q.br v) : q.owner x.val = q.ownG v := by
  rcases v with ⟨u, r⟩ | s
  · obtain ⟨m, hm, hxm⟩ := hx
    rw [← hxm]
    exact ((chainA_props h (twin_mk u.isLt r.isLt).1).1 m hm).2
  · rcases hx with ⟨m, hm, hxm⟩ | ⟨m, hm, hxm⟩
    all_goals rw [← hxm]
    · exact ((chainB_props h (slotS_lt s)).1 m hm).2
    · exact ((chainC_props h (slotS_lt s)).1 m hm).2

private theorem cross_edge {u : Fin q.N} {r : Fin q.t} {s : Fin q.N × Fin q.N × Fin q.M}
    (hs : q.touch s u) :
    ∃ x ∈ q.br (.inl (u, r)), ∃ y ∈ q.br (.inr s), (Graph q.inst).Adj x y := by
  have hf := h.facts
  obtain ⟨hact, hend⟩ := hs
  have hw := slotS_lt s
  obtain ⟨hx, hy, -⟩ := slotS_coords s
  obtain ⟨e, he2, hbe⟩ : ∃ e, e < 2 ∧ q.blockOf (q.slotS s) e = u := by
    rcases hend with h1 | h1
    · exact ⟨0, by omega, by simp [blockOf, hx, h1]⟩
    · exact ⟨1, by omega, by simp [blockOf, hy, h1]⟩
  obtain ⟨-, hk1, hkD, hend', hslot⟩ := posOf_props h hw he2
  obtain ⟨ha, hau, har⟩ := twin_mk u.isLt r.isLt
  refine ⟨⟨q.twinV (u * q.t + r) (q.posOf (q.slotS s) e), twinV_lt ha hkD⟩,
    ⟨q.P + q.posOf (q.slotS s) e, by omega, ?_⟩,
    ⟨q.spineV (2 * q.slotS s + e) (r + 1), spineV_lt (by omega) (by omega)⟩, ?_, ?_⟩
  · simp only [chainA]
    rw [ite_eq_right (by omega)]
    congr 1
    omega
  · rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · refine Or.inl ⟨q.P + 1 + (r + 1), by omega, ?_⟩
      simp only [chainB]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1
      omega
    · refine Or.inr ⟨r + 2, by omega, ?_⟩
      simp only [chainC]
      rw [ite_eq_right (by omega)]
      exact congrArg _ (by omega)
  · refine adj_of h _ _ (i := 2) (by omega) ?_
    rw [nbr_twin ha hkD, twinNbr_2, ite_eq_right (by omega)]
    rcases crossT_spec (q := q) (a := u * q.t + r) (k := q.posOf (q.slotS s) e) with
      ⟨-, h2⟩ | ⟨h3, -⟩
    · rw [h2, hau, har, ← hbe, hslot, hend']
    · rw [hau, ← hbe, hslot] at h3
      rw [h3] at hact
      exact absurd hact (by simp)

private theorem twoClique_tw (hfe : TreewidthFeasible q.inst) :
    (twoClique (N := q.N) (t := q.t) q.touch).HasTreewidthAtMost q.K := by
  have hf := h.facts
  have hP : q.P = 2 * (q.K + 2) := rfl
  refine hasTreewidthAtMost_of_lift Sum.isRight q.br q.col ?_ ?_ ?_ ?_ ?_ ?_
    (hasTreewidthAtMost_of_treewidthAtMost hfe)
  · rintro (⟨u, r⟩ | s)
    · obtain ⟨hA1, hA2⟩ := chainA_props h (twin_mk u.isLt r.isLt).1
      exact connected_chain _ _ (fun m hm => (hA1 m hm).1) fun m hm h1 h2 => by
        obtain ⟨i, hi, he⟩ := hA2 m hm
        exact adj_of h h1 h2 hi he
    · obtain ⟨hB1, hB2⟩ := chainB_props h (slotS_lt s)
      obtain ⟨hC1, hC2⟩ := chainC_props h (slotS_lt s)
      refine SimpleGraph.induce_union_connected
        (connected_chain _ _ (fun m hm => (hB1 m hm).1) fun m hm h1 h2 => ?_).preconnected
        (connected_chain _ _ (fun m hm => (hC1 m hm).1) fun m hm h1 h2 => ?_).preconnected
        ⟨⟨q.rootV (q.slotS s), rootV_lt (slotS_lt s)⟩, ⟨q.P, by omega, by simp [chainB]⟩,
          ⟨0, by omega, by simp [chainC]⟩⟩
      · obtain ⟨i, hi, he⟩ := hB2 m hm
        exact adj_of h h1 h2 hi he
      · obtain ⟨i, hi, he⟩ := hC2 m hm
        exact adj_of h h1 h2 hi he
  · intro u v huv
    rw [Set.disjoint_left]
    intro x hxu hxv
    exact huv (ownG_inj (by rw [← owner_br h hxu, ← owner_br h hxv]))
  · rintro (_ | _) j hj
    · obtain ⟨h1, h2⟩ := snake_props h (Or.inl ⟨rfl, rfl⟩) hj
      exact connected_chain _ _ (fun m hm => (h1 m hm).1) fun m hm a b => by
        obtain ⟨i, hi, he⟩ := h2 m hm
        exact adj_of h a b hi he
    · obtain ⟨h1, h2⟩ := snake_props h (Or.inr ⟨rfl, rfl⟩) hj
      exact connected_chain _ _ (fun m hm => (h1 m hm).1) fun m hm a b => by
        obtain ⟨i, hi, he⟩ := h2 m hm
        exact adj_of h a b hi he
  · rintro (_ | _) i j hi hj hij <;> rw [Set.disjoint_left] <;>
      rintro x ⟨m, hm, he⟩ ⟨m', hm', he'⟩
    · have h1 := ((snake_props h (Or.inl ⟨rfl, rfl⟩) hi).1 m hm).2.2
      have h2 := ((snake_props h (Or.inl ⟨rfl, rfl⟩) hj).1 m' hm').2.2
      rw [he] at h1
      rw [he'] at h2
      omega
    · have h1 := ((snake_props h (Or.inr ⟨rfl, rfl⟩) hi).1 m hm).2.2
      have h2 := ((snake_props h (Or.inr ⟨rfl, rfl⟩) hj).1 m' hm').2.2
      rw [he] at h1
      rw [he'] at h2
      omega
  · rintro (⟨u, r⟩ | s) j hj
    · obtain ⟨ha, -, -⟩ := twin_mk u.isLt r.isLt
      refine ⟨⟨q.wallV (u * q.t + r) (2 * j), wallV_lt (by omega) (by omega)⟩,
        ⟨2 * (u * q.t + r) + (if (u * q.t + r) % 2 = 0 then 1 else 0), by split_ifs <;> omega,
          ?_⟩, ⟨2 * j, by omega, ?_⟩⟩
      · simp only [snake]
        congr 1 <;> split_ifs <;> omega
      · simp only [chainA]
        rw [ite_eq_left (by omega)]
    · have hw := slotS_lt s
      refine ⟨⟨q.wallV (q.RA + q.slotS s) (2 * j), wallV_lt (by omega) (by omega)⟩,
        ⟨2 * q.slotS s + (if q.slotS s % 2 = 0 then 1 else 0), by split_ifs <;> omega, ?_⟩,
        Or.inl ⟨2 * j, by omega, ?_⟩⟩
      · simp only [snake]
        congr 1 <;> split_ifs <;> omega
      · simp only [chainB]
        rw [ite_eq_left (by omega)]
  · rintro (⟨u, r⟩ | s) (⟨u', r'⟩ | s') huv
    · exact Or.inl rfl
    · exact Or.inr (cross_edge h huv)
    · obtain ⟨x, hx, y, hy, hxy⟩ := cross_edge h (r := r') huv
      exact Or.inr ⟨y, hy, x, hx, hxy.symm⟩
    · exact Or.inl rfl

end Prm

namespace Prm

variable {q : Prm} (h : q.Ok)
include h

private theorem W_eq : q.W = (Finset.univ.filter fun s : Fin q.N × Fin q.N × Fin q.M =>
    q.active (q.slotS s) = true).card := by
  classical
  have h1 : q.W = ((Finset.range q.RB).filter fun w => q.active w = true).card := by
    unfold W
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
      List.toFinset_range]
  rw [h1, ← Finset.card_image_of_injective _ slotS_inj]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hw, hact⟩
    obtain ⟨hx, hy, hc⟩ := coords_lt h hw
    have he : q.slotS (⟨q.sx w, hx⟩, ⟨q.sy w, hy⟩, ⟨q.sc w, hc⟩) = w := slot_eta h
    exact ⟨_, by rw [he]; exact hact, he⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨slotS_lt s, hs⟩

private theorem inside_card (U : Finset (Fin q.N)) :
    (Finset.univ.filter fun s : Fin q.N × Fin q.N × Fin q.M =>
        q.active (q.slotS s) = true ∧ s.1 ∈ U ∧ s.2.1 ∈ U).card +
      ((U ×ˢ U).filter fun p : Fin q.N × Fin q.N => p.1 ≠ p.2 ∧ q.edgeB p.1 p.2 = false).card ≤
      U.card * U.card * q.M := by
  classical
  have hM : 0 < q.M := by have := h.facts.1; omega
  let In := U ×ˢ U ×ˢ (Finset.univ : Finset (Fin q.M))
  have hIn : In.card = U.card * U.card * q.M := by
    simp [In, Finset.card_product, mul_assoc]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := In) (fun s => q.active (q.slotS s) = true)
  have hA : (Finset.univ.filter fun s : Fin q.N × Fin q.N × Fin q.M =>
      q.active (q.slotS s) = true ∧ s.1 ∈ U ∧ s.2.1 ∈ U) =
      In.filter fun s => q.active (q.slotS s) = true := by
    ext s
    simp only [In, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
    tauto
  have hB : ((U ×ˢ U).filter fun p : Fin q.N × Fin q.N => p.1 ≠ p.2 ∧
      q.edgeB p.1 p.2 = false).card ≤ (In.filter fun s => ¬q.active (q.slotS s) = true).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2, ⟨q.M - 1, by omega⟩)) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hx, hy⟩, hxy, he⟩ := hp
      have hc := slot_coords (q := q) (x := p.1) p.2.isLt (show q.M - 1 < q.M by omega)
      rw [Finset.mem_coe, Finset.mem_filter]
      simp only [In, Finset.mem_product, Finset.mem_univ, and_true, hx, hy, true_and]
      simp only [slotS, active, hc.1, hc.2.1, hc.2.2, Fin.val_inj, hxy, decide_false,
        Bool.false_or, he]
      simp only [Nat.sub_add_cancel hM, lt_irrefl, decide_false]
      decide
    · intro p hp p' hp' e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext e.1 e.2.1
  rw [hA]
  omega

private theorem clique_of_feasible (hfe : TreewidthFeasible q.inst) :
    ∃ U : Finset (Fin q.N), U.card = q.κ ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → q.edgeB x y = true := by
  classical
  have hf := h.facts
  have hκ := h.2.1
  obtain ⟨U, hU, hb⟩ := exists_heavy_bag q.touch (show q.κ < q.N by have := h.2.2; omega)
    (twoClique_tw h hfe)
  refine ⟨U, hU, ?_⟩
  set act := Finset.univ.filter fun s : Fin q.N × Fin q.N × Fin q.M =>
    q.active (q.slotS s) = true with hact_def
  have hT : (Finset.univ.filter fun s => ∃ u ∉ U, q.touch s u) =
      act.filter fun s => ¬(s.1 ∈ U ∧ s.2.1 ∈ U) := by
    ext s
    rw [Finset.mem_filter, Finset.mem_filter, hact_def, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, hact, hs | hs⟩
      · exact ⟨hact, fun hh => hu (hs ▸ hh.1)⟩
      · exact ⟨hact, fun hh => hu (hs ▸ hh.2)⟩
    · rintro ⟨hact, hs⟩
      by_cases h1 : s.1 ∈ U
      · exact ⟨s.2.1, fun h2 => hs ⟨h1, h2⟩, hact, Or.inr rfl⟩
      · exact ⟨s.1, h1, hact, Or.inl rfl⟩
  have hI : (Finset.univ.filter fun s : Fin q.N × Fin q.N × Fin q.M =>
      q.active (q.slotS s) = true ∧ s.1 ∈ U ∧ s.2.1 ∈ U) =
      act.filter fun s => s.1 ∈ U ∧ s.2.1 ∈ U := by
    ext s
    rw [Finset.mem_filter, Finset.mem_filter, hact_def, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  have hsplit := Finset.card_filter_add_card_filter_not (s := act)
    (fun s => s.1 ∈ U ∧ s.2.1 ∈ U)
  have hW : q.W = act.card := W_eq h
  have hin := inside_card h U
  rw [hI] at hin
  rw [hT] at hb
  have ht1 : 1 ≤ q.t := by omega
  have hK : q.K + 1 = q.t + q.W + q.M * q.κ * (q.κ - 1) := by unfold K; omega
  have ht : q.t * q.κ = q.M * q.κ * q.κ + q.M * q.κ * (q.κ - 1) := by
    unfold t
    rw [show 2 * q.κ - 1 = q.κ + (q.κ - 1) by omega]
    ring
  have ht' : q.t * (q.κ + 1) = q.t * q.κ + q.t := by ring
  have hUU : U.card * U.card * q.M = q.M * q.κ * q.κ := by rw [hU]; ring
  have hne : ((U ×ˢ U).filter fun p : Fin q.N × Fin q.N => p.1 ≠ p.2 ∧
      q.edgeB p.1 p.2 = false).card = 0 := by omega
  intro x hx y hy hxy
  by_contra hfalse
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hne
  exact hne (show (x, y) ∈ U ×ˢ U from Finset.mem_product.mpr ⟨hx, hy⟩)
    ⟨hxy, by simpa using hfalse⟩

end Prm

/-! #### A clique gives a small decomposition -/

namespace Prm

variable (q : Prm) (pos : ℕ → ℕ)

-- The hubs of the twins and the roots of the witnesses form the core of the decomposition.
private abbrev torso (v : ℕ) : Prop := ((q.dec v).1 = 1 ∧ (q.dec v).2.2 = 0) ∨ (q.dec v).1 = 2

-- The piece of a vertex (the first wall with the hubs, the second wall with the roots, a block,
-- an inactive witness) and its rank in that piece.
private def pc (v : ℕ) : ℕ :=
  if (q.dec v).1 = 0 then (if (q.dec v).2.1 < q.RA then 0 else 1)
  else if (q.dec v).1 = 1 then (if (q.dec v).2.2 = 0 then 0 else 2 + (q.dec v).2.1 / q.t)
  else if (q.dec v).1 = 2 then 1
  else if q.active ((q.dec v).2.1 / 2) then 2 + q.blockOf ((q.dec v).2.1 / 2) ((q.dec v).2.1 % 2)
  else 2 + q.N + (q.dec v).2.1 / 2

private def rk (v : ℕ) : ℕ :=
  if (q.dec v).1 = 0 then
    (if (q.dec v).2.1 < q.RA then (q.P - (q.dec v).2.2) * q.RA + (q.dec v).2.1
     else (q.P - (q.dec v).2.2) * q.RB + ((q.dec v).2.1 - q.RA))
  else if (q.dec v).1 = 1 then
    (if (q.dec v).2.2 = 0 then (q.dec v).2.1
     else (q.dec v).2.2 * (2 * q.t + 1) + (q.dec v).2.1 % q.t)
  else if (q.dec v).1 = 2 then (q.dec v).2.1
  else if q.active ((q.dec v).2.1 / 2) then
    q.posOf ((q.dec v).2.1 / 2) ((q.dec v).2.1 % 2) * (2 * q.t + 1) + q.t + (q.dec v).2.2
  else (q.dec v).2.1 % 2 * (q.t + 1) + (q.dec v).2.2

private def wd (c : ℕ) : ℕ :=
  if c = 0 then q.RA else if c = 1 then q.RB else if c < 2 + q.N then 2 * q.t + 1 else 2 * q.t + 2

-- The core vertices kept in every bag of a block or of an inactive witness.
private def iface (c x : ℕ) : Prop :=
  (2 ≤ c ∧ c < 2 + q.N ∧ ((q.dec x).1 = 1 ∧ (q.dec x).2.2 = 0 ∧ (q.dec x).2.1 / q.t + 2 = c ∨
     (q.dec x).1 = 2 ∧ q.active (q.dec x).2.1 = true ∧
       (q.sx (q.dec x).2.1 + 2 = c ∨ q.sy (q.dec x).2.1 + 2 = c))) ∨
  (2 + q.N ≤ c ∧ (q.dec x).1 = 2 ∧ (q.dec x).2.1 + 2 + q.N = c)

private def key (v : ℕ) : ℕ := pos ((q.dec v).2.1 / q.t) * q.t + (q.dec v).2.1 % q.t

private def far (w : ℕ) : ℕ := max (pos (q.sx w)) (pos (q.sy w))

private def bagP (v x : ℕ) : Prop :=
  if q.torso v then
    (if (q.dec v).1 = 2 then (q.dec x).1 = 2 ∧ (q.dec x).2.1 < (q.dec v).2.1
     else ((q.dec x).1 = 1 ∧ (q.dec x).2.2 = 0 ∧ q.key pos x < q.key pos v) ∨
       ((q.dec x).1 = 2 ∧ q.active (q.dec x).2.1 = true ∧
         pos ((q.dec v).2.1 / q.t) ≤ q.far pos (q.dec x).2.1))
  else (q.pc x = q.pc v ∧ q.rk x < q.rk v ∧ q.rk v ≤ q.rk x + q.wd (q.pc v)) ∨
    q.iface (q.pc v) x

private def dv (v : ℕ) : ℕ :=
  if q.torso v then (if (q.dec v).1 = 2 then (q.dec v).2.1 else q.RB + q.key pos v)
  else q.RB + q.N * q.t + 1 + q.rk v

-- Back from a piece and a rank to the vertex.
private def unrk (c ρ : ℕ) : ℕ :=
  if c = 0 then (if ρ < q.RA then q.twinV ρ 0 else q.wallV (ρ % q.RA) (q.P - ρ / q.RA))
  else if c = 1 then
    (if ρ < q.RB then q.rootV ρ else q.wallV (q.RA + ρ % q.RB) (q.P - ρ / q.RB))
  else if c < 2 + q.N then
    (if ρ % (2 * q.t + 1) < q.t then
      q.twinV ((c - 2) * q.t + ρ % (2 * q.t + 1)) (ρ / (2 * q.t + 1))
     else q.spineV (2 * q.slotAt (c - 2) (ρ / (2 * q.t + 1)) + q.endAt (ρ / (2 * q.t + 1)))
       (ρ % (2 * q.t + 1) - q.t))
  else q.spineV (2 * (c - 2 - q.N) + ρ / (q.t + 1)) (ρ % (q.t + 1))

variable {q pos}

section At

variable {g p a k w j r : ℕ}

private theorem at_wall (hg : g < q.RA + q.RB) (hp : p < q.P) :
    ¬q.torso (q.wallV g p) ∧ q.pc (q.wallV g p) = (if g < q.RA then 0 else 1) ∧
      q.rk (q.wallV g p) = (if g < q.RA then (q.P - p) * q.RA + g
        else (q.P - p) * q.RB + (g - q.RA)) := by
  simp only [torso, pc, rk, dec_wall hg hp]
  simp

private theorem at_hub (ha : a < q.RA) :
    q.torso (q.twinV a 0) ∧ q.pc (q.twinV a 0) = 0 ∧ q.rk (q.twinV a 0) = a ∧
      q.key pos (q.twinV a 0) = pos (a / q.t) * q.t + a % q.t := by
  have h0 : (0 : ℕ) ≤ q.D := Nat.zero_le _
  simp only [torso, pc, rk, key, dec_twin ha h0]
  simp

private theorem at_twin (ha : a < q.RA) (hk1 : 1 ≤ k) (hk : k ≤ q.D) :
    ¬q.torso (q.twinV a k) ∧ q.pc (q.twinV a k) = 2 + a / q.t ∧
      q.rk (q.twinV a k) = k * (2 * q.t + 1) + a % q.t := by
  have hk0 : k ≠ 0 := by omega
  simp only [torso, pc, rk, dec_twin ha hk]
  simp [hk0]

private theorem at_root (hw : w < q.RB) :
    q.torso (q.rootV w) ∧ q.pc (q.rootV w) = 1 ∧ q.rk (q.rootV w) = w := by
  simp only [torso, pc, rk, dec_root hw]
  simp

private theorem at_spine (hr : r ≤ q.t) :
    ¬q.torso (q.spineV j r) ∧
      q.pc (q.spineV j r) = (if q.active (j / 2) then 2 + q.blockOf (j / 2) (j % 2)
        else 2 + q.N + j / 2) ∧
      q.rk (q.spineV j r) = (if q.active (j / 2) then
        q.posOf (j / 2) (j % 2) * (2 * q.t + 1) + q.t + r else j % 2 * (q.t + 1) + r) := by
  simp only [torso, pc, rk, dec_spine hr]
  simp

end At

end Prm

namespace Prm

private theorem ne_of_two_le {x : ℕ} (hx : 2 ≤ x) : x ≠ 0 ∧ x ≠ 1 := by omega

variable {q : Prm} {pos : ℕ → ℕ} (h : q.Ok)
include h

private theorem unrk_spec {x : ℕ} (hx : x < q.nH) : q.unrk (q.pc x) (q.rk x) = x := by
  have hf := h.facts
  rcases cases_vertex hx with ⟨g, p, hg, hp, rfl⟩ | ⟨a, k, ha, hk, rfl⟩ | ⟨w, hw, rfl⟩ |
    ⟨j, r, hj, hr, rfl⟩
  · obtain ⟨-, hpc, hrk⟩ := at_wall hg hp
    rw [hpc, hrk]
    have hP1 : 1 ≤ q.P - p := by omega
    by_cases hgA : g < q.RA
    · have h1 : q.RA ≤ (q.P - p) * q.RA := Nat.le_mul_of_pos_left _ hP1
      obtain ⟨e1, e2⟩ := div_mod_mk (a := q.P - p) hgA
      have c3 : ¬(q.P - p) * q.RA + g < q.RA := by omega
      simp only [hgA, ↓reduceIte, unrk, c3, e1, e2]
      congr 1
      omega
    · have hgB : g - q.RA < q.RB := by omega
      have h1 : q.RB ≤ (q.P - p) * q.RB := Nat.le_mul_of_pos_left _ hP1
      obtain ⟨e1, e2⟩ := div_mod_mk (a := q.P - p) hgB
      have c3 : ¬(q.P - p) * q.RB + (g - q.RA) < q.RB := by omega
      simp only [hgA, ↓reduceIte, unrk, one_ne_zero, c3, e1, e2]
      congr 1 <;> omega
  · by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨-, hpc, hrk, -⟩ := at_hub (pos := id) ha
      rw [hpc, hrk]
      simp [unrk, ha]
    · obtain ⟨-, hpc, hrk⟩ := at_twin ha (by omega) hk
      rw [hpc, hrk]
      obtain ⟨hu, hr, he⟩ := twin_coords ha
      obtain ⟨e1, e2⟩ := div_mod_mk (a := k) (show a % q.t < 2 * q.t + 1 by omega)
      obtain ⟨c0, c1⟩ := ne_of_two_le (Nat.le_add_right 2 (a / q.t))
      have c2 : 2 + a / q.t < 2 + q.N := Nat.add_lt_add_left hu 2
      simp only [unrk, c0, c1, c2, ↓reduceIte, e1, e2, hr, Nat.add_sub_cancel_left]
      rw [← he]
  · obtain ⟨-, hpc, hrk⟩ := at_root hw
    rw [hpc, hrk]
    simp [unrk, hw]
  · obtain ⟨-, hpc, hrk⟩ := at_spine (j := j) hr
    rw [hpc, hrk]
    have hw : j / 2 < q.RB := by omega
    have he : j % 2 < 2 := by omega
    obtain ⟨hb, hk1, hkD, hend, hslot⟩ := posOf_props h hw he
    by_cases hact : q.active (j / 2) = true
    · obtain ⟨e1, e2⟩ := div_mod_mk (a := q.posOf (j / 2) (j % 2))
        (show q.t + r < 2 * q.t + 1 by omega)
      obtain ⟨c0, c1⟩ := ne_of_two_le (Nat.le_add_right 2 (q.blockOf (j / 2) (j % 2)))
      have c2 : 2 + q.blockOf (j / 2) (j % 2) < 2 + q.N := Nat.add_lt_add_left hb 2
      have c3 : ¬q.t + r < q.t := by omega
      simp only [hact, ↓reduceIte, unrk, c0, c1, c2, Nat.add_assoc, e1, e2, c3,
        Nat.add_sub_cancel_left, hslot, hend]
      congr 1
      omega
    · have hact' : q.active (j / 2) = false := by simpa using hact
      obtain ⟨e1, e2⟩ := div_mod_mk (a := j % 2) (show r < q.t + 1 by omega)
      obtain ⟨c0, c1⟩ := ne_of_two_le (show 2 ≤ 2 + q.N + j / 2 by omega)
      have c2 : ¬2 + q.N + j / 2 < 2 + q.N := by omega
      simp only [hact', Bool.false_eq_true, ↓reduceIte, unrk, c0, c1, c2, e1, e2]
      congr 1
      omega

private theorem eq_of_pc_rk {x y : ℕ} (hx : x < q.nH) (hy : y < q.nH) (hpc : q.pc x = q.pc y)
    (hrk : q.rk x = q.rk y) : x = y := by
  rw [← unrk_spec h hx, ← unrk_spec h hy, hpc, hrk]

-- The vertices of the core are the hubs and the roots, the only members of pieces `0` and `1`
-- of rank below `RA` and `RB`.
private theorem classify {x : ℕ} (hx : x < q.nH) :
    (q.torso x → (q.pc x = 0 ∧ q.rk x < q.RA ∧ x = q.twinV (q.rk x) 0) ∨
      (q.pc x = 1 ∧ q.rk x < q.RB ∧ x = q.rootV (q.rk x))) ∧
    (¬q.torso x → (q.pc x = 0 → q.RA ≤ q.rk x) ∧ (q.pc x = 1 → q.RB ≤ q.rk x)) := by
  have hf := h.facts
  rcases cases_vertex hx with ⟨g, p, hg, hp, rfl⟩ | ⟨a, k, ha, hk, rfl⟩ | ⟨w, hw, rfl⟩ |
    ⟨j, r, hj, hr, rfl⟩
  · obtain ⟨ht, hpc, hrk⟩ := at_wall hg hp
    have hP1 : 1 ≤ q.P - p := by omega
    have hA : q.RA ≤ (q.P - p) * q.RA := Nat.le_mul_of_pos_left _ hP1
    have hB : q.RB ≤ (q.P - p) * q.RB := Nat.le_mul_of_pos_left _ hP1
    refine ⟨fun h' => absurd h' ht, fun _ => ⟨fun h0 => ?_, fun h1 => ?_⟩⟩
    · rw [hpc] at h0
      rw [hrk]
      split_ifs at h0 ⊢
      omega
    · rw [hpc] at h1
      rw [hrk]
      split_ifs at h1 ⊢
      omega
  · by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨ht, hpc, hrk, -⟩ := at_hub (pos := id) ha
      refine ⟨fun _ => Or.inl ⟨hpc, by omega, by rw [hrk]⟩, fun h' => absurd ht h'⟩
    · obtain ⟨ht, hpc, -⟩ := at_twin ha (by omega) hk
      obtain ⟨c0, c1⟩ := ne_of_two_le (Nat.le_add_right 2 (a / q.t))
      exact ⟨fun h' => absurd h' ht, fun _ => ⟨fun h0 => absurd (hpc.symm.trans h0) c0,
        fun h1 => absurd (hpc.symm.trans h1) c1⟩⟩
  · obtain ⟨ht, hpc, hrk⟩ := at_root hw
    exact ⟨fun _ => Or.inr ⟨hpc, by omega, by rw [hrk]⟩, fun h' => absurd ht h'⟩
  · obtain ⟨ht, hpc, -⟩ := at_spine (j := j) hr
    refine ⟨fun h' => absurd h' ht, fun _ => ⟨fun h0 => ?_, fun h1 => ?_⟩⟩ <;>
      rw [hpc] at * <;> split_ifs at * <;> omega

end Prm

namespace Prm

variable {q : Prm} {pos : ℕ → ℕ}

private theorem bag_low {v x : ℕ} (hv : ¬q.torso v) (hpc : q.pc x = q.pc v)
    (hlt : q.rk x < q.rk v) (hle : q.rk v ≤ q.rk x + q.wd (q.pc v)) : q.bagP pos v x := by
  unfold bagP
  rw [ite_eq_right hv]
  exact Or.inl ⟨hpc, hlt, hle⟩

private theorem bag_iface {v x : ℕ} (hv : ¬q.torso v) (hi : q.iface (q.pc v) x) :
    q.bagP pos v x := by
  unfold bagP
  rw [ite_eq_right hv]
  exact Or.inr hi

private theorem bag_pair {v x : ℕ} (hv : ¬q.torso v) (hx : ¬q.torso x) (hpc : q.pc x = q.pc v)
    (hne : q.rk x ≠ q.rk v) (hle : q.rk v ≤ q.rk x + q.wd (q.pc v))
    (hle' : q.rk x ≤ q.rk v + q.wd (q.pc v)) : q.bagP pos v x ∨ q.bagP pos x v := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (bag_low hv hpc hlt hle)
  · exact Or.inr (bag_low hx hpc.symm hgt (by rw [hpc]; exact hle'))

private theorem wd_0 : q.wd 0 = q.RA := rfl
private theorem wd_1 : q.wd 1 = q.RB := rfl
private theorem wd_block {u : ℕ} (hu : u < q.N) : q.wd (2 + u) = 2 * q.t + 1 := by
  unfold wd
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
private theorem wd_inact {w : ℕ} : q.wd (2 + q.N + w) = 2 * q.t + 2 := by
  unfold wd
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

-- Two vertices of the same wall, in one column or neighbouring in a row.
private theorem bag_wall {g p g' p' : ℕ} (hg : g < q.RA + q.RB) (hp : p < q.P)
    (hg' : g' < q.RA + q.RB) (hp' : p' < q.P) (hside : g < q.RA ↔ g' < q.RA)
    (hclose : (p = p' ∧ g ≠ g') ∨ (p' + 1 = p ∧ g = g') ∨ (p + 1 = p' ∧ g = g')) :
    q.bagP pos (q.wallV g p) (q.wallV g' p') ∨ q.bagP pos (q.wallV g' p') (q.wallV g p) := by
  obtain ⟨ht, hpc, hrk⟩ := at_wall hg hp
  obtain ⟨ht', hpc', hrk'⟩ := at_wall hg' hp'
  have hpcs : q.pc (q.wallV g' p') = q.pc (q.wallV g p) := by
    rw [hpc, hpc']
    by_cases hgA : g < q.RA
    · rw [ite_eq_left hgA, ite_eq_left (hside.mp hgA)]
    · rw [ite_eq_right hgA, ite_eq_right (fun h' => hgA (hside.mpr h'))]
  have key (R x y : ℕ) (hx : x < R) (hy : y < R)
      (hc : (p = p' ∧ x ≠ y) ∨ (p' + 1 = p ∧ x = y) ∨ (p + 1 = p' ∧ x = y)) :
      (q.P - p') * R + y ≠ (q.P - p) * R + x ∧
        (q.P - p) * R + x ≤ (q.P - p') * R + y + R ∧
        (q.P - p') * R + y ≤ (q.P - p) * R + x + R := by
    rcases hc with ⟨rfl, hxy⟩ | ⟨hpp, rfl⟩ | ⟨hpp, rfl⟩
    · exact ⟨by omega, by omega, by omega⟩
    · have e : q.P - p' = q.P - p + 1 := by omega
      rw [e, Nat.add_mul, one_mul]
      exact ⟨by omega, by omega, by omega⟩
    · have e : q.P - p = q.P - p' + 1 := by omega
      rw [e, Nat.add_mul, one_mul]
      exact ⟨by omega, by omega, by omega⟩
  by_cases hgA : g < q.RA
  · have hgA' := hside.mp hgA
    obtain ⟨k1, k2, k3⟩ := key q.RA g g' hgA hgA' hclose
    refine bag_pair ht ht' hpcs ?_ ?_ ?_ <;>
      simp only [hrk, hrk', hpc, hgA, hgA', ↓reduceIte, wd_0]
    exacts [k1, k2, k3]
  · have hgA' : ¬g' < q.RA := fun h' => hgA (hside.mpr h')
    have hc : (p = p' ∧ g - q.RA ≠ g' - q.RA) ∨ (p' + 1 = p ∧ g - q.RA = g' - q.RA) ∨
        (p + 1 = p' ∧ g - q.RA = g' - q.RA) := by
      rcases hclose with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr (Or.inl ⟨h1, by rw [h2]⟩)
      · exact Or.inr (Or.inr ⟨h1, by rw [h2]⟩)
    obtain ⟨k1, k2, k3⟩ := key q.RB (g - q.RA) (g' - q.RA) (by omega) (by omega) hc
    refine bag_pair ht ht' hpcs ?_ ?_ ?_ <;>
      simp only [hrk, hrk', hpc, hgA, hgA', ↓reduceIte, wd_1]
    exacts [k1, k2, k3]

end Prm

namespace Prm

variable {q : Prm} {pos : ℕ → ℕ}

private theorem iface_hub {a : ℕ} (ha : a < q.RA) :
    q.iface (2 + a / q.t) (q.twinV a 0) := by
  obtain ⟨hu, -, -⟩ := twin_coords ha
  refine Or.inl ⟨Nat.le_add_right 2 _, Nat.add_lt_add_left hu 2, Or.inl ?_⟩
  rw [dec_twin ha (Nat.zero_le _)]
  exact ⟨rfl, rfl, Nat.add_comm _ _⟩

private theorem iface_inact {w : ℕ} (hw : w < q.RB) : q.iface (2 + q.N + w) (q.rootV w) := by
  refine Or.inr ⟨by omega, ?_⟩
  rw [dec_root hw]
  exact ⟨rfl, by dsimp only; omega⟩

variable (h : q.Ok)
include h

private theorem iface_root {w e : ℕ} (hw : w < q.RB) (he : e < 2) (hact : q.active w = true) :
    q.iface (2 + q.blockOf w e) (q.rootV w) := by
  obtain ⟨hb, -⟩ := posOf_props h hw he
  refine Or.inl ⟨Nat.le_add_right 2 _, Nat.add_lt_add_left hb 2, Or.inr ?_⟩
  rw [dec_root hw]
  refine ⟨rfl, hact, ?_⟩
  unfold blockOf
  split_ifs
  · exact Or.inl (Nat.add_comm _ _)
  · exact Or.inr (Nat.add_comm _ _)

private theorem bag_edge {x : ℕ} (hx : x < q.nH) {i : ℕ} (hi : i < 3) :
    q.bagP pos x (q.nbr x i) ∨ q.bagP pos (q.nbr x i) x := by
  obtain ⟨-, -, hMt, -, hRA4, -, hRB4, -, hD2, hP4, -⟩ := h.facts
  have ht8 : 8 ≤ q.t := le_trans h.facts.1 hMt
  rcases cases_vertex hx with ⟨g, p, hg, hp, rfl⟩ | ⟨a, k, ha, hk, rfl⟩ | ⟨w, hw, rfl⟩ |
    ⟨j, r, hj, hr, rfl⟩
  · obtain ⟨hu1, -, -, hu4⟩ := up_props h hg
    obtain ⟨hd1, -, -, hd4, -, hug, hdg⟩ := dn_props h hg
    obtain ⟨ht, hpc, hrk⟩ := at_wall hg hp
    rw [nbr_wall hg hp]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [wallNbr_0]
      by_cases hp0 : p = 0
      · subst hp0
        rw [ite_eq_left rfl]
        exact bag_wall hg hp hd1 hp hd4.symm (Or.inl ⟨rfl, hdg.symm⟩)
      · rw [ite_eq_right hp0]
        exact bag_wall hg hp hg (by omega) Iff.rfl (Or.inr (Or.inl ⟨by omega, rfl⟩))
    · rw [wallNbr_1]
      by_cases hp1 : p + 1 = q.P
      · rw [ite_eq_left hp1]
        left
        have e1 : q.P - p = 1 := by omega
        rcases hub_spec (q := q) (g := g) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
        · obtain ⟨-, hpc', hrk', -⟩ := at_hub (pos := pos) h1
          refine bag_low ht ?_ ?_ ?_ <;>
            simp only [hpc, hpc', hrk, hrk', h1, ↓reduceIte, wd_0, e1, one_mul] <;> omega
        · have h1' : ¬g < q.RA := by omega
          obtain ⟨-, hpc', hrk'⟩ := at_root (show g - q.RA < q.RB by omega)
          refine bag_low ht ?_ ?_ ?_ <;>
            simp only [hpc, hpc', hrk, hrk', h1', ↓reduceIte, wd_1, e1, one_mul] <;> omega
      · rw [ite_eq_right hp1]
        exact bag_wall hg hp hg (by omega) Iff.rfl (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · rw [wallNbr_2]
      by_cases hp0 : p = 0
      · subst hp0
        rw [ite_eq_left rfl]
        exact bag_wall hg hp hu1 hp hu4.symm (Or.inl ⟨rfl, hug.symm⟩)
      · rw [ite_eq_right hp0]
        by_cases hpar : p % 2 = g % 2
        · rw [ite_eq_left hpar]
          exact bag_wall hg hp hu1 hp hu4.symm (Or.inl ⟨rfl, hug.symm⟩)
        · rw [ite_eq_right hpar]
          exact bag_wall hg hp hd1 hp hd4.symm (Or.inl ⟨rfl, hdg.symm⟩)
  · rw [nbr_twin ha hk]
    obtain ⟨hu, hr, he⟩ := twin_coords ha
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨-, hpcx, hrkx, -⟩ := at_hub (pos := pos) ha
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [twinNbr_0, ite_eq_left rfl]
        right
        obtain ⟨ht, hpc, hrk⟩ := at_wall (show a < q.RA + q.RB by omega)
          (show q.P - 1 < q.P by omega)
        have e1 : q.P - (q.P - 1) = 1 := by omega
        refine bag_low ht ?_ ?_ ?_ <;>
          simp only [hpc, hpcx, hrk, hrkx, ha, ↓reduceIte, wd_0, e1, one_mul] <;> omega
      · rw [twinNbr_1, ite_eq_right (by omega)]
        right
        obtain ⟨ht, hpc, -⟩ := at_twin ha (by omega) (show 0 + 1 ≤ q.D by omega)
        exact bag_iface ht (by rw [hpc]; exact iface_hub ha)
      · rw [twinNbr_2, ite_eq_left rfl]
        right
        obtain ⟨ht, hpc, -⟩ := at_twin ha (by omega) (le_refl q.D)
        exact bag_iface ht (by rw [hpc]; exact iface_hub ha)
    · obtain ⟨htx, hpcx, hrkx⟩ := at_twin ha (by omega) hk
      have hwd : q.wd (q.pc (q.twinV a k)) = 2 * q.t + 1 := by rw [hpcx, wd_block hu]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [twinNbr_0, ite_eq_right hk0]
        left
        by_cases hk1 : k - 1 = 0
        · rw [hk1]
          exact bag_iface htx (by rw [hpcx]; exact iface_hub ha)
        · obtain ⟨-, hpc, hrk⟩ := at_twin ha (by omega) (show k - 1 ≤ q.D by omega)
          have e : k * (2 * q.t + 1) = (k - 1) * (2 * q.t + 1) + (2 * q.t + 1) := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
          refine bag_low htx (by rw [hpc, hpcx]) ?_ ?_ <;> rw [hrk, hrkx] <;>
            (try rw [hwd]) <;> omega
      · rw [twinNbr_1]
        by_cases hkD : k = q.D
        · rw [ite_eq_left hkD]
          left
          exact bag_iface htx (by rw [hpcx]; exact iface_hub ha)
        · rw [ite_eq_right hkD]
          right
          obtain ⟨hty, hpc, hrk⟩ := at_twin ha (by omega) (show k + 1 ≤ q.D by omega)
          have e : (k + 1) * (2 * q.t + 1) = k * (2 * q.t + 1) + (2 * q.t + 1) := by ring
          refine bag_low hty (by rw [hpc, hpcx]) ?_ ?_ <;> rw [hrk, hrkx] <;>
            (try rw [hpc, wd_block hu]) <;> omega
      · rw [twinNbr_2, ite_eq_right hk0]
        obtain ⟨hw, hb, hp⟩ := slotAt_props h hu (by omega) hk
        have he2 := (pos_coords h (by omega) hk).1
        rcases crossT_spec (q := q) (a := a) (k := k) with ⟨hact, h2⟩ | ⟨hact, h2⟩ <;> rw [h2]
        · right
          obtain ⟨hty, hpc, hrk⟩ := at_spine (j := 2 * q.slotAt (a / q.t) k + q.endAt k)
            (show a % q.t + 1 ≤ q.t by omega)
          have e1 : (2 * q.slotAt (a / q.t) k + q.endAt k) / 2 = q.slotAt (a / q.t) k := by omega
          have e2 : (2 * q.slotAt (a / q.t) k + q.endAt k) % 2 = q.endAt k := by omega
          rw [e1, e2, hact, hb] at hpc
          rw [e1, e2, hact, hp] at hrk
          simp only [↓reduceIte] at hpc hrk
          refine bag_low hty (by rw [hpc, hpcx]) ?_ ?_ <;> rw [hrk, hrkx] <;>
            (try rw [hpc, wd_block hu]) <;> omega
        · obtain ⟨hpa, -, hpt, hpne⟩ := partner_props h ha
          obtain ⟨-, hr', he'⟩ := twin_coords hpa
          obtain ⟨hty, hpc, hrk⟩ := at_twin hpa (by omega) hk
          have hne : q.partner a % q.t ≠ a % q.t := by
            intro e
            apply hpne
            rw [he', hpt, e, ← he]
          refine bag_pair htx hty (by rw [hpc, hpcx, hpt]) ?_ ?_ ?_ <;> rw [hrk, hrkx] <;>
            (try rw [hwd]) <;> omega
  · rw [nbr_root hw]
    obtain ⟨-, hpcx, hrkx⟩ := at_root hw
    right
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [rootNbr_0]
      obtain ⟨ht, hpc, hrk⟩ := at_wall (show q.RA + w < q.RA + q.RB by omega)
        (show q.P - 1 < q.P by omega)
      have e1 : q.P - (q.P - 1) = 1 := by omega
      have e2 : ¬q.RA + w < q.RA := by omega
      refine bag_low ht ?_ ?_ ?_ <;>
        simp only [hpc, hpcx, hrk, hrkx, e2, ↓reduceIte, wd_1, e1, one_mul] <;> omega
    · rw [rootNbr_1]
      obtain ⟨ht, hpc, -⟩ := at_spine (q := q) (j := 2 * w) (Nat.zero_le q.t)
      have e1 : 2 * w / 2 = w := by omega
      have e2 : 2 * w % 2 = 0 := by omega
      rw [e1, e2] at hpc
      refine bag_iface ht ?_
      rw [hpc]
      cases hact : q.active w
      · exact iface_inact hw
      · exact iface_root h hw (by omega) hact
    · rw [rootNbr_2]
      obtain ⟨ht, hpc, -⟩ := at_spine (q := q) (j := 2 * w + 1) (Nat.zero_le q.t)
      have e1 : (2 * w + 1) / 2 = w := by omega
      have e2 : (2 * w + 1) % 2 = 1 := by omega
      rw [e1, e2] at hpc
      refine bag_iface ht ?_
      rw [hpc]
      cases hact : q.active w
      · exact iface_inact hw
      · exact iface_root h hw (by omega) hact
  · rw [nbr_spine hr]
    obtain ⟨htx, hpcx, hrkx⟩ := at_spine (j := j) hr
    have hw : j / 2 < q.RB := by omega
    have he : j % 2 < 2 := by omega
    obtain ⟨hb, hk1, hkD, hend, hslot⟩ := posOf_props h hw he
    -- the neighbours on the same spine
    have same (r' : ℕ) (hr' : r' ≤ q.t) : ¬q.torso (q.spineV j r') ∧
        q.pc (q.spineV j r') = q.pc (q.spineV j r) ∧
        q.rk (q.spineV j r') + r = q.rk (q.spineV j r) + r' := by
      obtain ⟨ht', hpc', hrk'⟩ := at_spine (j := j) hr'
      refine ⟨ht', by rw [hpc', hpcx], ?_⟩
      rw [hrk', hrkx]
      split_ifs <;> omega
    have hwd : q.wd (q.pc (q.spineV j r)) = 2 * q.t + 1 ∨
        q.wd (q.pc (q.spineV j r)) = 2 * q.t + 2 := by
      rw [hpcx]
      split_ifs
      · exact Or.inl (wd_block hb)
      · exact Or.inr wd_inact
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [spineNbr_0]
      by_cases hr0 : r = 0
      · subst hr0
        rw [ite_eq_left rfl]
        left
        refine bag_iface htx ?_
        rw [hpcx]
        cases hact : q.active (j / 2)
        · exact iface_inact hw
        · exact iface_root h hw he hact
      · rw [ite_eq_right hr0]
        left
        obtain ⟨-, hp', hr'⟩ := same (r - 1) (by omega)
        exact bag_low htx hp' (by omega) (by rcases hwd with e | e <;> rw [e] <;> omega)
    · rw [spineNbr_1]
      by_cases hrt : r = q.t
      · rw [ite_eq_left hrt]
        left
        obtain ⟨-, hp', hr'⟩ := same 0 (by omega)
        exact bag_low htx hp' (by omega) (by rcases hwd with e | e <;> rw [e] <;> omega)
      · rw [ite_eq_right hrt]
        right
        obtain ⟨ht', hp', hr'⟩ := same (r + 1) (by omega)
        exact bag_low ht' hp'.symm (by omega)
          (by rw [hp']; rcases hwd with e | e <;> rw [e] <;> omega)
    · rw [spineNbr_2]
      by_cases hr0 : r = 0
      · subst hr0
        rw [ite_eq_left rfl]
        right
        obtain ⟨ht', hp', hr'⟩ := same q.t le_rfl
        exact bag_low ht' hp'.symm (by omega)
          (by rw [hp']; rcases hwd with e | e <;> rw [e] <;> omega)
      · rw [ite_eq_right hr0]
        rcases crossS_spec (q := q) (j := j) (r := r) with ⟨hact, h2⟩ | ⟨hact, h2⟩ <;> rw [h2]
        · left
          obtain ⟨hta, hu', hr''⟩ := twin_mk hb (show r - 1 < q.t by omega)
          obtain ⟨-, hpc, hrk⟩ := at_twin hta hk1 hkD
          rw [hu'] at hpc
          rw [hr''] at hrk
          simp only [hact, ↓reduceIte] at hpcx hrkx
          refine bag_low htx (by rw [hpc, hpcx]) ?_ ?_ <;> rw [hrk, hrkx] <;>
            (try rw [hpcx, wd_block hb]) <;> omega
        · have hps := partnerS_props h (show 1 ≤ r by omega) hr
          obtain ⟨ht', hp', hr'⟩ := same (q.partnerS r) hps.2.1
          refine bag_pair htx ht' hp' ?_ ?_ ?_ <;>
            rcases hwd with e | e <;> (try rw [e]) <;> omega

end Prm

/-! #### Ordering the blocks -/

private theorem exists_order {N : ℕ} (C : Finset (Fin N)) :
    ∃ π : Equiv.Perm (Fin N), ∀ u, (π u).val < C.card ↔ u ∈ C := by
  classical
  let key : Fin N → ℕ := fun u => if u ∈ C then 0 else 1
  obtain ⟨σ, hmono⟩ : ∃ σ : Equiv.Perm (Fin N), Monotone (key ∘ σ) :=
    ⟨_, Tuple.monotone_sort key⟩
  let D := Finset.univ.filter fun i => σ i ∈ C
  have hD : D.card = C.card := by
    have : D = C.map σ.symm.toEmbedding := by
      ext i
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
        Equiv.symm_symm]
    rw [this, Finset.card_map]
  have hlow (i i' : Fin N) (hii : i ≤ i') (hi : σ i' ∈ C) : σ i ∈ C := by
    have := hmono hii
    simp only [Function.comp_apply, key, hi, ↓reduceIte] at this
    by_contra hn
    simp [hn] at this
  have hiff (i : Fin N) : σ i ∈ C ↔ i.val < C.card := by
    constructor
    · intro hi
      have hsub : Finset.Iic i ⊆ D := fun j hj => by
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlow j i (Finset.mem_Iic.mp hj) hi
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic, hD] at this
      omega
    · intro hi
      by_contra hn
      have hsub : D ⊆ Finset.Iio i := fun j hj => by
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_Iio]
        by_contra hge
        exact hn (hlow i j (not_lt.mp hge) hj)
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio, hD] at this
      omega
  refine ⟨σ.symm, fun u => ?_⟩
  rw [← hiff, Equiv.apply_symm_apply]

/-! #### Counting the witnesses inside a set of blocks -/

private theorem key_ineq {M t κ j ne : ℕ} (hκ : 1 ≤ κ) (ht : t = M * (2 * κ - 1))
    (hM : j + κ ≤ M)
    (hne : (j ≤ κ ∧ ne = 0) ∨ (κ < j ∧ ne + κ * (κ - 1) ≤ j * (j - 1))) :
    j * t + ne ≤ j * j * M + M * κ * (κ - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by omega⟩
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have e2 : k + 1 - 1 = k := by omega
  rw [ht, e1]
  rw [e2] at hne ⊢
  rcases hne with ⟨hj, rfl⟩ | ⟨hj, hn⟩
  · have hprod : j * (2 * k + 1) ≤ j * j + (k + 1) * k := by
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · have : 0 ≤ ((k : ℤ) - j) * ((k : ℤ) + 1 - j) := by
          apply mul_nonneg <;> omega
        zify
        nlinarith
      · have : j = k + 1 := by omega
        subst this
        ring_nf
        omega
    calc j * (M * (2 * k + 1)) + 0 = M * (j * (2 * k + 1)) := by ring
      _ ≤ M * (j * j + (k + 1) * k) := Nat.mul_le_mul_left M hprod
      _ = j * j * M + M * (k + 1) * k := by ring
  · obtain ⟨d, rfl⟩ : ∃ d, j = k + 2 + d := ⟨j - (k + 2), by omega⟩
    have hj1 : k + 2 + d - 1 = k + 1 + d := by omega
    rw [hj1] at hn
    have hM' : 2 * k + 3 + d ≤ M := by omega
    zify at hn hM' ⊢
    nlinarith [hn, hM', sq_nonneg ((d : ℤ) + 1)]

namespace Prm

variable {q : Prm}

-- The ordered pairs of distinct blocks of `U` that are not joined.
private def ne2 (U : Finset (Fin q.N)) : ℕ :=
  ((U ×ˢ U).filter fun p : Fin q.N × Fin q.N => p.1 ≠ p.2 ∧ q.edgeB p.1 p.2 = false).card

variable (h : q.Ok)
include h

private theorem inside_card_ge (U : Finset (Fin q.N)) :
    U.card * U.card * q.M ≤ (Finset.univ.filter fun s : Fin q.N × Fin q.N × Fin q.M =>
        q.active (q.slotS s) = true ∧ s.1 ∈ U ∧ s.2.1 ∈ U).card + q.ne2 U := by
  classical
  have hM : 0 < q.M := by have := h.facts.1; omega
  let In := U ×ˢ U ×ˢ (Finset.univ : Finset (Fin q.M))
  have hIn : In.card = U.card * U.card * q.M := by
    simp [In, Finset.card_product, mul_assoc]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := In) (fun s => q.active (q.slotS s) = true)
  have hA : (Finset.univ.filter fun s : Fin q.N × Fin q.N × Fin q.M =>
      q.active (q.slotS s) = true ∧ s.1 ∈ U ∧ s.2.1 ∈ U) =
      In.filter fun s => q.active (q.slotS s) = true := by
    ext s
    simp only [In, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
    tauto
  have hB : (In.filter fun s => ¬q.active (q.slotS s) = true).card ≤ q.ne2 U := by
    refine Finset.card_le_card_of_injOn (fun s => (s.1, s.2.1)) ?_ ?_
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_filter] at hs
      obtain ⟨hsIn, hact⟩ := hs
      simp only [In, Finset.mem_product, Finset.mem_univ, and_true] at hsIn
      have hc := slotS_coords s
      simp only [active, hc.1, hc.2.1, hc.2.2, Bool.or_eq_true, decide_eq_true_eq,
        not_or] at hact
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨hsIn, fun e => hact.1.1 (by rw [e]), by simpa using hact.2⟩
    · intro s hs s' hs' e
      simp only [Prod.mk.injEq] at e
      rw [Finset.mem_coe, Finset.mem_filter] at hs hs'
      have hc := slotS_coords s
      have hc' := slotS_coords s'
      have h1 := hs.2
      have h2 := hs'.2
      simp only [active, hc.1, hc.2.1, hc.2.2, hc'.1, hc'.2.1, hc'.2.2, Bool.or_eq_true,
        decide_eq_true_eq, not_or, not_lt] at h1 h2
      have b1 := s.2.2.isLt
      have b2 := s'.2.2.isLt
      have : s.2.2 = s'.2.2 := Fin.ext (by omega)
      exact Prod.ext e.1 (Prod.ext e.2 this)
  rw [hA]
  omega

end Prm

namespace Prm

variable {q : Prm} {pos : ℕ → ℕ}

private theorem bagP_root {w x : ℕ} (hw : w < q.RB) :
    q.bagP pos (q.rootV w) x ↔ (q.dec x).1 = 2 ∧ (q.dec x).2.1 < w := by
  unfold bagP
  rw [ite_eq_left (at_root hw).1, dec_root hw]
  simp

private theorem bagP_hub {a x : ℕ} (ha : a < q.RA) :
    q.bagP pos (q.twinV a 0) x ↔
      ((q.dec x).1 = 1 ∧ (q.dec x).2.2 = 0 ∧ q.key pos x < q.key pos (q.twinV a 0)) ∨
      ((q.dec x).1 = 2 ∧ q.active (q.dec x).2.1 = true ∧
        pos (a / q.t) ≤ q.far pos (q.dec x).2.1) := by
  unfold bagP
  rw [ite_eq_left (at_hub (pos := pos) ha).1, dec_twin ha (Nat.zero_le _)]
  simp

private theorem bagP_low {v x : ℕ} (hv : ¬q.torso v) :
    q.bagP pos v x ↔ (q.pc x = q.pc v ∧ q.rk x < q.rk v ∧ q.rk v ≤ q.rk x + q.wd (q.pc v)) ∨
      q.iface (q.pc v) x := by
  unfold bagP
  rw [ite_eq_right hv]

private theorem dv_root {w : ℕ} (hw : w < q.RB) : q.dv pos (q.rootV w) = w := by
  unfold dv
  rw [ite_eq_left (at_root hw).1, dec_root hw]
  simp

private theorem dv_hub {a : ℕ} (ha : a < q.RA) :
    q.dv pos (q.twinV a 0) = q.RB + q.key pos (q.twinV a 0) := by
  unfold dv
  rw [ite_eq_left (at_hub (pos := pos) ha).1, dec_twin ha (Nat.zero_le _)]
  simp

private theorem dv_low {v : ℕ} (hv : ¬q.torso v) :
    q.dv pos v = q.RB + q.N * q.t + 1 + q.rk v := by
  unfold dv
  rw [ite_eq_right hv]

private theorem core_cases {x : ℕ} (hx : x < q.nH) :
    ((q.dec x).1 = 2 → x = q.rootV (q.dec x).2.1 ∧ (q.dec x).2.1 < q.RB) ∧
    ((q.dec x).1 = 1 → (q.dec x).2.2 = 0 → x = q.twinV (q.dec x).2.1 0 ∧ (q.dec x).2.1 < q.RA) := by
  rcases cases_vertex hx with ⟨g, p, hg, hp, rfl⟩ | ⟨a, k, ha, hk, rfl⟩ | ⟨w, hw, rfl⟩ |
    ⟨j, r, hj, hr, rfl⟩
  · simp [dec_wall hg hp]
  · rw [dec_twin ha hk]
    exact ⟨by simp, fun _ hk0 => by simp only at hk0; subst hk0; exact ⟨rfl, ha⟩⟩
  · rw [dec_root hw]
    exact ⟨fun _ => ⟨rfl, hw⟩, by simp⟩
  · simp [dec_spine (j := j) hr]

private theorem key_hub {b : ℕ} (hb : b < q.RA) (hpos : ∀ u < q.N, pos u < q.N) :
    q.key pos (q.twinV b 0) = pos (b / q.t) * q.t + b % q.t ∧
      q.key pos (q.twinV b 0) < q.N * q.t := by
  obtain ⟨hu, hr, -⟩ := twin_coords hb
  refine ⟨(at_hub hb).2.2.2, ?_⟩
  rw [(at_hub hb).2.2.2]
  exact lt_mul_mk (hpos _ hu) hr |>.trans_le le_rfl

private theorem key_inj {b c : ℕ} (hb : b < q.RA) (hc : c < q.RA)
    (hinj : ∀ u < q.N, ∀ u' < q.N, pos u = pos u' → u = u')
    (he : pos (b / q.t) * q.t + b % q.t = pos (c / q.t) * q.t + c % q.t) : b = c := by
  obtain ⟨hu, hr, hbe⟩ := twin_coords hb
  obtain ⟨hu', hr', hce⟩ := twin_coords hc
  have h1 := div_mod_mk (a := pos (b / q.t)) hr
  have h2 := div_mod_mk (a := pos (c / q.t)) hr'
  rw [he] at h1
  have e1 : pos (b / q.t) = pos (c / q.t) := h1.1.symm.trans h2.1
  have e2 : b % q.t = c % q.t := h1.2.symm.trans h2.2
  rw [hbe, hce, hinj _ hu _ hu' e1, e2]

variable (h : q.Ok)
include h

private theorem pc_cases {v : ℕ} (hv : v < q.nH) (ht : ¬q.torso v) :
    q.pc v = 0 ∨ q.pc v = 1 ∨ (∃ u < q.N, q.pc v = 2 + u) ∨ (∃ w < q.RB, q.pc v = 2 + q.N + w) := by
  rcases cases_vertex hv with ⟨g, p, hg, hp, rfl⟩ | ⟨a, k, ha, hk, rfl⟩ | ⟨w, hw, rfl⟩ |
    ⟨j, r, hj, hr, rfl⟩
  · rw [(at_wall hg hp).2.1]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · by_cases hk0 : k = 0
    · subst hk0
      exact absurd (at_hub (pos := id) ha).1 ht
    · rw [(at_twin ha (by omega) hk).2.1]
      exact Or.inr (Or.inr (Or.inl ⟨_, (twin_coords ha).1, rfl⟩))
  · exact absurd (at_root hw).1 ht
  · rw [(at_spine (j := j) hr).2.1]
    split_ifs
    · exact Or.inr (Or.inr (Or.inl ⟨_, (posOf_props h (show j / 2 < q.RB by omega)
        (show j % 2 < 2 by omega)).1, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, by omega, rfl⟩))

private theorem bag_parent (hpos : ∀ u < q.N, pos u < q.N)
    (hinj : ∀ u < q.N, ∀ u' < q.N, pos u = pos u' → u = u')
    (hsurj : ∀ i < q.N, ∃ u < q.N, pos u = i) {v : ℕ} (hv : v < q.nH) :
    (∀ x < q.nH, ¬q.bagP pos v x) ∨
      ∃ p < q.nH, q.dv pos p < q.dv pos v ∧
        ∀ x < q.nH, q.bagP pos v x → x = p ∨ q.bagP pos p x := by
  obtain ⟨-, -, hMt, -, hRA4, -, hRB4, -, hD2, hP4, -⟩ := h.facts
  have ht8 : 8 ≤ q.t := le_trans h.facts.1 hMt
  have hN1 : 1 ≤ q.N := by have := h.1; omega
  by_cases hvt : q.torso v
  · rcases (classify h hv).1 hvt with ⟨-, hrk, hvh⟩ | ⟨-, hrk, hvr⟩
    · -- a hub
      set a := q.rk v
      rw [hvh]
      obtain ⟨hu, hr, he⟩ := twin_coords hrk
      obtain ⟨hkey, hkeyN⟩ := key_hub hrk hpos
      by_cases hk0 : pos (a / q.t) = 0 ∧ a % q.t = 0
      · right
        refine ⟨q.rootV (q.RB - 1), rootV_lt (by omega), ?_, fun x hx hb => ?_⟩
        · rw [dv_root (by omega), dv_hub hrk]
          omega
        · rw [bagP_hub hrk] at hb
          have hk00 : q.key pos (q.twinV a 0) = 0 := by rw [hkey, hk0.1, hk0.2, zero_mul]
          rcases hb with ⟨-, -, hlt⟩ | ⟨h2, -, -⟩
          · omega
          · obtain ⟨hxr, hxl⟩ := (core_cases hx).1 h2
            by_cases e : (q.dec x).2.1 = q.RB - 1
            · exact Or.inl (by rw [hxr, e])
            · exact Or.inr ((bagP_root (by omega)).mpr ⟨h2, by omega⟩)
      · right
        -- the hub with the previous key
        obtain ⟨b, hb, hbkey, hbpos⟩ : ∃ b < q.RA, pos (b / q.t) * q.t + b % q.t + 1 =
            pos (a / q.t) * q.t + a % q.t ∧ pos (b / q.t) ≤ pos (a / q.t) := by
          by_cases hr0 : a % q.t = 0
          · have hp0 : 1 ≤ pos (a / q.t) := by omega
            obtain ⟨u', hu', hpu'⟩ := hsurj (pos (a / q.t) - 1) (by have := hpos _ hu; omega)
            obtain ⟨hb, h1, h2⟩ := twin_mk hu' (show q.t - 1 < q.t by omega)
            refine ⟨_, hb, ?_, ?_⟩ <;> simp only [h1, h2, hpu']
            · rw [hr0]
              have e : (pos (a / q.t) - 1) * q.t + q.t = pos (a / q.t) * q.t := by
                rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp0]
              omega
            · omega
          · obtain ⟨hb, h1, h2⟩ := twin_mk hu (show a % q.t - 1 < q.t by omega)
            refine ⟨_, hb, ?_, ?_⟩ <;> simp only [h1, h2]
            · omega
            · exact le_rfl
        obtain ⟨hkeyb, -⟩ := key_hub hb hpos
        refine ⟨q.twinV b 0, twinV_lt hb (Nat.zero_le _), ?_, fun x hx hbx => ?_⟩
        · rw [dv_hub hb, dv_hub hrk, hkeyb, hkey]
          omega
        · rw [bagP_hub hrk] at hbx
          rcases hbx with ⟨h1, h2, hlt⟩ | ⟨h1, h2, h3⟩
          · obtain ⟨hxt, hxl⟩ := (core_cases hx).2 h1 h2
            rw [hxt] at hlt ⊢
            rw [(key_hub hxl hpos).1, hkey] at hlt
            by_cases e : pos ((q.dec x).2.1 / q.t) * q.t + (q.dec x).2.1 % q.t =
                pos (b / q.t) * q.t + b % q.t
            · exact Or.inl (by rw [key_inj hxl hb hinj e])
            · right
              rw [bagP_hub hb]
              refine Or.inl ⟨by rw [dec_twin hxl (Nat.zero_le _)], by
                rw [dec_twin hxl (Nat.zero_le _)], ?_⟩
              rw [(key_hub hxl hpos).1, hkeyb]
              omega
          · right
            rw [bagP_hub hb]
            exact Or.inr ⟨h1, h2, le_trans hbpos h3⟩
    · -- a root
      set w := q.rk v
      rw [hvr]
      by_cases hw0 : w = 0
      · left
        intro x hx hb
        rw [bagP_root hrk] at hb
        omega
      · right
        refine ⟨q.rootV (w - 1), rootV_lt (by omega), ?_, fun x hx hb => ?_⟩
        · rw [dv_root (by omega), dv_root hrk]
          omega
        · rw [bagP_root hrk] at hb
          obtain ⟨h1, h2⟩ := hb
          obtain ⟨hxr, -⟩ := (core_cases hx).1 h1
          by_cases e : (q.dec x).2.1 = w - 1
          · exact Or.inl (by rw [hxr, e])
          · exact Or.inr ((bagP_root (by omega)).mpr ⟨h1, by omega⟩)
  · classical
    let S := (Finset.range q.nH).filter fun y => ¬q.torso y ∧ q.pc y = q.pc v ∧ q.rk y < q.rk v
    by_cases hS : S.Nonempty
    · obtain ⟨p, hpS, hmax⟩ := S.exists_max_image q.rk hS
      simp only [S, Finset.mem_filter, Finset.mem_range] at hpS
      obtain ⟨hpn, hpt, hppc, hprk⟩ := hpS
      right
      refine ⟨p, hpn, by rw [dv_low hpt, dv_low hvt]; omega, fun x hx hb => ?_⟩
      rw [bagP_low hvt] at hb
      rcases hb with ⟨hpcx, hlt, hle⟩ | hif
      · by_cases hxt : q.torso x
        · right
          have hpcl := (classify h hpn).2 hpt
          have hxlt : q.rk x < q.rk p := by
            rcases (classify h hx).1 hxt with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩
            · have := hpcl.1 (by rw [hppc, ← hpcx, h0])
              omega
            · have := hpcl.2 (by rw [hppc, ← hpcx, h0])
              omega
          exact bag_low hpt (by rw [hpcx, hppc]) hxlt (by rw [hppc]; omega)
        · have hxS : x ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_range]
            exact ⟨hx, hxt, hpcx, hlt⟩
          have hle' := hmax x hxS
          rcases eq_or_lt_of_le hle' with e | e
          · exact Or.inl (eq_of_pc_rk h hx hpn (by rw [hpcx, hppc]) e)
          · exact Or.inr (bag_low hpt (by rw [hpcx, hppc]) e (by rw [hppc]; omega))
      · exact Or.inr (bag_iface hpt (by rw [hppc]; exact hif))
    · -- the lowest vertex of its piece
      have hlow (x : ℕ) (hx : x < q.nH) (hb : q.bagP pos v x) :
          (q.torso x ∧ q.pc x = q.pc v) ∨ q.iface (q.pc v) x := by
        rw [bagP_low hvt] at hb
        rcases hb with ⟨hpcx, hlt, -⟩ | hif
        · by_cases hxt : q.torso x
          · exact Or.inl ⟨hxt, hpcx⟩
          · have hxS : x ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_range]
              exact ⟨hx, hxt, hpcx, hlt⟩
            exact absurd ⟨x, hxS⟩ hS
        · exact Or.inr hif
      have hoff (y : ℕ) (hy : y < q.nH) (hyt : q.torso y) : q.dv pos y < q.dv pos v := by
        rw [dv_low hvt]
        rcases (classify h hy).1 hyt with ⟨-, hrk, hyh⟩ | ⟨-, hrk, hyr⟩
        · rw [hyh, dv_hub hrk]
          have := (key_hub hrk hpos).2
          omega
        · rw [hyr, dv_root hrk]
          omega
      rcases pc_cases h hv hvt with hc | hc | ⟨u, hu, hc⟩ | ⟨w, hw, hc⟩
      · obtain ⟨u, hu, hpu⟩ := hsurj (q.N - 1) (by omega)
        obtain ⟨hb, h1, h2⟩ := twin_mk hu (show q.t - 1 < q.t by omega)
        right
        refine ⟨q.twinV (u * q.t + (q.t - 1)) 0, twinV_lt hb (Nat.zero_le _),
          hoff _ (twinV_lt hb (Nat.zero_le _)) (at_hub (pos := pos) hb).1, fun x hx hbx => ?_⟩
        rcases hlow x hx hbx with ⟨hxt, hpcx⟩ | hif
        · rw [hc] at hpcx
          rcases (classify h hx).1 hxt with ⟨-, hrk, hxh⟩ | ⟨h0, -, -⟩
          · rw [hxh] at ⊢
            obtain ⟨hk1, -⟩ := key_hub hrk hpos
            obtain ⟨hu', hr', -⟩ := twin_coords hrk
            have hpx := hpos _ hu'
            by_cases e : pos (q.rk x / q.t) * q.t + q.rk x % q.t =
                pos ((u * q.t + (q.t - 1)) / q.t) * q.t + (u * q.t + (q.t - 1)) % q.t
            · exact Or.inl (by rw [key_inj hrk hb hinj e])
            · right
              rw [bagP_hub hb]
              refine Or.inl ⟨by rw [dec_twin hrk (Nat.zero_le _)], by
                rw [dec_twin hrk (Nat.zero_le _)], ?_⟩
              rw [hk1, (key_hub hb hpos).1, h1, h2, hpu]
              rw [h1, h2, hpu] at e
              have : pos (q.rk x / q.t) * q.t ≤ (q.N - 1) * q.t :=
                Nat.mul_le_mul_right _ (by omega)
              omega
          · omega
        · rw [hc] at hif
          rcases hif with ⟨h2, -⟩ | ⟨h2, -⟩ <;> omega
      · right
        refine ⟨q.rootV (q.RB - 1), rootV_lt (by omega), hoff _ (rootV_lt (by omega))
          (at_root (by omega)).1, fun x hx hbx => ?_⟩
        rcases hlow x hx hbx with ⟨hxt, hpcx⟩ | hif
        · rw [hc] at hpcx
          rcases (classify h hx).1 hxt with ⟨h0, -, -⟩ | ⟨-, hrk, hxr⟩
          · omega
          · by_cases e : q.rk x = q.RB - 1
            · exact Or.inl (by rw [hxr, e])
            · right
              rw [bagP_root (by omega), hxr, dec_root hrk]
              exact ⟨rfl, by dsimp only; omega⟩
        · rw [hc] at hif
          rcases hif with ⟨h2, -⟩ | ⟨h2, -⟩ <;> omega
      · obtain ⟨hb, h1, h2⟩ := twin_mk hu (show q.t - 1 < q.t by omega)
        right
        refine ⟨q.twinV (u * q.t + (q.t - 1)) 0, twinV_lt hb (Nat.zero_le _),
          hoff _ (twinV_lt hb (Nat.zero_le _)) (at_hub (pos := pos) hb).1, fun x hx hbx => ?_⟩
        rcases hlow x hx hbx with ⟨hxt, hpcx⟩ | hif
        · rcases (classify h hx).1 hxt with ⟨h0, -, -⟩ | ⟨h0, -, -⟩ <;> omega
        · rw [hc] at hif
          rcases hif with ⟨-, -, ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩⟩ | ⟨h3, -⟩
          · obtain ⟨hxt, hxl⟩ := (core_cases hx).2 h3 h4
            obtain ⟨hu', hr', hxe⟩ := twin_coords hxl
            have hu'' : (q.dec x).2.1 / q.t = u := by omega
            by_cases e : (q.dec x).2.1 % q.t = q.t - 1
            · left
              rw [hxt, hxe, hu'', e]
            · right
              rw [bagP_hub hb]
              refine Or.inl ⟨h3, h4, ?_⟩
              rw [hxt, (key_hub hxl hpos).1, (key_hub hb hpos).1, h1, h2, hu'']
              omega
          · right
            rw [bagP_hub hb]
            refine Or.inr ⟨h3, h4, ?_⟩
            rw [h1]
            unfold far
            rcases h5 with h5 | h5
            · rw [show q.sx (q.dec x).2.1 = u by omega]
              exact le_max_left _ _
            · rw [show q.sy (q.dec x).2.1 = u by omega]
              exact le_max_right _ _
          · omega
      · right
        refine ⟨q.rootV w, rootV_lt hw, hoff _ (rootV_lt hw) (at_root hw).1, fun x hx hbx => ?_⟩
        rcases hlow x hx hbx with ⟨hxt, hpcx⟩ | hif
        · rcases (classify h hx).1 hxt with ⟨h0, -, -⟩ | ⟨h0, -, -⟩ <;> omega
        · rw [hc] at hif
          rcases hif with ⟨-, h3, -⟩ | ⟨-, h3, h4⟩
          · omega
          · left
            obtain ⟨hxr, -⟩ := (core_cases hx).1 h3
            rw [hxr]
            congr 1
            omega

end Prm

namespace Prm

variable {q : Prm}

-- Positions of the blocks given by a permutation.
private def posF (π : Equiv.Perm (Fin q.N)) (u : ℕ) : ℕ :=
  if hu : u < q.N then (π ⟨u, hu⟩).val else 0

private theorem ne2_sub {U C : Finset (Fin q.N)} (hU : U ⊆ C)
    (hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → q.edgeB x y = true) : q.ne2 U = 0 := by
  rw [ne2, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ hxy ⟨hne, he⟩
  rw [Finset.mem_product] at hxy
  rw [hcl x (hU hxy.1) y (hU hxy.2) hne] at he
  exact absurd he (by simp)

private theorem ne2_sup {U C : Finset (Fin q.N)} (hU : C ⊆ U)
    (hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → q.edgeB x y = true) :
    q.ne2 U + C.card * (C.card - 1) ≤ U.card * (U.card - 1) := by
  have hsub : ((U ×ˢ U).filter fun p : Fin q.N × Fin q.N => p.1 ≠ p.2 ∧
      q.edgeB p.1 p.2 = false) ⊆ U.offDiag \ C.offDiag := by
    rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    simp only [Finset.mem_sdiff, Finset.mem_offDiag]
    refine ⟨⟨hp.1.1, hp.1.2, hp.2.1⟩, fun hc => ?_⟩
    rw [hcl x hc.1 y hc.2.1 hc.2.2] at hp
    exact absurd hp.2.2 (by simp)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.offDiag_mono hU), Finset.offDiag_card,
    Finset.offDiag_card] at h1
  have h2 : C.card ≤ U.card := Finset.card_le_card hU
  have e1 : U.card * U.card - U.card = U.card * (U.card - 1) := by
    rw [Nat.mul_sub_one]
  have e2 : C.card * C.card - C.card = C.card * (C.card - 1) := by
    rw [Nat.mul_sub_one]
  have h3 : C.card * (C.card - 1) ≤ U.card * (U.card - 1) := Nat.mul_le_mul h2 (by omega)
  unfold ne2
  omega

private theorem W_range : q.W = ((Finset.range q.RB).filter fun w => q.active w = true).card := by
  unfold W
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range]

variable (h : q.Ok)
include h

private theorem W_ge : q.RB ≤ q.W + q.N * q.N := by
  classical
  have hM : 0 < q.M := by have := h.facts.1; omega
  rw [W_eq h]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin q.N × Fin q.N × Fin q.M)))
    (fun s => q.active (q.slotS s) = true)
  have hall : (Finset.univ : Finset (Fin q.N × Fin q.N × Fin q.M)).card = q.RB := by
    simp [RB, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_assoc]
  have hB : (Finset.univ.filter fun s : Fin q.N × Fin q.N × Fin q.M =>
      ¬q.active (q.slotS s) = true).card ≤ q.N * q.N := by
    have := Finset.card_le_card_of_injOn (fun s : Fin q.N × Fin q.N × Fin q.M => (s.1, s.2.1))
      (s := Finset.univ.filter fun s : Fin q.N × Fin q.N × Fin q.M =>
        ¬q.active (q.slotS s) = true) (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr
          (Finset.mem_univ _)) (by
        intro s hs s' hs' e
        simp only [Prod.mk.injEq] at e
        rw [Finset.mem_coe, Finset.mem_filter] at hs hs'
        have hc := slotS_coords s
        have hc' := slotS_coords s'
        have h1 := hs.2
        have h2 := hs'.2
        simp only [active, hc.1, hc.2.1, hc.2.2, hc'.1, hc'.2.1, hc'.2.2, Bool.or_eq_true,
          decide_eq_true_eq, not_or, not_lt] at h1 h2
        have b1 := s.2.2.isLt
        have b2 := s'.2.2.isLt
        exact Prod.ext e.1 (Prod.ext e.2 (Fin.ext (by omega))))
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using this
  omega

private theorem K_facts : q.RA ≤ q.K ∧ q.RB ≤ q.K ∧ 3 * q.t + 1 + q.D ≤ q.K ∧
    2 * q.t + 3 ≤ q.K ∧ 1 ≤ q.t := by
  have h1 := h.1
  have h2 := h.2.1
  have h3 := h.2.2
  have hW := W_ge h
  have hMt : q.M ≤ q.t := (Ok.facts h).2.2.1
  have hNM : q.N ≤ q.M := (Ok.facts h).2.2.2.2.2.2.2.2.2.2
  have hM : q.M = 2 * (q.N * q.N) := rfl
  have hRA : q.RA = q.N * q.t := rfl
  have hRB : q.RB = q.N * q.N * q.M := rfl
  have hD : q.D = 2 * (q.N * q.M) := rfl
  have hK : q.K = q.t + q.W + q.M * q.κ * (q.κ - 1) - 1 := rfl
  have ht2 : q.t ≤ q.M * (q.N - 2) := Nat.mul_le_mul_left _ (by omega)
  have e1 : q.N * (q.M * (q.N - 2)) + 2 * (q.N * q.M) = q.N * q.N * q.M := by
    have : q.N - 2 + 2 = q.N := by omega
    calc q.N * (q.M * (q.N - 2)) + 2 * (q.N * q.M) = q.N * (q.M * (q.N - 2 + 2)) := by ring
      _ = q.N * q.N * q.M := by rw [this]; ring
  have e2 : q.N * q.t ≤ q.N * (q.M * (q.N - 2)) := Nat.mul_le_mul_left _ ht2
  have e3 : q.N * q.N ≤ q.N * q.M := Nat.mul_le_mul_left _ hNM
  have e4 : q.M * (q.N - 2) ≤ q.N * q.M := by
    calc q.M * (q.N - 2) ≤ q.M * q.N := Nat.mul_le_mul_left _ (by omega)
      _ = q.N * q.M := Nat.mul_comm _ _
  have e5 : 8 * (q.N * q.M) ≤ q.N * q.N * q.M := by
    calc 8 * (q.N * q.M) = 8 * q.N * q.M := by ring
      _ ≤ q.N * q.N * q.M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  have e6 : 64 ≤ q.N * q.M := by
    calc 64 = 8 * 8 := rfl
      _ ≤ q.N * q.M := Nat.mul_le_mul h1 (by omega)
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end Prm

namespace Prm

variable {q : Prm}

private theorem posF_props (π : Equiv.Perm (Fin q.N)) :
    (∀ u < q.N, q.posF π u < q.N) ∧
      (∀ u < q.N, ∀ u' < q.N, q.posF π u = q.posF π u' → u = u') ∧
      (∀ i < q.N, ∃ u < q.N, q.posF π u = i) := by
  refine ⟨fun u hu => by simp [posF, hu], fun u hu u' hu' e => ?_, fun i hi =>
    ⟨(π.symm ⟨i, hi⟩).val, (π.symm ⟨i, hi⟩).isLt, by simp [posF]⟩⟩
  simp only [posF, hu, hu', ↓reduceDIte] at e
  have := π.injective (Fin.ext e)
  simpa using this

private theorem card_prefix (π : Equiv.Perm (Fin q.N)) {j : ℕ} (hj : j < q.N) :
    (Finset.univ.filter fun u : Fin q.N => (π u).val < j).card = j := by
  have : (Finset.univ.filter fun u : Fin q.N => (π u).val < j).map π.toEmbedding =
      Finset.Iio ⟨j, hj⟩ := by
    ext i
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.apply_symm_apply, Finset.mem_Iio, Fin.lt_def]
  rw [← Finset.card_map, this, Fin.card_Iio]

variable (h : q.Ok)
include h

open Classical in
private theorem bag_card {C : Finset (Fin q.N)} {π : Equiv.Perm (Fin q.N)}
    (hC : C.card = q.κ) (hπ : ∀ u, (π u).val < q.κ ↔ u ∈ C)
    (hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → q.edgeB x y = true) {v : ℕ} (hv : v < q.nH) :
    ((Finset.univ : Finset (Fin q.inst.1)).filter fun x : Fin q.inst.1 =>
      q.bagP (q.posF π) v x.val).card ≤
      q.K := by
  classical
  obtain ⟨hpos, hinj, hsurj⟩ := posF_props π
  obtain ⟨hKA, hKB, hKblk, hKin, ht1⟩ := K_facts h
  obtain ⟨-, -, hMt, -, hRA4, -, hRB4, -, hD2, hP4, hNM⟩ := h.facts
  by_cases hvt : q.torso v
  · rcases (classify h hv).1 hvt with ⟨-, hrk, hvh⟩ | ⟨-, hrk, hvr⟩
    · obtain ⟨a, ha, rfl⟩ : ∃ a < q.RA, v = q.twinV a 0 := ⟨q.rk v, hrk, hvh⟩
      obtain ⟨hu, hr, -⟩ := twin_coords ha
      set j := q.posF π (a / q.t) with hj_def
      have hj : j < q.N := hpos _ hu
      obtain ⟨hkey, -⟩ := key_hub (pos := q.posF π) ha hpos
      rw [← hj_def] at hkey
      -- the core vertices of the bag: earlier hubs and roots of witnesses reaching block `j`
      let F1 := (Finset.univ : Finset (Fin q.inst.1)).filter fun x : Fin q.inst.1 =>
        (q.dec x.val).1 = 1 ∧
        (q.dec x.val).2.2 = 0 ∧ q.key (q.posF π) x.val < q.key (q.posF π) (q.twinV a 0)
      let F2 := (Finset.univ : Finset (Fin q.inst.1)).filter fun x : Fin q.inst.1 =>
        (q.dec x.val).1 = 2 ∧
        q.active (q.dec x.val).2.1 = true ∧ j ≤ q.far (q.posF π) (q.dec x.val).2.1
      have hsplit : ((Finset.univ : Finset (Fin q.inst.1)).filter fun x : Fin q.inst.1 =>
          q.bagP (q.posF π) (q.twinV a 0) x.val) ⊆ F1 ∪ F2 := by
        intro x hx
        rw [Finset.mem_filter, bagP_hub ha] at hx
        rw [Finset.mem_union]
        rcases hx.2 with hx' | hx'
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩)
      have hF1 : F1.card ≤ q.key (q.posF π) (q.twinV a 0) := by
        have := Finset.card_le_card_of_injOn (fun x : Fin q.inst.1 => q.key (q.posF π) x.val)
          (s := F1) (t := Finset.range (q.key (q.posF π) (q.twinV a 0))) (fun x hx => by
            rw [Finset.mem_coe, Finset.mem_filter] at hx
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hx.2.2.2)) (by
            intro x hx y hy e
            rw [Finset.mem_coe, Finset.mem_filter] at hx hy
            obtain ⟨hxt, hxl⟩ := (core_cases x.isLt).2 hx.2.1 hx.2.2.1
            obtain ⟨hyt, hyl⟩ := (core_cases y.isLt).2 hy.2.1 hy.2.2.1
            simp only at e
            rw [hxt, hyt, (key_hub hxl hpos).1, (key_hub hyl hpos).1] at e
            exact Fin.ext (by rw [hxt, hyt, key_inj hxl hyl hinj e]))
        simpa using this
      -- the witnesses touching the first `j` blocks only
      let Sj := Finset.univ.filter fun u : Fin q.N => (π u).val < j
      have hSj : Sj.card = j := card_prefix π hj
      let A := (Finset.range q.RB).filter fun w => q.active w = true
      have hA : A.card = q.W := (W_range).symm
      have hAs := Finset.card_filter_add_card_filter_not (s := A)
        (fun w => j ≤ q.far (q.posF π) w)
      have hF2 : F2.card ≤ (A.filter fun w => j ≤ q.far (q.posF π) w).card := by
        refine Finset.card_le_card_of_injOn (fun x : Fin q.inst.1 => (q.dec x.val).2.1) ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          obtain ⟨-, hxl⟩ := (core_cases x.isLt).1 hx.2.1
          rw [Finset.mem_coe]
          simp only [A, Finset.mem_filter, Finset.mem_range]
          exact ⟨⟨hxl, hx.2.2.1⟩, hx.2.2.2⟩
        · intro x hx y hy e
          rw [Finset.mem_coe, Finset.mem_filter] at hx hy
          obtain ⟨hxr, -⟩ := (core_cases x.isLt).1 hx.2.1
          obtain ⟨hyr, -⟩ := (core_cases y.isLt).1 hy.2.1
          simp only at e
          exact Fin.ext (by rw [hxr, hyr, e])
      have hIj : (Finset.univ.filter fun s : Fin q.N × Fin q.N × Fin q.M =>
          q.active (q.slotS s) = true ∧ s.1 ∈ Sj ∧ s.2.1 ∈ Sj).card ≤
          (A.filter fun w => ¬j ≤ q.far (q.posF π) w).card := by
        refine Finset.card_le_card_of_injOn q.slotS ?_ (fun s _ s' _ e => slotS_inj e)
        intro s hs
        rw [Finset.mem_coe, Finset.mem_filter] at hs
        obtain ⟨-, hact, h1, h2⟩ := hs
        simp only [Sj, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hc := slotS_coords s
        rw [Finset.mem_coe]
        simp only [A, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨slotS_lt s, hact⟩, ?_⟩
        simp only [far, hc.1, hc.2.1, posF, s.1.isLt, s.2.1.isLt, ↓reduceDIte, Fin.eta]
        omega
      have hin := inside_card_ge h Sj
      rw [hSj] at hin
      have hne : (j ≤ q.κ ∧ q.ne2 Sj = 0) ∨
          (q.κ < j ∧ q.ne2 Sj + q.κ * (q.κ - 1) ≤ j * (j - 1)) := by
        by_cases hjk : j ≤ q.κ
        · refine Or.inl ⟨hjk, ne2_sub (fun u hu => ?_) hcl⟩
          simp only [Sj, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact (hπ u).mp (by omega)
        · refine Or.inr ⟨by omega, ?_⟩
          have := ne2_sup (U := Sj) (fun u hu => ?_) hcl
          · rw [hC, hSj] at this
            exact this
          · simp only [Sj, Finset.mem_filter, Finset.mem_univ, true_and]
            have := (hπ u).mpr hu
            omega
      have hkey' := key_ineq (M := q.M) (t := q.t) (j := j) (ne := q.ne2 Sj) h.2.1 rfl
        (by have := h.2.2; have : 2 * q.N ≤ q.M := by
              have := Nat.mul_le_mul_right q.N (show 2 ≤ q.N by have := h.1; omega)
              unfold M; nlinarith
            omega) hne
      have hcard := (Finset.card_le_card hsplit).trans (Finset.card_union_le F1 F2)
      have hK : q.K + 1 = q.t + q.W + q.M * q.κ * (q.κ - 1) := by unfold K; omega
      rw [hkey] at hF1
      have hjt : j * q.t + a % q.t < j * q.t + q.t := by omega
      omega
    · obtain ⟨w, hw, rfl⟩ : ∃ w < q.RB, v = q.rootV w := ⟨q.rk v, hrk, hvr⟩
      have := Finset.card_le_card_of_injOn (fun x : Fin q.inst.1 => (q.dec x.val).2.1)
        (s := (Finset.univ : Finset (Fin q.inst.1)).filter fun x : Fin q.inst.1 =>
          q.bagP (q.posF π) (q.rootV w) x.val) (t := Finset.range w) (fun x hx => by
          rw [Finset.mem_coe, Finset.mem_filter, bagP_root hw] at hx
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr hx.2.2)) (by
          intro x hx y hy e
          rw [Finset.mem_coe, Finset.mem_filter, bagP_root hw] at hx hy
          obtain ⟨hxr, -⟩ := (core_cases x.isLt).1 hx.2.1
          obtain ⟨hyr, -⟩ := (core_cases y.isLt).1 hy.2.1
          simp only at e
          exact Fin.ext (by rw [hxr, hyr, e]))
      rw [Finset.card_range] at this
      omega
  · -- a vertex of a piece: a window of ranks and the core of its block
    let G1 := (Finset.univ : Finset (Fin q.inst.1)).filter fun x : Fin q.inst.1 =>
      q.pc x.val = q.pc v ∧ q.rk x.val < q.rk v ∧ q.rk v ≤ q.rk x.val + q.wd (q.pc v)
    let G2 := (Finset.univ : Finset (Fin q.inst.1)).filter fun x : Fin q.inst.1 =>
      q.iface (q.pc v) x.val
    have hsplit : ((Finset.univ : Finset (Fin q.inst.1)).filter fun x : Fin q.inst.1 =>
        q.bagP (q.posF π) v x.val) ⊆ G1 ∪ G2 := by
      intro x hx
      rw [Finset.mem_filter, bagP_low hvt] at hx
      rw [Finset.mem_union]
      rcases hx.2 with hx' | hx'
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩)
    have hG1 : G1.card ≤ q.wd (q.pc v) := by
      have := Finset.card_le_card_of_injOn (fun x : Fin q.inst.1 => q.rk x.val) (s := G1)
        (t := Finset.Ico (q.rk v - q.wd (q.pc v)) (q.rk v)) (fun x hx => by
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          rw [Finset.mem_coe, Finset.mem_Ico]
          dsimp only
          omega) (by
          intro x hx y hy e
          rw [Finset.mem_coe, Finset.mem_filter] at hx hy
          exact Fin.ext (eq_of_pc_rk h x.isLt y.isLt (by rw [hx.2.1, hy.2.1]) e))
      rw [Nat.card_Ico] at this
      omega
    have hcard := (Finset.card_le_card hsplit).trans (Finset.card_union_le G1 G2)
    rcases pc_cases h hv hvt with hc | hc | ⟨u, hu, hc⟩ | ⟨w, hw, hc⟩
    · have hG2 : G2 = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        rw [hc] at hx
        rcases hx with ⟨h2, -⟩ | ⟨h2, -⟩ <;> omega
      rw [hG2, Finset.card_empty] at hcard
      rw [hc, wd_0] at hG1
      omega
    · have hG2 : G2 = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        rw [hc] at hx
        rcases hx with ⟨h2, -⟩ | ⟨h2, -⟩ <;> omega
      rw [hG2, Finset.card_empty] at hcard
      rw [hc, wd_1] at hG1
      omega
    · -- the hubs of block `u` and the roots of the active witnesses on it
      let G2a := (Finset.univ : Finset (Fin q.inst.1)).filter fun x : Fin q.inst.1 =>
        (q.dec x.val).1 = 1 ∧ (q.dec x.val).2.2 = 0 ∧ (q.dec x.val).2.1 / q.t + 2 = 2 + u
      let G2b := (Finset.univ : Finset (Fin q.inst.1)).filter fun x : Fin q.inst.1 =>
        (q.dec x.val).1 = 2 ∧ q.active (q.dec x.val).2.1 = true ∧
          (q.sx (q.dec x.val).2.1 + 2 = 2 + u ∨ q.sy (q.dec x.val).2.1 + 2 = 2 + u)
      have hsub2 : G2 ⊆ G2a ∪ G2b := by
        intro x hx
        rw [Finset.mem_filter, hc] at hx
        rw [Finset.mem_union]
        rcases hx.2 with ⟨-, -, hx' | hx'⟩ | ⟨h2, -⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩)
        · omega
      have hGa : G2a.card ≤ q.t := by
        have := Finset.card_le_card_of_injOn (fun x : Fin q.inst.1 => (q.dec x.val).2.1 % q.t)
          (s := G2a) (t := Finset.range q.t) (fun x _ => Finset.mem_coe.mpr
            (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))) (by
            intro x hx y hy e
            rw [Finset.mem_coe, Finset.mem_filter] at hx hy
            obtain ⟨hxt, hxl⟩ := (core_cases x.isLt).2 hx.2.1 hx.2.2.1
            obtain ⟨hyt, hyl⟩ := (core_cases y.isLt).2 hy.2.1 hy.2.2.1
            simp only at e
            have ex := (twin_coords hxl).2.2
            have ey := (twin_coords hyl).2.2
            have e2 : (q.dec x.val).2.1 / q.t = (q.dec y.val).2.1 / q.t := by omega
            exact Fin.ext (by rw [hxt, hyt, ex, ey, e, e2]))
        simpa using this
      have hGb : G2b.card ≤ q.D := by
        have key (x : Fin q.inst.1) (hx : x ∈ G2b) : (q.dec x.val).2.1 < q.RB ∧
            q.blockOf (q.dec x.val).2.1 (if q.sx (q.dec x.val).2.1 = u then 0 else 1) = u := by
          rw [Finset.mem_filter] at hx
          obtain ⟨-, h2, -, h3⟩ := hx
          refine ⟨((core_cases x.isLt).1 h2).2, ?_⟩
          unfold blockOf
          by_cases h1 : q.sx (q.dec x.val).2.1 = u
          · simp only [h1, ↓reduceIte]
          · simp only [h1, ↓reduceIte, one_ne_zero]
            omega
        have := Finset.card_le_card_of_injOn (fun x : Fin q.inst.1 =>
            q.posOf (q.dec x.val).2.1 (if q.sx (q.dec x.val).2.1 = u then 0 else 1))
          (s := G2b) (t := Finset.Icc 1 q.D) (fun x hx => by
            obtain ⟨hw, -⟩ := key x hx
            obtain ⟨-, h1, h2, -⟩ := posOf_props h hw (show (if q.sx (q.dec x.val).2.1 = u
              then 0 else 1) < 2 by split_ifs <;> omega)
            exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h1, h2⟩)) (by
            intro x hx y hy e
            obtain ⟨hwx, hbx⟩ := key x hx
            obtain ⟨hwy, hby⟩ := key y hy
            have sx := (posOf_props h hwx (show (if q.sx (q.dec x.val).2.1 = u then 0 else 1) < 2
              by split_ifs <;> omega)).2.2.2.2
            have sy := (posOf_props h hwy (show (if q.sx (q.dec y.val).2.1 = u then 0 else 1) < 2
              by split_ifs <;> omega)).2.2.2.2
            rw [hbx] at sx
            rw [hby] at sy
            simp only at e
            rw [e] at sx
            have ew : (q.dec x.val).2.1 = (q.dec y.val).2.1 := sx.symm.trans sy
            rw [Finset.mem_coe, Finset.mem_filter] at hx hy
            obtain ⟨hxr, -⟩ := (core_cases x.isLt).1 hx.2.1
            obtain ⟨hyr, -⟩ := (core_cases y.isLt).1 hy.2.1
            exact Fin.ext (by rw [hxr, hyr, ew]))
        simpa using this
      have hG2 := (Finset.card_le_card hsub2).trans (Finset.card_union_le G2a G2b)
      rw [hc, wd_block hu] at hG1
      omega
    · have hsub2 : G2 ⊆ {⟨q.rootV w, rootV_lt hw⟩} := by
        intro x hx
        rw [Finset.mem_filter, hc] at hx
        rw [Finset.mem_singleton]
        rcases hx.2 with ⟨-, h2, -⟩ | ⟨-, h2, h3⟩
        · omega
        · obtain ⟨hxr, -⟩ := (core_cases x.isLt).1 h2
          exact Fin.ext (by rw [hxr]; congr 1; omega)
      have hG2 := (Finset.card_le_card hsub2)
      rw [Finset.card_singleton] at hG2
      rw [hc, wd_inact] at hG1
      omega

private theorem feasible_of_clique (U : Finset (Fin q.N)) (hU : U.card = q.κ)
    (hc : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → q.edgeB x y = true) : TreewidthFeasible q.inst := by
  classical
  obtain ⟨π, hπ⟩ := exists_order U
  rw [hU] at hπ
  obtain ⟨hpos, hinj, hsurj⟩ := posF_props π
  change TreewidthAtMost (Graph q.inst) q.K
  refine treewidthAtMost_of_rankedBags (fun v : Fin q.inst.1 => q.dv (q.posF π) v.val)
    (fun v : Fin q.inst.1 => (Finset.univ : Finset (Fin q.inst.1)).filter fun x : Fin q.inst.1 =>
      q.bagP (q.posF π) v.val x.val) (fun v => bag_card h hU hπ hc v.isLt) ?_ ?_
  · intro u v huv
    obtain ⟨i, hi, hv⟩ := (adj_inst h).mp huv
    rcases bag_edge (pos := q.posF π) h u.isLt hi with hb | hb
    · left
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hv]; exact hb⟩
    · right
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hv]; exact hb⟩
  · intro v
    rcases bag_parent h hpos hinj hsurj v.isLt with hn | ⟨p, hp, hdp, hsub⟩
    · left
      rw [Finset.filter_eq_empty_iff]
      intro x _
      exact hn x.val x.isLt
    · right
      refine ⟨⟨p, hp⟩, hdp, fun x hx => ?_⟩
      rw [Finset.mem_filter] at hx
      rcases hsub x.val x.isLt hx.2 with e | hb
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext e))
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)

end Prm
/-! ### Polynomial time -/

section Poly

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.BinaryNatArith
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.Karp Cslib.Complexity.Karp.UnaryGraph
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyDecode)

variable {f g : List Bool → ℕ} {b c : List Bool → Bool}

private theorem pAdd (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime fun s => f s + g s :=
  PolyTime.comp2 hf hg isPolyTime_natAdd

private theorem pSub (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime fun s => f s - g s :=
  PolyTime.comp2 hf hg isPolyTime_natSub

private theorem pMul (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime fun s => f s * g s :=
  PolyTime.comp2 hf hg isPolyTime_natMul

private theorem pDiv (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime fun s => f s / g s :=
  PolyTime.comp2 hf hg isPolyTime_natDiv

private theorem pMod (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime fun s => f s % g s :=
  PolyTime.comp2 hf hg isPolyTime_natMod

private theorem pLt (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => decide (f s < g s) :=
  PolyTime.comp2 hf hg isPolyTime_natLt

private theorem pLe (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => decide (f s ≤ g s) :=
  PolyTime.comp2 hf hg isPolyTime_natLe

private theorem pEq (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => decide (f s = g s) :=
  PolyTime.comp2 hf hg PolyRaw.natEq.isPolyTime

private theorem pIte (hb : IsPolyTime b) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => if b s then f s else g s :=
  PolyTime.ite hb hf hg

private theorem pOr (hb : IsPolyTime b) (hc : IsPolyTime c) : IsPolyTime fun s => b s || c s :=
  IsPolyTime.combine (· || ·) hb hc

private theorem pAnd (hb : IsPolyTime b) (hc : IsPolyTime c) : IsPolyTime fun s => b s && c s :=
  IsPolyTime.combine (· && ·) hb hc

private theorem pK (n : ℕ) : IsPolyTime fun _ : List Bool => n := PolyTime.const n

private theorem pMem {E : List Bool → List (ℕ × ℕ)} (hf : IsPolyTime f) (hg : IsPolyTime g)
    (hE : IsPolyTime fun s => bitEncode (E s)) : IsPolyTime fun s => decide ((f s, g s) ∈ E s) := by
  -- Compare the two entries of a query pair with those of a listed pair.
  let same : List Bool → List Bool → Bool := fun c e =>
    decide (Computability.decodeNat (firstFrame c) = Computability.decodeNat (firstFrame e) ∧
      Computability.decodeNat (afterFrame c) = Computability.decodeNat (afterFrame e))
  have hp : IsPolyTime fun s => same (firstFrame s) (afterFrame s) := by
    refine PolyTime.of_eq (IsPolyTime.combine (· && ·)
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame)))
      fun s => ?_
    simp [same]
  refine PolyTime.of_eq (polyAnyF hp (polyPack (hf.comp polyEncode) (hg.comp polyEncode)) hE)
    fun s => ?_
  simp only [Function.comp_apply]
  rw [anyF_decode (bitDecode_bitEncode (E s)) (Q := fun e => decide ((f s, g s) = e)) ?_]
  · apply Bool.eq_iff_iff.mpr
    simp
  · rintro y ⟨i, j⟩ hy
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hy
    change some (Computability.decodeNat (firstFrame y)) = some i at h₁
    change some (Computability.decodeNat (afterFrame y)) = some j at h₂
    apply Bool.eq_iff_iff.mpr
    simp [same, Option.some.inj h₁, Option.some.inj h₂, BinaryNatEncoding.bitEncode_nat,
      Computability.decode_encodeNat, Prod.mk.injEq]

-- The construction read off the input by three maps.
private def qq (N κ : List Bool → ℕ) (E : List Bool → List (ℕ × ℕ)) (s : List Bool) : Prm :=
  ⟨N s, κ s, E s⟩

variable {Q : List Bool → Prm} (hN : IsPolyTime fun s => (Q s).N) (hκ : IsPolyTime fun s => (Q s).κ)
  (hE : IsPolyTime fun s => bitEncode (Q s).es) (hW : IsPolyTime fun s => (Q s).W)

include hN in
private theorem p_M : IsPolyTime fun s => (Q s).M :=
  PolyTime.of_eq (pMul (pK 2) (pMul hN hN)) fun _ => rfl

include hN hκ in
private theorem p_t : IsPolyTime fun s => (Q s).t :=
  PolyTime.of_eq (pMul (p_M hN) (pSub (pMul (pK 2) hκ) (pK 1))) fun _ => rfl

include hN hκ in
private theorem p_RA : IsPolyTime fun s => (Q s).RA :=
  PolyTime.of_eq (pMul hN (p_t hN hκ)) fun _ => rfl

include hN in
private theorem p_RB : IsPolyTime fun s => (Q s).RB :=
  PolyTime.of_eq (pMul (pMul hN hN) (p_M hN)) fun _ => rfl

include hN in
private theorem p_D : IsPolyTime fun s => (Q s).D :=
  PolyTime.of_eq (pMul (pK 2) (pMul hN (p_M hN))) fun _ => rfl

variable {x y z : List Bool → ℕ} (hx : IsPolyTime x) (hy : IsPolyTime y) (hz : IsPolyTime z)

include hN hx in
private theorem p_sx : IsPolyTime fun s => (Q s).sx (x s) :=
  PolyTime.of_eq (pDiv hx (pMul hN (p_M hN))) fun _ => rfl

include hN hx in
private theorem p_sy : IsPolyTime fun s => (Q s).sy (x s) :=
  PolyTime.of_eq (pMod (pDiv hx (p_M hN)) hN) fun _ => rfl

include hN hx in
private theorem p_sc : IsPolyTime fun s => (Q s).sc (x s) :=
  PolyTime.of_eq (pMod hx (p_M hN)) fun _ => rfl

include hN hx hy hz in
private theorem p_slot : IsPolyTime fun s => (Q s).slot (x s) (y s) (z s) :=
  PolyTime.of_eq (pAdd (pMul (pAdd (pMul hx hN) hy) (p_M hN)) hz) fun _ => rfl

include hE hx hy in
private theorem p_edgeB : IsPolyTime fun s => (Q s).edgeB (x s) (y s) :=
  PolyTime.of_eq (pOr (pMem hx hy hE) (pMem hy hx hE)) fun s => by
    unfold Prm.edgeB
    by_cases h₁ : (x s, y s) ∈ (Q s).es <;> by_cases h₂ : (y s, x s) ∈ (Q s).es <;> simp [h₁, h₂]

include hN hE hx in
private theorem p_active : IsPolyTime fun s => (Q s).active (x s) :=
  PolyTime.of_eq (pOr (pOr (pEq (p_sx hN hx) (p_sy hN hx))
    (pLt (pAdd (p_sc hN hx) (pK 1)) (p_M hN)))
    (p_edgeB hE (p_sx hN hx) (p_sy hN hx))) fun _ => rfl



include hN hκ hW in
private theorem p_K : IsPolyTime fun s => (Q s).K :=
  PolyTime.of_eq (pSub (pAdd (pAdd (p_t hN hκ) hW) (pMul (pMul (p_M hN) hκ) (pSub hκ (pK 1))))
    (pK 1)) fun _ => rfl

include hN hκ hW in
private theorem p_P : IsPolyTime fun s => (Q s).P :=
  PolyTime.of_eq (pMul (pK 2) (pAdd (p_K hN hκ hW) (pK 2))) fun _ => rfl

include hN hκ hW in
private theorem p_wsz : IsPolyTime fun s => (Q s).wsz :=
  PolyTime.of_eq (pMul (pAdd (p_RA hN hκ) (p_RB hN)) (p_P hN hκ hW)) fun _ => rfl

include hN hκ in
private theorem p_tsz : IsPolyTime fun s => (Q s).tsz :=
  PolyTime.of_eq (pMul (p_RA hN hκ) (pAdd (p_D hN) (pK 1))) fun _ => rfl

include hN hκ hW hx hy in
private theorem p_wallV : IsPolyTime fun s => (Q s).wallV (x s) (y s) :=
  PolyTime.of_eq (pAdd (pMul hx (p_P hN hκ hW)) hy) fun _ => rfl

include hN hκ hW hx hy in
private theorem p_twinV : IsPolyTime fun s => (Q s).twinV (x s) (y s) :=
  PolyTime.of_eq (pAdd (pAdd (p_wsz hN hκ hW) (pMul hx (pAdd (p_D hN) (pK 1)))) hy) fun _ => rfl

include hN hκ hW hx in
private theorem p_rootV : IsPolyTime fun s => (Q s).rootV (x s) :=
  PolyTime.of_eq (pAdd (pAdd (p_wsz hN hκ hW) (p_tsz hN hκ)) hx) fun _ => rfl

include hN hκ hW hx hy in
private theorem p_spineV : IsPolyTime fun s => (Q s).spineV (x s) (y s) :=
  PolyTime.of_eq (pAdd (pAdd (pAdd (pAdd (p_wsz hN hκ hW) (p_tsz hN hκ)) (p_RB hN))
    (pMul hx (pAdd (p_t hN hκ) (pK 1)))) hy) fun _ => rfl

include hN hκ hW hx in
private theorem p_kind : IsPolyTime fun s => ((Q s).dec (x s)).1 := by
  have h1 := p_wsz hN hκ hW
  have h2 := pAdd h1 (p_tsz hN hκ)
  refine PolyTime.of_eq (pIte (pLt hx h1) (pK 0) (pIte (pLt hx h2) (pK 1)
    (pIte (pLt hx (pAdd h2 (p_RB hN))) (pK 2) (pK 3)))) fun s => ?_
  simp only [Prm.dec, decide_eq_true_eq]
  split_ifs <;> rfl

include hN hκ hW hx in
private theorem p_fst : IsPolyTime fun s => ((Q s).dec (x s)).2.1 := by
  have h1 := p_wsz hN hκ hW
  have h2 := pAdd h1 (p_tsz hN hκ)
  have h3 := pAdd h2 (p_RB hN)
  refine PolyTime.of_eq (pIte (pLt hx h1) (pDiv hx (p_P hN hκ hW))
    (pIte (pLt hx h2) (pDiv (pSub hx h1) (pAdd (p_D hN) (pK 1)))
    (pIte (pLt hx h3) (pSub (pSub hx h1) (p_tsz hN hκ))
      (pDiv (pSub (pSub (pSub hx h1) (p_tsz hN hκ)) (p_RB hN))
        (pAdd (p_t hN hκ) (pK 1)))))) fun s => ?_
  simp only [Prm.dec, decide_eq_true_eq]
  split_ifs <;> rfl

include hN hκ hW hx in
private theorem p_snd : IsPolyTime fun s => ((Q s).dec (x s)).2.2 := by
  have h1 := p_wsz hN hκ hW
  have h2 := pAdd h1 (p_tsz hN hκ)
  have h3 := pAdd h2 (p_RB hN)
  refine PolyTime.of_eq (pIte (pLt hx h1) (pMod hx (p_P hN hκ hW))
    (pIte (pLt hx h2) (pMod (pSub hx h1) (pAdd (p_D hN) (pK 1)))
    (pIte (pLt hx h3) (pK 0)
      (pMod (pSub (pSub (pSub hx h1) (p_tsz hN hκ)) (p_RB hN))
        (pAdd (p_t hN hκ) (pK 1)))))) fun s => ?_
  simp only [Prm.dec, decide_eq_true_eq]
  split_ifs <;> rfl

include hN hκ hx in
private theorem p_up : IsPolyTime fun s => (Q s).up (x s) := by
  have h1 := pAdd hx (pK 1)
  refine PolyTime.of_eq (pIte (pEq h1 (p_RA hN hκ)) (pK 0)
    (pIte (pEq h1 (pAdd (p_RA hN hκ) (p_RB hN))) (p_RA hN hκ) h1)) fun s => ?_
  simp only [Prm.up, decide_eq_true_eq]

include hN hκ hx in
private theorem p_dn : IsPolyTime fun s => (Q s).dn (x s) := by
  refine PolyTime.of_eq (pIte (pEq hx (pK 0)) (pSub (p_RA hN hκ) (pK 1))
    (pIte (pEq hx (p_RA hN hκ)) (pSub (pAdd (p_RA hN hκ) (p_RB hN)) (pK 1))
      (pSub hx (pK 1)))) fun s => ?_
  simp only [Prm.dn, decide_eq_true_eq]

include hN hκ hW hx in
private theorem p_hub : IsPolyTime fun s => (Q s).hub (x s) := by
  refine PolyTime.of_eq (pIte (pLt hx (p_RA hN hκ)) (p_twinV hN hκ hW hx (pK 0))
    (p_rootV hN hκ hW (pSub hx (p_RA hN hκ)))) fun s => ?_
  simp only [Prm.hub, decide_eq_true_eq]

include hN hκ hx in
private theorem p_partner : IsPolyTime fun s => (Q s).partner (x s) := by
  have ht := p_t hN hκ
  have h2 := pDiv ht (pK 2)
  refine PolyTime.of_eq (pIte (pLt (pMod hx ht) h2) (pAdd hx h2) (pSub hx h2)) fun s => ?_
  simp only [Prm.partner, decide_eq_true_eq]

include hN hκ hx in
private theorem p_partnerS : IsPolyTime fun s => (Q s).partnerS (x s) := by
  have h2 := pDiv (p_t hN hκ) (pK 2)
  refine PolyTime.of_eq (pIte (pLe hx h2) (pAdd hx h2) (pSub hx h2)) fun s => ?_
  simp only [Prm.partnerS, decide_eq_true_eq]

include hN hx in
private theorem p_endAt : IsPolyTime fun s => (Q s).endAt (x s) :=
  PolyTime.of_eq (pDiv (pSub hx (pK 1)) (pMul hN (p_M hN))) fun _ => rfl

include hN hx hy in
private theorem p_slotAt : IsPolyTime fun s => (Q s).slotAt (x s) (y s) := by
  have hk := pSub hy (pK 1)
  have ho := pMod (pDiv hk (p_M hN)) hN
  have hc := pMod hk (p_M hN)
  refine PolyTime.of_eq (pIte (pEq (p_endAt hN hy) (pK 0)) (p_slot hN hx ho hc)
    (p_slot hN ho hx hc)) fun s => ?_
  simp only [Prm.slotAt, decide_eq_true_eq]

include hN hx hy in
private theorem p_blockOf : IsPolyTime fun s => (Q s).blockOf (x s) (y s) := by
  refine PolyTime.of_eq (pIte (pEq hy (pK 0)) (p_sx hN hx) (p_sy hN hx)) fun s => ?_
  simp only [Prm.blockOf, decide_eq_true_eq]

include hN hx hy in
private theorem p_posOf : IsPolyTime fun s => (Q s).posOf (x s) (y s) := by
  refine PolyTime.of_eq (pAdd (pAdd (pK 1) (pMul (pAdd (pMul hy hN)
    (pIte (pEq hy (pK 0)) (p_sy hN hx) (p_sx hN hx))) (p_M hN))) (p_sc hN hx))
    fun s => ?_
  simp only [Prm.posOf, decide_eq_true_eq]

include hN hκ hE hW hx hy in
private theorem p_crossT : IsPolyTime fun s => (Q s).crossT (x s) (y s) := by
  have ht := p_t hN hκ
  have hsl := p_slotAt hN (pDiv hx ht) hy
  refine PolyTime.of_eq (pIte (p_active hN hE hsl)
    (p_spineV hN hκ hW (pAdd (pMul (pK 2) hsl) (p_endAt hN hy)) (pAdd (pMod hx ht) (pK 1)))
    (p_twinV hN hκ hW (p_partner hN hκ hx) hy)) fun s => ?_
  simp only [Prm.crossT]

include hN hκ hE hW hx hy in
private theorem p_crossS : IsPolyTime fun s => (Q s).crossS (x s) (y s) := by
  have hw := pDiv hx (pK 2)
  have he := pMod hx (pK 2)
  refine PolyTime.of_eq (pIte (p_active hN hE hw)
    (p_twinV hN hκ hW (pAdd (pMul (p_blockOf hN hw he) (p_t hN hκ)) (pSub hy (pK 1)))
      (p_posOf hN hw he))
    (p_spineV hN hκ hW hx (p_partnerS hN hκ hy))) fun s => ?_
  simp only [Prm.crossS]

include hN hκ hW hx hy hz in
private theorem p_wallNbr : IsPolyTime fun s => (Q s).wallNbr (x s) (y s) (z s) := by
  have hP := p_P hN hκ hW
  have hup := p_up hN hκ hx
  have hdn := p_dn hN hκ hx
  refine PolyTime.of_eq (pIte (pEq hz (pK 0))
    (pIte (pEq hy (pK 0)) (p_wallV hN hκ hW hdn (pK 0)) (p_wallV hN hκ hW hx (pSub hy (pK 1))))
    (pIte (pEq hz (pK 1))
      (pIte (pEq (pAdd hy (pK 1)) hP) (p_hub hN hκ hW hx) (p_wallV hN hκ hW hx (pAdd hy (pK 1))))
      (pIte (pEq hy (pK 0)) (p_wallV hN hκ hW hup (pK 0))
        (pIte (pEq (pMod hy (pK 2)) (pMod hx (pK 2))) (p_wallV hN hκ hW hup hy)
          (p_wallV hN hκ hW hdn hy))))) fun s => ?_
  simp only [Prm.wallNbr, decide_eq_true_eq]

include hN hκ hE hW hx hy hz in
private theorem p_twinNbr : IsPolyTime fun s => (Q s).twinNbr (x s) (y s) (z s) := by
  have hD := p_D hN
  refine PolyTime.of_eq (pIte (pEq hz (pK 0))
    (pIte (pEq hy (pK 0)) (p_wallV hN hκ hW hx (pSub (p_P hN hκ hW) (pK 1)))
      (p_twinV hN hκ hW hx (pSub hy (pK 1))))
    (pIte (pEq hz (pK 1))
      (pIte (pEq hy hD) (p_twinV hN hκ hW hx (pK 0)) (p_twinV hN hκ hW hx (pAdd hy (pK 1))))
      (pIte (pEq hy (pK 0)) (p_twinV hN hκ hW hx hD) (p_crossT hN hκ hE hW hx hy)))) fun s => ?_
  simp only [Prm.twinNbr, decide_eq_true_eq]

include hN hκ hW hx hz in
private theorem p_rootNbr : IsPolyTime fun s => (Q s).rootNbr (x s) (z s) := by
  refine PolyTime.of_eq (pIte (pEq hz (pK 0))
    (p_wallV hN hκ hW (pAdd (p_RA hN hκ) hx) (pSub (p_P hN hκ hW) (pK 1)))
    (pIte (pEq hz (pK 1)) (p_spineV hN hκ hW (pMul (pK 2) hx) (pK 0))
      (p_spineV hN hκ hW (pAdd (pMul (pK 2) hx) (pK 1)) (pK 0)))) fun s => ?_
  simp only [Prm.rootNbr, decide_eq_true_eq]

include hN hκ hE hW hx hy hz in
private theorem p_spineNbr : IsPolyTime fun s => (Q s).spineNbr (x s) (y s) (z s) := by
  have ht := p_t hN hκ
  refine PolyTime.of_eq (pIte (pEq hz (pK 0))
    (pIte (pEq hy (pK 0)) (p_rootV hN hκ hW (pDiv hx (pK 2)))
      (p_spineV hN hκ hW hx (pSub hy (pK 1))))
    (pIte (pEq hz (pK 1))
      (pIte (pEq hy ht) (p_spineV hN hκ hW hx (pK 0)) (p_spineV hN hκ hW hx (pAdd hy (pK 1))))
      (pIte (pEq hy (pK 0)) (p_spineV hN hκ hW hx ht) (p_crossS hN hκ hE hW hx hy)))) fun s => ?_
  simp only [Prm.spineNbr, decide_eq_true_eq]

include hN hκ hE hW hx hz in
private theorem p_nbr : IsPolyTime fun s => (Q s).nbr (x s) (z s) := by
  have hk := p_kind hN hκ hW hx
  have h1 := p_fst hN hκ hW hx
  have h2 := p_snd hN hκ hW hx
  refine PolyTime.of_eq (pIte (pEq hk (pK 0)) (p_wallNbr hN hκ hW h1 h2 hz)
    (pIte (pEq hk (pK 1)) (p_twinNbr hN hκ hE hW h1 h2 hz)
      (pIte (pEq hk (pK 2)) (p_rootNbr hN hκ hW h1 hz) (p_spineNbr hN hκ hE hW h1 h2 hz))))
    fun s => ?_
  simp only [Prm.nbr, decide_eq_true_eq]

include hN hκ hE hW hx hy in
private theorem p_link : IsPolyTime fun s => (Q s).link (x s) (y s) :=
  PolyTime.of_eq (pAnd (pLt hx hy) (pOr (pOr (pEq hy (p_nbr hN hκ hE hW hx (pK 0)))
    (pEq hy (p_nbr hN hκ hE hW hx (pK 1)))) (pEq hy (p_nbr hN hκ hE hW hx (pK 2))))) fun _ => rfl


/-! ### The reduction -/

variable {N κ : List Bool → ℕ} {E : List Bool → List (ℕ × ℕ)}

private theorem length_flatMap_ite (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).flatMap fun w => if p w then [true] else []).length =
      ((List.range n).filter p).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.filter_append, List.length_append, ih,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons, List.filter_nil]
    cases p n <;> rfl

private theorem u_W (hN : Unary N) (hE : IsPolyTime fun s => bitEncode (E s)) :
    Unary fun s => (qq N κ E s).W := by
  have hNb := polyDecode hN.binary
  have hRB : Unary fun s => (qq N κ E s).RB := (hN.mul hN).mul ((Unary.const 2).mul (hN.mul hN))
  have ha := p_active (Q := fun y => qq N κ E (afterFrame y)) (hN := polyAfterFrame.comp hNb)
    (hE := polyAfterFrame.comp hE) (x := fun y => (firstFrame y).length)
    (hx := polyDecode (Unary.length polyFirstFrame).binary)
  have h := Unary.length (polyRange hRB
    (f := fun x w => if (qq N κ E x).active w then [true] else []) (polyIte ha (polyConst [true])
      (polyConst [])))
  unfold Unary at h ⊢
  exact PolyTime.of_eq h fun s => by beta_reduce; rw [length_flatMap_ite]; rfl

private theorem nH_eq (q : Prm) {k : ℕ} (hN : 1 ≤ q.N) (hκ : q.κ = k + 2) :
    q.nH = (q.RA + q.RB) * (2 * (q.M * (2 * k + 3) + q.W + q.M * (k + 2) * (k + 1) + 1)) +
      q.RA * (q.D + 1) + q.RB + 2 * q.RB * (q.M * (2 * k + 3) + 1) ∧
    q.RA = q.N * (q.M * (2 * k + 3)) := by
  have ht : q.t = q.M * (2 * k + 3) := by
    unfold Prm.t
    rw [hκ, show 2 * (k + 2) - 1 = 2 * k + 3 by omega]
  have hM : 1 ≤ q.M := by
    have : 1 ≤ q.N * q.N := Nat.one_le_iff_ne_zero.mpr (by positivity)
    unfold Prm.M
    omega
  have h1 : 1 ≤ q.M * (2 * k + 3) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hK : q.K + 2 = q.M * (2 * k + 3) + q.W + q.M * (k + 2) * (k + 1) + 1 := by
    unfold Prm.K
    rw [ht, hκ, show k + 2 - 1 = k + 1 by omega]
    omega
  refine ⟨?_, by unfold Prm.RA; rw [ht]⟩
  unfold Prm.nH Prm.wsz Prm.tsz Prm.P
  rw [hK, ht]

private def nOf (x : List Bool) : ℕ := (firstFrame (header (afterFrame (header x)))).length
private def kOf (x : List Bool) : ℕ := (firstFrame (header x)).length
private def k₂Of (x : List Bool) : ℕ := (firstFrame (header x)).tail.tail.length

private theorem inst_edges (q : Prm) :
    bitEncode q.inst.2.1 = (List.range q.nH).flatMap fun a =>
      (List.range q.nH).flatMap fun b => if q.link a b then delimit (bitEncode (a, b)) else [] := by
  change bitEncode (((List.range q.nH).product (List.range q.nH)).filter
    fun e => q.link e.1 e.2) = _
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.product,
    List.map_eq_flatMap, List.filter_flatMap, List.flatMap_assoc, List.filter_singleton,
    Bool.cond_eq_ite, apply_ite (List.flatMap _), List.flatMap_singleton, List.flatMap_nil]

private theorem p_inst {n k : List Bool → ℕ} (hn : Unary n) (hk : Unary k)
    (hE : IsPolyTime fun s => bitEncode (E s)) :
    IsPolyTime fun s => bitEncode (qq (fun s => 2 * n s + 8) (fun s => k s + 2) E s).inst := by
  have hNu : Unary fun s => 2 * n s + 8 := ((Unary.const 2).mul hn).add (Unary.const 8)
  have hκu : Unary fun s => k s + 2 := hk.add (Unary.const 2)
  have hWu := u_W (κ := fun s => k s + 2) hNu hE
  have hNb := polyDecode hNu.binary
  have hκb := polyDecode hκu.binary
  have hWb := polyDecode hWu.binary
  have hM : Unary fun s => 2 * ((2 * n s + 8) * (2 * n s + 8)) := (Unary.const 2).mul (hNu.mul hNu)
  have ht : Unary fun s => 2 * ((2 * n s + 8) * (2 * n s + 8)) * (2 * k s + 3) :=
    hM.mul (((Unary.const 2).mul hk).add (Unary.const 3))
  have hRA := hNu.mul ht
  have hRB := (hNu.mul hNu).mul hM
  have hD := (Unary.const 2).mul (hNu.mul hM)
  have hP := (Unary.const 2).mul ((((ht.add hWu).add
    ((hM.mul hκu).mul (hk.add (Unary.const 1)))).add (Unary.const 1)))
  have hnH0 := (((hRA.add hRB).mul hP).add (hRA.mul (hD.add (Unary.const 1)))).add hRB |>.add
    (((Unary.const 2).mul hRB).mul (ht.add (Unary.const 1)))
  have hnH : Unary fun s => (qq (fun s => 2 * n s + 8) (fun s => k s + 2) E s).nH := by
    unfold Unary at hnH0 ⊢
    refine PolyTime.of_eq hnH0 fun s => ?_
    obtain ⟨h1, h2⟩ := nH_eq (qq (fun s => 2 * n s + 8) (fun s => k s + 2) E s) (k := k s)
      (by change 1 ≤ 2 * n s + 8; omega) rfl
    beta_reduce
    rw [h1, h2]
    rfl
  have hK := p_K (Q := qq (fun s => 2 * n s + 8) (fun s => k s + 2) E) hNb hκb hWb
  have he : IsPolyTime fun s =>
      bitEncode (qq (fun s => 2 * n s + 8) (fun s => k s + 2) E s).inst.2.1 := by
    simp only [inst_edges]
    refine polyRange hnH (f := fun x a =>
      (List.range (qq (fun s => 2 * n s + 8) (fun s => k s + 2) E x).nH).flatMap fun b =>
        if (qq (fun s => 2 * n s + 8) (fun s => k s + 2) E x).link a b then
          delimit (bitEncode (a, b)) else []) ?_
    refine polyRange hnH.lift (f := fun y b =>
      if (qq (fun s => 2 * n s + 8) (fun s => k s + 2) E (afterFrame y)).link
          (firstFrame y).length b then
        delimit (bitEncode ((firstFrame y).length, b)) else []) ?_
    have ha := polyDecode (Unary.length (polyAfterFrame.comp polyFirstFrame)).binary
    have hb := polyDecode (Unary.length polyFirstFrame).binary
    have h2 : ∀ {g : List Bool → ℕ}, IsPolyTime g →
        IsPolyTime fun z => g (afterFrame (afterFrame z)) :=
      fun hg => (polyAfterFrame.comp polyAfterFrame).comp hg
    have hl := p_link (Q := fun z => qq (fun s => 2 * n s + 8) (fun s => k s + 2) E
      (afterFrame (afterFrame z))) (h2 hNb) (h2 hκb) ((polyAfterFrame.comp polyAfterFrame).comp hE)
      (h2 hWb) ha hb
    exact polyIte hl (((PolyTime.pair ha hb).comp polyEncode).comp polyDelimit) (polyConst [])
  refine PolyTime.of_eq (polyPack hnH.binary (polyPack he (hK.comp polyEncode))) fun s => ?_
  rw [show (qq (fun s => 2 * n s + 8) (fun s => k s + 2) E s).inst =
      ((qq (fun s => 2 * n s + 8) (fun s => k s + 2) E s).nH,
        (qq (fun s => 2 * n s + 8) (fun s => k s + 2) E s).inst.2.1,
        (qq (fun s => 2 * n s + 8) (fun s => k s + 2) E s).K) from rfl,
    PolyTime.bitEncode_pair, PolyTime.bitEncode_pair]
  rfl

private def params (x : List Bool) : Prm :=
  qq (fun s => 2 * nOf s + 8) (fun s => k₂Of s + 2) Cslib.Complexity.Karp.UnaryGraph.sourceEdges x

-- Malformed inputs and inputs asking for more vertices than the graph has.
private def rejects (x : List Bool) : Bool := (cliqueToDensest x).isEmpty || decide (nOf x < kOf x)

-- The graph with no vertices answers a request for at most one vertex.
private def target (x : List Bool) : TreewidthInstance :=
  if kOf x ≤ 1 then (0, [], 0) else (params x).inst

private def toCubic (x : List Bool) : List Bool := if rejects x then [] else bitEncode (target x)

private theorem toCubic_poly : IsPolyTime toCubic := by
  have hh : IsPolyTime header := polyScan _ _ _
  have hn : Unary nOf :=
    Unary.length (((hh.comp polyAfterFrame).comp hh).comp polyFirstFrame)
  have hk : Unary kOf := Unary.length (hh.comp polyFirstFrame)
  have hk2 : Unary k₂Of := Unary.length (((hh.comp polyFirstFrame).comp polyTail).comp polyTail)
  have hlt : IsPolyTime fun x => decide (nOf x < kOf x) :=
    PolyTime.of_eq (Unary.le (hn.add (Unary.const 1)) hk) fun x => by
      simp only [decide_eq_decide]
      omega
  have hinst := p_inst hn hk2 polySourceEdges
  refine PolyTime.of_eq (polyIte (pOr (isPolyTime_cliqueToDensest.comp polyIsEmpty) hlt)
    (polyConst []) (polyIte (Unary.le hk (Unary.const 1))
      (polyConst (bitEncode ((0, [], 0) : TreewidthInstance))) hinst)) fun x => ?_
  simp only [toCubic, rejects, target, Function.comp_apply, params, decide_eq_true_eq]
  split_ifs <;> simp_all


/-! ### Correctness of the reduction -/

private theorem header_encodeKG (k n : ℕ) (bits : List Bool) :
    kOf (encodeKG k n bits) = k ∧ nOf (encodeKG k n bits) = n ∧
      k₂Of (encodeKG k n bits) = k - 2 := by
  simp [kOf, nOf, k₂Of, encodeKG, header_unary, firstFrame_delimit, afterFrame_delimit]
  omega

private theorem decision_no : treewidthCubicDec [] = false := rfl

private theorem decision_yes :
    treewidthCubicDec (bitEncode ((0, [], 0) : TreewidthInstance)) = true := by
  simp only [treewidthCubicDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [WellFormed], fun v => Fin.elim0 v⟩, ?_⟩
  exact ⟨1, ⊥, fun _ => ∅, ⟨SimpleGraph.IsTree.of_subsingleton, fun v => Fin.elim0 v,
    fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩, by simp⟩

private theorem decision_inst {q : Prm} (h : q.Ok) :
    treewidthCubicDec (bitEncode q.inst) = true ↔
      ∃ U : Finset (Fin q.N), U.card = q.κ ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → q.edgeB x y = true := by
  simp only [treewidthCubicDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right (Prm.cubic_inst h)]
  exact ⟨Prm.clique_of_feasible h, fun ⟨U, hU, hc⟩ => Prm.feasible_of_clique h U hU hc⟩

private theorem adjBits_comm (n : ℕ) (bits : List Bool) (a b : ℕ) :
    adjBits n bits a b = adjBits n bits b a := by
  simp [adjBits, min_comm, max_comm]

-- An edge of the instance graph on the source vertices.
private theorem edgeB_iff {N k n : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    {a b : ℕ} (hab : a ≠ b) :
    (⟨N, k, edgesOfBits n bits⟩ : Prm).edgeB a b = true ↔
      a < n ∧ b < n ∧ adjBits n bits a b = true := by
  simp only [Prm.edgeB, decide_eq_true_eq]
  constructor
  · rintro (he | he)
    · have hi := edge_increasing he
      exact ⟨hi.1.trans hi.2, hi.2, (mem_edgesOfBits hb hi.1).mp he⟩
    · have hi := edge_increasing he
      exact ⟨hi.2, hi.1.trans hi.2, (adjBits_comm ..).trans ((mem_edgesOfBits hb hi.1).mp he)⟩
  · rintro ⟨-, -, hadj⟩
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact .inl ((mem_edgesOfBits hb hlt).mpr hadj)
    · exact .inr ((mem_edgesOfBits hb hlt).mpr ((adjBits_comm ..).trans hadj))

private theorem source_clique {N k n : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    (hk : 2 ≤ k) (hn : n ≤ N) :
    (∃ U : Finset (Fin N), U.card = k ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (⟨N, k, edgesOfBits n bits⟩ : Prm).edgeB x y = true) ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  classical
  constructor
  · rintro ⟨U, hU, hc⟩
    have hbound (a : Fin N) (ha : a ∈ U) : a.val < n := by
      obtain ⟨b, hb', hba⟩ := Finset.exists_mem_ne (s := U) (by omega : 1 < U.card) a
      have hne : a.val ≠ b.val := fun h => hba (Fin.ext h).symm
      exact ((edgeB_iff hb hne).mp (hc a ha b hb' (Ne.symm hba))).1
    let e : U ↪ Fin n :=
      ⟨fun a => ⟨a.val.val, hbound a.val a.property⟩,
        fun _ _ h => Subtype.ext (Fin.ext (congrArg (@Fin.val n) h))⟩
    refine ⟨U.attach.map e, ⟨?_, by simpa using hU⟩⟩
    intro a ha b hb' hne
    obtain ⟨a', _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', _, rfl⟩ := Finset.mem_map.mp hb'
    have hv : a'.val.val ≠ b'.val.val := fun h => hne (Fin.ext h)
    exact ⟨hne, ((edgeB_iff hb hv).mp (hc _ a'.property _ b'.property
      (fun h => hv (congrArg Fin.val h)))).2.2⟩
  · rintro ⟨s, hs⟩
    refine ⟨s.map (Fin.castLEEmb hn), by simpa using hs.card_eq, ?_⟩
    intro a ha b hb' hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb'', rfl⟩ := Finset.mem_map.mp hb'
    have hne : a' ≠ b' := fun h => hab (h ▸ rfl)
    have hv : a'.val ≠ b'.val := fun h => hne (Fin.ext h)
    simpa using (edgeB_iff hb hv).mpr ⟨a'.isLt, b'.isLt, (hs.isClique ha' hb'' hne).2⟩

private theorem toCubic_correct (x : List Bool) : cliqueDec x = treewidthCubicDec (toCubic x) := by
  cases hd : decodeKG x with
  | none =>
    change kgDec (fun _ k G => ∃ s, G.IsNClique k s) x = _
    rw [kgDec_of_decodeKG_eq_none hd]
    simpa [toCubic, rejects, cliqueToDensest, hd] using decision_no.symm
  | some i =>
    obtain ⟨k, n, bits⟩ := i
    obtain rfl := decodeKG_eq_some_iff.mp hd
    rw [Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true]
    obtain ⟨hk, hn, hk2⟩ := header_encodeKG k n bits
    by_cases hb : bits.length = (pairs n).length
    · have hcode : cliqueToDensest (encodeKG k n bits) =
          bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by
        simp [cliqueToDensest, hb]
      have hne : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
        rw [hcode, PolyRaw.encode_pair]
        cases bitEncode n <;> rfl
      simp only [hb, true_and, toCubic, rejects, target, hk, hn, hne, Bool.false_or]
      by_cases hkn : n < k
      · simp only [hkn, decide_true, ite_true, decision_no, Bool.false_eq_true, iff_false]
        rintro ⟨s, hs⟩
        have hc : s.card ≤ n := by simpa using s.card_le_univ
        rw [hs.card_eq] at hc
        omega
      · simp only [hkn, decide_false, Bool.false_eq_true, ite_false]
        by_cases hk1 : k ≤ 1
        · simp only [hk1, ↓reduceIte, decision_yes, iff_true]
          obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
            (s := (Finset.univ : Finset (Fin n))) (by simpa using Nat.le_of_not_gt hkn)
          exact ⟨s, ⟨fun a ha b hb hne =>
            (hne (Finset.card_le_one_iff.mp (hs.symm ▸ hk1) ha hb)).elim, hs⟩⟩
        · simp only [hk1, ↓reduceIte]
          have hp : params (encodeKG k n bits) = ⟨2 * n + 8, k, edgesOfBits n bits⟩ := by
            simp only [params, qq, hn, hk2, sourceEdges, decodeKG_encodeKG, hb, ite_true]
            congr 1
            omega
          have hok : (⟨2 * n + 8, k, edgesOfBits n bits⟩ : Prm).Ok :=
            ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
          rw [hp, decision_inst hok]
          exact (source_clique (N := 2 * n + 8) (k := k) hb (by omega) (by omega)).symm
    · simp [hb, toCubic, rejects, cliqueToDensest, decision_no]

end Poly


/-- **SAT reduces to TREEWIDTH OF CUBIC GRAPHS.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Bodlaender et al. (2025), Theorem 4.1. -/
public theorem satDec_polyManyOneRed_treewidthCubic :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec treewidthCubicDec :=
  ⟨toCubic ∘ Cslib.Complexity.Karp.reduceClique,
    Cslib.Complexity.Karp.isPolyTime_reduceClique.comp toCubic_poly, fun x =>
      (Cslib.Complexity.Karp.satDec_eq_cliqueDec_reduceClique x).trans
        (toCubic_correct (Cslib.Complexity.Karp.reduceClique x))⟩

end MetaMathlibExt.Complexity.NPComplete.TreewidthCubic
