/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthHamiltonianDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Combinatorics.SimpleGraph.TreeHelly
import MathlibExt.Combinatorics.SimpleGraph.Ore
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to TREEWIDTH on Hamiltonian graphs

Pad Karp's graph to `N` vertices, the length of its encoding. This gives `N > k` even on the
fixed no-instance for malformed input. Forbid every pair starting at a padding vertex and
every increasing pair absent from the edge list.

The reduction uses two cliques. The first has `2Wk + 1` copies of each vertex, the second has
`W = N² + 1` witnesses for each ordered pair. The witnesses touch both endpoint blocks, and
one witness of each forbidden pair touches every block. Each vertex has a neighbor in the
opposite clique, so Ore's theorem gives a Hamiltonian cycle.

Starting at a bag containing all witnesses, order the vertex blocks by the depth at which all
their copies have appeared. At the next block after a prefix of size `s`, a bag must hold all
`s + 1` blocks and all witnesses except possibly those internal to the prefix. The block sizes
make this bound peak at `k`, where there is no room for even one forbidden pair. Conversely,
starting with a clique of size `k` gives a path decomposition within the bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthHamiltonian

open SimpleGraph Finset Treewidth
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private def weight (N : ℕ) := N * N + 1
private def copies (N k : ℕ) := 2 * weight N * k + 1
private def bound (N k : ℕ) := N * N * weight N + weight N * k * k + k + 2 * weight N * k

private abbrev Block (N k : ℕ) := Fin N × Fin (copies N k)
private abbrev Token (N : ℕ) := (Fin N × Fin N) × Fin (weight N)
private abbrev Vertex (N k : ℕ) := Block N k ⊕ Token N

variable {N k : ℕ} (Q : Fin N → Fin N → Prop)

private def forced (t : Token N) : Prop := t.2.val = 0 ∧ ¬Q t.1.1 t.1.2

private def gadget (k : ℕ) : SimpleGraph (Vertex N k) where
  Adj
    | .inl x, .inl y => x ≠ y
    | .inr x, .inr y => x ≠ y
    | .inl x, .inr t | .inr t, .inl x => x.1 = t.1.1 ∨ x.1 = t.1.2 ∨ forced Q t
  symm := ⟨by rintro (x | x) (y | y) <;> simp [eq_comm]⟩
  loopless := ⟨by rintro (x | x) <;> simp⟩

private def box (S : Finset (Fin N)) : Finset (Token N) := (S ×ˢ S) ×ˢ univ

open Classical in
private noncomputable def omitted (S : Finset (Fin N)) := (box S).filter (¬ forced Q ·)

private noncomputable def bag (k : ℕ) (S U : Finset (Fin N)) : Finset (Vertex N k) :=
  (U ×ˢ univ).disjSum (omitted Q S)ᶜ

private theorem left_mem {S U : Finset (Fin N)} {x : Block N k} :
    Sum.inl x ∈ bag Q k S U ↔ x.1 ∈ U := by simp [bag]

private theorem right_mem {S U : Finset (Fin N)} {t : Token N} :
    Sum.inr t ∈ bag Q k S U ↔ t.1.1 ∉ S ∨ t.1.2 ∉ S ∨ forced Q t := by
  classical
  simp only [bag, inr_mem_disjSum, mem_compl, omitted, mem_filter, box, mem_product, mem_univ,
    and_true]
  tauto

private theorem size_bag (k : ℕ) (S U : Finset (Fin N)) :
    (bag Q k S U).card + (omitted Q S).card = U.card * copies N k + N * N * weight N := by
  simp only [bag, card_disjSum, card_product, card_univ, Fintype.card_fin, add_assoc,
    card_compl_add_card, Fintype.card_prod]

private def Good (k : ℕ) := ∃ S : Finset (Fin N), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, Q u v

private theorem tight {S U : Finset (Fin N)} (hs : S.card = k) (hu : U.card = k + 1)
    (h : (bag Q k S U).card ≤ bound N k + 1) : ∀ u ∈ S, ∀ v ∈ S, Q u v := by
  classical
  have eq := size_bag Q k S U
  rw [hu, copies] at eq
  unfold bound at h
  have he : omitted Q S = box S := by
    apply eq_of_subset_of_card_le (show omitted Q S ⊆ box S from filter_subset ..)
    have hb : (box S).card = k * k * weight N := by simp [box, hs]
    rw [hb]
    linarith
  intro u hu v hv
  let t : Token N := ((u, v), ⟨0, by unfold weight; omega⟩)
  have ht : t ∈ omitted Q S := he.symm ▸ (by simp [box, t, hu, hv] : t ∈ box S)
  exact of_not_not fun hn => (mem_filter.mp ht).2 ⟨rfl, hn⟩

-- Away from k, the loss of at most one witness per pair fits in the quadratic slack.
private theorem slack {s : ℕ} (hs : s ≤ N) (hne : s ≠ k) :
    (s + 1) * copies N k + N * N * weight N ≤ bound N k + 1 + s * s * (N * N) := by
  have h₁ : 2 * s * k + 1 ≤ s * s + k * k := by
    rcases lt_or_gt_of_ne hne with h | h
    · nlinarith [Nat.mul_le_mul (show s + 1 ≤ k from h) (show s + 1 ≤ k from h)]
    · nlinarith [Nat.mul_le_mul (show k + 1 ≤ s from h) (show k + 1 ≤ s from h)]
  have h₂ : 2 * s * k + s ≤ s * s + k * k + k := by
    rcases le_total s k with h | h
    · omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) d]
  unfold copies bound weight
  linarith [Nat.mul_le_mul_left (N * N) h₁, Nat.mul_le_mul hs hs]

private theorem fits {S U : Finset (Fin N)} (hu : U.card = S.card + 1)
    (hc : S.card = k → ∀ u ∈ S, ∀ v ∈ S, Q u v) : (bag Q k S U).card ≤ bound N k + 1 := by
  classical
  have eq := size_bag Q k S U
  rw [hu] at eq
  by_cases h : S.card = k
  · have all : omitted Q S = box S := by
      apply filter_true_of_mem
      rintro ⟨⟨u, v⟩, t⟩ ht hf
      simp only [box, mem_product, mem_univ, and_true] at ht
      exact hf.2 (hc h u ht.1 v ht.2)
    rw [all, box, card_product, card_product, card_univ, Fintype.card_fin, h, copies] at eq
    unfold bound
    linarith
  · let z : Fin (weight N) := ⟨0, by unfold weight; omega⟩
    have sub : (S ×ˢ S) ×ˢ (univ.erase z) ⊆ omitted Q S := by
      intro t ht
      obtain ⟨hp, hz⟩ := mem_product.mp ht
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hp, mem_univ _⟩,
        fun hf => (mem_erase.mp hz).1 (Fin.ext hf.1)⟩
    have hl : S.card * S.card * (N * N) ≤ (omitted Q S).card := by
      refine le_trans (le_of_eq ?_) (card_le_card sub)
      rw [card_product, card_product, card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]
      rfl
    have := slack (N := N) (k := k) (by simpa using S.card_le_univ) h
    omega

/-! ### Extracting a clique from an arbitrary tree decomposition -/

-- Two intersecting subtrees meet at the deeper of their two nearest points to the root.
private theorem deeper {V : Type} {m : ℕ} {T : SimpleGraph (Fin m)} {β : Fin m → Finset V}
    (tree : T.IsTree) (conn : ∀ v, (T.induce {i | v ∈ β i}).Connected)
    (r : Fin m) (top : V → Fin m) (own : ∀ v, v ∈ β (top v))
    (near : ∀ v i, v ∈ β i → T.dist r (top v) ≤ T.dist r i)
    {x y : V} (le : T.dist r (top x) ≤ T.dist r (top y))
    {i : Fin m} (hx : x ∈ β i) (hy : y ∈ β i) : x ∈ β (top y) := by
  classical
  obtain ⟨p, hp, len⟩ := tree.connected.exists_path_of_dist r i
  have along (v : V) (hv : v ∈ β i) : top v ∈ p.support := by
    obtain ⟨q, hq, h⟩ := exists_isPath_mem_support_of_dist_min tree (conn v) (own v) hv (near v)
    have : q = p := congrArg Subtype.val
      ((tree.isAcyclic.subsingleton_path r i).elim ⟨q, hq⟩ ⟨p, hp⟩)
    rwa [← this]
  have ax := along x hx
  have ay := along y hy
  rw [← p.take_spec ax, Walk.mem_support_append_iff] at ay
  rcases ay with h | h
  · by_cases e : top y = top x
    · rw [e]; exact own x
    let q := p.takeUntil (top x) ax
    have l : q.length = T.dist r (top x) := length_eq_dist_of_subwalk len (p.isSubwalk_takeUntil ax)
    have pos : 0 < (q.dropUntil (top y) h).length :=
      Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne e)
    have split := congrArg Walk.length (q.take_spec h)
    rw [Walk.length_append] at split
    have := T.dist_le (q.takeUntil (top y) h)
    omega
  · exact mem_of_path_of_connected_induce tree.isAcyclic (conn x) (own x) hx (hp.dropUntil ax) h

private theorem necessary (hk : k < N) (h : TreewidthAtMost (gadget Q k) (bound N k)) :
    Good Q k := by
  classical
  obtain ⟨m, T, β, ⟨tree, cover, edge, conn⟩, width⟩ := h
  let occ (t : Token N) := {i | Sum.inr t ∈ β i}
  have root : ∃ r, ∀ t, Sum.inr t ∈ β r := by
    obtain ⟨r, hr⟩ := tree.exists_forall_mem_of_pairwise_inter_nonempty (univ.image occ)
      (by intro s hs; obtain ⟨t, _, rfl⟩ := mem_image.mp hs; exact conn (.inr t)) (by
        intro s hs u hu
        obtain ⟨x, _, rfl⟩ := mem_image.mp hs
        obtain ⟨y, _, rfl⟩ := mem_image.mp hu
        by_cases e : x = y
        · subst y
          obtain ⟨i, hi⟩ := cover (.inr x)
          exact ⟨i, hi, hi⟩
        · exact edge (.inr x) (.inr y) e)
    exact ⟨r, fun t => hr _ (mem_image_of_mem occ (mem_univ t))⟩
  obtain ⟨r, hr⟩ := root
  let top (v : Vertex N k) := Function.argminOn (T.dist r) {i | v ∈ β i} (cover v)
  let depth (v : Vertex N k) := T.dist r (top v)
  have own (v) : v ∈ β (top v) :=
    Function.argminOn_mem (f := T.dist r) {i | v ∈ β i} (cover v)
  have near (v i) (h : v ∈ β i) : depth v ≤ T.dist r i :=
    Function.argminOn_le (f := T.dist r) {j | v ∈ β j} h
  have meet {x y : Vertex N k} (le : depth x ≤ depth y) {i} (hx : x ∈ β i) (hy : y ∈ β i) :=
    deeper tree conn r top own near le hx hy
  have together {x y : Block N k} (h : depth (.inl x) ≤ depth (.inl y)) :
      Sum.inl x ∈ β (top (.inl y)) := by
    by_cases e : x = y
    · subst y; exact own _
    obtain ⟨i, hx, hy⟩ := edge (.inl x) (.inl y) e
    exact meet h hx hy
  have existsLast (u : Fin N) : ∃ a : Fin (copies N k), ∀ b : Fin (copies N k),
      depth (.inl (u, b)) ≤ depth (.inl (u, a)) := by
    obtain ⟨a, _, ha⟩ := exists_max_image univ (fun b => depth (.inl (u, b)))
      ⟨⟨0, by unfold copies; omega⟩, mem_univ _⟩
    exact ⟨a, fun b => ha b (mem_univ _)⟩
  choose last hlast using existsLast
  let rep (u : Fin N) : Block N k := (u, last u)
  let score (u : Fin N) := depth (.inl (rep u))
  let e := Tuple.sort score
  let j : Fin N := ⟨k, hk⟩
  let S := (Iio j).map e.toEmbedding
  let U := (Iic j).map e.toEmbedding
  let p := rep (e j)
  have hs : S.card = k := by simp [S, j]
  have hu : U.card = k + 1 := by simp [U, j]
  refine ⟨S, hs, tight Q hs hu (le_trans (card_le_card ?_) (width (top (.inl p))))⟩
  have ordered {a b : Fin N} (hab : e.symm a ≤ e.symm b) : score a ≤ score b := by
    have hh : score (e (e.symm a)) ≤ score (e (e.symm b)) := Tuple.monotone_sort score hab
    simpa using hh
  have keep (t : Token N) (u : Fin N) (hu : u ∉ S)
      (ha : (gadget Q k).Adj (.inl (rep u)) (.inr t)) : Sum.inr t ∈ β (top (.inl p)) := by
    have hd : depth (.inr t) = 0 := Nat.eq_zero_of_le_zero (by simpa using near _ r (hr t))
    obtain ⟨i, hi, ht⟩ := edge _ _ ha
    have ht' : Sum.inr t ∈ β (top (.inl (rep u))) := meet (hd.le.trans (Nat.zero_le _)) ht hi
    have hp : depth (.inl p) ≤ score u := by
      apply ordered (a := e j)
      simpa [S, mem_map_equiv] using hu
    exact meet (hd.le.trans (Nat.zero_le _)) ht' (together hp)
  rintro (x | t) h
  · have hx := (left_mem Q).mp h
    apply together
    refine (hlast x.1 x.2).trans (ordered (a := x.1) (b := e j) ?_)
    simpa [U, mem_map_equiv] using hx
  · rcases (right_mem Q).mp h with ha | hb | hf
    · exact keep t t.1.1 ha (.inl rfl)
    · exact keep t t.1.2 hb (.inr (.inl rfl))
    · exact keep t (e j) (by simp [S]) (.inr (.inr hf))

/-! ### Constructing the path decomposition -/

private theorem interval_connected (s : Set (Fin N)) (hne : s.Nonempty)
    (h : ∀ a b c, a ≤ b → b ≤ c → a ∈ s → c ∈ s → b ∈ s) :
    ((pathGraph N).induce s).Connected := by
  let G := (pathGraph N).induce s
  have reach (x y : s) (hle : x.val ≤ y.val) : G.Reachable x y := by
    induction y using (measure fun y : s => y.val.val).wf.induction with
    | h y ih =>
      rcases hle.eq_or_lt with e | lt
      · rw [Subtype.ext e]
      let z : Fin N := ⟨y.val.val - 1, by omega⟩
      have hzval : z.val = y.val.val - 1 := rfl
      have hx : x.val ≤ z := by omega
      have hz : z ≤ y.val := by omega
      let t : s := ⟨z, h _ _ _ hx hz x.property y.property⟩
      have adj : G.Adj t y := by
        change (pathGraph N).Adj z y.val
        rw [pathGraph_adj]
        omega
      exact (ih t (show z.val < y.val.val by omega) hx).trans adj.reachable
  let : Nonempty s := hne.to_subtype
  refine ⟨fun x y => ?_⟩
  rcases le_total x.val y.val with h | h
  · exact reach x y h
  · exact (reach y x h).symm

private theorem sufficient (hk : k < N) (h : Good Q k) :
    TreewidthAtMost (gadget Q k) (bound N k) := by
  classical
  obtain ⟨C, hc, clique⟩ := h
  let key (u : Fin N) := if u ∈ C then 0 else 1
  let e := Tuple.sort key
  let S (i : Fin N) := (Iio i).map e.toEmbedding
  let U (i : Fin N) := (Iic i).map e.toEmbedding
  let β (i : Fin N) := bag Q k (S i) (U i)
  have first (i : Fin N) (hi : (S i).card = k) : S i ⊆ C := by
    intro u hu
    by_contra hn
    have sub : C ⊆ S i := by
      intro v hv
      have lt : e.symm v < e.symm u := by
        by_contra! ge
        have he : key (e (e.symm u)) ≤ key (e (e.symm v)) := Tuple.monotone_sort key ge
        simp [key, hn, hv] at he
      exact mem_map_equiv.mpr (mem_Iio.mpr (lt.trans (mem_Iio.mp (mem_map_equiv.mp hu))))
    exact hn ((eq_of_subset_of_card_le sub (hi.trans hc.symm).le) ▸ hu)
  let z : Fin N := ⟨0, by omega⟩
  let l : Fin N := ⟨N - 1, by omega⟩
  have left (x : Block N k) : Sum.inl x ∈ β l :=
    (left_mem Q).mpr (mem_map_equiv.mpr (mem_Iic.mpr
      (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (e.symm x.1).isLt))))
  have right (t : Token N) : Sum.inr t ∈ β z :=
    (right_mem Q).mpr (.inl (by simp [S, mem_map_equiv, Fin.le_iff_val_le_val, z]))
  have cover (v : Vertex N k) : ∃ i, v ∈ β i := by
    cases v with
    | inl x => exact ⟨l, left x⟩
    | inr t => exact ⟨z, right t⟩
  have cross (x : Block N k) (t : Token N) (a : (gadget Q k).Adj (.inl x) (.inr t)) :
      ∃ i, Sum.inl x ∈ β i ∧ Sum.inr t ∈ β i := by
    refine ⟨e.symm x.1, (left_mem Q).mpr (mem_map_equiv.mpr (mem_Iic.mpr le_rfl)),
      (right_mem Q).mpr ?_⟩
    rcases a with h | h | h
    · exact .inl (by simp [S, mem_map_equiv, h])
    · exact .inr (.inl (by simp [S, mem_map_equiv, h]))
    · exact .inr (.inr h)
  refine ⟨N, pathGraph N, β, ⟨isTree_pathGraph.mpr (by omega), cover, ?_, ?_⟩, ?_⟩
  · rintro (x | t) (y | u) h
    · exact ⟨l, left x, left y⟩
    · exact cross x u h
    · obtain ⟨i, hy, ht⟩ := cross y t h.symm
      exact ⟨i, ht, hy⟩
    · exact ⟨z, right t, right u⟩
  · intro v
    apply interval_connected {i | v ∈ β i} (cover v)
    intro a b c hab hbc ha hc
    have sub : S b ⊆ S c := map_subset_map.mpr (Iio_subset_Iio hbc)
    cases v with
    | inl x =>
      exact (left_mem Q).mpr ((map_subset_map.mpr (Iic_subset_Iic.mpr hab) : U a ⊆ U b)
        ((left_mem Q).mp ha))
    | inr t =>
      apply (right_mem Q).mpr
      exact ((right_mem Q).mp hc).imp (mt (fun h => sub h)) (Or.imp_left (mt (fun h => sub h)))
  · intro i
    apply fits Q (by simp [S, U])
    exact fun hi u hu v hv => clique u (first i hi hu) v (first i hi hv)

/-! ### Hamiltonicity -/

private theorem cycle (k : ℕ) (hN : 2 ≤ N) :
    ∃ (v : Vertex N k) (p : (gadget Q k).Walk v v), p.IsHamiltonianCycle := by
  classical
  let G := gadget Q k
  have card : 3 ≤ Fintype.card (Vertex N k) := by
    simp only [Vertex, Block, Token, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h : 4 ≤ N * N := Nat.mul_le_mul hN hN
    have := Nat.mul_le_mul h (show 1 ≤ weight N by unfold weight; omega)
    omega
  have left (x : Block N k) : Fintype.card (Block N k) ≤ G.degree (.inl x) := by
    let t : Token N := ((x.1, x.1), ⟨0, by unfold weight; omega⟩)
    have sub : (univ.erase x).disjSum {t} ⊆ G.neighborFinset (.inl x) := by
      rintro (y | u) h
      · exact (G.mem_neighborFinset ..).mpr (mem_erase.mp (inl_mem_disjSum.mp h)).1.symm
      · rw [mem_singleton.mp (inr_mem_disjSum.mp h)]
        exact (G.mem_neighborFinset ..).mpr (.inl rfl)
    have := card_le_card sub
    rw [card_disjSum, card_erase_of_mem (mem_univ x), card_univ, card_singleton,
      card_neighborFinset_eq_degree] at this
    omega
  have right (t : Token N) : Fintype.card (Token N) ≤ G.degree (.inr t) := by
    let x : Block N k := (t.1.1, ⟨0, by unfold copies; omega⟩)
    have sub : ({x} : Finset _).disjSum (univ.erase t) ⊆ G.neighborFinset (.inr t) := by
      rintro (y | u) h
      · rw [mem_singleton.mp (inl_mem_disjSum.mp h)]
        exact (G.mem_neighborFinset ..).mpr (.inl rfl)
      · exact (G.mem_neighborFinset ..).mpr (mem_erase.mp (inr_mem_disjSum.mp h)).1.symm
    have := card_le_card sub
    rw [card_disjSum, card_erase_of_mem (mem_univ t), card_univ, card_singleton,
      card_neighborFinset_eq_degree] at this
    omega
  have ham : G.IsHamiltonian := by
    apply MathlibExt.Combinatorics.SimpleGraph.OreWanted.ore G card
    rintro (x | t) (y | u) ne non
    · exact (non fun e => ne (congrArg Sum.inl e)).elim
    · rw [Fintype.card_sum]; exact Nat.add_le_add (left x) (right u)
    · rw [Fintype.card_sum, add_comm]; exact Nat.add_le_add (right t) (left y)
    · exact (non fun e => ne (congrArg Sum.inr e)).elim
  let : Nontrivial (Vertex N k) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact ⟨Classical.arbitrary _, ham.exists_isHamiltonianCycle _⟩

/-! ### Numbering the vertices and emitting the graph -/

private abbrev Edges := List (ℕ × ℕ)

-- A diagonal tests that the vertex is real. Only increasing pairs need an edge-list lookup.
private def allowed (n : ℕ) (es : Edges) (u v : ℕ) : Bool :=
  decide (u < n) && (!decide (u < v) || decide ((u, v) ∈ es))

private def relation (N n : ℕ) (es : Edges) (u v : Fin N) : Prop := allowed n es u v

private def order (N k : ℕ) := N * copies N k + N * N * weight N

private def label (N k : ℕ) : Vertex N k ≃ Fin (order N k) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv

private def linked (N k n : ℕ) (es : Edges) (x y : ℕ) : Bool :=
  let L := N * copies N k
  let i := x / copies N k
  let p := (y - L) / weight N
  decide (y < L) || !decide (x < L) || decide (i = p / N) || decide (i = p % N) ||
    (decide ((y - L) % weight N = 0) && !allowed n es (p / N) (p % N))

private def output (N k n : ℕ) (es : Edges) : TreewidthInstance :=
  let vs := List.range (order N k)
  (order N k, (vs ×ˢ vs).filter fun e => decide (e.1 < e.2) && linked N k n es e.1 e.2,
    bound N k)

private theorem mem_output {n x y : ℕ} {es : Edges} :
    (x, y) ∈ (output N k n es).2.1 ↔
      (x < order N k ∧ y < order N k) ∧ x < y ∧ linked N k n es x y = true := by
  simp [output, List.mem_product]

private theorem wf (N k n : ℕ) (es : Edges) : WellFormed (output N k n es) := by
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩
  rintro ⟨x, y⟩ h
  obtain ⟨⟨hx, hy⟩, lt, _⟩ := mem_output.mp h
  exact ⟨hx, hy, lt.ne, fun hr => lt.asymm (mem_output.mp hr).2.1⟩

private theorem output_adj (n : ℕ) (es : Edges) (x y : Fin (order N k)) :
    (Graph (output N k n es)).Adj x y ↔
      x.val < y.val ∧ linked N k n es x y ∨ y.val < x.val ∧ linked N k n es y x := by
  change (edgeGraph (order N k) (output N k n es).2.1).Adj x y ↔ _
  rw [edgeGraph, fromRel_adj]
  simp only [mem_output, x.isLt, y.isLt, and_self, true_and]
  exact and_iff_right_of_imp fun h => by rintro rfl; simp at h

private theorem coordinates {a b : ℕ} (x : Fin a × Fin b) :
    (finProdFinEquiv x).val / b = x.1.val ∧ (finProdFinEquiv x).val % b = x.2.val :=
  (Nat.div_mod_unique (Nat.zero_lt_of_lt x.2.isLt)).mpr ⟨rfl, x.2.isLt⟩

private def iso (N k n : ℕ) (es : Edges) :
    gadget (relation N n es) k ≃g Graph (output N k n es) := by
  let e := label N k
  let L := N * copies N k
  have low (x : Block N k) : (e (.inl x)).val < L := (finProdFinEquiv x).isLt
  have high (t : Token N) : L ≤ (e (.inr t)).val :=
    Nat.le_add_right L (finProdFinEquiv (finProdFinEquiv t.1, t.2)).val
  have cross (x : Block N k) (t : Token N) :
      (Graph (output N k n es)).Adj (e (.inl x)) (e (.inr t)) ↔
        (gadget (relation N n es) k).Adj (.inl x) (.inr t) := by
    have lt := (low x).trans_le (high t)
    have l : (e (.inl x)).val / copies N k = x.1.val := (coordinates x).1
    have r : (e (.inr t)).val - L = (finProdFinEquiv (finProdFinEquiv t.1, t.2)).val :=
      Nat.add_sub_cancel_left _ _
    have c := coordinates (finProdFinEquiv t.1, t.2)
    have d := coordinates t.1
    rw [output_adj]
    change _ ↔ x.1 = t.1.1 ∨ x.1 = t.1.2 ∨ forced (relation N n es) t
    simp only [lt, not_lt_of_ge lt.le, true_and, false_and, or_false, linked,
      ← show L = N * copies N k from rfl,
      not_lt_of_ge (high t), low x, l, r, c.1, c.2, d.1, d.2, forced, relation]
    simp [Fin.ext_iff, or_assoc]
  have same (x y : Vertex N k)
      (h : ((e x).val < L ∧ (e y).val < L) ∨ (L ≤ (e x).val ∧ L ≤ (e y).val)) :
      (Graph (output N k n es)).Adj (e x) (e y) ↔ x ≠ y := by
    have hl (a b : Vertex N k) (h : (e b).val < L ∨ L ≤ (e a).val) :
        linked N k n es (e a) (e b) = true := by
      rcases h with h | h
      · simp [linked, show (e b).val < N * copies N k from h]
      · simp [linked, not_lt_of_ge (show N * copies N k ≤ (e a).val from h)]
    rw [output_adj, hl x y (by tauto), hl y x (by tauto)]
    simp only [and_true, ← ne_iff_lt_or_gt, ne_eq, Fin.val_inj, e.injective.eq_iff]
  refine ⟨e, ?_⟩
  rintro (x | t) (y | u)
  · exact (same _ _ (.inl ⟨low x, low y⟩)).trans (not_congr Sum.inl.inj_iff)
  · exact cross x u
  · exact (adj_comm ..).trans ((cross y t).trans (adj_comm ..))
  · exact (same _ _ (.inr ⟨high t, high u⟩)).trans (not_congr Sum.inr.inj_iff)

private theorem transfer {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (h : TreewidthAtMost G k) : TreewidthAtMost H k := by
  obtain ⟨m, T, β, ⟨tree, cover, edge, conn⟩, width⟩ := h
  have mem (v : W) (i : Fin m) : v ∈ (β i).map e.toEquiv.toEmbedding ↔ e.symm v ∈ β i :=
    mem_map_equiv (f := e.toEquiv)
  refine ⟨m, T, fun i => (β i).map e.toEquiv.toEmbedding, ⟨tree, ?_, ?_, ?_⟩, ?_⟩
  · intro v; simpa only [mem] using cover (e.symm v)
  · intro v w h
    simpa only [mem] using edge (e.symm v) (e.symm w) (e.symm.map_rel_iff.mpr h)
  · intro v
    rw [show {i | v ∈ (β i).map e.toEquiv.toEmbedding} = {i | e.symm v ∈ β i} from
      Set.ext (mem v)]
    exact conn _
  · simpa only [card_map] using width

private theorem output_correct (n : ℕ) (es : Edges) (hn : 2 ≤ N) (hk : k < N) :
    treewidthHamiltonianDec (bitEncode (output N k n es)) = true ↔ Good (relation N n es) k := by
  classical
  let e := iso N k n es
  simp only [treewidthHamiltonianDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · exact fun h => necessary _ hk (transfer e.symm h.2)
  · intro h
    obtain ⟨v, p, hp⟩ := cycle (relation N n es) k hn
    exact ⟨⟨wf .., e v, p.map e.toHom, hp.map (f := e.toHom) e.bijective⟩,
      transfer e (sufficient _ hk h)⟩

/-! ### Polynomial time on the actual encodings -/

section

variable {α : Type} [MetaMathlibExt.BitstringEncoding α]

private theorem rawFilter {l : α → Edges} {f : α → ℕ × ℕ → Bool} (hl : PolyRaw l)
    (hf : PolyRaw fun p : α × (ℕ × ℕ) => f p.1 p.2) :
    PolyRaw fun a => (l a).filter (f a) := by
  refine (PolyRaw.listFlatMap (f := fun a e => if f a e then [e] else []) hl
    (PolyRaw.ite hf (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons x xs ih => cases h : f a x <;> simp [h, ih]

private theorem rawNot {f : α → Bool} (hf : PolyRaw f) : PolyRaw fun a => !(f a) :=
  (PolyRaw.ite hf (PolyRaw.const false) (PolyRaw.const true)).congr fun a => by cases f a <;> rfl

private theorem rawMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % g a := (hf.pair hg).comp BinaryNatArith.natMod_raw

private theorem rawAllowed {n u v : α → ℕ} {es : α → Edges}
    (hn : PolyRaw n) (he : PolyRaw es) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw fun a => allowed (n a) (es a) (u a) (v a) := by
  have hm : PolyRaw fun a => decide ((u a, v a) ∈ es a) := by
    let f (a : α) (p : ℕ × ℕ) := decide (p.1 = u a) && decide (p.2 = v a)
    have hf : PolyRaw fun p : α × (ℕ × ℕ) => f p.1 p.2 :=
      PolyRaw.boolOp (· && ·)
        (((PolyRaw.snd.comp PolyRaw.fst).pair (PolyRaw.fst.comp hu)).comp PolyRaw.natEq)
        (((PolyRaw.snd.comp PolyRaw.snd).pair (PolyRaw.fst.comp hv)).comp PolyRaw.natEq)
    have len := (rawFilter (f := f) he hf).comp PolyRaw.length
    refine (rawNot ((len.pair (PolyRaw.const 0)).comp PolyRaw.natEq)).congr fun a => ?_
    rw [Bool.eq_iff_iff]
    simp [List.filter_eq_nil_iff, f]
  exact PolyRaw.boolOp (· && ·) ((hu.pair hn).comp PolyRaw.natLt)
    (PolyRaw.boolOp (· || ·) (rawNot ((hu.pair hv).comp PolyRaw.natLt)) hm)

private theorem rawLinked {m k n x y : α → ℕ} {es : α → Edges}
    (hm : PolyRaw m) (hk : PolyRaw k) (hn : PolyRaw n) (he : PolyRaw es)
    (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw fun a => linked (m a) (k a) (n a) (es a) (x a) (y a) := by
  have hw := (hm.natMul hm).comp PolyRaw.succ
  have hc := (((PolyRaw.const 2).natMul hw).natMul hk).comp PolyRaw.succ
  have hL := hm.natMul hc
  have hi := hx.natDiv hc
  have hY := hy.natSub hL
  have hp := hY.natDiv hw
  have hu := hp.natDiv hm
  have hv := rawMod hp hm
  have h₁ := PolyRaw.boolOp (· || ·) ((hy.pair hL).comp PolyRaw.natLt)
    (rawNot ((hx.pair hL).comp PolyRaw.natLt))
  have h₂ := PolyRaw.boolOp (· || ·) h₁ ((hi.pair hu).comp PolyRaw.natEq)
  have h₃ := PolyRaw.boolOp (· || ·) h₂ ((hi.pair hv).comp PolyRaw.natEq)
  exact PolyRaw.boolOp (· || ·) h₃ (PolyRaw.boolOp (· && ·)
    (((rawMod hY hw).pair (PolyRaw.const 0)).comp PolyRaw.natEq)
    (rawNot (rawAllowed hn he hu hv)))

private theorem rawSquare {f : α → List ℕ} (hf : PolyRaw f) :
    PolyRaw fun a => (f a) ×ˢ (f a) := by
  have row : PolyRaw fun p : α × ℕ => (f p.1).map fun y => (p.2, y) :=
    PolyRaw.listMap (f := fun p y => (p.2, y)) (PolyRaw.fst.comp hf)
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd)
  exact PolyRaw.listFlatMap (f := fun a x => (f a).map fun y => (x, y)) hf row

end

-- Keep the unary input as padding beside the converter's four binary fields. The modulo
-- bounds the running time on arbitrary tuples; on Karp's output `k` is already smaller.
private abbrev Input := List Bool × ℕ × Edges × ℕ × ℕ

private def transform (i : Input) :=
  output i.1.length (i.2.2.2.1 % (i.1.length + 1)) i.2.1 i.2.2.1

private theorem rawTransform : PolyRaw transform := by
  have hm : PolyRaw fun i : Input => i.1.length := PolyRaw.fst.comp PolyRaw.length
  have hn : PolyRaw fun i : Input => i.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have he : PolyRaw fun i : Input => i.2.2.1 := PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have ht : PolyRaw fun i : Input => i.2.2.2.1 :=
    PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  have hk := rawMod ht (hm.comp PolyRaw.succ)
  have hw := (hm.natMul hm).comp PolyRaw.succ
  have ha := ((PolyRaw.const 2).natMul hw).natMul hk
  have hr := (hm.natMul hm).natMul hw
  have hsize := (hm.natMul (ha.comp PolyRaw.succ)).natAdd hr
  have hb := ((hr.natAdd ((hw.natMul hk).natMul hk)).natAdd hk).natAdd ha
  let w := (Polynomial.X : Polynomial ℕ) * Polynomial.X + 1
  let p := Polynomial.X * (Polynomial.C 2 * w * Polynomial.X + 1) + Polynomial.X * Polynomial.X * w
  have hl := PolyRaw.range hsize p (by
    intro i
    have hx : i.1.length ≤ (bitEncode i).length := by
      have := PolyRaw.length_le_encode_list i.1
      rw [PolyRaw.encode_prod i, List.length_append, length_delimit]
      omega
    have hz : i.2.2.2.1 % (i.1.length + 1) ≤ (bitEncode i).length :=
      (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))).trans hx
    simp only [p, w, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one]
    gcongr)
  have hedges := rawFilter (f := fun i e => decide (e.1 < e.2) &&
      linked i.1.length (i.2.2.2.1 % (i.1.length + 1)) i.2.1 i.2.2.1 e.1 e.2) (rawSquare hl)
    (PolyRaw.boolOp (· && ·) (PolyRaw.snd.comp PolyRaw.natLt)
      (rawLinked (PolyRaw.fst.comp hm) (PolyRaw.fst.comp hk) (PolyRaw.fst.comp hn)
        (PolyRaw.fst.comp he) (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.snd)))
  exact hsize.pair (hedges.pair hb)

private theorem good_iff {n : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    (hn : n ≤ N) : Good (relation N n (edgesOfBits n bits)) k ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  rw [exists_natClique_iff]
  have pair (x y : Fin N) : relation N n (edgesOfBits n bits) x y ↔
      x.val < n ∧ (x.val < y.val → (x.val, y.val) ∈ edgesOfBits n bits) := by
    simp [relation, allowed, imp_iff_not_or]
  constructor
  · rintro ⟨S, hs, good⟩
    have lt (x) (hx : x ∈ S) := ((pair x x).mp (good x hx x hx)).1
    refine ⟨S.map Fin.valEmbedding, ?_, by simpa using hs, ?_⟩
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      exact lt u hu
    · intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact (mem_edges hb hxy (lt v hv)).mp (((pair u v).mp (good u hu v hv)).2 hxy)
  · rintro ⟨S, lt, hs, clique⟩
    let U := S.preimage (Fin.val : Fin N → ℕ) Fin.val_injective.injOn
    have range (x) (hx : x ∈ S) : x ∈ Set.range (Fin.val : Fin N → ℕ) :=
      ⟨⟨x, (lt x hx).trans_le hn⟩, rfl⟩
    have hu : U.card = k := by
      unfold U
      rw [card_preimage, filter_true_of_mem range, hs]
    refine ⟨U, hu, fun x hx y hy => (pair x y).mpr ?_⟩
    have h₁ := mem_preimage.mp hx
    have h₂ := mem_preimage.mp hy
    exact ⟨lt _ h₁, fun h => (mem_edges hb h (lt _ h₂)).mpr (clique _ h₁ _ h₂ h)⟩

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

/-- **SAT reduces to TREEWIDTH on Hamiltonian graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Cavallaro (2019), Theorem 7.3; Arnborg, Corneil and
Proskurowski (1987) (parent problem). -/
public theorem satDec_polyManyOneRed_treewidthHamiltonian :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec treewidthHamiltonianDec := by
  obtain ⟨F, hF, spec⟩ := rawTransform
  have hp := (polyPack (polyEncode (α := List Bool)) isPolyTime_cliqueToDensest).comp hF
  refine ⟨_, isPolyTime_reduceClique.comp hp, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique]
  obtain ⟨k, n, bits, hx, hb⟩ : ∃ k n bits, reduceClique x = encodeKG k n bits ∧
      bits.length = (pairs n).length := by
    unfold reduceClique
    cases Cslib.CookLevin.decodeCNF x with
    | none => exact ⟨1, 0, [], rfl, rfl⟩
    | some φ => exact ⟨φ.length, (occs φ).length, cliqueBits φ, rfl, by simp [cliqueBits]⟩
  let y := encodeKG k n bits
  have hs : y.length = k + (n + bits.length) + 2 := by simp [y, encodeKG]; omega
  have ht : cliqueToDensest y = bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by
    simp [cliqueToDensest, y, hb]
  simp only [Function.comp_apply, hx]
  change cliqueDec y = treewidthHamiltonianDec (F (delimit (bitEncode y) ++ cliqueToDensest y))
  rw [ht, ← PolyRaw.encode_pair, spec, transform]
  change cliqueDec (encodeKG k n bits) = treewidthHamiltonianDec
    (bitEncode (output y.length (k % (y.length + 1)) n (edgesOfBits n bits)))
  rw [Nat.mod_eq_of_lt (by omega : k < y.length + 1), Bool.eq_iff_iff, cliqueDec,
    kgDec_encodeKG_eq_true, and_iff_right hb, output_correct _ _ (by omega) (by omega),
    good_iff hb (by omega)]

end MetaMathlibExt.Complexity.NPComplete.TreewidthHamiltonian
