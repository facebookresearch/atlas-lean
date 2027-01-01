/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.MinMax
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.Tauto

/-!
# Smallest edge boundary with a prescribed number of vertices

A tree is assembled by joining two disjoint labeled pieces with a single edge between
their roots. The left root remains available for another child. Only a cardinality and
one root-side bit must survive at the interface. On valid assemblies with
order-preserving addition the table keeps actual minimizing vertex sets, including for
signed integer weights.
-/

public section

namespace Cslib.Algorithms.Lean.TreeCardinalityCut

open Finset

variable {V W : Type*} [DecidableEq V]

/-- **A rooted tree assembly.** Start at a labeled vertex, or connect the roots of two
pieces by one edge, retaining the first root. Distinct pieces are required to have
disjoint vertex sets by the separate validity predicate.

Source: Hanaka, Kobayashi and Sone, [§3.1, p. 4](https://arxiv.org/pdf/2002.12706v2#page=4),
for combining partial cuts. This single-edge assembly is specific to trees. -/
inductive Piece (V : Type*)
  /-- One vertex and no edges. -/
  | atom (vertex : V)
  /-- Attach the second rooted piece to the root of the first. -/
  | join (left right : Piece V)

namespace Piece

/-- **Attachment vertex.** The root is the unique vertex of an atom and is inherited
from the left piece at a join.

Source: the tree specialization of the partial interfaces in Hanaka et al.,
[§3.1, p. 4](https://arxiv.org/pdf/2002.12706v2#page=4), defined here. -/
@[expose] def root : Piece V → V
  | .atom x => x
  | .join a _ => a.root

/-- **Vertex set of an assembly.** A join takes the union of the two vertex sets.

Source: Hanaka et al., [§3.1, p. 4](https://arxiv.org/pdf/2002.12706v2#page=4), for the
vertices represented in a partial cut. -/
@[expose] def vertices : Piece V → Finset V
  | .atom x => {x}
  | .join a b => a.vertices ∪ b.vertices

/-- **Undirected edges of an assembly.** A join adds the unordered pair of attachment
vertices to the edges already present on each side.

Source: the weighted-cut objective of Hanaka et al.,
[§3, p. 3](https://arxiv.org/pdf/2002.12706v2#page=3), specialized here to tree edges. -/
@[expose] def edges : Piece V → Finset (Sym2 V)
  | .atom _ => ∅
  | .join a b => insert s(a.root, b.root) (a.edges ∪ b.edges)

/-- **Disjoint labels at each join.** Both halves must be valid and no vertex may
occur in both. This ensures that the cardinalities of chosen parts add without correction.

Source: Hanaka et al., [§3.1, eq. (1)](https://arxiv.org/pdf/2002.12706v2#page=4), for the
cardinality correction on overlapping bags. The pieces here are disjoint instead. -/
@[expose] def Valid : Piece V → Prop
  | .atom _ => True
  | .join a b => a.Valid ∧ b.Valid ∧ Disjoint a.vertices b.vertices

/-- **The attachment vertex belongs to its piece.** In particular, disjoint joined
pieces have distinct roots.

Source: proved here for the tree specialization of Hanaka et al.,
[§3.1](https://arxiv.org/pdf/2002.12706v2#page=4). -/
theorem root_mem (a : Piece V) : a.root ∈ a.vertices := by
  induction a with
  | atom => simp [root,vertices]
  | join a b ha _ => exact mem_union_left _ ha

/-- **Every endpoint belongs to the vertex set.** In particular an edge internal to
one child cannot be the bridge joining two disjoint children.

Source: proved here for the tree specialization of Hanaka et al.,
[§3.1](https://arxiv.org/pdf/2002.12706v2#page=4). -/
theorem endpoint_mem (a : Piece V) {e : Sym2 V} (he : e ∈ a.edges) {x : V} (hx : x ∈ e) :
    x ∈ a.vertices := by
  induction a with
  | atom => simp [edges] at he
  | join a b ia ib =>
    rcases mem_insert.mp he with rfl | old
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact mem_union_left _ a.root_mem
      · exact mem_union_right _ b.root_mem
    · rcases mem_union.mp old with l | r
      · exact mem_union_left _ (ia l)
      · exact mem_union_right _ (ib r)

end Piece

/-- **An edge crosses a chosen side.** Exactly one of its two endpoints belongs to
the given vertex set. This test does not depend on which endpoint is written first.

Source: Hanaka et al., [§3, p. 3](https://arxiv.org/pdf/2002.12706v2#page=3), for the
weighted undirected bisection objective. -/
@[expose] def crosses (S : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide (u ∈ S) != decide (v ∈ S),fun u v => by
    dsimp only; cases decide (u ∈ S) <;> cases decide (v ∈ S) <;> rfl⟩

/-- **Total weight of the boundary.** Sum the weights of just the original edges with
one endpoint on the chosen side. Neither that side nor its complement need be connected.

Source: Hanaka et al., [§3, p. 3](https://arxiv.org/pdf/2002.12706v2#page=3), for signed
edge weights. -/
@[expose] def boundary [AddCommMonoid W] (w : Sym2 V → W) (E : Finset (Sym2 V))
    (S : Finset V) : W :=
  ∑ e ∈ E, if crosses S e then w e else 0

private def toll [Zero W] (c : W) (b d : Bool) : W := if b = d then 0 else c

private theorem bridge_boundary [AddCommMonoid W] (w : Sym2 V → W) (a b : Piece V)
    (disj : Disjoint a.vertices b.vertices) (S : Finset V) :
    boundary w (a.join b).edges S = boundary w a.edges S + boundary w b.edges S +
      toll (w s(a.root, b.root)) (decide (a.root ∈ S)) (decide (b.root ∈ S)) := by
  have separate := disjoint_left.mp disj
  have sides : Disjoint a.edges b.edges := by
    apply disjoint_left.mpr; intro e ea eb
    induction e using Sym2.ind with | _ x y =>
      exact separate (a.endpoint_mem ea (show x ∈ s(x, y) by simp)) (b.endpoint_mem eb (by simp))
  have fresh : s(a.root, b.root) ∉ a.edges ∪ b.edges := by
    intro m; rcases mem_union.mp m with l | r
    · exact separate (a.endpoint_mem l (show b.root ∈ s(a.root, b.root) by simp)) b.root_mem
    · exact separate a.root_mem (b.endpoint_mem r (show a.root ∈ s(a.root, b.root) by simp))
  simp only [boundary,Piece.edges,sum_insert fresh,sum_union sides]
  change (if (decide (a.root ∈ S) != decide (b.root ∈ S)) = true then _ else _) + _ = _
  by_cases l : a.root ∈ S <;> by_cases r : b.root ∈ S <;> simp [l,r,toll,add_comm]

private theorem local_boundary [AddCommMonoid W] (w : Sym2 V → W) (a : Piece V) {S R : Finset V}
    (same : ∀ x ∈ a.vertices, x ∈ S ↔ x ∈ R) : boundary w a.edges S = boundary w a.edges R := by
  unfold boundary; apply sum_congr rfl; intro e he; induction e using Sym2.ind with | _ x y =>
    have xeq := same x (a.endpoint_mem he (by simp : x ∈ s(x, y)))
    have yeq := same y (a.endpoint_mem he (by simp : y ∈ s(x, y)))
    simp [crosses,xeq,yeq]

private def key (r : V) (z : W × Finset V) := (z.2.card,decide (r ∈ z.2))

private def best [LinearOrder W] (xs : List (W × Finset V)) : Option (W × Finset V) :=
  if h : xs = [] then none else some (xs.minOn Prod.fst h)

omit [DecidableEq V] in
private theorem best_mem [LinearOrder W] {xs : List (W × Finset V)} {z} (h : best xs = some z) :
    z ∈ xs := by
  unfold best at h; split at h
  · contradiction
  · cases h; exact List.minOn_mem ..

omit [DecidableEq V] in
private theorem best_le [LinearOrder W] {xs : List (W × Finset V)} {z} (h : z ∈ xs) :
    ∃ y, best xs = some y ∧ y.1 ≤ z.1 := by
  have non : xs ≠ [] := List.ne_nil_of_mem h
  exact ⟨_,by simp [best,non],List.apply_minOn_le_of_mem h⟩

private def packRow [LinearOrder W] (r : V) (n : ℕ) (xs : List (W × Finset V)) :=
  ((List.range (n + 1)).product [false,true]).filterMap fun q =>
    best (xs.filter fun z => decide (key r z = q))

private theorem pack_mem [LinearOrder W] {r : V} {n : ℕ} {xs : List (W × Finset V)} {y}
    (hy : y ∈ packRow r n xs) : y ∈ xs := by
  obtain ⟨q,_,h⟩ := List.mem_filterMap.mp hy; exact (List.mem_filter.mp (best_mem h)).1

private theorem pack_le [LinearOrder W] {r : V} {n : ℕ} {xs : List (W × Finset V)} {z}
    (hz : z ∈ xs) (small : z.2.card ≤ n) :
    ∃ y ∈ packRow r n xs, key r y = key r z ∧ y.1 ≤ z.1 := by
  let q := key r z
  have mem : z ∈ xs.filter (fun p => decide (key r p = q)) := by simp [q,hz]
  obtain ⟨y,pick,le⟩ := best_le mem
  have hq : q ∈ (List.range (n+1)).product [false,true] := by
    apply List.mem_product.mpr; refine ⟨List.mem_range.mpr (by exact Nat.lt_succ_of_le small),?_⟩
    exact (show ∀ b : Bool, b ∈ [false,true] from by decide) _
  exact ⟨y,List.mem_filterMap.mpr ⟨q,hq,pick⟩,
    of_decide_eq_true (List.mem_filter.mp (best_mem pick)).2,le⟩

private def combine [Add W] [Zero W] (w : Sym2 V → W) (a b : V) (x y : W × Finset V) :
    W × Finset V := (x.1 + y.1 + toll (w s(a, b)) (decide (a ∈ x.2)) (decide (b ∈ y.2)),x.2 ∪ y.2)

/-- **Bottom-up table of boundary witnesses.** Combine two child entries by adding their
costs and charging the bridge only when their root bits differ. Keep the cheapest candidate
at each cardinality and root bit. On a valid assembly, each cost prices its witness correctly.
If adding a fixed weight preserves order, every retained witness is optimal for its state.

Source: Hanaka et al., [§3.1, p. 4, eq. (1)](https://arxiv.org/pdf/2002.12706v2#page=4),
for cardinality and bag-membership states and their convolution. Their display maximizes
with overlapping bags. This minimum recurrence uses disjoint pieces and one bridge. -/
def table [AddCommMonoid W] [LinearOrder W] (w : Sym2 V → W) : Piece V → List (W × Finset V)
  | .atom x => [(0,∅),(0,{x})]
  | .join a b =>
    let left := table w a
    let right := table w b
    packRow a.root (a.vertices ∪ b.vertices).card
      (left.flatMap fun x => right.map fun y => combine w a.root b.root x y)

private theorem union_local {a b X Y : Finset V} (d : Disjoint a b) (hx : X ⊆ a) (hy : Y ⊆ b) :
    (∀ v ∈ a, v ∈ X ∪ Y ↔ v ∈ X) ∧ (∀ v ∈ b, v ∈ X ∪ Y ↔ v ∈ Y) := by
  constructor
  · intro v va; have no : v ∉ Y := fun h => disjoint_left.mp d va (hy h); simp [no]
  · intro v vb; have no : v ∉ X := fun h => disjoint_left.mp d (hx h) vb; simp [no]

private theorem combine_sound [AddCommMonoid W] (w : Sym2 V → W) {a b : Piece V}
    (d : Disjoint a.vertices b.vertices) {x y : W × Finset V}
    (sx : x.2 ⊆ a.vertices) (cx : x.1 = boundary w a.edges x.2)
    (sy : y.2 ⊆ b.vertices) (cy : y.1 = boundary w b.edges y.2) :
    let z := combine w a.root b.root x y
    z.2 ⊆ (a.join b).vertices ∧ z.1 = boundary w (a.join b).edges z.2 := by
  obtain ⟨l,r⟩ := union_local d sx sy
  refine ⟨union_subset_union sx sy,?_⟩; dsimp [combine]
  rw [bridge_boundary w _ _ d,local_boundary w a l,local_boundary w b r,cx,cy]
  simp only [l _ a.root_mem,r _ b.root_mem]

/-- **Soundness of stored witnesses on a valid assembly.** With disjoint labels at each
join, every entry consists of a subset and its exact boundary weight on the piece's edges.
Disjointness matters: the algorithm treats the two root memberships as separate choices.

Source: Hanaka et al., [§3.1](https://arxiv.org/pdf/2002.12706v2#page=4), for partial cut
values. Exact witness reconstruction with disjoint joins is proved here. -/
theorem table_sound [AddCommMonoid W] [LinearOrder W] (w : Sym2 V → W) (a : Piece V)
    (ha : a.Valid) {z} (hz : z ∈ table w a) : z.2 ⊆ a.vertices ∧ z.1 = boundary w a.edges z.2 := by
  induction a generalizing z with
  | atom x => simp only [table,List.mem_cons,List.not_mem_nil,or_false] at hz
              rcases hz with rfl | rfl <;> simp [Piece.vertices,Piece.edges,boundary]
  | join a b ia ib =>
    obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp (pack_mem hz)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    have l := ia ha.1 hx; have r := ib ha.2.1 hy
    exact combine_sound w ha.2.2 l.1 l.2 r.1 r.2

/-- **Optimality for each cardinality and root side.** When addition preserves order, for any
subset of a valid piece there is a stored witness of the same cardinality, with the same
root-membership bit, and of no greater weight. The competitor may have disconnected parts on
either side.

Source: Hanaka et al., [§3.1, p. 4](https://arxiv.org/pdf/2002.12706v2#page=4), for optimizing
a fixed cardinality subject to a boundary assignment. Here the assignment is one bit. -/
theorem table_complete [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    (w : Sym2 V → W) (a : Piece V) (ha : a.Valid) (S : Finset V) (sub : S ⊆ a.vertices) :
    ∃ z ∈ table w a, z.2.card = S.card ∧ (a.root ∈ z.2 ↔ a.root ∈ S) ∧
      z.1 ≤ boundary w a.edges S := by
  induction a generalizing S with
  | atom v =>
    have h : S = ∅ ∨ S = {v} := by
      by_cases mem : v ∈ S
      · exact Or.inr (Subset.antisymm sub (singleton_subset_iff.mpr mem))
      · exact Or.inl (eq_empty_iff_forall_notMem.mpr fun x hx =>
          mem (mem_singleton.mp (sub hx) ▸ hx))
    rcases h with rfl | rfl
    · exact ⟨(0,∅),by simp [table],rfl,Iff.rfl,by simp [Piece.edges,boundary]⟩
    · exact ⟨(0,{v}),by simp [table],rfl,Iff.rfl,by simp [Piece.edges,boundary]⟩
  | join a b ia ib =>
    let L := S ∩ a.vertices
    let R := S ∩ b.vertices
    have l : L ⊆ a.vertices := inter_subset_right
    have r : R ⊆ b.vertices := inter_subset_right
    have cover : L ∪ R = S := by ext v; specialize @sub v; simp [L,R,Piece.vertices] at *; tauto
    have disj := ha.2.2
    obtain ⟨x,hx,xc,xbit,xle⟩ := ia ha.1 L l
    obtain ⟨y,hy,yc,ybit,yle⟩ := ib ha.2.1 R r
    have xsub := (table_sound w a ha.1 hx).1; have ysub := (table_sound w b ha.2.1 hy).1
    have U := union_local disj xsub ysub
    let z := combine w a.root b.root x y
    have count : z.2.card = S.card := by
      change (x.2 ∪ y.2).card = _; rw [card_union_of_disjoint (disj.mono xsub ysub),xc,yc,
        ← card_union_of_disjoint (disj.mono l r),cover]
    have la (v) (hv : v ∈ a.vertices) : v ∈ L ↔ v ∈ S := by simp [L,hv]
    have rb (v) (hv : v ∈ b.vertices) : v ∈ R ↔ v ∈ S := by simp [R,hv]
    have xb := xbit.trans (la _ a.root_mem); have yb := ybit.trans (rb _ b.root_mem)
    have zbit : a.root ∈ z.2 ↔ a.root ∈ S := (U.1 _ a.root_mem).trans xb
    have enough : z.1 ≤ boundary w (a.join b).edges S := by
      rw [local_boundary w a la] at xle; rw [local_boundary w b rb] at yle
      rw [bridge_boundary w _ _ disj]; dsimp [z,combine]; simp only [xb,yb]
      exact add_le_add_left (add_le_add xle yle) _
    have made : z ∈ (table w a).flatMap (fun u => (table w b).map
        (fun v => combine w a.root b.root u v)) :=
      List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
    obtain ⟨win,mem,eq,better⟩ := pack_le (r := a.root) made
      (n := (a.join b).vertices.card) (count ▸ card_le_card sub)
    have k := congrArg Prod.fst eq; have bit := congrArg Prod.snd eq
    change win.2.card = z.2.card at k
    change decide (a.root ∈ win.2) = decide (a.root ∈ z.2) at bit
    have sameBit : a.root ∈ win.2 ↔ a.root ∈ z.2 := by
      by_cases h : a.root ∈ win.2 <;> by_cases g : a.root ∈ z.2 <;> simp [h,g] at bit ⊢
    exact ⟨win,mem,k.trans count,sameBit.trans zbit,better.trans enough⟩


private theorem pack_agree [LinearOrder W] {r : V} {n : ℕ} {xs : List (W × Finset V)} {a b}
    (ha : a ∈ packRow r n xs) (hb : b ∈ packRow r n xs) (same : key r a = key r b) : a = b := by
  obtain ⟨q,_,pa⟩ := List.mem_filterMap.mp ha; obtain ⟨s,_,pb⟩ := List.mem_filterMap.mp hb
  have qa : key r a = q := of_decide_eq_true (List.mem_filter.mp (best_mem pa)).2
  have sb : key r b = s := of_decide_eq_true (List.mem_filter.mp (best_mem pb)).2
  have h := qa.symm.trans (same.trans sb); rw [← h] at pb; exact Option.some.inj (pa.symm.trans pb)

/-- **Every retained cell of a valid assembly is a conditional optimum.** Suppose addition
preserves the weight order. Any subset of the piece's vertices of the same size and root bit
as a table entry has boundary weight at least that entry's cost.
 This also covers zero weights and ties between different witnesses.

Source: Hanaka et al., [§3.1](https://arxiv.org/pdf/2002.12706v2#page=4), for optimizing at
fixed cardinality and bag membership; here each interface is a single tree root. -/
theorem table_entry_le [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    (w : Sym2 V → W) (a : Piece V) (ha : a.Valid) {z} (mem : z ∈ table w a)
    (R : Finset V) (sub : R ⊆ a.vertices) (size : R.card = z.2.card)
    (side : a.root ∈ R ↔ a.root ∈ z.2) : z.1 ≤ boundary w a.edges R := by
  obtain ⟨y,my,sz,bit,le⟩ := table_complete w a ha R sub
  have keyEq : key a.root y = key a.root z := by simp [key,sz,size,bit,side]
  cases a with
  | atom x =>
    simp only [table,List.mem_cons,List.not_mem_nil,or_false] at mem my
    rcases mem with rfl | rfl <;> rcases my with rfl | rfl <;> exact le
  | join l r =>
    have eq := pack_agree (r := l.root) (xs := (table w l).flatMap fun u =>
      (table w r).map fun v => combine w l.root r.root u v) my mem keyEq
    exact eq ▸ le

/-- **A linear number of retained states per piece.** There are at most two entries
per possible cardinality, one for each root bit. This counts the stored cells, not
operations on the sets carried as witnesses or time for intermediate joins.

Source: Hanaka et al., [§3.1](https://arxiv.org/pdf/2002.12706v2#page=4), for indexing cut
states by cardinality and a subset of the bag. -/
theorem table_length_le [AddCommMonoid W] [LinearOrder W] (w : Sym2 V → W) (a : Piece V) :
    (table w a).length ≤ (a.vertices.card + 1) * 2 := by
  cases a with
  | atom v => simp [table,Piece.vertices]
  | join l r =>
    apply (List.length_filterMap_le ..).trans
    let ks := List.range ((l.join r).vertices.card + 1)
    have size : (ks.product [false,true]).length = ks.length * 2 := List.length_product _ _
    exact size.le.trans (by simp [ks])

/-- **Minimum over both root colors.** Select the cheapest table entry with the requested
cardinality, without imposing a side at the root. An unattainable size has no entry.

Source: Hanaka et al., [§3.1](https://arxiv.org/pdf/2002.12706v2#page=4), for forgetting a
boundary assignment. The selection here minimizes and retains its vertex set. -/
def select [LinearOrder W] (xs : List (W × Finset V)) (k : ℕ) : Option (W × Finset V) :=
  best (xs.filter fun z => z.2.card == k)

/-- **Sharp minimum and feasibility at every cardinality.** For a valid assembly,
selection fails precisely outside its size range; success gives an actual subset of the
requested size and, when addition preserves order, a minimum against every other subset of
that size.

Source: Hanaka et al., [§3.1](https://arxiv.org/pdf/2002.12706v2#page=4), for the cardinality
state. This all-sizes minimum and witness statement is proved here. -/
theorem select_spec [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    (w : Sym2 V → W) (a : Piece V) (ha : a.Valid) (k : ℕ) :
    match select (table w a) k with
    | none => a.vertices.card < k
    | some (c,S) => S ⊆ a.vertices ∧ S.card = k ∧ boundary w a.edges S = c ∧
        ∀ R ⊆ a.vertices, R.card = k → c ≤ boundary w a.edges R := by
  let xs := (table w a).filter (fun z => z.2.card == k)
  have avail (R : Finset V) (sub : R ⊆ a.vertices) (size : R.card = k) :
      ∃ z ∈ xs, z.1 ≤ boundary w a.edges R := by
    obtain ⟨z,mem,eq,_,le⟩ := table_complete w a ha R sub
    exact ⟨z,List.mem_filter.mpr ⟨mem,by simp [eq,size]⟩,le⟩
  change match best xs with | none => _ | some (c,S) => _
  cases pick : best xs with
  | none =>
    by_contra! small; obtain ⟨R,sub,eq⟩ := exists_subset_card_eq small
    obtain ⟨z,mem,_⟩ := avail R sub eq; obtain ⟨y,h,_⟩ := best_le mem; simp [pick] at h
  | some z =>
    obtain ⟨c,S⟩ := z
    obtain ⟨mem,eq⟩ := List.mem_filter.mp (best_mem pick)
    have sound := table_sound w a ha mem
    refine ⟨sound.1,eq_of_beq eq,sound.2.symm,?_⟩
    intro R sub size; obtain ⟨z,hz,le⟩ := avail R sub size
    obtain ⟨u,hu,hle⟩ := best_le hz; rw [pick] at hu; cases hu; exact hle.trans le

end Cslib.Algorithms.Lean.TreeCardinalityCut
