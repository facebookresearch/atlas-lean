/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.Logic.Relation
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Data.Fintype.EquivFin
public import MathlibExt.Combinatorics.SimpleGraph.BipartiteExtendability
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi

/-!
# The fine Dulmage–Mendelsohn decomposition

The two vertex types are the two sides of a bipartite graph. Throughout the
structural theorem both sides are finite and there is a perfect matching: there are no
deficient outer parts.
Direct a left-to-right edge forward and contract the reference matching. Our order
is **forward reachability**, so a Hall-tight left set corresponds to an upper set.
For finite sides this order does not depend on the reference matching. Finiteness is needed:
on `ℤ` with edges `i → i` and `i → i + 1`, the identity and shift matchings give opposite
orders.

On finite sides with a perfect matching, the proof forces one proposed edge and applies Hall's
theorem. Failure gives a tight set that needs its right endpoint but excludes its left endpoint. The
least closed set containing a contracted vertex is its reachable set, so this obstruction detects
exactly the edges crossing strict block boundaries. The blocks and their order are presented
intrinsically by profiles of tight sets; the graph formed by all allowed edges and the contraction
by any reference matching recover these same labels.

`factorEquiv` restricts and assembles global matchings block by block. `partition`,
`isAllowed`, `barrier` and `rotate?` compute blocks, test edges, and check witnesses.
The search here is a bounded finite reference implementation, not a linear-time claim.
-/
namespace SimpleGraph.FineDM
open Function Finset Relation
open SimpleGraph.Plummer (neighbors)
variable {L R : Type*} (E : L → R → Prop)

/-- **Perfect matchings between the two sides.** A matching is a bijection from
left vertices onto right vertices along graph edges. It covers both sides; in a finite
graph they must have the same size. The cited paper also calls a matching saturating
only the smaller side “perfect”; that rectangular convention is not used here.

Source: Bérczi, Iwata, Kato and Yamaguchi, [*Making Bipartite Graphs DM-irreducible*, §2.2, Thm. 2.2, printed pp. 4–5](https://arxiv.org/pdf/1612.08828v3#page=6). -/
public abbrev Matching := {p : L ≃ R // ∀ x, E x (p x)}

/-- **Allowed edge.** An edge is allowed if some perfect matching actually uses
it, that is, a bijection along edges sends its left endpoint to its right endpoint. In a
finite graph admitting such a bijection, the maximum-cardinality matchings are exactly
the perfect matchings. No weighted assignment objective is involved.

Source: Bérczi et al., [§2.2, Thm. 2.2, conditions 4–5](https://arxiv.org/pdf/1612.08828v3#page=6). -/
@[expose] public def Allowed (x : L) (y : R) := ∃ p : Matching E, p.val x = y

private lemma allowed_edge {x : L} {y : R} (a : Allowed E x y) : E x y := by
  obtain ⟨p, rfl⟩ := a; exact p.prop x
private lemma matched (p : Matching E) (x : L) : Allowed E x (p.val x) := ⟨p, rfl⟩

/-- **Arcs after contracting a perfect matching.** The left vertex `x` has an arc
to `z` when there is an input edge from `x` to the right partner of `z`. Retaining
matched self-arcs has no effect on the strong components.

Source: Bérczi et al., [§2.2, auxiliary graph construction, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
@[expose] public def Arc (p : Matching E) (x z : L) := E x (p.val z)

/-- **Reachability between contracted pairs.** Reachability is reflexive and
transitive. In this convention a successor must be included whenever its predecessor
belongs to a tight left set.

Source: Bérczi et al., [§2.2, auxiliary graph and partial order, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7); here order points forward along arcs. -/
public abbrev Reach (p : Matching E) := ReflTransGen (Arc E p)

private lemma neighbor_iff [Fintype R] [DecidableRel E] {S : Finset L} {y : R} :
    y ∈ neighbors E S ↔ ∃ x ∈ S, E x y := by
  simp [neighbors]

/-- **A Hall-tight left set.** Exactly as many distinct right vertices are its
neighbors as there are left vertices in the set. In the perfect-matchable case
these are precisely the minimizers of Hall surplus, whose minimum is zero.

Source: Bérczi et al., [§2.2, eq. (2) and lattice of minimizers, printed pp. 4–5](https://arxiv.org/pdf/1612.08828v3#page=6). -/
@[expose] public def Tight [Fintype R] [DecidableRel E] (S : Finset L) :=
    (neighbors E S).card = S.card
private lemma partner_sub [Fintype R] [DecidableRel E] (p : Matching E) (S : Finset L) :
    S.map p.val.toEmbedding ⊆ neighbors E S := by
  intro y m; obtain ⟨x, xm, rfl⟩ := mem_map.mp m; exact (neighbor_iff E).mpr ⟨x, xm, p.prop x⟩
private lemma hall [Fintype R] [DecidableRel E] (p : Matching E) (S : Finset L) : S.card ≤
    (neighbors E S).card := by
  simpa using card_le_card (partner_sub E p S)
private lemma tight_image [Fintype R] [DecidableRel E] (p : Matching E) {S : Finset L} :
    Tight E S ↔ neighbors E S = S.map p.val.toEmbedding := by
  constructor
  · intro t; exact (eq_of_subset_of_card_le (partner_sub E p S) (by simpa [Tight] using t.le)).symm
  · intro eq; simp [Tight, eq]
private lemma partner_mem [Fintype R] [DecidableRel E] (p : Matching E) {S : Finset L} (tight :
    Tight E S) (x : L) : p.val x ∈ neighbors E S ↔ x ∈ S := by
  rw [(tight_image E p).mp tight, mem_map_equiv, Equiv.symm_apply_apply]

/-- **Tight sets are successor-closed.** Given any perfect matching, a set is
tight exactly when no contracted arc leaves it; equivalently its neighborhood is
precisely its set of matched partners.

Source: Bérczi et al., [§2.2, eq. (2) and auxiliary graph, printed pp. 4–5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
public theorem tight_iff_closed [Fintype R] [DecidableRel E] (p : Matching E) (S : Finset L) :
    Tight E S ↔ ∀ x ∈ S, ∀ z, Arc E p x z → z ∈ S := by
  constructor
  · intro t x xm z arc; exact (partner_mem E p t z).mp ((neighbor_iff E).mpr ⟨x, xm, arc⟩)
  · intro close; apply (tight_image E p).mpr; apply Subset.antisymm _ (partner_sub E p S)
    intro y m; obtain ⟨x, xm, h⟩ := (neighbor_iff E).mp m
    exact mem_map.mpr ⟨p.val.symm y, close x xm _ (by simpa [Arc] using
      h), p.val.apply_symm_apply y⟩
private lemma stay {p : Matching E} {S : Finset L} (close : ∀ x ∈ S, ∀ z, Arc E p x z → z ∈ S)
    {x z} (r : Reach E p x z) (xm : x ∈ S) : z ∈ S := by
  induction r with | refl => exact xm | tail _ h ih => exact close _ ih _ h

/-- **Intrinsic description of the block order.** On finite sides with a perfect
matching, a contracted vertex reaches a second one exactly when every tight left set containing the
first contains the second. If reachability fails, the set reachable from the first supplies a
separating tight set.

Source: Bérczi et al., [§2.2, canonical partial order and its auxiliary-graph computation, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
public theorem reach_iff_tight [Fintype R] [DecidableRel E] (p : Matching E) (x z : L) :
    Reach E p x z ↔ ∀ S : Finset L, Tight E S → x ∈ S → z ∈ S := by
  classical
  let _ := Fintype.ofEquiv R p.val.symm
  refine ⟨fun r S h => stay E ((tight_iff_closed E p S).mp h) r, ?_⟩
  intro all; let S := univ.filter (Reach E p x)
  have mem (i : L) : i ∈ S ↔ Reach E p x i := by simp [S]
  apply (mem z).mp (all S ((tight_iff_closed E p S).mpr ?_) ((mem x).mpr .refl))
  intro i im j edge; exact (mem j).mpr (((mem i).mp im).tail edge)

/-- **Choice of matching does not affect reachability on finite sides.** When the left side is
finite (so the right side is too, by the matching), the entire preorder on the left vertex
labels, not just the number of strong components, is canonical.

Source: Bérczi et al., [§2.2, uniqueness and computation from an arbitrary maximum matching, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
public theorem reach_independent [Finite L] (p q : Matching E) (x z : L) :
    Reach E p x z ↔ Reach E q x z := by
  classical
  let _ := Fintype.ofFinite L; let _ := Fintype.ofEquiv L p.val
  rw [reach_iff_tight, reach_iff_tight]
private lemma allowed_tight [Fintype R] [DecidableRel E] {x : L} {y : R} (allow :
    Allowed E x y) {S : Finset L} (t : Tight E S) (ym : y ∈ neighbors E S) : x ∈ S := by
  obtain ⟨p, rfl⟩ := allow; exact (partner_mem E p t x).mp ym

/-- **Allowed edge or Hall obstruction.** On finite sides with a perfect matching, an
input edge can be used by a perfect matching unless some tight set excludes its left endpoint but
needs its right endpoint. For the converse, force the proposed edge and check Hall's inequalities on
the modified neighborhoods. This yields a genuine matching, not just a local capacity test.

Source: Bérczi et al., [Thm. 2.2 and eq. (2), printed pp. 4–5](https://arxiv.org/pdf/1612.08828v3#page=6); the forced-edge obstruction is derived using Hall's theorem. -/
public theorem allowed_iff_no_barrier [Fintype R] [DecidableRel E] (p : Matching E) (x : L) (y :
    R) :
    Allowed E x y ↔ E x y ∧ ∀ S : Finset L, Tight E S → y ∈ neighbors E S → x ∈ S := by
  classical
  let _ := Fintype.ofEquiv R p.val.symm
  refine ⟨fun h => ⟨allowed_edge E h, fun _ t => allowed_tight E h t⟩, ?_⟩
  rintro ⟨edge, no⟩
  let N (i : L) : Finset R := if i = x then {y} else univ.filter (E i)
  have eq (A : Finset L) (absent : x ∉ A) : A.biUnion N = neighbors E A := by
    ext v
    rw [mem_biUnion, neighbor_iff]; apply exists_congr; intro i; apply and_congr_right; intro im
    have ix : i ≠ x := fun h => absent (h ▸ im); simp [N, ix]
  -- Sets omitting the forced row see the original neighborhoods. A set containing
  -- it gains the forced column, unless its other rows already have positive surplus.
  have enough (S : Finset L) : S.card ≤ (S.biUnion N).card := by
    by_cases xin : x ∈ S
    · let A := S.erase x
      have out : x ∉ A := notMem_erase x S; have re : insert x A = S := insert_erase xin
      have cn : S.card = A.card + 1 := re ▸ card_insert_of_notMem out
      have ni : S.biUnion N = insert y (neighbors E A) := by
        nth_rw 1 [← re]; rw [biUnion_insert, eq A out]; simp [N]
      rw [cn, ni]; by_cases ym : y ∈ neighbors E A
      · rw [insert_eq_of_mem ym]; have le := hall E p A; by_contra! lt
        exact out (no A (by change (neighbors E A).card = A.card; omega) ym)
      · rw [card_insert_of_notMem ym]; exact Nat.add_le_add_right (hall E p A) 1
    · rw [eq S xin]; exact hall E p S
  obtain ⟨f, inj, each⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp enough
  let q := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,
    Fintype.card_congr p.val⟩)
  have hit : f x = y := by simpa [N] using each x
  refine ⟨⟨q, fun i => ?_⟩, hit⟩; by_cases ix : i = x
  · subst i; simpa [q, hit] using edge
  · simpa [N, ix, q] using each i

/-- **Alternating strong-component criterion for allowed edges.** On finite sides,
contract the reference perfect matching. An input edge `x—p(z)` is allowed precisely when `z`
reaches `x`; the edge itself gives the forward arc. In particular every edge internal to a strong
component is matching-covered, and every cross-component edge is forbidden.

Source: Bérczi et al., [Thm. 2.2, conditions 4–5, and the SCC construction, printed pp. 4–5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
public theorem allowed_iff_return [Finite L] (p : Matching E) (x z : L) :
    Allowed E x (p.val z) ↔ Arc E p x z ∧ Reach E p z x := by
  classical
  let _ := Fintype.ofFinite L; let _ := Fintype.ofEquiv L p.val
  rw [allowed_iff_no_barrier E p, reach_iff_tight E p]
  exact and_congr_right (fun _ => forall_congr' (fun S => forall_congr' (fun t => imp_congr_left
    (partner_mem E p t z))))


section Blocks
variable [Fintype R] [DecidableRel E]
/-- **Tight-set profile of a row.** Record the family of all tight left sets
containing it. This invariant is defined without choosing a reference matching.
Profile inclusion uses the forward-reach orientation of the block order.

Source: Bérczi et al., [§2.2, uniqueness and the order from minimizers, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
@[expose] public def profile (x : L) : Set (Finset L) := {S | Tight E S ∧ x ∈ S}

/-- **Canonical fine DM blocks.** The labels are the tight-set profiles realized by rows,
ordered by inclusion. For a finite bipartite graph with a perfect matching they identify
the fine blocks. An arc goes up in this order, opposite to the source’s printed order;
the underlying partition does not change.

Source: Bérczi et al., [§2.2, canonical partially ordered partition, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
public abbrev Block := ↥(Set.range (profile E))

/-- **Canonical row label.** Two rows have the same label exactly when no tight
left set separates them.

Source: Bérczi et al., [§2.2, lattice of minimizers, printed pp. 4–5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
@[expose] public def row (x : L) : Block E := ⟨profile E x, x, rfl⟩

/-- **Block label of a right vertex.** Transport the right vertex through a
perfect matching to its left partner. The independence theorem below proves that
this assigns the same actual block for every reference matching.

Source: Bérczi et al., [§2.2, computation using any maximum matching, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
@[expose] public def col (p : Matching E) (y : R) := row E (p.val.symm y)
private lemma row_surj : Surjective (row E) := by rintro ⟨c, x, rfl⟩; exact ⟨x, rfl⟩
private lemma mates (p : Matching E) (x : L) : col E p (p.val x) = row E x := by simp [col]

/-- **Reachability order on the fine blocks.** The canonical label of one row is
below another exactly when the second is reachable from the first in the contraction.
In particular the statement determines the order even when no single arc joins the rows.

Source: Bérczi et al., [§2.2, canonical order and the auxiliary graph, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7); here the order is oriented forward. -/
public theorem row_le_iff (p : Matching E) (x z : L) : row E x ≤ row E z ↔ Reach E p x z := by
  rw [reach_iff_tight]; change (∀ ⦃S : Finset L⦄, S ∈ profile E x → S ∈ profile E z) ↔ _
  exact ⟨fun h S t xm => (h ⟨t, xm⟩).2, fun h S ⟨t, xm⟩ => ⟨t, h S t xm⟩⟩

/-- **Strong components are intrinsic row blocks.** The two directed reachability
tests identify exactly the equal tight-set profiles. This is equality of labels,
not an equality only up to renumbering the strong components.

Source: Bérczi et al., [§2.2, auxiliary graph and uniqueness, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
public theorem same_block_iff (p : Matching E) (x z : L) :
    row E x = row E z ↔ Reach E p x z ∧ Reach E p z x := by
  rw [le_antisymm_iff, row_le_iff E p, row_le_iff E p]

/-- **Block-triangular incidence.** Every graph edge points weakly upwards in
the block poset. Incomparable blocks have no such edge in either direction. An edge
need not exist for every comparable pair of blocks.

Source: Bérczi et al., [§2.2, order on the auxiliary strong components, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
public theorem edge_order (p : Matching E) {x : L} {y : R} (e : E x y) : row E x ≤ col E p y := by
  apply (row_le_iff E p ..).mpr
  exact .single (show Arc E p x (p.val.symm y) by simpa [Arc] using e)

/-- **All and only internal edges occur in perfect matchings.** Within a block
every input edge occurs in some perfect matching. An actual edge between different
blocks occurs in none, even though a forward contracted path exists.

Source: Bérczi et al., [Thm. 2.2, conditions 4–5, printed p. 4](https://arxiv.org/pdf/1612.08828v3#page=6). -/
public theorem allowed_iff_internal (p : Matching E) (x : L) (y : R) :
    Allowed E x y ↔ E x y ∧ row E x = col E p y := by
  let _ := Fintype.ofEquiv R p.val.symm
  obtain ⟨z, rfl⟩ := p.val.surjective y; rw [mates, allowed_iff_return E p, same_block_iff E p]
  exact ⟨fun ⟨edge, back⟩ => ⟨edge, .single edge, back⟩, fun ⟨edge, _, back⟩ => ⟨edge, back⟩⟩

/-- **Right-side labels are independent of the reference matching.** Different
references may pair a column with different rows, but those rows lie in the very same
fine block, so the partition on both original vertex sets is canonical.

Source: Bérczi et al., [§2.2, canonical partition, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
public theorem col_independent (p q : Matching E) (y : R) : col E p y = col E q y := by
  obtain ⟨x, rfl⟩ := q.val.surjective y
  rw [mates]; exact ((allowed_iff_internal E p ..).mp (matched E q x)).2.symm
private def index (p : Matching E) : L ⊕ R → L := Sum.elim id p.val.symm
omit [Fintype R] [DecidableRel E] in
private lemma from_index (p : Matching E) (v : L ⊕ R) : (Plummer.graph (Allowed E)).Reachable (.inl
    (index E p v)) v := by
  cases v with
  | inl x => exact .refl _
  | inr y => exact (show (Plummer.graph (Allowed E)).Adj (.inl (p.val.symm y)) (.inr y) from
    ⟨p, p.val.apply_symm_apply y⟩).reachable
omit [Fintype R] [DecidableRel E] in
private lemma via_allowed [Finite L] {p : Matching E} {x z} (r : Reach E p x z) (back :
    Reach E p z x) :
    (Plummer.graph (Allowed E)).Reachable (.inl x) (.inl z) := by
  induction r with
  | refl => exact .refl _
  | @tail u v before edge ih =>
    have bridge : Allowed E u (p.val v) := (allowed_iff_return E p u v).mpr ⟨edge,
      back.trans before⟩
    have jump := (show (Plummer.graph (Allowed E)).Adj (.inl u) (.inr (p.val v)) from
      bridge).reachable
    have mate := (show (Plummer.graph (Allowed E)).Adj (.inl v) (.inr (p.val v)) from
      matched E p v).reachable
    exact ((ih ((ReflTransGen.single edge).trans back)).trans jump).trans mate.symm

/-- **Fine blocks are the connected components of the union of perfect matchings.**
On finite sides with a perfect matching, this is undirected connectivity on the original two sides,
using precisely the allowed edges. It agrees with mutual directed reachability after contracting any
one matching.

Source: Bérczi et al., [Thm. 2.2, conditions 2, 4–5, and SCC construction, printed pp. 4–5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
public theorem components_iff (p : Matching E) (v w : L ⊕ R) :
    (Plummer.graph (Allowed E)).Reachable v w ↔ Sum.elim (row E) (col E p) v =
      Sum.elim (row E) (col E p) w := by
  let _ := Fintype.ofEquiv R p.val.symm
  constructor
  · rintro ⟨walk⟩; induction walk with
    | nil => rfl
    | @cons a b c edge walk ih =>
      apply Eq.trans _ ih
      cases a <;> cases b <;> first | exact edge.elim | exact
        ((allowed_iff_internal E p ..).mp edge).2 | exact
          ((allowed_iff_internal E p ..).mp edge).2.symm
  · intro eq; have rep (a : L ⊕ R) : row E (index E p a) = Sum.elim (row E) (col E p) a := by
      cases a <;> rfl
    have r := (same_block_iff E p ..).mp ((rep v).trans (eq.trans (rep w).symm))
    exact ((from_index E p v).symm.trans (via_allowed E r.1 r.2)).trans (from_index E p w)

/-- **The Hall-tight sets are the upper sets of blocks.** This order isomorphism
uses inclusion on both sides. Its inverse expands a collection of blocks to its rows;
thus it describes every tight left set, not merely a chain of nested examples.

Source: Bérczi et al., [§2.2, eq. (2), lattice and canonical block order, printed pp. 4–5](https://arxiv.org/pdf/1612.08828v3#page=7). Our reachability order is forward, hence successor-closed sets are upper sets. -/
public noncomputable def tightUpperIso [Fintype L] (p : Matching E) :
    {S : Finset L // Tight E S} ≃o {U : Set (Block E) // IsUpperSet U} := by
  classical
  let up (S : Finset L) := (row E) '' (S : Set L)
  let down (U : Set (Block E)) := univ.filter (fun x => row E x ∈ U)
  have closed {S} (t : Tight E S) : IsUpperSet (up S) := by
    rintro c k le ⟨x, xm, rfl⟩; obtain ⟨z, rfl⟩ := row_surj E k
    exact ⟨z, ((reach_iff_tight E p x z).mp ((row_le_iff E p x z).mp le)) S t xm, rfl⟩
  have tight {U} (h : IsUpperSet U) : Tight E (down U) := by
    apply (tight_iff_closed E p _).mpr
    intro x xm z edge; simp only [down, mem_filter, mem_univ, true_and] at xm ⊢
    exact h ((row_le_iff E p x z).mpr (.single edge)) xm
  have recover {S} (t : Tight E S) : down (up S) = S := by
    ext x; simp only [down, up, mem_filter, mem_univ, true_and, Set.mem_image, mem_coe]; constructor
    · rintro ⟨z, zm, eq⟩
      have reach := ((same_block_iff E p ..).mp eq).1
      exact (reach_iff_tight E p ..).mp reach S t zm
    · exact fun h => ⟨x, h, rfl⟩
  refine ⟨⟨fun S => ⟨up S.val, closed S.prop⟩, fun U => ⟨down U.val, tight U.prop⟩,
    fun S => Subtype.ext (recover S.prop), ?_⟩, ?_⟩
  · intro U; apply Subtype.ext; ext c; obtain ⟨x, rfl⟩ := row_surj E c; constructor
    · rintro ⟨z, zm, eq⟩; exact eq ▸ (mem_filter.mp zm).2
    · exact fun h => ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  · intro S T; change up S.val ⊆ up T.val ↔ S.val ⊆ T.val; refine ⟨?_, fun h => Set.image_mono h⟩
    intro h x xm; have proof := h (show row E x ∈ up S.val from ⟨x, xm, rfl⟩)
    have m : x ∈ down (up T.val) := mem_filter.mpr ⟨mem_univ _, proof⟩; rwa [recover T.prop] at m

/-- **Strict Hall criterion for a single fine block.** In a perfect-matchable
finite bipartite graph every proper nonempty left set has more neighbors than rows
exactly when all rows reach one another after contraction. With a perfect matching on
nonempty sides this means there is one fine block. On empty sides both conditions hold
vacuously, but there is no occupied block.

Source: Bérczi et al., [§3.2, Lemma 3.2, printed p. 7](https://arxiv.org/pdf/1612.08828v3#page=9), for at least two columns; the vacuous boundary cases are included here. -/
public theorem irreducible_iff [Fintype L] (p : Matching E) :
    (∀ x z, Reach E p x z) ↔ ∀ S : Finset L, S.Nonempty → S ≠ univ →
      S.card < (neighbors E S).card := by
  constructor
  · intro all S ⟨x, xm⟩ proper; have base := hall E p S; by_contra! weak
    have tight : Tight E S := Nat.le_antisymm weak base
    exact proper (eq_univ_of_forall (fun z => (reach_iff_tight E p x z).mp (all x z) S tight xm))
  · intro strict x z; apply (reach_iff_tight E p x z).mpr; intro S t xm; by_contra zm
    have proper : S ≠ univ := fun eq => zm (eq ▸ mem_univ z)
    exact (strict S ⟨x, xm⟩ proper).ne t.symm
end Blocks


section GraphMatchings
private def matchingSubgraph (p : Matching E) : (Plummer.graph E).Subgraph :=
  SimpleGraph.toSubgraph (Plummer.graph (fun x y => p.val x = y)) (by
    intro x y h; cases x <;> cases y <;> first | exact h.elim | exact h ▸ p.prop _)
private lemma isPerfect (p : Matching E) : (matchingSubgraph E p).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]; rintro (x | y)
  · refine ⟨.inr (p.val x), rfl, ?_⟩; rintro (z | r) h; · exact h.elim
    exact congrArg Sum.inr (show p.val x = r from h).symm
  · refine ⟨.inl (p.val.symm y), p.val.apply_symm_apply y, ?_⟩; rintro (z | r) h
    · exact congrArg Sum.inl (p.val.injective ((show p.val z = y from
        h).trans (p.val.apply_symm_apply y).symm))
    · exact h.elim
private lemma recoverMatching (M : (Plummer.graph E).Subgraph) (perfect : M.IsPerfectMatching) :
    ∃ p : Matching E, matchingSubgraph E p = M := by
  classical
  have all := Subgraph.isPerfectMatching_iff.mp perfect
  have left (x : L) : ∃! y : R, M.Adj (.inl x) (.inr y) := by
    obtain ⟨v, hv, uniq⟩ := all (.inl x); cases v with
    | inl z => exact (M.adj_sub hv).elim
    | inr y => exact ⟨y, hv, fun z hz => Sum.inr.inj (uniq _ hz)⟩
  have right (y : R) : ∃! x : L, M.Adj (.inl x) (.inr y) := by
    obtain ⟨v, hv, uniq⟩ := all (.inr y); cases v with
    | inl x => exact ⟨x, M.symm.symm _ _ hv, fun z hz => Sum.inl.inj (uniq _ (M.symm.symm _ _ hz))⟩
    | inr z => exact (M.adj_sub hv).elim
  let f (x : L) := (left x).choose
  have adj (x : L) : M.Adj (.inl x) (.inr (f x)) := (left x).choose_spec.1
  let g (y : R) := (right y).choose
  let eqv : L ≃ R := ⟨f, g, fun x => ((right (f x)).choose_spec.2 x (adj x)).symm, fun y => ((left
    (g y)).choose_spec.2 y (right y).choose_spec.1).symm⟩
  let p : Matching E := ⟨eqv, fun x => M.adj_sub (adj x)⟩
  have edge_eq (x : L) (y : R) : p.val x = y ↔ M.Adj (.inl x) (.inr y) :=
    ⟨fun h => h ▸ adj x, fun h => ((left x).choose_spec.2 y h).symm⟩
  refine ⟨p, Subgraph.ext ?_ ?_⟩
  · exact (Subgraph.isSpanning_iff.mp (isPerfect E p).2).trans
      (Subgraph.isSpanning_iff.mp perfect.2).symm
  · funext x y; apply propext; cases x <;> cases y
    · exact ⟨False.elim, fun h => M.adj_sub h⟩
    · exact edge_eq ..
    · exact (edge_eq ..).trans ⟨M.symm.symm _ _, M.symm.symm _ _⟩
    · exact ⟨False.elim, fun h => M.adj_sub h⟩

/-- **Bijections along edges are the graph's perfect matchings.** The typed
row-to-column representation corresponds one-to-one with Mathlib's perfect matching
subgraphs on the original disjoint union of the two sides. No finiteness is needed
for this change of representation.

Source: Bérczi et al., [Thm. 2.2, printed p. 4](https://arxiv.org/pdf/1612.08828v3#page=6); the equivalence with the library representation is derived here. -/
public noncomputable def graphMatchingEquiv : Matching E ≃ {M :
    (Plummer.graph E).Subgraph // M.IsPerfectMatching} := by
  let f (p : Matching E) : {M : (Plummer.graph E).Subgraph // M.IsPerfectMatching} :=
    ⟨matchingSubgraph E p, isPerfect E p⟩
  apply Equiv.ofBijective f; constructor
  · intro p q eq; apply Subtype.ext; ext x
    have graphs : matchingSubgraph E p = matchingSubgraph E q := congrArg Subtype.val eq
    have h : (matchingSubgraph E p).Adj (.inl x) (.inr (p.val x)) := rfl
    rw [graphs] at h; exact (show q.val x = p.val x from h).symm
  · rintro ⟨M, perfect⟩; obtain ⟨p, eq⟩ := recoverMatching E M perfect; exact ⟨p, Subtype.ext eq⟩

/-- **Allowed edges in the library matching representation.** The support graph
used for the block decomposition is the union of the edge sets of all actual perfect
matching subgraphs; an edge missing from that union is not interpreted as allowed.

Source: Bérczi et al., [Thm. 2.2, conditions 4–5, printed p. 4](https://arxiv.org/pdf/1612.08828v3#page=6). -/
public theorem allowed_iff_matching_edge (x : L) (y : R) : Allowed E x y ↔
    ∃ M : (Plummer.graph E).Subgraph, M.IsPerfectMatching ∧ M.Adj (.inl x) (.inr y) := by
  constructor
  · rintro ⟨p, h⟩; exact ⟨_, isPerfect E p, h⟩
  · rintro ⟨M, perfect, m⟩; obtain ⟨p, rfl⟩ := recoverMatching E M perfect; exact ⟨p, m⟩
end GraphMatchings

section Factor
variable [Fintype R] [DecidableRel E]
/-- **Rows in one fine block.** These are original left vertex labels, not copies
introduced by the contraction.

Source: Bérczi et al., [Thm. 2.2, printed pp. 4–5](https://arxiv.org/pdf/1612.08828v3#page=6). -/
public abbrev Rows (c : Block E) := {x : L // row E x = c}

/-- **Columns in the same block.** Right incidence is transported by a reference
matching; the independence theorem identifies the fiber for different references.

Source: Bérczi et al., [Thm. 2.2, printed pp. 4–5](https://arxiv.org/pdf/1612.08828v3#page=6). -/
public abbrev Cols (p : Matching E) (c : Block E) := {y : R // col E p y = c}
private lemma preserves (p q : Matching E) (x : L) : col E p (q.val x) = row E x :=
    ((allowed_iff_internal E p x _).mp (matched E q x)).2.symm
private def restrictMatch (p q : Matching E) (c : Block E) : Matching (fun x :
    Rows E c => fun y : Cols E p c => E x.val y.val) :=
  ⟨q.val.subtypeEquiv (fun x => by rw [preserves E p q]), fun x => q.prop x.val⟩
private def assemble (p : Matching E) (h : ∀ c : Block E, Matching (fun x : Rows E c => fun y :
    Cols E p c => E x.val y.val)) : Matching E := by
  let q := (Equiv.sigmaFiberEquiv (row E)).symm.trans ((Equiv.sigmaCongrRight (fun c =>
    (h c).val)).trans (Equiv.sigmaFiberEquiv (col E p)))
  exact ⟨q, fun x => (h (row E x)).prop ⟨x, rfl⟩⟩

/-- **Perfect matchings factor independently across the fine blocks.** Restrict
a global matching to each balanced induced block. Conversely *any* tuple of perfect
matchings of those blocks assembles to a perfect matching on the original graph,
without testing the edges between blocks.

Source: Bérczi et al., [Thm. 2.2(2),(4),(5), printed p. 4](https://arxiv.org/pdf/1612.08828v3#page=6). -/
public def factorEquiv (p : Matching E) : Matching E ≃ ((c : Block E) → Matching (fun x :
    Rows E c => fun y : Cols E p c => E x.val y.val)) where
  toFun q := restrictMatch E p q
  invFun h := assemble E p h
  left_inv q := by apply Subtype.ext; ext x; rfl
  right_inv h := by funext c; apply Subtype.ext; ext ⟨x, hx⟩; subst c; rfl

/-- **The number of perfect matchings is a block product.** Count the matchings
of each balanced induced block and multiply; cross-block edges make no contribution.
The empty bipartite graph has the empty product, one.

Source: Bérczi et al., [Thm. 2.2(5), printed p. 4](https://arxiv.org/pdf/1612.08828v3#page=6); the cardinal formula follows by counting the independent choices. -/
public theorem matching_count (p : Matching E) : Nat.card (Matching E) =
    letI : Fintype L := Fintype.ofEquiv R p.val.symm
    letI : Fintype (Block E) := Fintype.ofFinite _
    ∏ c : Block E, Nat.card (Matching (fun x : Rows E c =>
      fun y : Cols E p c => E x.val y.val)) := by
  classical
  let _ := Fintype.ofEquiv R p.val.symm
  let _ := Fintype.ofFinite (Block E)
  exact (Nat.card_congr (factorEquiv E p)).trans Nat.card_pi

/-- **Each block has equally many rows and columns.** The reference matching
restricts to an actual bijection along edges, so equality is witnessed even when
several reference matchings are possible.

Source: Bérczi et al., [Thm. 2.2(2), printed p. 4](https://arxiv.org/pdf/1612.08828v3#page=6). -/
public theorem block_balanced (p : Matching E) (c : Block E) : Nat.card (Rows E c) = Nat.card
    (Cols E p c) := Nat.card_congr (restrictMatch E p p c).val
end Factor


section Compute
variable [Fintype L] [DecidableEq L] [DecidableRel E]
/-- **Bounded forward search on contracted pairs.** Retain all previously
reachable rows and add every destination of an outgoing arc at each round. No
permutation enumeration or graph of all possible matchings is constructed.

Source: Bérczi et al., [§2.2, auxiliary graph, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7); the bounded reachability implementation is derived here. -/
@[expose] public def flood (p : Matching E) (x : L) : ℕ → Finset L
  | 0 => {x}
  | k + 1 => let S := flood p x k
           S ∪ S.biUnion (fun z => univ.filter (fun v => E z (p.val v)))
private lemma flood_next (p : Matching E) (x z : L) (k : ℕ) : z ∈ flood E p x
    (k + 1) ↔ z ∈ flood E p x k ∨ ∃ i ∈ flood E p x k, Arc E p i z := by
  simp [flood, Arc]
private lemma flood_sub (p : Matching E) (x : L) (k : ℕ) : flood E p x k ⊆ flood E p x (k + 1) :=
    fun _ m => (flood_next ..).mpr (Or.inl m)
private lemma flood_self (p : Matching E) (x : L) (k : ℕ) : x ∈ flood E p x k := by
  induction k with | zero => simp [flood] | succ k ih => exact flood_sub E p x k ih
private lemma flood_sound {p : Matching E} {x z : L} {k : ℕ} (m : z ∈ flood E p x k) :
    Reach E p x z := by
  induction k generalizing z with
  | zero => obtain rfl := mem_singleton.mp m; exact .refl
  | succ k ih =>
    rcases (flood_next ..).mp m with old | ⟨i, im, edge⟩
    · exact ih old
    · exact (ih im).tail edge
private lemma saturated (p : Matching E) (x : L) (k : ℕ) :
    flood E p x (k + 1) = flood E p x k ∨ k + 1 ≤ (flood E p x k).card := by
  induction k with
  | zero => right; simp [flood]
  | succ k ih =>
    by_cases eq : flood E p x (k + 1) = flood E p x k
    · left; change flood E p x (k + 1) ∪ (flood E p x (k + 1)).biUnion _ = _; rw [eq]; exact eq
    · right; have sz := ih.resolve_left eq
      have lt := card_lt_card (ssubset_of_subset_of_ne (flood_sub E p x k) (Ne.symm eq)); omega

/-- **Forward search computes exact reachability.** After at most `|L|` rounds
the search has stabilized. This bound does not assume a topological order or that
the contracted graph is itself acyclic.

Source: Bérczi et al., [§2.2, SCC computation, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7); the elementary search bound is derived here. -/
public theorem flood_iff (p : Matching E) (x z : L) : z ∈ flood E p x
    (Fintype.card L) ↔ Reach E p x z := by
  let n := Fintype.card L
  have fixed : flood E p x (n + 1) = flood E p x n := by
    rcases saturated E p x n with eq | sz; · exact eq
    have le := card_le_univ (flood E p x n); change _ ≤ n at le; omega
  refine ⟨flood_sound E, fun r => stay E (S := flood E p x n) ?_ r (flood_self E p x n)⟩
  intro i im v arc; exact fixed ▸ (flood_next E p x v n).mpr (Or.inr ⟨i, im, arc⟩)

/-- **The row block of a specified vertex, computed on the original labels.**
Test mutual reachability rather than just forward reachability: one-way links between
blocks are not allowed matching edges.

Source: Bérczi et al., [§2.2, SCC computation, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
@[expose] public def blockRows (p : Matching E) (x : L) := (flood E p x
    (Fintype.card L)).filter (fun z => x ∈ flood E p z (Fintype.card L))

/-- **The executable row block agrees with the canonical block.** The result is
independent of which perfect matching the algorithm was handed.

Source: Bérczi et al., [§2.2, uniqueness and SCC computation, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
public theorem mem_blockRows [Fintype R] (p : Matching E) (x z : L) :
    z ∈ blockRows E p x ↔ row E x = row E z := by
  rw [blockRows, mem_filter, flood_iff, flood_iff, same_block_iff E p]

/-- **Compute the fine blocks on both sides.** Each pair consists of the rows
of a strong component and their matched columns; duplicate presentations by different
starting rows collapse to a single pair of finite sets.

Source: Bérczi et al., [§2.2, construction of the canonical partially ordered partition, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
@[expose] public def partition [DecidableEq R] (p : Matching E) := univ.image (fun x =>
    (blockRows E p x, (blockRows E p x).map p.val.toEmbedding))

/-- **Classify an edge without enumerating matchings.** Test its existence and
one reverse reachability query in the contraction. Missing edges are rejected as well.

Source: Bérczi et al., [Thm. 2.2 and SCC computation, printed pp. 4–5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
@[expose] public def isAllowed (p : Matching E) (x : L) (y : R) := decide
    (E x y ∧ x ∈ flood E p (p.val.symm y) (Fintype.card L))

/-- **Correct classification of every original edge.** A positive result is
equivalent to a perfect matching through the specific edge, not just to equality
of its endpoint blocks.

Source: Bérczi et al., [Thm. 2.2, conditions 4–5, printed p. 4](https://arxiv.org/pdf/1612.08828v3#page=6). -/
public theorem isAllowed_iff (p : Matching E) (x : L) (y : R) :
    isAllowed E p x y = true ↔ Allowed E x y := by
  obtain ⟨z, rfl⟩ := p.val.surjective y
  simp only [isAllowed, decide_eq_true_eq, Equiv.symm_apply_apply, flood_iff,
    allowed_iff_return E p]
  rfl

/-- **A Hall certificate for a forbidden input edge.** Return the rows reachable
from the matched partner of the right endpoint. For an actual forbidden edge this
is a tight set excluding the left endpoint and needing the right endpoint.

Source: Bérczi et al., [§2.2, eq. (2) and the auxiliary graph, printed pp. 4–5](https://arxiv.org/pdf/1612.08828v3#page=7); this negative certificate is derived here. -/
@[expose] public def barrier (p : Matching E) (y : R) := flood E p (p.val.symm y) (Fintype.card L)

/-- **The forbidden-edge certificate is sound and sharp.** The returned set is
tight and its right neighborhood contains `y`. Among actual edges into `y`, precisely
the forbidden ones start outside it.

Source: Bérczi et al., [§2.2, Thm. 2.2 and eq. (2), printed pp. 4–5](https://arxiv.org/pdf/1612.08828v3#page=6); the reachable witness is derived here. -/
public theorem barrier_spec [Fintype R] (p : Matching E) (y : R) :
    Tight E (barrier E p y) ∧ y ∈ neighbors E (barrier E p y) ∧ ∀ x, E x y → (x ∈ barrier E p y ↔
      Allowed E x y) := by
  have t : Tight E (barrier E p y) := by
    apply (tight_iff_closed E p _).mpr
    intro x xm z edge; exact (flood_iff E p ..).mpr (((flood_iff E p ..).mp xm).tail edge)
  have ym : y ∈ neighbors E (barrier E p y) := (neighbor_iff E).mpr ⟨p.val.symm y,
    flood_self E p _ (Fintype.card L), by simpa using p.prop (p.val.symm y)⟩
  refine ⟨t, ym, ?_⟩
  intro x e; rw [← isAllowed_iff E p, isAllowed, decide_eq_true_eq]; exact (and_iff_right e).symm

/-- **The computed two-sided partition is independent of the perfect matching.**
Both coordinates are equal as finite sets of the original vertex labels. In
particular, replacing the reference need not keep individual partners fixed.

Source: Bérczi et al., [§2.2, uniqueness of the partition, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
public theorem partition_independent [DecidableEq R] (p q : Matching E) :
    partition E p = partition E q := by
  let _ := Fintype.ofEquiv L p.val
  have eq (x : L) : blockRows E p x = blockRows E q x := by ext z; rw [mem_blockRows, mem_blockRows]
  have right (x : L) : (blockRows E p x).map p.val.toEmbedding =
    (blockRows E q x).map q.val.toEmbedding := by
    ext y
    rw [mem_map_equiv, mem_map_equiv, mem_blockRows, mem_blockRows]
    change (row E x = col E p y) ↔ row E x = col E q y; rw [col_independent E p q]
  unfold partition; apply image_congr; intro x _; exact Prod.ext (eq x) (right x)
end Compute


section Chain
variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableRel E]
private lemma flood_tight (p : Matching E) (x : L) : Tight E (flood E p x (Fintype.card L)) := by
  have h := (barrier_spec E p (p.val x)).1; simpa [barrier] using h
omit [Fintype L] in
private lemma tight_union (p : Matching E) {S T : Finset L} (s : Tight E S) (t : Tight E T) :
    Tight E (S ∪ T) := by
  apply (tight_iff_closed E p _).mpr; intro x xm z edge; rcases mem_union.mp xm with m | m
  · exact mem_union_left _ ((tight_iff_closed E p _).mp s x m z edge)
  · exact mem_union_right _ ((tight_iff_closed E p _).mp t x m z edge)

/-- **Successive tight sets recover exactly one fine block.** Suppose `S` is a
proper subset of `T`, both tight. No tight set lies strictly in between exactly when
the newly added rows are one full block and the newly added neighbors are precisely
its columns. Thus consecutive terms of *any* maximal tight-set chain recover the
same two-sided blocks, without a tie rule for choosing a chain.

Source: Bérczi et al., [§2.2, construction by maximal chains and uniqueness, printed pp. 4–5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
public theorem cover_iff_block [DecidableEq R] (p : Matching E) {S T : Finset L} (s :
    Tight E S) (t : Tight E T) (st : S ⊂ T) :
    (∀ U : Finset L, Tight E U → S ⊆ U → U ⊆ T → U = S ∨ U = T) ↔
    ∃ x ∈ T \ S, T \ S = blockRows E p x ∧ neighbors E T \ neighbors E S =
      (blockRows E p x).map p.val.toEmbedding := by
  have interior {x : L} (xm : x ∈ T) : flood E p x (Fintype.card L) ⊆ T :=
    fun z m => (reach_iff_tight E p ..).mp ((flood_iff E p ..).mp m) _ t xm
  constructor
  · -- Closing S together with one new row must give T in a cover interval.
    intro cover; obtain ⟨x, xt, xs⟩ := exists_of_ssubset st
    have up {y : L} (yt : y ∈ T) (ys : y ∉ S) : S ∪ flood E p y (Fintype.card L) = T := by
      rcases cover _ (tight_union E p s (flood_tight E p y)) subset_union_left
        (union_subset st.subset (interior yt)) with h | h
      · exact (ys (h ▸ mem_union_right S (flood_self E p y _))).elim
      · exact h
    have reaches {y z : L} (ym : y ∈ T \ S) (zm : z ∈ T \ S) : Reach E p y z := by
      have u := up (mem_sdiff.mp ym).1 (mem_sdiff.mp ym).2
      have m := (mem_sdiff.mp zm).1; rw [← u] at m
      exact (flood_iff E p ..).mp ((mem_union.mp m).resolve_left (mem_sdiff.mp zm).2)
    have xm := mem_sdiff.mpr ⟨xt, xs⟩
    have shape : T \ S = blockRows E p x := by
      ext z; rw [mem_blockRows, same_block_iff E p]; constructor
      · exact fun zm => ⟨reaches xm zm, reaches zm xm⟩
      · rintro ⟨xz, zx⟩
        exact mem_sdiff.mpr ⟨(reach_iff_tight E p ..).mp xz _ t xt, fun zs => xs
          ((reach_iff_tight E p ..).mp zx _ s zs)⟩
    refine ⟨x, xm, shape, ?_⟩
    rw [(tight_image E p).mp t, (tight_image E p).mp s, ← shape]
    ext y; simp only [mem_sdiff, mem_map_equiv]
  · rintro ⟨x, xm, shape, _⟩ U u su ut; by_cases eq : U = S; · exact Or.inl eq
    right
    apply Subset.antisymm ut
    obtain ⟨y, yu, ys⟩ := exists_of_ssubset (ssubset_of_subset_of_ne su (Ne.symm eq))
    have yb : y ∈ blockRows E p x := shape ▸ mem_sdiff.mpr ⟨ut yu, ys⟩
    intro z zt; by_cases zs : z ∈ S; · exact su zs
    have zb : z ∈ blockRows E p x := shape ▸ mem_sdiff.mpr ⟨zt, zs⟩
    have eq := ((mem_blockRows E p ..).mp yb).symm.trans ((mem_blockRows E p ..).mp zb)
    exact (reach_iff_tight E p ..).mp ((same_block_iff E p ..).mp eq).1 U u yu
end Chain

section Internal
variable [Fintype R] [DecidableRel E]
private lemma stay_inside (p : Matching E) (c : Block E) {x z : L} (reach : Reach E p x z)
    (back : Reach E p z x) (xc : row E x = c) (zc : row E z = c) :
    Reach (fun a : Rows E c => fun b : Cols E p c => E a.val b.val) (restrictMatch E p p c) ⟨x,
      xc⟩ ⟨z, zc⟩ := by
  induction reach with
  | refl => exact .refl
  | @tail u v before edge ih =>
    have rev := (ReflTransGen.single edge).trans back
    have uc := ((same_block_iff E p x u).mpr ⟨before, rev⟩).symm.trans xc
    exact (ih rev uc).tail (show Arc _ (restrictMatch E p p c) ⟨u, uc⟩ ⟨v, zc⟩ from edge)

/-- **Each induced block is DM-irreducible in its own right.** Every nonempty
proper subset of its rows has strictly more neighbors *inside that block*. This is
stronger than balance or merely having a perfect matching, and prevents a nontrivial
further tight-set decomposition of an individual block.

Source: Bérczi et al., [§3.2, Lemma 3.2, printed p. 7](https://arxiv.org/pdf/1612.08828v3#page=9), for the nontrivial balanced case. A singleton block has no nonempty proper row subset. -/
public theorem strict_hall_in_block (p : Matching E) (c : Block E) :
    letI := Fintype.ofEquiv R p.val.symm
    letI := Fintype.ofFinite (Rows E c)
    letI := Fintype.ofFinite (Cols E p c)
    ∀ X : Finset (Rows E c), X.Nonempty → X ≠ univ →
      X.card < (neighbors (fun x : Rows E c => fun y : Cols E p c => E x.val y.val) X).card := by
  classical
  let _ := Fintype.ofEquiv R p.val.symm
  let _ := Fintype.ofFinite (Rows E c); let _ := Fintype.ofFinite (Cols E p c)
  apply (irreducible_iff _ (restrictMatch E p p c)).mp
  intro x z; have both := (same_block_iff E p x.val z.val).mp (x.prop.trans z.prop.symm)
  exact stay_inside E p c both.1 both.2 x.prop z.prop
end Internal

/-- **A nonreference allowed edge can be realized by one permutation-orbit switch.** A permutation
of the rows with a single nontrivial orbit replaces the reference edges along that orbit only; all
other pairs remain fixed. On finite sides the switch follows a finite alternating cycle; otherwise
it may follow a doubly infinite alternating path. Conversely any such admissible switch placing
the specified edge gives a perfect matching through it.

Source: Bérczi et al.,
[§2.2, matching-covered blocks and auxiliary matching arcs, printed pp. 4–5](https://arxiv.org/pdf/1612.08828v3#page=7);
the single-orbit witness follows by decomposing the difference of two perfect matchings. -/
public theorem allowed_iff_cycle_switch (p : Matching E) (x : L) (y : R) (different :
    p.val x ≠ y) : Allowed E x y ↔
    ∃ f : Equiv.Perm L, f.IsCycle ∧ p.val (f x) = y ∧ ∀ z, E z (p.val (f z)) := by
  classical
  constructor
  · rintro ⟨q, rfl⟩; let f : Equiv.Perm L := q.val.trans p.val.symm
    have changed : f x ≠ x := fun eq => different ((congrArg p.val eq).symm.trans
      (p.val.apply_symm_apply _))
    refine ⟨f.cycleOf x, Equiv.Perm.isCycle_cycleOf f changed, ?_, ?_⟩
    · rw [Equiv.Perm.cycleOf_apply_self]; exact p.val.apply_symm_apply _
    · intro z; by_cases same : f.SameCycle x z
      · rw [same.cycleOf_apply]; simpa [f] using q.prop z
      · rw [Equiv.Perm.cycleOf_apply_of_not_sameCycle same]; exact p.prop z
  · rintro ⟨f, _, atX, edges⟩; exact ⟨⟨f.trans p.val, edges⟩, atX⟩


/-- **Replay a positive matching-edge certificate.** A duplicate-free cyclic
list of rows rotates their matched columns once and leaves the other pairs unchanged.
The result is returned only if every proposed pair is an input edge. The empty list
is the identity switch, so reference edges need no nontrivial cycle.

Source: Bérczi et al., [§2.2, auxiliary matching arcs, printed p. 5](https://arxiv.org/pdf/1612.08828v3#page=7); the cyclic witness checker is derived here. -/
@[expose] public def rotate? [Fintype L] [DecidableEq L] [DecidableRel E] (p : Matching E) (l :
    List L) : Option (Matching E) :=
  let f := l.formPerm.trans p.val
  if h : l.Nodup ∧ ∀ z, E z (f z) then some ⟨f, h.2⟩ else none

/-- **Every allowed edge has a single-cycle replay certificate.** On finite sides with
a reference perfect matching, the verifier returns an actual perfect matching which pairs the
requested endpoints. Completeness uses only the cycle through the requested row in the difference of
two matchings; it does not require changing partners in several disjoint cycles.

Source: Bérczi et al., [Thm. 2.2, matching-covered blocks, printed p. 4](https://arxiv.org/pdf/1612.08828v3#page=6); completeness of the explicit cycle certificate is derived here. -/
public theorem rotate_complete [Fintype L] [DecidableEq L] [DecidableRel E] (p : Matching E) (x :
    L) (y : R) :
    Allowed E x y ↔ ∃ (l : List L) (q : Matching E), rotate? E p l = some q ∧ q.val x = y := by
  refine ⟨?_, fun ⟨_, q, _, atX⟩ => ⟨q, atX⟩⟩
  intro a; by_cases eq : p.val x = y
  · refine ⟨[], p, ?_, eq⟩; unfold rotate?; dsimp only; split_ifs with ok
    · apply congrArg some; apply Subtype.ext; ext; rfl
    · exact (ok ⟨by simp, p.prop⟩).elim
  obtain ⟨f, cycle, hit, ok⟩ := (allowed_iff_cycle_switch E p x y eq).mp a
  let l := f.toList x
  have mv : f x ≠ x := fun h => eq (h ▸ hit)
  have rot : l.formPerm = f := (Equiv.Perm.formPerm_toList f x).trans (cycle.cycleOf_eq mv)
  let q : Matching E := ⟨f.trans p.val, ok⟩; refine ⟨l, q, ?_, hit⟩
  unfold rotate?; dsimp only; split_ifs with h
  · apply congrArg some; exact Subtype.ext (congrArg (fun t : Equiv.Perm L => t.trans p.val) rot)
  · exact (h ⟨Equiv.Perm.nodup_toList f x, fun z => by rw [rot]; exact ok z⟩).elim


/-- **Exact specification of the two-sided decomposition output.** Each returned
pair comprises all rows and all columns of one occupied fine block, and every block
is returned. Thus vertices are not lost when repeated row presentations are removed.

Source: Bérczi et al., [§2.2, Thm. 2.2 and the two-sided partition, printed pp. 4–5](https://arxiv.org/pdf/1612.08828v3#page=7). -/
public theorem mem_partition_iff [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
  [DecidableRel E] (p : Matching E) (S : Finset L) (T : Finset R) :
    (S, T) ∈ partition E p ↔ ∃ c : Block E, (∀ x, x ∈ S ↔ row E x = c) ∧ (∀ y, y ∈ T ↔ col E p y =
      c) := by
  constructor
  · intro m
    obtain ⟨x, _, eq⟩ := mem_image.mp m
    cases eq; refine ⟨row E x, fun z => (mem_blockRows E p x z).trans eq_comm, ?_⟩
    intro y; rw [mem_map_equiv, mem_blockRows]; exact eq_comm
  · rintro ⟨c, rows, cols⟩; obtain ⟨x, rfl⟩ := row_surj E c
    refine mem_image.mpr ⟨x, mem_univ _, Prod.ext ?_ ?_⟩
    · ext z; rw [mem_blockRows, rows]; exact eq_comm
    · ext y; rw [mem_map_equiv, mem_blockRows, cols]; exact eq_comm

/-- **The allowed-edge component type is the block type.** Quotienting the
original disjoint union by undirected paths of allowed edges gives precisely the
canonical block labels. A column maps to the block of its partner, independently of
the chosen reference; a row maps to its own profile.

Source: Bérczi et al., [Thm. 2.2, conditions 2, 4–5, printed p. 4](https://arxiv.org/pdf/1612.08828v3#page=6). -/
public noncomputable def componentEquiv [Fintype R] [DecidableRel E] (p : Matching E) :
    (Plummer.graph (Allowed E)).ConnectedComponent ≃ Block E := by
  let f : (Plummer.graph (Allowed E)).ConnectedComponent → Block E :=
    Quot.lift (Sum.elim (row E) (col E p)) (fun x y => (components_iff E p x y).mp)
  apply Equiv.ofBijective f; constructor
  · intro u v
    refine Quot.induction_on₂ u v ?_
    intro x y h; exact ConnectedComponent.sound ((components_iff E p x y).mpr h)
  · intro c
    obtain ⟨x, rfl⟩ := row_surj E c
    exact ⟨(Plummer.graph (Allowed E)).connectedComponentMk (.inl x), rfl⟩

end SimpleGraph.FineDM
