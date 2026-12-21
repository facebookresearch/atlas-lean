/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Frucht
public import MathlibExt.Combinatorics.SimpleGraph.VertexTransitive
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Data.Set.Card

/-! # Left-invariant graphs on a coset space and their Cayley pullbacks

## References

* R. Barber and T. Dobson, *Finding automorphism groups of double coset graphs and Cayley graphs
  are equivalent*, arXiv:2407.02316v1 (2024); cited below as Barber and Dobson.
-/

namespace SimpleGraph.Sabidussi
open Function
universe u w
variable {V : Type u} {A : Type w} [Group A] {G : SimpleGraph V}

/-- **Connection data for a loopless undirected coset graph.** The connection set is disjoint
from the stabilizer, closed under inverse, and is a union of whole double cosets. The subgroup
is arbitrary: no normality hypothesis is hidden in the coset space.

Source: Barber and Dobson, [Defs. 2.9–2.11, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3); inverse closure is the undirected specialization. -/
@[expose] public def Admissible (H : Subgroup A) (D : Set A) := Disjoint (H : Set A) D ∧
  (∀ a : A, a⁻¹ ∈ D ↔ a ∈ D) ∧ ∀ a ∈ D, DoubleCoset.doubleCoset a H H ⊆ D

private lemma sameCoset {H : Subgroup A} {g h : A} : (QuotientGroup.mk g :
    A ⧸ H) = QuotientGroup.mk h ↔ g⁻¹ * h ∈ H := by
  rw [Quotient.eq'', QuotientGroup.leftRel_apply]
private lemma change_reps {H : Subgroup A} {D : Set A} (good : Admissible H D) {a b x y : A}
    (ax : (QuotientGroup.mk a : A ⧸ H) = QuotientGroup.mk x) (by' : (QuotientGroup.mk b : A ⧸ H) =
      QuotientGroup.mk y) (ab : a⁻¹ * b ∈ D) : x⁻¹ * y ∈ D := by
  -- Replacing each representative multiplies the connecting difference on each side by H.
  apply good.2.2 _ ab; apply DoubleCoset.mem_doubleCoset.mpr
  refine ⟨x⁻¹ * a, sameCoset.mp ax.symm, b⁻¹ * y, sameCoset.mp by', ?_⟩; simp [mul_assoc]

/-- **The undirected graph on left cosets.** A representative `a` is linked to `b` when
`a⁻¹b` is in the connection set. Double-coset saturation makes the choice of representatives
irrelevant. This quotient is a type of left cosets, not a group quotient.

Source: Barber and Dobson, [Def. 2.10, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3). -/
@[expose] public def cosetGraph (H : Subgroup A) (D : Set A) (good : Admissible H D) :
    SimpleGraph (A ⧸ H) where
  Adj i j := ∃ a b : A, QuotientGroup.mk a = i ∧ QuotientGroup.mk b = j ∧ a⁻¹ * b ∈ D
  symm := ⟨by
    rintro i j ⟨a, b, rfl, rfl, m⟩; refine ⟨b, a, rfl, rfl, ?_⟩; simpa using (good.2.1 _).mpr m⟩
  loopless := ⟨by
    rintro i ⟨a, b, ai, bi, m⟩
    exact Set.disjoint_left.mp good.1 (sameCoset.mp (ai.trans bi.symm)) m⟩

/-- **Representative-independent adjacency test.** Any pair of representatives of the two
left cosets gives the same answer. In particular one must allow independent changes at the
two endpoints, not only simultaneous conjugation.

Source: Barber and Dobson, [Def. 2.10, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3). -/
public theorem coset_adj {H : Subgroup A} {D : Set A} (good : Admissible H D) (x y : A) :
    (cosetGraph H D good).Adj (QuotientGroup.mk x) (QuotientGroup.mk y) ↔ x⁻¹ * y ∈ D :=
  ⟨fun ⟨_, _, hx, hy, h⟩ => change_reps good hx hy h, fun h => ⟨x, y, rfl, rfl, h⟩⟩

private lemma left_adj {H : Subgroup A} {D : Set A} (good : Admissible H D) (g : A) (i j : A ⧸ H) :
    (cosetGraph H D good).Adj (g • i) (g • j) ↔ (cosetGraph H D good).Adj i j := by
  induction i, j using Quotient.inductionOn₂' with
  | _ a b =>
    change (cosetGraph H D good).Adj (QuotientGroup.mk (g * a)) (QuotientGroup.mk (g * b)) ↔ _
    rw [coset_adj, coset_adj]; simp [mul_assoc]

/-- **Coset translations as graph automorphisms.** Left multiplication on the cosets
preserves adjacency. It defines a homomorphism even if the subgroup has nontrivial normal
core, in which case this homomorphism need not be injective.

Source: Barber and Dobson, [Def. 2.10 and discussion of core-freeness, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3). -/
public def cosetTranslations {H : Subgroup A} {D : Set A} (good : Admissible H D) :
    A →* (cosetGraph H D good ≃g cosetGraph H D good) where
  toFun g := {toEquiv := MulAction.toPerm g, map_rel_iff' := left_adj good g _ _}
  map_one' := by ext q; change (1 : A) • q = q; simp
  map_mul' g h := by ext q; change (g * h) • q = g • h • q; rw [mul_smul]

/-- **Coset-action kernel is the normal core.** Faithfulness depends on the intersection of
all conjugates of the stabilizer, not on the stabilizer itself being trivial.

Source: Barber and Dobson, [discussion following Def. 2.10, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3); Mathlib's coset permutation kernel is transferred to graph automorphisms. -/
public theorem kernel_cosetTranslations {H : Subgroup A} {D : Set A} (good : Admissible H D) :
    (cosetTranslations good).ker = H.normalCore := by
  rw [H.normalCore_eq_ker]
  ext g; change cosetTranslations good g = 1 ↔ MulAction.toPermHom A (A ⧸ H) g = 1
  constructor
  · intro e; ext q; exact congrArg (fun f : cosetGraph H D good ≃g cosetGraph H D good => f q) e
  · intro e; ext q; exact congrArg (fun f : Equiv.Perm (A ⧸ H) => f q) e

/-- **Every double-coset graph is vertex-transitive.** The automorphism induced by `b*a⁻¹`
sends the coset of `a` to that of `b`, irrespective of normality or connectedness.

Source: Barber and Dobson, [§1, p. 1 and Def. 2.10, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3). -/
public theorem coset_transitive {H : Subgroup A} {D : Set A} (good : Admissible H D) :
    (cosetGraph H D good).IsVertexTransitive := by
  intro i j; induction i, j using Quotient.inductionOn₂' with
  | _ a b =>
    refine ⟨cosetTranslations good (b * a⁻¹), ?_⟩
    change QuotientGroup.mk (b * a⁻¹ * a) = _; rw [inv_mul_cancel_right]

/-- **Cayley adjacency is the pullback of coset adjacency.** Edges in the group occur between
all representatives of adjacent cosets, and never within one coset. The projection need not
be a graph covering map with bijective neighbor maps.

Source: Barber and Dobson, [§4, p. 6, discussion of Sabidussi's quotient and multiple](https://arxiv.org/pdf/2407.02316v1#page=6). -/
public theorem pullback {H : Subgroup A} {D : Set A} (good : Admissible H D) :
    (cosetGraph H D good).comap (QuotientGroup.mk : A → A ⧸ H) = mulCayley D := by
  ext a b; rw [comap_adj, coset_adj, mulCayley_adj]; constructor
  · intro step
    refine ⟨?_, Or.inl step⟩
    rintro rfl; exact Set.disjoint_left.mp good.1 H.one_mem (by simpa using step)
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa using (good.2.1 _).mpr h

/-- **The independent-fiber blow-up is a Cayley graph.** Replace each coset vertex by a
copy of the stabilizer, with complete bipartite adjacency between copies of adjacent cosets
and no edges inside a copy. This gives an actual graph isomorphism, even for a nonnormal
stabilizer, rather than just an equality of vertex counts.

Source: Barber and Dobson, [§4, p. 6, Sabidussi's Theorems 2 and 4](https://arxiv.org/pdf/2407.02316v1#page=6). -/
public noncomputable def blowUpIso {H : Subgroup A} {D : Set A} (good : Admissible H D) :
    mulCayley D ≃g (cosetGraph H D good).comap (Prod.fst : (A ⧸ H) × H → A ⧸ H) where
  toEquiv := Subgroup.groupEquivQuotientProdSubgroup
  map_rel_iff' := by
    intro a b; change ((cosetGraph H D good).comap QuotientGroup.mk).Adj a b ↔ _; rw [pullback]

/-- **Recover the connection set from the identity coset's neighbors.** Its elements are
exactly the representatives of the neighbor cosets. This gives uniqueness for a fixed coset
labeling, not for arbitrary abstractly isomorphic graphs.

Source: Barber and Dobson, [Def. 2.10, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3). -/
public theorem recover_steps {H : Subgroup A} {D : Set A} (good : Admissible H D) :
    QuotientGroup.mk ⁻¹' ((cosetGraph H D good).neighborSet (QuotientGroup.mk (1 : A))) = D := by
  ext a
  change (cosetGraph H D good).Adj (QuotientGroup.mk (1 : A)) (QuotientGroup.mk a) ↔ a ∈ D
  rw [coset_adj]; simp

/-- **Connection-set size and degree.** Every neighbor coset contributes exactly one entire
stabilizer-sized fiber to the connection set, so its cardinality is the stabilizer order
times the degree at any specified vertex in the finite case. The formal identity uses
`Nat.card` and `Set.ncard`, which take value zero on infinite types and sets; it is not
an identity of infinite cardinals.

Source: Barber and Dobson, [Defs. 2.9–2.10, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3); finite double-coset degree count. -/
public theorem size_steps {H : Subgroup A} {D : Set A} (good : Admissible H D) (q : A ⧸ H) :
    D.ncard = Nat.card H * ((cosetGraph H D good).neighborSet q).ncard := by
  let Γ := cosetGraph H D good; let o : A ⧸ H := QuotientGroup.mk 1
  obtain ⟨f, fo⟩ := coset_transitive good o q
  let E := QuotientGroup.preimageMkEquivSubgroupProdSet H (Γ.neighborSet o)
  have sz := Nat.card_congr E; rw [Nat.card_prod, Nat.card_coe_set_eq, recover_steps good] at sz
  have n := Nat.card_congr (f.mapNeighborSet o)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, fo] at n
  exact sz.trans (congrArg (Nat.card H * ·) n)

/-- **Left-invariant labeled graphs on a coset space.** Simultaneously translating both
endpoints preserves and reflects adjacency. The property does not ask for a group law on
vertices, or require every graph automorphism to be a left translation.

Source: Barber and Dobson, [Def. 2.10, p. 3](https://arxiv.org/pdf/2407.02316v1#page=3), action form. -/
@[expose] public def Invariant (H : Subgroup A) (Γ : SimpleGraph (A ⧸ H)) :=
  ∀ (g : A) (i j : A ⧸ H), Γ.Adj (g • i) (g • j) ↔ Γ.Adj i j
private def readSet {H : Subgroup A} (Γ : SimpleGraph (A ⧸ H)) : Set A :=
  {a | Γ.Adj (QuotientGroup.mk (1 : A)) (QuotientGroup.mk a)}
private lemma read_iff {H : Subgroup A} {Γ : SimpleGraph (A ⧸ H)} (inv : Invariant H Γ) (x y :
    A) : x⁻¹ * y ∈ readSet Γ ↔ Γ.Adj (QuotientGroup.mk x) (QuotientGroup.mk y) := by
  change Γ.Adj (QuotientGroup.mk 1) (QuotientGroup.mk (x⁻¹ * y)) ↔ _
  have eq := inv x (QuotientGroup.mk 1) (QuotientGroup.mk (x⁻¹ * y))
  change Γ.Adj (QuotientGroup.mk (x * 1)) (QuotientGroup.mk (x * (x⁻¹ * y))) ↔ _ at eq
  simpa using eq.symm
private lemma read_good {H : Subgroup A} {Γ : SimpleGraph (A ⧸ H)} (inv : Invariant H Γ) :
    Admissible H (readSet Γ) := by
  have coh (a : A) (m : a ∈ H) : (QuotientGroup.mk a : A ⧸ H) = QuotientGroup.mk 1 :=
    sameCoset.mpr (by simpa using H.inv_mem m)
  refine ⟨Set.disjoint_left.mpr ?_, ?_, ?_⟩
  · intro a am e
    change Γ.Adj (QuotientGroup.mk 1) (QuotientGroup.mk a) at e
    rw [coh a am] at e; exact Γ.loopless.irrefl _ e
  · intro a; have eq := read_iff inv a 1; rw [mul_one] at eq; exact eq.trans (Γ.adj_comm _ _)
  · intro a m b bm; obtain ⟨h, hm, k, km, rfl⟩ := DoubleCoset.mem_doubleCoset.mp bm
    have rep : (QuotientGroup.mk (a * k) : A ⧸ H) = QuotientGroup.mk a :=
      (sameCoset.mpr (by simpa using km) : (QuotientGroup.mk a : A ⧸ H) =
        QuotientGroup.mk (a * k)).symm
    have adj : Γ.Adj (QuotientGroup.mk h⁻¹) (QuotientGroup.mk (a * k)) := by
      rw [coh _ (H.inv_mem hm), rep]; exact m
    simpa [mul_assoc] using (read_iff inv h⁻¹ (a * k)).mpr adj

/-- **Double-coset data classify the invariant graphs on a fixed coset space.** The forward
map builds the graph of a saturated inverse-closed set disjoint from `H`. The inverse reads
the full preimage of the neighbors of `H`. This is a bijection on *labeled* graphs, not an
isomorphism classification after relabeling.

Source: Barber and Dobson, [Def. 2.10, p. 3 and §4, p. 6](https://arxiv.org/pdf/2407.02316v1#page=3); fixed-coset correspondence derived here. -/
public def invariantEquiv (H : Subgroup A) : {D : Set A // Admissible H D} ≃ {Γ : SimpleGraph
    (A ⧸ H) // Invariant H Γ} where
  toFun D := ⟨cosetGraph H D.val D.prop, left_adj D.prop⟩
  invFun Γ := ⟨readSet Γ.val, read_good Γ.prop⟩
  left_inv D := Subtype.ext (recover_steps D.prop)
  right_inv Γ := by
    apply Subtype.ext; ext i j; induction i, j using Quotient.inductionOn₂' with
    | _ a b => exact (coset_adj (read_good Γ.prop) a b).trans (read_iff Γ.prop a b)

end SimpleGraph.Sabidussi
