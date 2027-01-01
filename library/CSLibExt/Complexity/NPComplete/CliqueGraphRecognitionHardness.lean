/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueGraphRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.Color
import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Powerset

/-!
# SAT reduces to CLIQUE GRAPH

We reduce 3-COLOR, through the SAT-to-3-COLOR map `Cslib.Complexity.Karp.reduceCol`, to CLIQUE
GRAPH.

**Criterion.** A finite graph on at least one vertex is a clique graph exactly when some family of
complete sets covers its edges and has the Helly property: the stars of the vertices of `H` form
such a family for `K(H)`, and conversely a graph `H` whose vertices are the members and the
vertices, a member being adjacent to the members it meets and to its own vertices, has the given
graph as clique graph. The Helly property of a finite family follows from the case of three
points: for any three vertices, the members containing two of them share a point, their *center*.

**Gadgets.** The graph encodes a CNF with three literals per clause. A *signal* is a complete graph
on `U, P, N, TP, TN` minus the edge `TP TN`. A *clause* is a triangle `A, B, C` with an outer
vertex on each of its edges and, for each outer triangle, an apex joined to the triangle and to the
outer vertex; the three apexes are pairwise adjacent. Each position of a clause is joined to the
signal of its literal through a chain of complete sets ending at the edge `U P` (positive literal)
or `U N` (negative literal), whose apex is `TP` or `TN`.

**Correctness.** In a Helly cover some outer triangle of each clause lies in no member, since the
three outer triangles of a clause have no common neighbor. Following the chain, the edge `U P` (or
`U N`) is then *locked*: every member containing it contains `TP` (or `TN`); both edges of a signal
are never locked, as the center of `U, P, N` would have to be adjacent to `TP` and to `TN`. The
locked edges give a satisfying assignment. Conversely, from a satisfying assignment we list the
members of an explicit Helly cover, and check the centers of all triangles by cases on their
positions in the gadgets.

**Encoding.** The CNF of 3-colorability has three signals per vertex (one per color), a clause per
vertex and, per edge and color, a clause forbidding both ends to take that color. We run it on the
loop-free 3-COLOR instance produced by `GraphColoring.Transducer.convF`, and write the edges block
by block with the list combinators of `Cslib.Complexity.PolynomialEncoding.PolyRaw`.

Source: the construction and its correctness are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition

/-- A Helly cover of `G`: complete sets covering every edge, with the Helly property
(every nonempty pairwise intersecting subfamily has a common point). -/
def HellyCover {V : Type*} (G : SimpleGraph V) (F : Set (Set V)) : Prop :=
  (∀ s ∈ F, G.IsClique s) ∧ (∀ v w, G.Adj v w → ∃ s ∈ F, v ∈ s ∧ w ∈ s) ∧
    ∀ S ⊆ F, S.Nonempty → (∀ s ∈ S, ∀ t ∈ S, (s ∩ t).Nonempty) → (⋂₀ S).Nonempty

/-- Necessity: the stars of the vertices of `H` form a Helly cover of `K(H)`. -/
theorem hellyCover_cliqueGraph {W : Type*} [Finite W] (H : SimpleGraph W) :
    HellyCover (cliqueGraph H) (Set.range fun h : W => {s | h ∈ s.1}) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨h, rfl⟩ s hs t ht hst
    rw [cliqueGraph, SimpleGraph.fromRel_adj]
    exact ⟨hst, .inl ⟨h, hs, ht⟩⟩
  · intro s t hst
    rw [cliqueGraph, SimpleGraph.fromRel_adj] at hst
    obtain ⟨h, hs, ht⟩ : ((s : Set W) ∩ t).Nonempty :=
      hst.2.elim id fun h => by rwa [Set.inter_comm]
    exact ⟨_, ⟨h, rfl⟩, hs, ht⟩
  · intro S hS _ hpair
    let T : Set W := {h | {s : {s : Set W // Maximal H.IsClique s} | h ∈ s.1} ∈ S}
    have hT : H.IsClique T := by
      intro h₁ h₁T h₂ h₂T hne
      obtain ⟨s, hs₁, hs₂⟩ := hpair _ h₁T _ h₂T
      exact s.2.1 hs₁ hs₂ hne
    obtain ⟨Q, hTQ, hQ⟩ := Finite.exists_le_maximal (p := H.IsClique) hT
    refine ⟨⟨Q, hQ⟩, Set.mem_sInter.2 fun A hA => ?_⟩
    obtain ⟨h, rfl⟩ := hS hA
    exact hTQ hA

section Transfer

variable {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}

private theorem isClique_image_iff (φ : H ≃g H') (s : Set W) :
    H'.IsClique (φ '' s) ↔ H.IsClique s := by
  constructor
  · intro h x hx y hy hxy
    exact φ.map_adj_iff.1 (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (φ.injective.ne hxy))
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact φ.map_adj_iff.2 (h hx hy fun e => hxy (e ▸ rfl))

private theorem maximal_image_iff (φ : H ≃g H') (s : Set W) :
    Maximal H'.IsClique (φ '' s) ↔ Maximal H.IsClique s := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨(isClique_image_iff φ s).1 h₁, fun t ht hst => ?_⟩
    exact (Set.image_subset_image_iff φ.injective).1
      (h₂ ((isClique_image_iff φ t).2 ht) (Set.image_mono hst))
  · rintro ⟨h₁, h₂⟩
    refine ⟨(isClique_image_iff φ s).2 h₁, fun t ht hst => ?_⟩
    have ht' : t = φ '' (φ ⁻¹' t) := (Set.image_preimage_eq t φ.surjective).symm
    rw [ht'] at ht hst ⊢
    exact Set.image_mono (h₂ ((isClique_image_iff φ _).1 ht)
      ((Set.image_subset_image_iff φ.injective).1 hst))

/-- Isomorphic graphs have isomorphic clique graphs. -/
private def cliqueGraphIso (φ : H ≃g H') : cliqueGraph H ≃g cliqueGraph H' where
  toFun s := ⟨φ '' s.1, (maximal_image_iff φ s.1).2 s.2⟩
  invFun s := ⟨φ.symm '' s.1, (maximal_image_iff φ.symm s.1).2 s.2⟩
  left_inv s := Subtype.ext (by simp [Set.image_image])
  right_inv s := Subtype.ext (by simp [Set.image_image])
  map_rel_iff' {s t} := by
    simp only [cliqueGraph, SimpleGraph.fromRel_adj, Equiv.coe_fn_mk, ne_eq, Subtype.mk.injEq,
      Set.image_eq_image φ.injective, ← Set.image_inter φ.injective, Set.image_nonempty]
    rw [Subtype.ext_iff]

end Transfer

section Sufficiency

variable {n : ℕ} (F : Set (Set (Fin n)))

/-- The vertices of the cover graph: the nonempty members, then the vertices. -/
private abbrev RSV := {s // s ∈ F ∧ s.Nonempty} ⊕ Fin n

private def rsAdj : RSV F → RSV F → Prop
  | .inl s, .inl t => s ≠ t ∧ (s.1 ∩ t.1).Nonempty
  | .inl s, .inr v => v ∈ s.1
  | .inr v, .inl s => v ∈ s.1
  | .inr _, .inr _ => False

/-- Members are adjacent when they meet; a vertex is adjacent to the members containing it. -/
private def rsGraph : SimpleGraph (RSV F) where
  Adj := rsAdj F
  symm := ⟨by
    rintro (s | v) (t | w) h <;> simp only [rsAdj] at h ⊢
    · exact ⟨Ne.symm h.1, by rw [Set.inter_comm]; exact h.2⟩
    all_goals exact h⟩
  loopless := ⟨by
    rintro (s | v) h <;> simp [rsAdj] at h⟩

/-- The maximal clique of the cover graph standing for `v`. -/
private def star (v : Fin n) : Set (RSV F) := {x | Sum.elim (fun s => v ∈ s.1) (· = v) x}

private theorem star_isClique (v : Fin n) : (rsGraph F).IsClique (star F v) := by
  rintro (s | w) hx (t | u) hy hxy <;> simp only [star, Set.mem_ofPred_eq, Sum.elim_inl,
    Sum.elim_inr] at hx hy
  · exact ⟨fun e => hxy (e ▸ rfl), v, hx, hy⟩
  · subst hy; exact hx
  · subst hx; exact hy
  · subst hx hy; exact (hxy rfl).elim

private theorem mem_star_of_adj {v : Fin n} {x : RSV F} (h : (rsGraph F).Adj x (.inr v)) :
    x ∈ star F v := by
  rcases x with s | w
  · exact h
  · exact h.elim

private theorem star_maximal (v : Fin n) : Maximal (rsGraph F).IsClique (star F v) := by
  refine ⟨star_isClique F v, fun t ht hsub x hx => ?_⟩
  have hv : (Sum.inr v : RSV F) ∈ t := hsub (show v = v from rfl)
  by_cases e : x = .inr v
  · exact e ▸ (show v = v from rfl)
  · exact mem_star_of_adj F (ht hx hv e)

private theorem eq_star (hn : 0 < n)
    (hH : ∀ S ⊆ F, S.Nonempty → (∀ s ∈ S, ∀ t ∈ S, (s ∩ t).Nonempty) → (⋂₀ S).Nonempty)
    {Q : Set (RSV F)} (hQ : Maximal (rsGraph F).IsClique Q) : ∃ v, Q = star F v := by
  by_cases h : ∃ v, (Sum.inr v : RSV F) ∈ Q
  · obtain ⟨v, hv⟩ := h
    have hsub : Q ⊆ star F v := fun x hx => by
      by_cases e : x = .inr v
      · exact e ▸ (show v = v from rfl)
      · exact mem_star_of_adj F (hQ.1 hx hv e)
    exact ⟨v, hsub.antisymm (hQ.2 (star_isClique F v) hsub)⟩
  · push Not at h
    let S : Set (Set (Fin n)) := {s | ∃ hs, (Sum.inl ⟨s, hs⟩ : RSV F) ∈ Q}
    have hne : S.Nonempty := by
      by_contra hS
      have hQe : Q ⊆ {Sum.inr ⟨0, hn⟩} := by
        rintro (⟨s, hs⟩ | w) hx
        · exact (hS ⟨s, hs, hx⟩).elim
        · exact (h w hx).elim
      exact h ⟨0, hn⟩ (hQ.2 (SimpleGraph.isClique_singleton _) hQe rfl)
    obtain ⟨v, hv⟩ := hH S (fun s ⟨hs, _⟩ => hs.1) hne (by
      rintro s ⟨hs, hsQ⟩ t ⟨ht, htQ⟩
      by_cases e : s = t
      · subst e; simpa using hs.2
      · exact (hQ.1 hsQ htQ (fun h' => e (congrArg (fun x => x.1)
          (Sum.inl_injective h')))).2)
    have hins : (rsGraph F).IsClique (insert (Sum.inr v) Q) := by
      refine hQ.1.insert fun b hb _ => ?_
      rcases b with ⟨s, hs⟩ | w
      · exact Set.mem_sInter.1 hv s ⟨hs, hb⟩
      · exact (h w hb).elim
    exact (h v (hQ.2 hins (Set.subset_insert _ _) (Set.mem_insert _ _))).elim

end Sufficiency

/-- Sufficiency: a finite graph on at least one vertex with a Helly cover is a clique
graph. -/
theorem exists_iso_of_hellyCover {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (F : Set (Set (Fin n))) (hF : HellyCover G F) :
    ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), Nonempty (G ≃g cliqueGraph H) := by
  obtain ⟨hcl, hcov, hH⟩ := hF
  have inj : Function.Injective (star F) := fun v w h => by
    have hv : (Sum.inr v : RSV F) ∈ star F w := by rw [← h]; exact rfl
    exact hv
  let e : Fin n ≃ {Q // Maximal (rsGraph F).IsClique Q} :=
    Equiv.ofBijective (fun v => ⟨star F v, star_maximal F v⟩)
      ⟨fun v w h => inj (congrArg Subtype.val h), fun Q => by
        obtain ⟨v, hv⟩ := eq_star F hn hH Q.2
        exact ⟨v, Subtype.ext hv.symm⟩⟩
  have iso : G ≃g cliqueGraph (rsGraph F) := by
    refine ⟨e, fun {v w} => ?_⟩
    change (cliqueGraph (rsGraph F)).Adj ⟨star F v, star_maximal F v⟩
      ⟨star F w, star_maximal F w⟩ ↔ G.Adj v w
    rw [cliqueGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, hx⟩
      have hvw : v ≠ w := fun h => hne (by subst h; rfl)
      have hx' : (star F v ∩ star F w).Nonempty :=
        hx.elim id fun h => by rw [Set.inter_comm]; exact h
      obtain ⟨⟨s, hs⟩ | u, hv, hw⟩ := hx'
      · exact hcl s hs.1 hv hw hvw
      · exact (hvw ((show u = v from hv).symm.trans hw)).elim
    · intro h
      refine ⟨fun e' => G.ne_of_adj h (inj (congrArg Subtype.val e')), .inl ?_⟩
      obtain ⟨s, hs, hv, hw⟩ := hcov v w h
      exact ⟨.inl ⟨s, hs, v, hv⟩, hv, hw⟩
  have : Finite (RSV F) := by unfold RSV; infer_instance
  exact ⟨_, _, ⟨iso.trans (cliqueGraphIso
    (SimpleGraph.Iso.map (@Fintype.equivFin (RSV F) (Fintype.ofFinite _)) (rsGraph F)))⟩⟩

/-! ### Centers of triangles -/

section Centers

variable {V : Type*} {G : SimpleGraph V} {F : Set (Set V)}

/-- Every triangle has a center: a vertex lying in every member that contains two of its
vertices. -/
theorem exists_center (hF : HellyCover G F) {x y z : V} (hxy : G.Adj x y) :
    ∃ c, ∀ M ∈ F, (x ∈ M ∧ y ∈ M) ∨ (y ∈ M ∧ z ∈ M) ∨ (x ∈ M ∧ z ∈ M) → c ∈ M := by
  obtain ⟨_, hcov, hH⟩ := hF
  let S : Set (Set V) := {M | M ∈ F ∧ ((x ∈ M ∧ y ∈ M) ∨ (y ∈ M ∧ z ∈ M) ∨ (x ∈ M ∧ z ∈ M))}
  obtain ⟨M₀, hM₀, hx₀, hy₀⟩ := hcov x y hxy
  obtain ⟨c, hc⟩ := hH S (fun M hM => hM.1) ⟨M₀, hM₀, .inl ⟨hx₀, hy₀⟩⟩ (by
    rintro M ⟨-, hM⟩ N ⟨-, hN⟩
    rcases hM with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rcases hN with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    all_goals first
      | exact ⟨x, by assumption, by assumption⟩
      | exact ⟨y, by assumption, by assumption⟩
      | exact ⟨z, by assumption, by assumption⟩)
  exact ⟨c, fun M hM h => Set.mem_sInter.1 hc M ⟨hM, h⟩⟩

/-- A triangle no member contains has its center outside it, adjacent to its three vertices. -/
theorem center_adj (hF : HellyCover G F) {x y z c : V} (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hxz : G.Adj x z) (htrue : ∀ M ∈ F, x ∈ M → y ∈ M → z ∉ M)
    (hc : ∀ M ∈ F, (x ∈ M ∧ y ∈ M) ∨ (y ∈ M ∧ z ∈ M) ∨ (x ∈ M ∧ z ∈ M) → c ∈ M) :
    G.Adj c x ∧ G.Adj c y ∧ G.Adj c z := by
  obtain ⟨hcl, hcov, -⟩ := hF
  obtain ⟨M₁, hM₁, hx₁, hy₁⟩ := hcov x y hxy
  obtain ⟨M₂, hM₂, hy₂, hz₂⟩ := hcov y z hyz
  obtain ⟨M₃, hM₃, hx₃, hz₃⟩ := hcov x z hxz
  have c₁ := hc M₁ hM₁ (.inl ⟨hx₁, hy₁⟩)
  have c₂ := hc M₂ hM₂ (.inr (.inl ⟨hy₂, hz₂⟩))
  have c₃ := hc M₃ hM₃ (.inr (.inr ⟨hx₃, hz₃⟩))
  have nx : c ≠ x := fun e => htrue M₂ hM₂ (e ▸ c₂) hy₂ hz₂
  have ny : c ≠ y := fun e => htrue M₃ hM₃ hx₃ (e ▸ c₃) hz₃
  have nz : c ≠ z := fun e => htrue M₁ hM₁ hx₁ hy₁ (e ▸ c₁)
  exact ⟨hcl M₁ hM₁ c₁ hx₁ nx, hcl M₁ hM₁ c₁ hy₁ ny, hcl M₂ hM₂ c₂ hz₂ nz⟩

/-- **Helly property from triples.** A finite family of sets in which, for any three points, the
members containing two of them share a point, has the Helly property. -/
theorem helly_of_triples (hfin : F.Finite)
    (h3 : ∀ x y z : V, ∃ c, ∀ M ∈ F, (x ∈ M ∧ y ∈ M) ∨ (y ∈ M ∧ z ∈ M) ∨ (x ∈ M ∧ z ∈ M) →
      c ∈ M) :
    ∀ S ⊆ F, S.Nonempty → (∀ s ∈ S, ∀ t ∈ S, (s ∩ t).Nonempty) → (⋂₀ S).Nonempty := by
  classical
  intro S hS hne hpair
  obtain ⟨T, rfl⟩ := (hfin.subset hS).exists_finset_coe
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hc : T.card ≤ 2
    · obtain ⟨A, hA⟩ := hne
      by_cases h1 : ∀ B ∈ T, B = A
      · obtain ⟨x, hx⟩ := hpair A hA A hA
        exact ⟨x, Set.mem_sInter.2 fun B hB => (h1 B hB) ▸ hx.1⟩
      push Not at h1
      obtain ⟨B, hB, hBA⟩ := h1
      have hT : T = {A, B} := by
        refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.2
          ⟨hA, Finset.singleton_subset_iff.2 hB⟩) ?_).symm
        rw [Finset.card_pair (Ne.symm hBA)]; exact hc
      obtain ⟨x, hxA, hxB⟩ := hpair A hA B hB
      refine ⟨x, Set.mem_sInter.2 fun C hC => ?_⟩
      have : C ∈ ({A, B} : Finset (Set V)) := hT ▸ hC
      rcases Finset.mem_insert.1 this with rfl | h
      · exact hxA
      · rw [Finset.mem_singleton.1 h]; exact hxB
    push Not at hc
    obtain ⟨A₁, h₁, A₂, h₂, A₃, h₃, n₁₂, n₁₃, n₂₃⟩ := Finset.two_lt_card.1 hc
    have sub (A : Set V) (hA : A ∈ T) : ∃ x, ∀ B ∈ T, B ≠ A → x ∈ B := by
      have hlt : T.erase A ⊂ T := Finset.erase_ssubset hA
      have hne' : ((T.erase A : Finset (Set V)) : Set (Set V)).Nonempty := by
        have := Finset.card_erase_of_mem hA
        obtain ⟨B, hB⟩ : (T.erase A).Nonempty := by
          rw [← Finset.card_pos]; omega
        exact ⟨B, hB⟩
      obtain ⟨x, hx⟩ := ih _ hlt (fun B hB => hS (Finset.mem_of_mem_erase hB)) hne'
        (fun B hB C hC => hpair B (Finset.mem_of_mem_erase hB) C (Finset.mem_of_mem_erase hC))
      exact ⟨x, fun B hB hBA => Set.mem_sInter.1 hx B (Finset.mem_erase.2 ⟨hBA, hB⟩)⟩
    obtain ⟨x₁, hx₁⟩ := sub A₁ h₁
    obtain ⟨x₂, hx₂⟩ := sub A₂ h₂
    obtain ⟨x₃, hx₃⟩ := sub A₃ h₃
    obtain ⟨c, hc⟩ := h3 x₁ x₂ x₃
    refine ⟨c, Set.mem_sInter.2 fun B hB => hc B (hS hB) ?_⟩
    by_cases e₁ : B = A₁
    · subst e₁; exact .inr (.inl ⟨hx₂ B hB n₁₂, hx₃ B hB n₁₃⟩)
    by_cases e₂ : B = A₂
    · subst e₂; exact .inr (.inr ⟨hx₁ B hB (Ne.symm n₁₂), hx₃ B hB n₂₃⟩)
    · exact .inl ⟨hx₁ B hB e₁, hx₂ B hB e₂⟩

/-- For a finite family of cliques, the Helly property follows from centers of triangles. -/
theorem helly_of_triangles (hfin : F.Finite) (hcl : ∀ M ∈ F, G.IsClique M)
    (htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → ∃ c, ∀ M ∈ F,
      (x ∈ M ∧ y ∈ M) ∨ (y ∈ M ∧ z ∈ M) ∨ (x ∈ M ∧ z ∈ M) → c ∈ M) :
    ∀ S ⊆ F, S.Nonempty → (∀ s ∈ S, ∀ t ∈ S, (s ∩ t).Nonempty) → (⋂₀ S).Nonempty := by
  refine helly_of_triples hfin fun x y z => ?_
  -- a pair that is neither equal nor adjacent lies in no member
  have no (a b : V) (hab : a ≠ b) (hn : ¬ G.Adj a b) (M : Set V) (hM : M ∈ F) (ha : a ∈ M)
      (hb : b ∈ M) : False := hn (hcl M hM ha hb hab)
  by_cases hxy : x = y
  · subst hxy; exact ⟨x, fun M _ h => by rcases h with h | h | h <;> exact h.1⟩
  by_cases hyz : y = z
  · subst hyz; exact ⟨y, fun M _ h => by rcases h with h | h | h <;> exact h.2⟩
  by_cases hxz : x = z
  · subst hxz
    exact ⟨x, fun M _ h => by
      rcases h with h | h | h
      · exact h.1
      · exact h.2
      · exact h.1⟩
  by_cases a₁ : G.Adj x y
  · by_cases a₂ : G.Adj y z
    · by_cases a₃ : G.Adj x z
      · exact htri x y z a₁ a₂ a₃
      · refine ⟨y, fun M hM h => ?_⟩
        rcases h with h | h | h
        · exact h.2
        · exact h.1
        · exact (no x z hxz a₃ M hM h.1 h.2).elim
    · refine ⟨x, fun M hM h => ?_⟩
      rcases h with h | h | h
      · exact h.1
      · exact (no y z hyz a₂ M hM h.1 h.2).elim
      · exact h.1
  · refine ⟨z, fun M hM h => ?_⟩
    rcases h with h | h | h
    · exact (no x y hxy a₁ M hM h.1 h.2).elim
    · exact h.2
    · exact h.2

end Centers

/-! ### The gadget graph -/

namespace Gadget

/-- Vertex labels: the five vertices of signal `s` and the eighteen vertices of clause `j`. -/
inductive Lbl
  | sig (s : ℕ) (k : Fin 5)
  | cl (j : ℕ) (k : Fin 18)
  deriving DecidableEq

/-- The core triangle of a clause gadget. -/
def core (i : Fin 3) : Fin 18 := ⟨i.1, by omega⟩
/-- The outer vertex of position `i`, on the core edge `core i`, `core (i + 1)`. -/
def outer (i : Fin 3) : Fin 18 := ⟨3 + 5 * i.1, by omega⟩
/-- The apex of the outer triangle of position `i`. -/
def apex (i : Fin 3) : Fin 18 := ⟨4 + 5 * i.1, by omega⟩
/-- The fan vertex of position `i`, joined to the hub edge of its literal. -/
def fan (i : Fin 3) : Fin 18 := ⟨5 + 5 * i.1, by omega⟩
/-- The first link apex of position `i`. -/
def wa (i : Fin 3) : Fin 18 := ⟨6 + 5 * i.1, by omega⟩
/-- The second link apex of position `i`. -/
def wb (i : Fin 3) : Fin 18 := ⟨7 + 5 * i.1, by omega⟩

/-- The hub vertex of polarity `b` of a signal gadget: `P = 1` for `true`, `N = 2` for `false`. -/
def pol (b : Bool) : Fin 5 := if b then 1 else 2
/-- The apex of polarity `b` of a signal gadget: `TP = 3` for `true`, `TN = 4` for `false`. -/
def top (b : Bool) : Fin 5 := if b then 3 else 4

/-- A signal gadget: `U, P, N, TP, TN` pairwise adjacent except `TP`, `TN`. -/
def sigEdges : List (Fin 5 × Fin 5) :=
  [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4)]

/-- The edges inside a clause gadget. -/
def clEdges : List (Fin 18 × Fin 18) :=
  [(0, 1), (1, 2), (0, 2), (apex 0, apex 1), (apex 1, apex 2), (apex 0, apex 2)] ++
    (List.finRange 3).flatMap fun i =>
      [(apex i, 0), (apex i, 1), (apex i, 2), (outer i, core i), (outer i, core (i + 1)),
        (outer i, apex i), (core i, fan i), (core i, wa i), (outer i, fan i), (outer i, wa i),
        (fan i, wa i), (wa i, apex i), (outer i, wb i), (fan i, wb i), (wb i, wa i)]

/-- The edges from position `i` of a clause gadget to a signal gadget, for a literal of
polarity `b`. -/
def glEdges (i : Fin 3) (b : Bool) : List (Fin 5 × Fin 18) :=
  [(0, fan i), (pol b, fan i), (top b, fan i), (pol b, outer i), (pol b, wb i), (top b, wb i)]

/-- Symmetric membership of a pair in an edge list. -/
def sym {α : Type} [DecidableEq α] (l : List (α × α)) (a b : α) : Bool :=
  decide ((a, b) ∈ l) || decide ((b, a) ∈ l)

variable (S m : ℕ) (lit : ℕ → Fin 3 → ℕ × Bool)

/-- Signal vertex `(s, k)` is joined to clause vertex `(j, k')` by some link of clause `j`. -/
def gl (s : ℕ) (k : Fin 5) (j : ℕ) (k' : Fin 18) : Prop :=
  ∃ i, (lit j i).1 = s ∧ (k, k') ∈ glEdges i (lit j i).2

/-- Adjacency of the gadget graph with `S` signals and `m` clauses, clause `j` having the
literal `lit j i` at position `i`. -/
def ladj : Lbl → Lbl → Prop
  | .sig s k, .sig s' k' => s = s' ∧ s < S ∧ sym sigEdges k k' = true
  | .cl j k, .cl j' k' => j = j' ∧ j < m ∧ sym clEdges k k' = true
  | .sig s k, .cl j k' => j < m ∧ gl lit s k j k'
  | .cl j k', .sig s k => j < m ∧ gl lit s k j k'

/-- The gadget graph. -/
def graph : SimpleGraph Lbl where
  Adj := ladj S m lit
  symm := ⟨by
    rintro (⟨s, k⟩ | ⟨j, k⟩) (⟨s', k'⟩ | ⟨j', k'⟩) h <;> simp only [ladj] at h ⊢
    · obtain ⟨rfl, h₁, h₂⟩ := h
      exact ⟨rfl, h₁, by simpa [sym, Bool.or_comm] using h₂⟩
    · exact h
    · exact h
    · obtain ⟨rfl, h₁, h₂⟩ := h
      exact ⟨rfl, h₁, by simpa [sym, Bool.or_comm] using h₂⟩⟩
  loopless := ⟨by
    rintro (⟨s, k⟩ | ⟨j, k⟩) h <;> simp only [ladj] at h
    · have h₂ := h.2.2; clear h; revert h₂; revert k; decide
    · have h₂ := h.2.2; clear h; revert h₂; revert k; decide⟩

/-! ### From a Helly cover to a satisfying assignment -/

section Hardness

variable {S m lit} {F : Set (Set Lbl)}

private theorem eq_or_adj {V : Type*} {G : SimpleGraph V} {M : Set V} (h : G.IsClique M)
    {a b : V} (ha : a ∈ M) (hb : b ∈ M) : a = b ∨ G.Adj a b := by
  by_cases e : a = b
  · exact .inl e
  · exact .inr (h ha hb e)

private theorem cl_of {j j' : ℕ} {k k' : Fin 18}
    (h : Lbl.cl j' k' = Lbl.cl j k ∨ (graph S m lit).Adj (.cl j' k') (.cl j k)) :
    j' = j ∧ (k' = k ∨ sym clEdges k' k = true) := by
  rcases h with h | ⟨h₁, -, h₂⟩
  · cases h; exact ⟨rfl, .inl rfl⟩
  · exact ⟨h₁, .inr h₂⟩

private theorem gl_of {s j : ℕ} {k : Fin 5} {k' : Fin 18}
    (h : Lbl.sig s k = Lbl.cl j k' ∨ (graph S m lit).Adj (.sig s k) (.cl j k')) :
    gl lit s k j k' := by
  rcases h with h | ⟨-, h⟩
  · cases h
  · exact h

private theorem not_gl_core {s j : ℕ} {k : Fin 5} {c : Fin 3} : ¬ gl lit s k j (core c) := by
  rintro ⟨i, -, h⟩
  revert h; generalize (lit j i).2 = b; revert k c i b; decide

/-- Some outer triangle of each clause lies in no member. -/
theorem outer_true (hF : HellyCover (graph S m lit) F) {j : ℕ} (hj : j < m) :
    ∃ i : Fin 3, ∀ M ∈ F, Lbl.cl j (core i) ∈ M → Lbl.cl j (core (i + 1)) ∈ M →
      Lbl.cl j (outer i) ∉ M := by
  by_contra! h
  obtain ⟨M₀, hM₀, a₀, b₀, x₀⟩ := h 0
  obtain ⟨M₁, hM₁, a₁, b₁, x₁⟩ := h 1
  obtain ⟨M₂, hM₂, a₂, b₂, x₂⟩ := h 2
  obtain ⟨c, hc⟩ := exists_center (z := Lbl.cl j (core 2)) hF
    (x := Lbl.cl j (core 0)) (y := Lbl.cl j (core 1)) ⟨rfl, hj, by decide⟩
  have c₀ := hc M₀ hM₀ (.inl ⟨a₀, b₀⟩)
  have c₁ := hc M₁ hM₁ (.inr (.inl ⟨a₁, b₁⟩))
  have c₂ := hc M₂ hM₂ (.inr (.inr ⟨b₂, a₂⟩))
  have e₀ := eq_or_adj (hF.1 _ hM₀) c₀ a₀
  have e₁ := eq_or_adj (hF.1 _ hM₁) c₁ a₁
  have e₂ := eq_or_adj (hF.1 _ hM₂) c₂ a₂
  have f₀ := eq_or_adj (hF.1 _ hM₀) c₀ x₀
  have f₁ := eq_or_adj (hF.1 _ hM₁) c₁ x₁
  have f₂ := eq_or_adj (hF.1 _ hM₂) c₂ x₂
  rcases c with ⟨s, k⟩ | ⟨j', k⟩
  · exact not_gl_core (gl_of e₀)
  · obtain ⟨rfl, g₀⟩ := cl_of e₀
    obtain ⟨-, g₁⟩ := cl_of e₁
    obtain ⟨-, g₂⟩ := cl_of e₂
    obtain ⟨-, h₀⟩ := cl_of f₀
    obtain ⟨-, h₁⟩ := cl_of f₁
    obtain ⟨-, h₂⟩ := cl_of f₂
    have key : ∀ k : Fin 18, (k = core 0 ∨ sym clEdges k (core 0) = true) →
        (k = core 1 ∨ sym clEdges k (core 1) = true) →
        (k = core 2 ∨ sym clEdges k (core 2) = true) →
        (k = outer 0 ∨ sym clEdges k (outer 0) = true) →
        (k = outer 1 ∨ sym clEdges k (outer 1) = true) →
        (k = outer 2 ∨ sym clEdges k (outer 2) = true) → False := by decide
    exact key k g₀ g₁ g₂ h₀ h₁ h₂

private theorem f_core (i : Fin 3) : sym clEdges (core i) (core (i + 1)) = true := by
  revert i; decide
private theorem f_core_outer (i : Fin 3) : sym clEdges (core i) (outer i) = true := by
  revert i; decide
private theorem f_core'_outer (i : Fin 3) : sym clEdges (core (i + 1)) (outer i) = true := by
  revert i; decide
private theorem f_core_fan (i : Fin 3) : sym clEdges (core i) (fan i) = true := by
  revert i; decide
private theorem f_outer_fan (i : Fin 3) : sym clEdges (outer i) (fan i) = true := by
  revert i; decide
private theorem key_apex : ∀ (i : Fin 3) (k : Fin 18), sym clEdges k (core i) = true →
    sym clEdges k (core (i + 1)) = true → sym clEdges k (outer i) = true → k = apex i := by
  decide
private theorem key_wa : ∀ (i : Fin 3) (k : Fin 18), sym clEdges k (core i) = true →
    sym clEdges k (outer i) = true → sym clEdges k (fan i) = true → k = wa i := by
  decide
private theorem key_wb : ∀ (i i' : Fin 3) (b b' : Bool) (k : Fin 18),
    sym clEdges k (outer i) = true → sym clEdges k (fan i) = true →
    (pol b, k) ∈ glEdges i' b' → k = wb i := by
  decide
private theorem key_outer : ∀ (i i' : Fin 3) (b : Bool) (k : Fin 5),
    (k, outer i) ∈ glEdges i' b → i' = i ∧ k = pol b := by
  decide
private theorem key_fan : ∀ (i i' : Fin 3) (b : Bool) (k : Fin 5),
    (k, fan i) ∈ glEdges i' b → i' = i ∧ (k = 0 ∨ k = pol b ∨ k = top b) := by
  decide
private theorem key_top : ∀ (b : Bool) (k : Fin 5), sym sigEdges k 0 = true →
    sym sigEdges k (pol b) = true → (k = 0 ∨ k = pol b ∨ k = top b) → k = top b := by
  decide
private theorem apex_ne_fan : ∀ i : Fin 3, apex i ≠ fan i := by decide
private theorem sym_apex_fan : ∀ i : Fin 3, sym clEdges (apex i) (fan i) = false := by decide
private theorem not_gl_wa : ∀ (i i' : Fin 3) (b : Bool) (k : Fin 5), (k, wa i) ∉ glEdges i' b := by
  decide
private theorem not_gl_wb : ∀ (i i' : Fin 3) (b : Bool), ((0 : Fin 5), wb i) ∉ glEdges i' b := by
  decide
private theorem key_fan_fan : ∀ (i i' : Fin 3) (b : Bool) (k : Fin 18),
    (0, k) ∈ glEdges i' b → sym clEdges k (fan i) = true → False := by
  decide

/-- If the outer triangle of position `i` lies in no member, neither does the triangle
`core i, outer i, fan i`. -/
theorem link1_true (hF : HellyCover (graph S m lit) F) {j : ℕ} (hj : j < m) {i : Fin 3}
    (hO : ∀ M ∈ F, Lbl.cl j (core i) ∈ M → Lbl.cl j (core (i + 1)) ∈ M →
      Lbl.cl j (outer i) ∉ M) :
    ∀ M ∈ F, Lbl.cl j (core i) ∈ M → Lbl.cl j (outer i) ∈ M → Lbl.cl j (fan i) ∉ M := by
  have a₁ : (graph S m lit).Adj (.cl j (core i)) (.cl j (core (i + 1))) := ⟨rfl, hj, f_core i⟩
  have a₂ : (graph S m lit).Adj (.cl j (core (i + 1))) (.cl j (outer i)) :=
    ⟨rfl, hj, f_core'_outer i⟩
  have a₃ : (graph S m lit).Adj (.cl j (core i)) (.cl j (outer i)) := ⟨rfl, hj, f_core_outer i⟩
  obtain ⟨c, hc⟩ := exists_center (z := Lbl.cl j (outer i)) hF a₁
  obtain ⟨h₁, h₂, h₃⟩ := center_adj hF a₁ a₂ a₃ hO hc
  rcases c with ⟨s, k⟩ | ⟨j', k⟩
  · exact (not_gl_core h₁.2).elim
  obtain ⟨rfl, -, g₁⟩ := h₁
  obtain ⟨-, -, g₂⟩ := h₂
  obtain ⟨-, -, g₃⟩ := h₃
  obtain rfl := key_apex i k g₁ g₂ g₃
  intro M hM ha hx hf
  rcases eq_or_adj (hF.1 M hM) (hc M hM (.inr (.inr ⟨ha, hx⟩))) hf with e | ⟨-, -, e⟩
  · exact apex_ne_fan i (Lbl.cl.inj e).2
  · rw [sym_apex_fan] at e; exact Bool.false_ne_true e

/-- If the triangle `core i, outer i, fan i` lies in no member, neither does the triangle
`outer i, fan i, P` of the literal's signal. -/
theorem link2_true (hF : HellyCover (graph S m lit) F) {j : ℕ} (hj : j < m) {i : Fin 3}
    (h : ∀ M ∈ F, Lbl.cl j (core i) ∈ M → Lbl.cl j (outer i) ∈ M → Lbl.cl j (fan i) ∉ M) :
    ∀ M ∈ F, Lbl.cl j (outer i) ∈ M → Lbl.cl j (fan i) ∈ M →
      Lbl.sig (lit j i).1 (pol (lit j i).2) ∉ M := by
  have a₁ : (graph S m lit).Adj (.cl j (core i)) (.cl j (outer i)) := ⟨rfl, hj, f_core_outer i⟩
  have a₂ : (graph S m lit).Adj (.cl j (outer i)) (.cl j (fan i)) := ⟨rfl, hj, f_outer_fan i⟩
  have a₃ : (graph S m lit).Adj (.cl j (core i)) (.cl j (fan i)) := ⟨rfl, hj, f_core_fan i⟩
  obtain ⟨c, hc⟩ := exists_center (z := Lbl.cl j (fan i)) hF a₁
  obtain ⟨h₁, h₂, h₃⟩ := center_adj hF a₁ a₂ a₃ h hc
  rcases c with ⟨s, k⟩ | ⟨j', k⟩
  · exact (not_gl_core h₁.2).elim
  obtain ⟨rfl, -, g₁⟩ := h₁
  obtain ⟨-, -, g₂⟩ := h₂
  obtain ⟨-, -, g₃⟩ := h₃
  obtain rfl := key_wa i k g₁ g₂ g₃
  intro M hM hx hf hp
  rcases eq_or_adj (hF.1 M hM) (hc M hM (.inr (.inl ⟨hx, hf⟩))) hp with e | ⟨-, i', -, e⟩
  · cases e
  · exact not_gl_wa i i' _ _ e

/-- If the triangle `outer i, fan i, P` lies in no member, neither does the fan triangle
`U, P, fan i`. -/
theorem link3_true (hF : HellyCover (graph S m lit) F) {j : ℕ} (hj : j < m) {i : Fin 3}
    (h : ∀ M ∈ F, Lbl.cl j (outer i) ∈ M → Lbl.cl j (fan i) ∈ M →
      Lbl.sig (lit j i).1 (pol (lit j i).2) ∉ M) :
    ∀ M ∈ F, Lbl.sig (lit j i).1 0 ∈ M → Lbl.sig (lit j i).1 (pol (lit j i).2) ∈ M →
      Lbl.cl j (fan i) ∉ M := by
  have a₁ : (graph S m lit).Adj (.cl j (outer i)) (.cl j (fan i)) := ⟨rfl, hj, f_outer_fan i⟩
  have a₂ : (graph S m lit).Adj (.cl j (fan i)) (.sig (lit j i).1 (pol (lit j i).2)) :=
    ⟨hj, i, rfl, by simp [glEdges]⟩
  have a₃ : (graph S m lit).Adj (.cl j (outer i)) (.sig (lit j i).1 (pol (lit j i).2)) :=
    ⟨hj, i, rfl, by simp [glEdges]⟩
  obtain ⟨c, hc⟩ := exists_center (z := Lbl.sig (lit j i).1 (pol (lit j i).2)) hF a₁
  obtain ⟨h₁, h₂, h₃⟩ := center_adj hF a₁ a₂ a₃ h hc
  rcases c with ⟨s, k⟩ | ⟨j', k⟩
  · obtain ⟨-, i', hs, e⟩ := h₁
    obtain ⟨rfl, rfl⟩ := key_outer i i' _ k e
    exact ((graph S m lit).ne_of_adj h₃ (by rw [← hs])).elim
  obtain ⟨rfl, -, g₁⟩ := h₁
  obtain ⟨-, -, g₂⟩ := h₂
  obtain ⟨-, i', -, g₃⟩ := h₃
  obtain rfl := key_wb i i' _ _ k g₁ g₂ g₃
  intro M hM hu hp hf
  rcases eq_or_adj (hF.1 M hM) (hc M hM (.inr (.inl ⟨hf, hp⟩))) hu with e | ⟨-, i'', -, e⟩
  · cases e
  · exact not_gl_wb i i'' _ e

/-- If the fan triangle of a link lies in no member, every member containing `U` and the hub
vertex of the literal's polarity contains the apex of that polarity. -/
theorem lock_of_fan (hF : HellyCover (graph S m lit) F) {j : ℕ} (hj : j < m) {i : Fin 3}
    (hS : (lit j i).1 < S)
    (h : ∀ M ∈ F, Lbl.sig (lit j i).1 0 ∈ M → Lbl.sig (lit j i).1 (pol (lit j i).2) ∈ M →
      Lbl.cl j (fan i) ∉ M) :
    ∀ M ∈ F, Lbl.sig (lit j i).1 0 ∈ M → Lbl.sig (lit j i).1 (pol (lit j i).2) ∈ M →
      Lbl.sig (lit j i).1 (top (lit j i).2) ∈ M := by
  have a₁ : (graph S m lit).Adj (.sig (lit j i).1 0) (.sig (lit j i).1 (pol (lit j i).2)) :=
    ⟨rfl, hS, by generalize (lit j i).2 = b; revert b; decide⟩
  have a₂ : (graph S m lit).Adj (.sig (lit j i).1 (pol (lit j i).2)) (.cl j (fan i)) :=
    ⟨hj, i, rfl, by simp [glEdges]⟩
  have a₃ : (graph S m lit).Adj (.sig (lit j i).1 0) (.cl j (fan i)) :=
    ⟨hj, i, rfl, by simp [glEdges]⟩
  obtain ⟨c, hc⟩ := exists_center (z := Lbl.cl j (fan i)) hF a₁
  obtain ⟨h₁, h₂, h₃⟩ := center_adj hF a₁ a₂ a₃ h hc
  rcases c with ⟨s, k⟩ | ⟨j', k⟩
  · obtain ⟨rfl, -, g₁⟩ := h₁
    obtain ⟨-, -, g₂⟩ := h₂
    obtain ⟨-, i', hs, g₃⟩ := h₃
    obtain ⟨rfl, g₄⟩ := key_fan i i' _ k g₃
    obtain rfl := key_top _ k g₁ g₂ g₄
    exact fun M hM hu hp => hc M hM (.inl ⟨hu, hp⟩)
  · obtain ⟨-, i', -, g₁⟩ := h₁
    obtain ⟨rfl, -, g₃⟩ := h₃
    exact (key_fan_fan i i' _ k g₁ g₃).elim

/-- The two hub edges of a signal are not both locked to their apexes. -/
theorem not_both_locked (hF : HellyCover (graph S m lit) F) {s : ℕ} (hS : s < S)
    (hP : ∀ M ∈ F, Lbl.sig s 0 ∈ M → Lbl.sig s 1 ∈ M → Lbl.sig s 3 ∈ M)
    (hN : ∀ M ∈ F, Lbl.sig s 0 ∈ M → Lbl.sig s 2 ∈ M → Lbl.sig s 4 ∈ M) : False := by
  have hcl := hF.1
  have hcov := hF.2.1
  have adj (k k' : Fin 5) (h : sym sigEdges k k' = true) :
      (graph S m lit).Adj (.sig s k) (.sig s k') := ⟨rfl, hS, h⟩
  obtain ⟨c, hc⟩ := exists_center (z := Lbl.sig s 2) hF (adj 0 1 (by decide))
  obtain ⟨M₁, hM₁, u₁, p₁⟩ := hcov _ _ (adj 0 1 (by decide))
  obtain ⟨M₂, hM₂, u₂, n₂⟩ := hcov _ _ (adj 0 2 (by decide))
  obtain ⟨M₃, hM₃, p₃, n₃⟩ := hcov _ _ (adj 1 2 (by decide))
  have c₁ := hc M₁ hM₁ (.inl ⟨u₁, p₁⟩)
  have c₂ := hc M₂ hM₂ (.inr (.inr ⟨u₂, n₂⟩))
  have c₃ := hc M₃ hM₃ (.inr (.inl ⟨p₃, n₃⟩))
  have t₁ := hP M₁ hM₁ u₁ p₁
  have t₂ := hN M₂ hM₂ u₂ n₂
  -- `TP` and `TN` are not adjacent
  have bad (M : Set Lbl) (hM : M ∈ F) (h₃ : Lbl.sig s 3 ∈ M) (h₄ : Lbl.sig s 4 ∈ M) : False := by
    rcases eq_or_adj (hcl M hM) h₃ h₄ with e | ⟨-, -, e⟩
    · cases e
    · exact absurd e (by decide)
  rcases eq_or_adj (hcl M₁ hM₁) c₁ t₁ with e₁ | e₁ <;>
    rcases eq_or_adj (hcl M₂ hM₂) c₂ t₂ with e₂ | e₂
  · exact absurd (e₁.symm.trans e₂) (by simp)
  · subst e₁; exact bad M₂ hM₂ c₂ t₂
  · subst e₂; exact bad M₁ hM₁ t₁ c₁
  rcases c with ⟨s', k⟩ | ⟨j, k⟩
  · obtain ⟨rfl, -, g₁⟩ := e₁
    obtain ⟨-, -, g₂⟩ := e₂
    have key : ∀ k : Fin 5, sym sigEdges k 3 = true → sym sigEdges k 4 = true →
        k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases key k g₁ g₂ with rfl | rfl | rfl
    · exact bad M₃ hM₃ (hP M₃ hM₃ c₃ p₃) (hN M₃ hM₃ c₃ n₃)
    · exact bad M₂ hM₂ (hP M₂ hM₂ u₂ c₂) t₂
    · exact bad M₁ hM₁ t₁ (hN M₁ hM₁ u₁ c₁)
  · obtain ⟨-, i, hi, g₁⟩ := e₁
    obtain ⟨-, i', hi', g₂⟩ := e₂
    have key : ∀ (i i' : Fin 3) (b b' : Bool) (k : Fin 18), ((3 : Fin 5), k) ∈ glEdges i b →
        ((4 : Fin 5), k) ∈ glEdges i' b' → i = i' ∧ b ≠ b' := by decide
    obtain ⟨rfl, hne⟩ := key i i' _ _ k g₁ g₂
    exact hne rfl

/-- **Hardness half.** A Helly cover of the gadget graph yields an assignment
satisfying some literal of every clause. -/
theorem sat_of_hellyCover (hlit : ∀ j < m, ∀ i, (lit j i).1 < S)
    (hF : HellyCover (graph S m lit) F) :
    ∃ α : ℕ → Bool, ∀ j < m, ∃ i : Fin 3, α (lit j i).1 = (lit j i).2 := by
  classical
  refine ⟨fun s => decide (∀ M ∈ F, Lbl.sig s 0 ∈ M → Lbl.sig s 1 ∈ M → Lbl.sig s 3 ∈ M),
    fun j hj => ?_⟩
  obtain ⟨i, hO⟩ := outer_true hF hj
  have hlock := lock_of_fan hF hj (hlit j hj i)
    (link3_true hF hj (link2_true hF hj (link1_true hF hj hO)))
  refine ⟨i, ?_⟩
  revert hlock
  cases (lit j i).2 <;> intro hlock
  · simp only [decide_eq_false_iff_not]
    exact fun hP => not_both_locked hF (hlit j hj i) hP hlock
  · simpa [pol, top] using hlock
end Hardness

/-! ### From a satisfying assignment to a Helly cover -/

/-- A member template: clause roles (in clause `j`) and signal roles (in signal `s`). -/
structure Tpl where
  /-- The clause roles. -/
  cls : List (Fin 18)
  /-- The signal roles. -/
  sigs : List (Fin 5)

/-- The member of a template placed at clause `j` and signal `s`. -/
def Tpl.set (t : Tpl) (j s : ℕ) : Set Lbl := {x : Lbl | match x with
  | Lbl.cl j' k => j' = j ∧ k ∈ t.cls
  | Lbl.sig s' k => s' = s ∧ k ∈ t.sigs}

/-- The clause member: the core and the three apexes. -/
def k6 : Tpl := ⟨[0, 1, 2, apex 0, apex 1, apex 2], []⟩

/-- The members of a signal gadget whose value is `a`. -/
def sigTpl (a : Bool) : List Tpl :=
  if a then [⟨[], [0, 1, 2, 3]⟩, ⟨[], [2, 1, 4]⟩, ⟨[], [2, 4, 0]⟩]
  else [⟨[], [0, 1, 2, 4]⟩, ⟨[], [1, 2, 3]⟩, ⟨[], [1, 3, 0]⟩]

/-- The members of the link at position `i` to a literal of polarity `b`, true when `τ`. -/
def linkTpl (i : Fin 3) (b τ : Bool) : List Tpl :=
  if τ then
    [⟨[core (i + 1), apex i, outer i], []⟩, ⟨[core i, outer i, apex i, wa i], []⟩,
      ⟨[core i, fan i, wa i], []⟩, ⟨[outer i, fan i, wa i, wb i], []⟩,
      ⟨[outer i, wb i], [pol b]⟩, ⟨[fan i, wb i], [pol b, top b]⟩, ⟨[fan i], [top b, 0]⟩]
  else
    [⟨[core i, core (i + 1), outer i], []⟩, ⟨[core i, outer i, apex i, wa i], []⟩,
      ⟨[core i, outer i, fan i, wa i], []⟩, ⟨[outer i, wa i, wb i], []⟩,
      ⟨[outer i, fan i, wb i], [pol b]⟩, ⟨[wb i], [pol b, top b]⟩, ⟨[fan i], [pol b, top b]⟩,
      ⟨[fan i], [pol b, 0]⟩]

/-- Two of three roles lie in a list. -/
def two {α : Type} [DecidableEq α] (l : List α) (a b c : α) : Bool :=
  (decide (a ∈ l) && decide (b ∈ l)) || (decide (b ∈ l) && decide (c ∈ l)) ||
    (decide (a ∈ l) && decide (c ∈ l))

/-- The truth value of position `i` among three. -/
def pick (τ₀ τ₁ τ₂ : Bool) (i : Fin 3) : Bool := if i = 0 then τ₀ else if i = 1 then τ₁ else τ₂

/-- A clause role lies in every clause member containing two of three roles. -/
def ccc (τ₀ τ₁ τ₂ : Bool) (k₁ k₂ k₃ k : Fin 18) : Bool :=
  (!two k6.cls k₁ k₂ k₃ || decide (k ∈ k6.cls)) &&
    (List.finRange 3).all fun i => (linkTpl i false (pick τ₀ τ₁ τ₂ i)).all fun t =>
      !two t.cls k₁ k₂ k₃ || decide (k ∈ t.cls)

/-- Centers of triangles inside a clause gadget, for each pattern of true links (not all
false). -/
theorem center_ccc : ∀ (τ₀ τ₁ τ₂ : Bool) (k₁ k₂ k₃ : Fin 18), (τ₀ || τ₁ || τ₂) = true →
    sym clEdges k₁ k₂ = true → sym clEdges k₂ k₃ = true → sym clEdges k₁ k₃ = true →
    (List.finRange 18).any (ccc τ₀ τ₁ τ₂ k₁ k₂ k₃) = true := by
  decide

/-- The clause roles of link templates do not depend on the polarity. -/
theorem linkTpl_cls : ∀ (i : Fin 3) (b τ : Bool), ∀ t ∈ linkTpl i b τ,
    ∃ t' ∈ linkTpl i false τ, t'.cls = t.cls := by
  decide

/-- Signal templates are cliques of a signal gadget. -/
theorem sigTpl_clique : ∀ (a : Bool), (sigTpl a).all (fun t => t.sigs.all fun k =>
    t.sigs.all fun k' => k == k' || sym sigEdges k k') = true := by
  decide

/-- The clause member is a clique of a clause gadget. -/
theorem k6_clique : ∀ k ∈ k6.cls, ∀ k' ∈ k6.cls, k ≠ k' → sym clEdges k k' = true := by
  decide

/-- Link templates are cliques. -/
theorem linkTpl_clique : ∀ (i : Fin 3) (b τ : Bool), (linkTpl i b τ).all (fun t =>
    t.cls.all (fun k => t.cls.all fun k' => k == k' || sym clEdges k k') &&
    t.sigs.all (fun k => t.sigs.all fun k' => k == k' || sym sigEdges k k') &&
    t.cls.all (fun k => t.sigs.all fun k' => decide ((k', k) ∈ glEdges i b))) = true := by
  decide

/-- Signal templates cover the edges of a signal gadget. -/
theorem sigTpl_cover : ∀ (a : Bool) (k k' : Fin 5), sym sigEdges k k' = true →
    ∃ t ∈ sigTpl a, k ∈ t.sigs ∧ k' ∈ t.sigs := by
  decide

/-- The clause member and the link templates cover the edges of a clause gadget. -/
theorem cl_cover : ∀ (k k' : Fin 18), sym clEdges k k' = true →
    (k ∈ k6.cls ∧ k' ∈ k6.cls) ∨ ∃ i : Fin 3, ∀ b τ : Bool, ∃ t ∈ linkTpl i b τ,
      k ∈ t.cls ∧ k' ∈ t.cls := by
  decide

/-- Link templates cover the edges of their link to the signal gadget. -/
theorem gl_cover : ∀ (i : Fin 3) (b τ : Bool) (k : Fin 5) (k' : Fin 18), (k, k') ∈ glEdges i b →
    ∃ t ∈ linkTpl i b τ, k' ∈ t.cls ∧ k ∈ t.sigs := by
  decide

/-- Membership of a role or of a signal role in a template. -/
def memR (t : Tpl) : Fin 18 ⊕ Fin 5 → Bool
  | .inl k => decide (k ∈ t.cls)
  | .inr k => decide (k ∈ t.sigs)

/-- The center test for a triangle of one signal role `k` and two clause roles of the link at
position `i`. -/
def scc (i : Fin 3) (b τ : Bool) (k : Fin 5) (k₂ k₃ : Fin 18) (c : Fin 18 ⊕ Fin 5) : Bool :=
  (linkTpl i b τ).all fun t =>
    !((decide (k ∈ t.sigs) && decide (k₂ ∈ t.cls)) ||
      (decide (k₂ ∈ t.cls) && decide (k₃ ∈ t.cls)) ||
      (decide (k ∈ t.sigs) && decide (k₃ ∈ t.cls))) || memR t c

theorem center_scc : ∀ (i : Fin 3) (b τ : Bool) (k : Fin 5) (k₂ k₃ : Fin 18),
    (k, k₂) ∈ glEdges i b → (k, k₃) ∈ glEdges i b → sym clEdges k₂ k₃ = true →
    (((List.finRange 18).any fun c => scc i b τ k k₂ k₃ (.inl c)) ||
      (List.finRange 5).any fun c => scc i b τ k k₂ k₃ (.inr c)) = true := by
  decide

/-- Signal role `c` lies in every member containing the signal roles `k`, `k'`, when the signal
has value `a`. -/
def pairOK (a : Bool) (k k' c : Fin 5) : Bool :=
  ((sigTpl a).all fun t =>
      !(decide (k ∈ t.sigs) && decide (k' ∈ t.sigs)) || decide (c ∈ t.sigs)) &&
    (List.finRange 3).all fun i => [false, true].all fun b => (linkTpl i b (a == b)).all fun t =>
      !(decide (k ∈ t.sigs) && decide (k' ∈ t.sigs)) || decide (c ∈ t.sigs)

/-- The center test for a triangle of two signal roles and a clause role of the link at
position `i`. -/
def ssc (a : Bool) (i : Fin 3) (b : Bool) (k k' : Fin 5) (k₃ : Fin 18) (c : Fin 5) : Bool :=
  pairOK a k k' c && (linkTpl i b (a == b)).all fun t =>
    !(decide (k₃ ∈ t.cls) && (decide (k ∈ t.sigs) || decide (k' ∈ t.sigs))) || decide (c ∈ t.sigs)

set_option maxHeartbeats 4000000 in
-- `decide` enumerates every triangle with two signal roles.
theorem center_ssc : ∀ (a : Bool) (i : Fin 3) (b : Bool) (k k' : Fin 5) (k₃ : Fin 18),
    sym sigEdges k k' = true → (k, k₃) ∈ glEdges i b → (k', k₃) ∈ glEdges i b →
    ((List.finRange 5).any fun c => ssc a i b k k' k₃ c) = true := by
  decide

/-- The center test for a triangle of three signal roles. -/
def sss (a : Bool) (k₁ k₂ k₃ c : Fin 5) : Bool :=
  pairOK a k₁ k₂ c && pairOK a k₂ k₃ c && pairOK a k₁ k₃ c

set_option maxHeartbeats 4000000 in
-- `decide` enumerates every triangle of a signal gadget.
theorem center_sss : ∀ (a : Bool) (k₁ k₂ k₃ : Fin 5), sym sigEdges k₁ k₂ = true →
    sym sigEdges k₂ k₃ = true → sym sigEdges k₁ k₃ = true →
    ((List.finRange 5).any fun c => sss a k₁ k₂ k₃ c) = true := by
  decide

/-- The position of a clause role joined to signal gadgets (`outer`, `fan`, `wb`). -/
def linkPos (k : Fin 18) : Option (Fin 3) :=
  if k = outer 0 ∨ k = fan 0 ∨ k = wb 0 then some 0
  else if k = outer 1 ∨ k = fan 1 ∨ k = wb 1 then some 1
  else if k = outer 2 ∨ k = fan 2 ∨ k = wb 2 then some 2 else none

theorem linkPos_gl : ∀ (i : Fin 3) (b : Bool) (k : Fin 5) (k₂ : Fin 18),
    (k, k₂) ∈ glEdges i b → linkPos k₂ = some i := by
  decide

/-- Adjacent or equal link roles have the same position. -/
theorem linkPos_eq : ∀ (k₂ k₃ : Fin 18) (i i' : Fin 3), linkPos k₂ = some i →
    linkPos k₃ = some i' → (k₂ = k₃ ∨ sym clEdges k₂ k₃ = true) → i = i' := by
  decide

/-- A link role of position `i` lies in no template of another position, nor in the clause
member. -/
theorem linkPos_only : ∀ (k₂ : Fin 18) (i i' : Fin 3) (b' τ : Bool), linkPos k₂ = some i →
    k₂ ∉ k6.cls ∧ ∀ t ∈ linkTpl i' b' τ, k₂ ∈ t.cls → i' = i := by
  decide

section Yes

variable (α : ℕ → Bool)

/-- Whether the literal at position `i` of clause `j` is true under `α`. -/
def tv (j : ℕ) (i : Fin 3) : Bool := α (lit j i).1 == (lit j i).2

/-- The Helly cover of the gadget graph built from the assignment `α`. -/
def fam : Set (Set Lbl) :=
  (⋃ s ∈ Set.Iio S, (fun t : Tpl => t.set 0 s) '' {t | t ∈ sigTpl (α s)}) ∪
    (⋃ j ∈ Set.Iio m, {k6.set j 0}) ∪
    ⋃ j ∈ Set.Iio m, ⋃ i : Fin 3,
      (fun t : Tpl => t.set j (lit j i).1) '' {t | t ∈ linkTpl i (lit j i).2 (tv lit α j i)}

theorem fam_finite : (fam S m lit α).Finite := by
  refine ((Set.finite_Iio S).biUnion fun s _ => (List.finite_toSet _).image _).union
    ((Set.finite_Iio m).biUnion fun j _ => Set.finite_singleton _) |>.union ?_
  exact (Set.finite_Iio m).biUnion fun j _ => Set.finite_iUnion fun i =>
    (List.finite_toSet _).image _

theorem mem_set_cl {t : Tpl} {j j' s : ℕ} {k : Fin 18} :
    Lbl.cl j' k ∈ t.set j s ↔ j' = j ∧ k ∈ t.cls := Iff.rfl

theorem mem_set_sig {t : Tpl} {j s s' : ℕ} {k : Fin 5} :
    Lbl.sig s' k ∈ t.set j s ↔ s' = s ∧ k ∈ t.sigs := Iff.rfl

theorem sigTpl_cls : ∀ a : Bool, ∀ t ∈ sigTpl a, t.cls = [] := by decide

theorem mem_fam {M : Set Lbl} : M ∈ fam S m lit α ↔
    (∃ s < S, ∃ t ∈ sigTpl (α s), t.set 0 s = M) ∨ (∃ j < m, M = k6.set j 0) ∨
      ∃ j < m, ∃ i : Fin 3, ∃ t ∈ linkTpl i (lit j i).2 (tv lit α j i),
        t.set j (lit j i).1 = M := by
  simp only [fam, Set.mem_union, Set.mem_iUnion, Set.mem_Iio, Set.mem_image,
    Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop, or_assoc]

theorem two_of {β : Type} [DecidableEq β] {l : List β} {a b c : β}
    (h : (a ∈ l ∧ b ∈ l) ∨ (b ∈ l ∧ c ∈ l) ∨ (a ∈ l ∧ c ∈ l)) : two l a b c = true := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [two, h₁, h₂]

/-- Some vertex lies in every member containing two of three given vertices. -/
def Cen (F : Set (Set Lbl)) (x y z : Lbl) : Prop :=
  ∃ c, ∀ M ∈ F, (x ∈ M ∧ y ∈ M) ∨ (y ∈ M ∧ z ∈ M) ∨ (x ∈ M ∧ z ∈ M) → c ∈ M

theorem Cen.swap₁₂ {F : Set (Set Lbl)} {x y z : Lbl} (h : Cen F x y z) : Cen F y x z := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun M hM h' => hc M hM (by tauto)⟩

theorem Cen.swap₂₃ {F : Set (Set Lbl)} {x y z : Lbl} (h : Cen F x y z) : Cen F x z y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun M hM h' => hc M hM (by tauto)⟩

theorem Cen.rot {F : Set (Set Lbl)} {x y z : Lbl} (h : Cen F x y z) : Cen F y z x := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun M hM h' => hc M hM (by tauto)⟩

theorem pick_tv (j : ℕ) (i : Fin 3) :
    pick (tv lit α j 0) (tv lit α j 1) (tv lit α j 2) i = tv lit α j i := by
  fin_cases i <;> rfl

variable {S m lit α}

/-- Triangles inside a clause gadget have centers. -/
theorem cen_ccc (hα : ∀ j < m, ∃ i : Fin 3, α (lit j i).1 = (lit j i).2) {j : ℕ}
    {k₁ k₂ k₃ : Fin 18} (h₁ : (graph S m lit).Adj (.cl j k₁) (.cl j k₂))
    (h₂ : (graph S m lit).Adj (.cl j k₂) (.cl j k₃))
    (h₃ : (graph S m lit).Adj (.cl j k₁) (.cl j k₃)) :
    Cen (fam S m lit α) (.cl j k₁) (.cl j k₂) (.cl j k₃) := by
  obtain ⟨-, hj, g₁⟩ := h₁
  obtain ⟨-, -, g₂⟩ := h₂
  obtain ⟨-, -, g₃⟩ := h₃
  have hsat : (tv lit α j 0 || tv lit α j 1 || tv lit α j 2) = true := by
    obtain ⟨i, hi⟩ := hα j hj
    have : tv lit α j i = true := by simp [tv, hi]
    fin_cases i <;> simp_all
  obtain ⟨kc, -, hkc⟩ := List.any_eq_true.1 (center_ccc _ _ _ k₁ k₂ k₃ hsat g₁ g₂ g₃)
  simp only [ccc, Bool.and_eq_true, List.all_eq_true] at hkc
  obtain ⟨hk6, hlink⟩ := hkc
  refine ⟨.cl j kc, fun M hM two' => ?_⟩
  rcases (mem_fam S m lit α).1 hM with ⟨s, -, t, ht, rfl⟩ | ⟨j', -, rfl⟩ | ⟨j', -, i, t, ht, rfl⟩
  · rcases two' with ⟨⟨-, h⟩, -⟩ | ⟨⟨-, h⟩, -⟩ | ⟨⟨-, h⟩, -⟩ <;> simp [sigTpl_cls _ t ht] at h
  · have e : j = j' := by rcases two' with ⟨⟨e, -⟩, -⟩ | ⟨⟨e, -⟩, -⟩ | ⟨⟨e, -⟩, -⟩ <;> exact e
    subst e
    have h2 : two k6.cls k₁ k₂ k₃ = true := two_of (by
      rcases two' with ⟨⟨-, a⟩, ⟨-, b⟩⟩ | ⟨⟨-, a⟩, ⟨-, b⟩⟩ | ⟨⟨-, a⟩, ⟨-, b⟩⟩
      exacts [.inl ⟨a, b⟩, .inr (.inl ⟨a, b⟩), .inr (.inr ⟨a, b⟩)])
    refine ⟨rfl, ?_⟩
    simpa [h2] using hk6
  · have e : j = j' := by rcases two' with ⟨⟨e, -⟩, -⟩ | ⟨⟨e, -⟩, -⟩ | ⟨⟨e, -⟩, -⟩ <;> exact e
    subst e
    obtain ⟨t', ht', hcls⟩ := linkTpl_cls _ _ _ t ht
    have h2 : two t'.cls k₁ k₂ k₃ = true := two_of (by
      rw [hcls]
      rcases two' with ⟨⟨-, a⟩, ⟨-, b⟩⟩ | ⟨⟨-, a⟩, ⟨-, b⟩⟩ | ⟨⟨-, a⟩, ⟨-, b⟩⟩
      exacts [.inl ⟨a, b⟩, .inr (.inl ⟨a, b⟩), .inr (.inr ⟨a, b⟩)])
    have := hlink i (List.mem_finRange i) t' (by rw [pick_tv]; exact ht')
    refine ⟨rfl, ?_⟩
    rw [← hcls]
    simpa [h2] using this

/-- Triangles of one signal vertex and two clause vertices have centers. -/
theorem cen_scc {s j : ℕ} {k : Fin 5} {k₂ k₃ : Fin 18}
    (h₁ : (graph S m lit).Adj (.sig s k) (.cl j k₂))
    (h₂ : (graph S m lit).Adj (.cl j k₂) (.cl j k₃))
    (h₃ : (graph S m lit).Adj (.sig s k) (.cl j k₃)) :
    Cen (fam S m lit α) (.sig s k) (.cl j k₂) (.cl j k₃) := by
  obtain ⟨hj, i, rfl, g₁⟩ := h₁
  obtain ⟨-, -, g₂⟩ := h₂
  obtain ⟨-, i', -, g₃⟩ := h₃
  have p₂ := linkPos_gl _ _ _ _ g₁
  obtain rfl := linkPos_eq _ _ _ _ p₂ (linkPos_gl _ _ _ _ g₃) (.inr g₂)
  have p₃ := linkPos_gl _ _ _ _ g₃
  have hc := center_scc i (lit j i).2 (tv lit α j i) k k₂ k₃ g₁ g₃ g₂
  obtain ⟨c, hc⟩ : ∃ c, scc i (lit j i).2 (tv lit α j i) k k₂ k₃ c = true := by
    rw [Bool.or_eq_true] at hc
    rcases hc with h | h
    · obtain ⟨c, -, h⟩ := List.any_eq_true.1 h; exact ⟨_, h⟩
    · obtain ⟨c, -, h⟩ := List.any_eq_true.1 h; exact ⟨_, h⟩
  refine ⟨Sum.elim (Lbl.cl j) (Lbl.sig (lit j i).1) c, fun M hM two' => ?_⟩
  rcases (mem_fam S m lit α).1 hM with ⟨s', -, t, ht, rfl⟩ | ⟨j', -, rfl⟩ | ⟨j', -, i'', t, ht, rfl⟩
  · rcases two' with ⟨-, ⟨-, h⟩⟩ | ⟨⟨-, h⟩, -⟩ | ⟨-, ⟨-, h⟩⟩ <;> simp [sigTpl_cls _ t ht] at h
  · rcases two' with ⟨⟨-, h⟩, -⟩ | ⟨⟨-, h⟩, -⟩ | ⟨⟨-, h⟩, -⟩
    · simp [k6] at h
    · exact absurd h (linkPos_only k₂ i i (lit j i).2 true p₂).1
    · simp [k6] at h
  · obtain ⟨rfl, hm⟩ : j = j' ∧ (k₂ ∈ t.cls ∨ k₃ ∈ t.cls) := by
      rcases two' with ⟨-, ⟨e, h⟩⟩ | ⟨⟨e, h⟩, -⟩ | ⟨-, ⟨e, h⟩⟩
      exacts [⟨e, .inl h⟩, ⟨e, .inl h⟩, ⟨e, .inr h⟩]
    obtain rfl : i'' = i := by
      rcases hm with h | h
      · exact (linkPos_only k₂ i i'' _ _ p₂).2 t ht h
      · exact (linkPos_only k₃ i i'' _ _ p₃).2 t ht h
    have key := List.all_eq_true.1 hc t ht
    have h2 : ((decide (k ∈ t.sigs) && decide (k₂ ∈ t.cls)) ||
        (decide (k₂ ∈ t.cls) && decide (k₃ ∈ t.cls)) ||
        (decide (k ∈ t.sigs) && decide (k₃ ∈ t.cls))) = true := by
      rcases two' with ⟨⟨-, a⟩, ⟨-, b⟩⟩ | ⟨⟨-, a⟩, ⟨-, b⟩⟩ | ⟨⟨-, a⟩, ⟨-, b⟩⟩ <;> simp [a, b]
    rw [h2] at key
    rcases c with kc | kc
    · exact ⟨rfl, by simpa [memR] using key⟩
    · exact ⟨rfl, by simpa [memR] using key⟩

/-- Triangles of two signal vertices and one clause vertex have centers. -/
theorem cen_ssc {s j : ℕ} {k k' : Fin 5} {k₃ : Fin 18}
    (h₁ : (graph S m lit).Adj (.sig s k) (.sig s k'))
    (h₂ : (graph S m lit).Adj (.sig s k') (.cl j k₃))
    (h₃ : (graph S m lit).Adj (.sig s k) (.cl j k₃)) :
    Cen (fam S m lit α) (.sig s k) (.sig s k') (.cl j k₃) := by
  obtain ⟨-, -, g₁⟩ := h₁
  obtain ⟨-, i, rfl, g₃⟩ := h₃
  obtain ⟨-, i', -, g₂⟩ := h₂
  have p₃ := linkPos_gl _ _ _ _ g₃
  obtain rfl := linkPos_eq _ _ _ _ p₃ (linkPos_gl _ _ _ _ g₂) (.inl rfl)
  obtain ⟨kc, -, hkc⟩ := List.any_eq_true.1
    (center_ssc (α (lit j i).1) i (lit j i).2 k k' k₃ g₁ g₃ g₂)
  simp only [ssc, pairOK, Bool.and_eq_true, List.all_eq_true] at hkc
  obtain ⟨⟨hsig, hlinks⟩, hloc⟩ := hkc
  refine ⟨.sig (lit j i).1 kc, fun M hM two' => ?_⟩
  rcases (mem_fam S m lit α).1 hM with ⟨s', -, t, ht, rfl⟩ | ⟨j', -, rfl⟩ | ⟨j', -, i'', t, ht, rfl⟩
  · obtain ⟨e, a, b⟩ : (lit j i).1 = s' ∧ k ∈ t.sigs ∧ k' ∈ t.sigs := by
      rcases two' with ⟨⟨e, a⟩, ⟨-, b⟩⟩ | ⟨-, ⟨-, h⟩⟩ | ⟨-, ⟨-, h⟩⟩
      · exact ⟨e, a, b⟩
      all_goals simp [sigTpl_cls _ t ht] at h
    subst e
    have := hsig t ht
    exact ⟨rfl, by simpa [a, b] using this⟩
  · rcases two' with ⟨⟨-, h⟩, -⟩ | ⟨⟨-, h⟩, -⟩ | ⟨⟨-, h⟩, -⟩ <;> simp [k6] at h
  · by_cases hz : j = j' ∧ k₃ ∈ t.cls
    · obtain ⟨rfl, hz⟩ := hz
      obtain rfl : i'' = i := (linkPos_only k₃ i i'' _ _ p₃).2 t ht hz
      have hx : k ∈ t.sigs ∨ k' ∈ t.sigs := by
        rcases two' with ⟨⟨-, a⟩, -⟩ | ⟨⟨-, a⟩, -⟩ | ⟨⟨-, a⟩, -⟩
        exacts [.inl a, .inr a, .inl a]
      have := hloc t ht
      refine ⟨rfl, ?_⟩
      rcases hx with a | a <;> simpa [hz, a] using this
    · obtain ⟨⟨e, a⟩, ⟨-, b⟩⟩ : Lbl.sig (lit j i).1 k ∈ t.set j' (lit j' i'').1 ∧
          Lbl.sig (lit j i).1 k' ∈ t.set j' (lit j' i'').1 := by
        rcases two' with h | ⟨-, h⟩ | ⟨-, h⟩
        · exact h
        all_goals exact absurd h hz
      have hb : (lit j' i'').2 ∈ [false, true] := by cases (lit j' i'').2 <;> simp
      have := hlinks i'' (List.mem_finRange _) _ hb t (by
        rw [e]; exact ht)
      exact ⟨e, by simpa [a, b] using this⟩

/-- Triangles of a signal gadget have centers. -/
theorem cen_sss {s : ℕ} {k₁ k₂ k₃ : Fin 5}
    (h₁ : (graph S m lit).Adj (.sig s k₁) (.sig s k₂))
    (h₂ : (graph S m lit).Adj (.sig s k₂) (.sig s k₃))
    (h₃ : (graph S m lit).Adj (.sig s k₁) (.sig s k₃)) :
    Cen (fam S m lit α) (.sig s k₁) (.sig s k₂) (.sig s k₃) := by
  obtain ⟨kc, -, hkc⟩ := List.any_eq_true.1 (center_sss (α s) k₁ k₂ k₃ h₁.2.2 h₂.2.2 h₃.2.2)
  simp only [sss, pairOK, Bool.and_eq_true, List.all_eq_true] at hkc
  obtain ⟨⟨⟨s₁, l₁⟩, ⟨s₂, l₂⟩⟩, ⟨s₃, l₃⟩⟩ := hkc
  refine ⟨.sig s kc, fun M hM two' => ?_⟩
  have hb (b : Bool) : b ∈ [false, true] := by cases b <;> simp
  rcases (mem_fam S m lit α).1 hM with ⟨s', -, t, ht, rfl⟩ | ⟨j', -, rfl⟩ | ⟨j', -, i, t, ht, rfl⟩
  · rcases two' with ⟨⟨e, a⟩, ⟨-, b⟩⟩ | ⟨⟨e, a⟩, ⟨-, b⟩⟩ | ⟨⟨e, a⟩, ⟨-, b⟩⟩ <;> subst e <;>
      refine ⟨rfl, ?_⟩
    · simpa [a, b] using s₁ t ht
    · simpa [a, b] using s₂ t ht
    · simpa [a, b] using s₃ t ht
  · rcases two' with ⟨⟨-, h⟩, -⟩ | ⟨⟨-, h⟩, -⟩ | ⟨⟨-, h⟩, -⟩ <;> simp [k6] at h
  · rcases two' with ⟨⟨e, a⟩, ⟨-, b⟩⟩ | ⟨⟨e, a⟩, ⟨-, b⟩⟩ | ⟨⟨e, a⟩, ⟨-, b⟩⟩ <;>
      refine ⟨e, ?_⟩
    · simpa [a, b] using l₁ i (List.mem_finRange _) _ (hb _) t (by rw [e]; exact ht)
    · simpa [a, b] using l₂ i (List.mem_finRange _) _ (hb _) t (by rw [e]; exact ht)
    · simpa [a, b] using l₃ i (List.mem_finRange _) _ (hb _) t (by rw [e]; exact ht)

/-- Every triangle of the gadget graph has a center. -/
theorem centers (hα : ∀ j < m, ∃ i : Fin 3, α (lit j i).1 = (lit j i).2) :
    ∀ x y z, (graph S m lit).Adj x y → (graph S m lit).Adj y z → (graph S m lit).Adj x z →
      Cen (fam S m lit α) x y z := by
  rintro (⟨s₁, k₁⟩ | ⟨j₁, k₁⟩) (⟨s₂, k₂⟩ | ⟨j₂, k₂⟩) (⟨s₃, k₃⟩ | ⟨j₃, k₃⟩) h₁₂ h₂₃ h₁₃
  · obtain rfl := h₁₂.1
    obtain rfl := h₂₃.1
    exact cen_sss h₁₂ h₂₃ h₁₃
  · obtain rfl := h₁₂.1
    exact cen_ssc h₁₂ h₂₃ h₁₃
  · obtain rfl := h₁₃.1
    exact (cen_ssc h₁₃ h₂₃.symm h₁₂).swap₂₃
  · obtain rfl := h₂₃.1
    exact cen_scc h₁₂ h₂₃ h₁₃
  · obtain rfl := h₂₃.1
    exact (cen_ssc h₂₃ h₁₃.symm h₁₂.symm).rot.rot
  · obtain rfl := h₁₃.1
    exact (cen_scc h₁₂.symm h₁₃ h₂₃).swap₁₂
  · obtain rfl := h₁₂.1
    exact (cen_scc h₁₃.symm h₁₂ h₂₃.symm).rot
  · obtain rfl := h₁₂.1
    obtain rfl := h₂₃.1
    exact cen_ccc hα h₁₂ h₂₃ h₁₃

/-- The members are cliques. -/
theorem fam_clique (hlit : ∀ j < m, ∀ i, (lit j i).1 < S) :
    ∀ M ∈ fam S m lit α, (graph S m lit).IsClique M := by
  intro M hM
  rcases (mem_fam S m lit α).1 hM with ⟨s, hs, t, ht, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, i, t, ht, rfl⟩
  · rintro (⟨s₁, k₁⟩ | ⟨j₁, k₁⟩) ⟨e₁, h₁⟩ (⟨s₂, k₂⟩ | ⟨j₂, k₂⟩) ⟨e₂, h₂⟩ hne
    · subst e₁ e₂
      have := List.all_eq_true.1 (List.all_eq_true.1
        (List.all_eq_true.1 (sigTpl_clique _) t ht) k₁ h₁) k₂ h₂
      have hk : k₁ ≠ k₂ := fun e => hne (by rw [e])
      exact ⟨rfl, hs, by simpa [hk] using this⟩
    all_goals simp [sigTpl_cls _ t ht] at *
  · rintro (⟨s₁, k₁⟩ | ⟨j₁, k₁⟩) ⟨e₁, h₁⟩ (⟨s₂, k₂⟩ | ⟨j₂, k₂⟩) ⟨e₂, h₂⟩ hne
    · simp [k6] at h₁
    · simp [k6] at h₁
    · simp [k6] at h₂
    · subst e₁ e₂
      exact ⟨rfl, hj, k6_clique k₁ h₁ k₂ h₂ fun e => hne (by rw [e])⟩
  · have hT := List.all_eq_true.1 (linkTpl_clique i (lit j i).2 (tv lit α j i)) t ht
    simp only [Bool.and_eq_true, List.all_eq_true] at hT
    obtain ⟨⟨hcc, hss⟩, hcs⟩ := hT
    rintro (⟨s₁, k₁⟩ | ⟨j₁, k₁⟩) ⟨e₁, h₁⟩ (⟨s₂, k₂⟩ | ⟨j₂, k₂⟩) ⟨e₂, h₂⟩ hne <;> subst e₁ e₂
    · have hk : k₁ ≠ k₂ := fun e => hne (by rw [e])
      exact ⟨rfl, hlit j hj i, by simpa [hk] using hss k₁ h₁ k₂ h₂⟩
    · exact ⟨hj, i, rfl, by simpa using hcs k₂ h₂ k₁ h₁⟩
    · exact ⟨hj, i, rfl, by simpa using hcs k₁ h₁ k₂ h₂⟩
    · have hk : k₁ ≠ k₂ := fun e => hne (by rw [e])
      exact ⟨rfl, hj, by simpa [hk] using hcc k₁ h₁ k₂ h₂⟩

/-- The members cover the edges. -/
theorem fam_cover : ∀ v w, (graph S m lit).Adj v w → ∃ M ∈ fam S m lit α, v ∈ M ∧ w ∈ M := by
  have link (j : ℕ) (hj : j < m) (i : Fin 3) (t : Tpl)
      (ht : t ∈ linkTpl i (lit j i).2 (tv lit α j i)) : t.set j (lit j i).1 ∈ fam S m lit α :=
    (mem_fam S m lit α).2 (.inr (.inr ⟨j, hj, i, t, ht, rfl⟩))
  rintro (⟨s₁, k₁⟩ | ⟨j₁, k₁⟩) (⟨s₂, k₂⟩ | ⟨j₂, k₂⟩) h
  · obtain ⟨rfl, hs, g⟩ := h
    obtain ⟨t, ht, a, b⟩ := sigTpl_cover (α s₁) k₁ k₂ g
    exact ⟨t.set 0 s₁, (mem_fam S m lit α).2 (.inl ⟨s₁, hs, t, ht, rfl⟩), ⟨rfl, a⟩, ⟨rfl, b⟩⟩
  · obtain ⟨hj, i, rfl, g⟩ := h
    obtain ⟨t, ht, a, b⟩ := gl_cover i (lit j₂ i).2 (tv lit α j₂ i) k₁ k₂ g
    exact ⟨_, link j₂ hj i t ht, ⟨rfl, b⟩, ⟨rfl, a⟩⟩
  · obtain ⟨hj, i, rfl, g⟩ := h
    obtain ⟨t, ht, a, b⟩ := gl_cover i (lit j₁ i).2 (tv lit α j₁ i) k₂ k₁ g
    exact ⟨_, link j₁ hj i t ht, ⟨rfl, a⟩, ⟨rfl, b⟩⟩
  · obtain ⟨rfl, hj, g⟩ := h
    rcases cl_cover k₁ k₂ g with ⟨a, b⟩ | ⟨i, hi⟩
    · exact ⟨k6.set j₁ 0, (mem_fam S m lit α).2 (.inr (.inl ⟨j₁, hj, rfl⟩)), ⟨rfl, a⟩, ⟨rfl, b⟩⟩
    · obtain ⟨t, ht, a, b⟩ := hi (lit j₁ i).2 (tv lit α j₁ i)
      exact ⟨_, link j₁ hj i t ht, ⟨rfl, a⟩, ⟨rfl, b⟩⟩

/-- **Yes half.** An assignment satisfying some literal of every clause yields a
Helly cover of the gadget graph. -/
theorem hellyCover_fam (hlit : ∀ j < m, ∀ i, (lit j i).1 < S)
    (hα : ∀ j < m, ∃ i : Fin 3, α (lit j i).1 = (lit j i).2) :
    HellyCover (graph S m lit) (fam S m lit α) :=
  ⟨fam_clique hlit, fam_cover, helly_of_triangles (fam_finite S m lit α) (fam_clique hlit)
    fun x y z h₁ h₂ h₃ => centers hα x y z h₁ h₂ h₃⟩

end Yes

end Gadget

end MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition

namespace MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition.Reduction

open Cslib.Complexity.Karp Gadget

variable (n : ℕ) (es : List (ℕ × ℕ))

/-- The literal at position `i` of clause `j`: vertex clauses `X v 0 ∨ X v 1 ∨ X v 2` for
`j = v < n`, then for the `k`-th edge `(u, w)` and color `c` the clause
`¬X u c ∨ ¬X w c ∨ ¬X w c` at `j = n + 3 k + c`. Signal `3 v + c` is `X v c`. -/
def lit (j : ℕ) (i : Fin 3) : ℕ × Bool :=
  if j < n then (3 * j + i, true)
  else (3 * (if i = 0 then (es.getD ((j - n) / 3) (0, 0)).1
    else (es.getD ((j - n) / 3) (0, 0)).2) + (j - n) % 3, false)

/-- The edges of signal `s`, as label pairs. -/
def sigLbl (s : ℕ) : List (Lbl × Lbl) := sigEdges.map fun e => (.sig s e.1, .sig s e.2)

/-- The edges of clause `j` and of its links, as label pairs. -/
def clauseLbl (j : ℕ) : List (Lbl × Lbl) :=
  clEdges.map (fun e => (.cl j e.1, .cl j e.2)) ++
    (List.finRange 3).flatMap fun i =>
      (glEdges i (lit n es j i).2).map fun e => (.sig (lit n es j i).1 e.1, .cl j e.2)

/-- The block of vertex `v`: its three signals and its vertex clause. -/
def vLbl (v : ℕ) : List (Lbl × Lbl) :=
  (List.finRange 3).flatMap (fun c : Fin 3 => sigLbl (3 * v + c.1)) ++ clauseLbl n es v

/-- The block of the `k`-th edge: its three clauses. -/
def eLbl (k : ℕ) : List (Lbl × Lbl) :=
  (List.finRange 3).flatMap fun c : Fin 3 => clauseLbl n es (n + 3 * k + c.1)

/-- All edges of the gadget graph, as label pairs. -/
def rowsLbl : List (Lbl × Lbl) :=
  (List.range n).flatMap (vLbl n es) ++ (List.range es.length).flatMap (eLbl n es)

/-- The number of a label: vertex `v` owns `33 v, …, 33 v + 32` (signals, then its clause), and
edge `k` owns `33 n + 54 k, …` (its three clauses). -/
def num : Lbl → ℕ
  | .sig s k => 33 * (s / 3) + 5 * (s % 3) + k
  | .cl j k => if j < n then 33 * j + 15 + k
      else 33 * n + 54 * ((j - n) / 3) + 18 * ((j - n) % 3) + k

/-- The instance: `33 n + 54 |es|` vertices and the numbered edges. -/
def inst : CliqueGraphRecognitionInstance :=
  (33 * n + 54 * es.length, (rowsLbl n es).map fun p => (num n p.1, num n p.2))

/-- The labels of the instance. -/
def Valid : Lbl → Prop
  | .sig s _ => s < 3 * n
  | .cl j _ => j < n + 3 * es.length

/-- The directed edges of the gadget graph. -/
def DEdge : Lbl → Lbl → Prop
  | .sig s k, .sig s' k' => s = s' ∧ (k, k') ∈ sigEdges
  | .cl j k, .cl j' k' => j = j' ∧ (k, k') ∈ clEdges
  | .sig s k, .cl j k' => ∃ i, (lit n es j i).1 = s ∧ (k, k') ∈ glEdges i (lit n es j i).2
  | .cl _ _, .sig _ _ => False

variable {n es}

theorem getD_mem {k : ℕ} (hk : k < es.length) : es.getD k (0, 0) ∈ es := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

/-- Literals refer to signals of the instance. -/
theorem lit_lt (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {j : ℕ} (hj : j < n + 3 * es.length)
    (i : Fin 3) : (lit n es j i).1 < 3 * n := by
  have hmod := Nat.mod_lt (j - n) (show 0 < 3 by decide)
  unfold lit
  split_ifs with h h'
  · have := i.isLt; dsimp only; omega
  · have hk : (j - n) / 3 < es.length := by omega
    have := (hb _ (getD_mem hk)).1
    dsimp only; omega
  · have hk : (j - n) / 3 < es.length := by omega
    have := (hb _ (getD_mem hk)).2
    dsimp only; omega

theorem lit_vertex {v : ℕ} (hv : v < n) (i : Fin 3) : lit n es v i = (3 * v + i, true) := by
  simp [lit, hv]

/-- The owner of a label: its vertex for signals, its clause for clauses. -/
def own : Lbl → ℕ
  | .sig s _ => s / 3
  | .cl j _ => j

theorem own_clauseLbl {j : ℕ} {p : Lbl × Lbl} (hp : p ∈ clauseLbl n es j) : own p.2 = j := by
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hp; rfl
  · obtain ⟨i, -, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hp; rfl

theorem own_vLbl {v : ℕ} {p : Lbl × Lbl} (hp : p ∈ vLbl n es v) : own p.2 = v := by
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨c, -, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hp
    have := c.isLt
    change (3 * v + c.1) / 3 = v
    omega
  · exact own_clauseLbl hp

theorem own_eLbl {k : ℕ} {p : Lbl × Lbl} (hp : p ∈ eLbl n es k) :
    n + 3 * k ≤ own p.2 ∧ own p.2 < n + 3 * k + 3 := by
  obtain ⟨c, -, hp⟩ := List.mem_flatMap.1 hp
  rw [own_clauseLbl hp]; have := c.isLt; omega

theorem sigLbl_nodup (s : ℕ) : (sigLbl s).Nodup :=
  (show sigEdges.Nodup by decide).map fun e e' h => by
    simp only [Prod.mk.injEq, Lbl.sig.injEq, true_and] at h; exact Prod.ext h.1 h.2

theorem glEdges_nodup : ∀ (i : Fin 3) (b : Bool), (glEdges i b).Nodup := by
  decide

theorem clauseLbl_nodup (j : ℕ) : (clauseLbl n es j).Nodup := by
  rw [clauseLbl, List.nodup_append]
  refine ⟨(show clEdges.Nodup by decide).map fun e e' h => by
    simp only [Prod.mk.injEq, Lbl.cl.injEq, true_and] at h; exact Prod.ext h.1 h.2, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => (glEdges_nodup i _).map fun e e' h => by
      simp only [Prod.mk.injEq, Lbl.sig.injEq, Lbl.cl.injEq, true_and] at h
      exact Prod.ext h.1 h.2, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange 3)
    intro i i' _ _ hne p hp hp'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    obtain ⟨e', he', h⟩ := List.mem_map.1 hp'
    simp only [Prod.mk.injEq, Lbl.cl.injEq, true_and] at h
    have h₁ := linkPos_gl _ _ _ _ he
    have h₂ := linkPos_gl _ _ _ _ he'
    rw [h.2] at h₂
    exact hne (Option.some.inj (h₁.symm.trans h₂))
  · intro p hp q hq hpq
    subst hpq
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨i, -, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨e', -, h⟩ := List.mem_map.1 hq
    simp only [Prod.mk.injEq, reduceCtorEq, false_and] at h

theorem vLbl_nodup (v : ℕ) : (vLbl n es v).Nodup := by
  rw [vLbl, List.nodup_append]
  refine ⟨?_, clauseLbl_nodup v, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun c _ => sigLbl_nodup _, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange 3)
    intro c c' _ _ hne p hp hp'
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨e', -, h⟩ := List.mem_map.1 hp'
    simp only [Prod.mk.injEq, Lbl.sig.injEq] at h
    exact hne (Fin.ext (by omega))
  · intro p hp q hp' hpq
    subst hpq
    obtain ⟨c, -, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hp
    rcases List.mem_append.1 hp' with hp' | hp'
    · obtain ⟨e', -, h⟩ := List.mem_map.1 hp'
      simp only [Prod.mk.injEq, reduceCtorEq, false_and] at h
    · obtain ⟨i, -, hp'⟩ := List.mem_flatMap.1 hp'
      obtain ⟨e', -, h⟩ := List.mem_map.1 hp'
      simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h

theorem eLbl_nodup (k : ℕ) : (eLbl n es k).Nodup := by
  rw [eLbl, List.nodup_flatMap]
  refine ⟨fun c _ => clauseLbl_nodup _, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange 3)
  intro c c' _ _ hne p hp hp'
  have := own_clauseLbl hp
  have := own_clauseLbl hp'
  exact hne (Fin.ext (by omega))

theorem rowsLbl_nodup : (rowsLbl n es).Nodup := by
  rw [rowsLbl, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun v _ => vLbl_nodup v, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro v v' _ _ hne p hp hp'
    exact hne ((own_vLbl hp).symm.trans (own_vLbl hp'))
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => eLbl_nodup k, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro k k' _ _ hne p hp hp'
    have := own_eLbl hp
    have := own_eLbl hp'
    exact hne (by omega)
  · intro p hp q hp' hpq
    subst hpq
    obtain ⟨v, hv, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨k, -, hp'⟩ := List.mem_flatMap.1 hp'
    have := own_vLbl hp
    have := own_eLbl hp'
    rw [List.mem_range] at hv
    omega

theorem clauseLbl_sub {j : ℕ} (hj : j < n + 3 * es.length) :
    clauseLbl n es j ⊆ rowsLbl n es := by
  intro p hp
  rw [rowsLbl, List.mem_append]
  by_cases h : j < n
  · refine .inl (List.mem_flatMap.2 ⟨j, List.mem_range.2 h, List.mem_append_right _ hp⟩)
  · refine .inr (List.mem_flatMap.2 ⟨(j - n) / 3, List.mem_range.2 (by omega), ?_⟩)
    refine List.mem_flatMap.2 ⟨⟨(j - n) % 3, Nat.mod_lt _ (by omega)⟩, List.mem_finRange _, ?_⟩
    have e : n + 3 * ((j - n) / 3) + (j - n) % 3 = j := by omega
    rw [e]; exact hp

/-- The listed pairs are exactly the directed edges between labels of the instance. -/
theorem mem_rowsLbl (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {p : Lbl × Lbl} :
    p ∈ rowsLbl n es ↔ Valid n es p.1 ∧ Valid n es p.2 ∧ DEdge n es p.1 p.2 := by
  have hcl (j : ℕ) (hj : j < n + 3 * es.length) (hp : p ∈ clauseLbl n es j) :
      Valid n es p.1 ∧ Valid n es p.2 ∧ DEdge n es p.1 p.2 := by
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      exact ⟨hj, hj, rfl, he⟩
    · obtain ⟨i, -, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      exact ⟨lit_lt hb hj i, hj, i, rfl, he⟩
  constructor
  · intro hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨v, hv, hp⟩ := List.mem_flatMap.1 hp
      rw [List.mem_range] at hv
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨c, -, hp⟩ := List.mem_flatMap.1 hp
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
        have := c.isLt
        exact ⟨show 3 * v + c.1 < 3 * n by omega, show 3 * v + c.1 < 3 * n by omega, rfl, he⟩
      · exact hcl v (by omega) hp
    · obtain ⟨k, hk, hp⟩ := List.mem_flatMap.1 hp
      rw [List.mem_range] at hk
      obtain ⟨c, -, hp⟩ := List.mem_flatMap.1 hp
      exact hcl _ (by have := c.isLt; omega) hp
  · obtain ⟨a, b⟩ := p
    rintro ⟨ha, hb', hd⟩
    rcases a with ⟨s, k⟩ | ⟨j, k⟩ <;> rcases b with ⟨s', k'⟩ | ⟨j', k'⟩
    · obtain ⟨rfl, he⟩ := hd
      change s < 3 * n at ha
      rw [rowsLbl, List.mem_append]
      refine .inl (List.mem_flatMap.2 ⟨s / 3, List.mem_range.2 (by omega), ?_⟩)
      refine List.mem_append_left _ (List.mem_flatMap.2 ⟨⟨s % 3, Nat.mod_lt _ (by omega)⟩,
        List.mem_finRange _, ?_⟩)
      have e : 3 * (s / 3) + s % 3 = s := by omega
      rw [e]
      exact List.mem_map.2 ⟨(k, k'), he, rfl⟩
    · obtain ⟨i, rfl, he⟩ := hd
      refine clauseLbl_sub hb' (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
        List.mem_map.2 ⟨(k, k'), he, rfl⟩⟩))
    · exact hd.elim
    · obtain ⟨rfl, he⟩ := hd
      exact clauseLbl_sub ha (List.mem_append_left _ (List.mem_map.2 ⟨(k, k'), he, rfl⟩))

theorem num_lt {a : Lbl} (ha : Valid n es a) : num n a < 33 * n + 54 * es.length := by
  rcases a with ⟨s, k⟩ | ⟨j, k⟩
  · change s < 3 * n at ha
    have := k.isLt
    simp only [num]; omega
  · change j < n + 3 * es.length at ha
    have := k.isLt
    simp only [num]; split_ifs <;> omega

theorem num_inj {a b : Lbl} (ha : Valid n es a) (hb : Valid n es b) (h : num n a = num n b) :
    a = b := by
  rcases a with ⟨s, k⟩ | ⟨j, k⟩ <;> rcases b with ⟨s', k'⟩ | ⟨j', k'⟩
  · have hk := k.isLt
    have hk' := k'.isLt
    have hr := Nat.mod_lt s (show 0 < 3 by decide)
    have hr' := Nat.mod_lt s' (show 0 < 3 by decide)
    simp only [num] at h
    have hq : s / 3 = s' / 3 := by omega
    have hrr : s % 3 = s' % 3 := by omega
    have e₁ : s = s' := by omega
    have e₂ : k = k' := Fin.ext (by omega)
    rw [e₁, e₂]
  · have hk := k.isLt
    have hk' := k'.isLt
    change s < 3 * n at ha
    have hr := Nat.mod_lt s (show 0 < 3 by decide)
    have hq : s / 3 < n := by omega
    simp only [num] at h
    split_ifs at h with hj
    · have : 33 * (s / 3) + 5 * (s % 3) + k < 33 * (s / 3) + 15 := by omega
      have : s / 3 ≠ j' := by omega
      rcases Nat.lt_or_gt_of_ne this with h₁ | h₁ <;> omega
    · omega
  · have hk := k.isLt
    have hk' := k'.isLt
    change s' < 3 * n at hb
    have hr := Nat.mod_lt s' (show 0 < 3 by decide)
    have hq : s' / 3 < n := by omega
    simp only [num] at h
    split_ifs at h with hj
    · have : j ≠ s' / 3 := by omega
      rcases Nat.lt_or_gt_of_ne this with h₁ | h₁ <;> omega
    · omega
  · have hk := k.isLt
    have hk' := k'.isLt
    simp only [num] at h
    have e₁ : j = j' := by split_ifs at h <;> omega
    subst e₁
    have e₂ : k = k' := Fin.ext (by split_ifs at h <;> omega)
    rw [e₂]

variable (n) in
/-- Decoding a vertex number of the instance into its label. -/
def dec (x : ℕ) : Lbl :=
  if x < 33 * n then
    if x % 33 < 15 then .sig (3 * (x / 33) + x % 33 / 5) ⟨x % 33 % 5, Nat.mod_lt _ (by omega)⟩
    else .cl (x / 33) ⟨x % 33 - 15, by omega⟩
  else .cl (n + 3 * ((x - 33 * n) / 54) + (x - 33 * n) % 54 / 18)
    ⟨(x - 33 * n) % 54 % 18, Nat.mod_lt _ (by omega)⟩

theorem dec_spec {x : ℕ} (hx : x < 33 * n + 54 * es.length) :
    Valid n es (dec n x) ∧ num n (dec n x) = x := by
  unfold dec
  split_ifs with h₁ h₂
  · refine ⟨show 3 * (x / 33) + x % 33 / 5 < 3 * n by omega, ?_⟩
    simp only [num]; omega
  · refine ⟨show x / 33 < n + 3 * es.length by omega, ?_⟩
    simp only [num]; split_ifs <;> omega
  · refine ⟨show n + 3 * ((x - 33 * n) / 54) + (x - 33 * n) % 54 / 18 < n + 3 * es.length by
      omega, ?_⟩
    simp only [num]; split_ifs <;> omega

/-- The vertices of the instance are the labels of the instance. -/
def lblEquiv : Fin (33 * n + 54 * es.length) ≃ {a : Lbl // Valid n es a} where
  toFun x := ⟨dec n x, (dec_spec x.2).1⟩
  invFun a := ⟨num n a, num_lt a.2⟩
  left_inv x := Fin.ext (dec_spec x.2).2
  right_inv a := Subtype.ext (num_inj (dec_spec (num_lt a.2)).1 a.2 (dec_spec (num_lt a.2)).2)

theorem mem_edges (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {x y : ℕ}
    (hx : x < 33 * n + 54 * es.length) (hy : y < 33 * n + 54 * es.length) :
    (x, y) ∈ (inst n es).2 ↔ DEdge n es (dec n x) (dec n y) := by
  obtain ⟨vx, nx⟩ := dec_spec (es := es) hx
  obtain ⟨vy, ny⟩ := dec_spec (es := es) hy
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hp, he⟩ := List.mem_map.1 h
    obtain ⟨va, vb, hd⟩ := (mem_rowsLbl hb).1 hp
    dsimp only at va vb hd
    simp only [Prod.mk.injEq] at he
    rw [num_inj vx va (nx.trans he.1.symm), num_inj vy vb (ny.trans he.2.symm)]
    exact hd
  · intro h
    exact List.mem_map.2 ⟨(dec n x, dec n y), (mem_rowsLbl hb).2 ⟨vx, vy, h⟩, by rw [nx, ny]⟩

/-- Adjacency of labels of the instance is the symmetric closure of the directed edges. -/
theorem adj_iff_dedge {a b : Lbl} (ha : Valid n es a) (hb : Valid n es b) :
    (graph (3 * n) (n + 3 * es.length) (lit n es)).Adj a b ↔
      DEdge n es a b ∨ DEdge n es b a := by
  rcases a with ⟨s, k⟩ | ⟨j, k⟩ <;> rcases b with ⟨s', k'⟩ | ⟨j', k'⟩
  · change s = s' ∧ s < 3 * n ∧ sym sigEdges k k' = true ↔
      (s = s' ∧ (k, k') ∈ sigEdges) ∨ (s' = s ∧ (k', k) ∈ sigEdges)
    change s < 3 * n at ha
    simp only [sym, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, -, h | h⟩
      exacts [.inl ⟨rfl, h⟩, .inr ⟨rfl, h⟩]
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      exacts [⟨rfl, ha, .inl h⟩, ⟨rfl, ha, .inr h⟩]
  · change j' < n + 3 * es.length at hb
    exact ⟨fun h => .inl h.2, fun h => h.elim (fun h => ⟨hb, h⟩) False.elim⟩
  · change j < n + 3 * es.length at ha
    exact ⟨fun h => .inr h.2, fun h => h.elim False.elim (fun h => ⟨ha, h⟩)⟩
  · change j = j' ∧ j < n + 3 * es.length ∧ sym clEdges k k' = true ↔
      (j = j' ∧ (k, k') ∈ clEdges) ∨ (j' = j ∧ (k', k) ∈ clEdges)
    change j < n + 3 * es.length at ha
    simp only [sym, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, -, h | h⟩
      exacts [.inl ⟨rfl, h⟩, .inr ⟨rfl, h⟩]
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      exacts [⟨rfl, ha, .inl h⟩, ⟨rfl, ha, .inr h⟩]

/-- The instance graph is the gadget graph on the labels of the instance. -/
def graphIso (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    Graph (inst n es) ≃g (graph (3 * n) (n + 3 * es.length) (lit n es)).induce
      {a | Valid n es a} where
  toEquiv := lblEquiv
  map_rel_iff' {x y} := by
    change (graph _ _ _).Adj (dec n x) (dec n y) ↔ (SimpleGraph.fromRel _).Adj x y
    rw [SimpleGraph.fromRel_adj, adj_iff_dedge (dec_spec x.2).1 (dec_spec y.2).1,
      mem_edges hb x.2 y.2, mem_edges hb y.2 x.2]
    constructor
    · intro h
      refine ⟨fun e => ?_, h⟩
      subst e
      simp only [or_self] at h
      generalize dec n x = a at h
      rcases a with ⟨s, k⟩ | ⟨j, k⟩
      · obtain ⟨-, h⟩ := h; revert h; revert k; decide
      · obtain ⟨-, h⟩ := h; revert h; revert k; decide
    · exact fun h => h.2

theorem dedge_irrefl {a : Lbl} (h : DEdge n es a a) : False := by
  rcases a with ⟨s, k⟩ | ⟨j, k⟩
  · obtain ⟨-, h⟩ := h; revert h; revert k; decide
  · obtain ⟨-, h⟩ := h; revert h; revert k; decide

theorem dedge_asymm {a b : Lbl} (h : DEdge n es a b) (h' : DEdge n es b a) : False := by
  rcases a with ⟨s, k⟩ | ⟨j, k⟩ <;> rcases b with ⟨s', k'⟩ | ⟨j', k'⟩
  · obtain ⟨-, h⟩ := h; obtain ⟨-, h'⟩ := h'; revert h h'; revert k k'; decide
  · exact h'
  · exact h
  · obtain ⟨-, h⟩ := h; obtain ⟨-, h'⟩ := h'; revert h h'; revert k k'; decide

theorem inst_wellFormed (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (inst n es) := by
  have key {e : ℕ × ℕ} (he : e ∈ (inst n es).2) : ∃ a b, Valid n es a ∧ Valid n es b ∧
      DEdge n es a b ∧ num n a = e.1 ∧ num n b = e.2 := by
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨va, vb, hd⟩ := (mem_rowsLbl hb).1 hp
    exact ⟨a, b, va, vb, hd, rfl, rfl⟩
  refine ⟨rowsLbl_nodup.map_on fun p hp q hq h => ?_, fun e he => ?_⟩
  · obtain ⟨vp₁, vp₂, -⟩ := (mem_rowsLbl hb).1 hp
    obtain ⟨vq₁, vq₂, -⟩ := (mem_rowsLbl hb).1 hq
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (num_inj vp₁ vq₁ h.1) (num_inj vp₂ vq₂ h.2)
  obtain ⟨a, b, va, vb, hd, ea, eb⟩ := key he
  refine ⟨ea ▸ num_lt va, eb ▸ num_lt vb, fun h => ?_, fun h => ?_⟩
  · exact dedge_irrefl (num_inj va vb (ea.trans (h.trans eb.symm)) ▸ hd)
  · obtain ⟨a', b', va', vb', hd', ea', eb'⟩ := key h
    rw [num_inj va' vb (ea'.trans eb.symm), num_inj vb' va (eb'.trans ea.symm)] at hd'
    exact dedge_asymm hd hd'

end MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition.Reduction

namespace MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition

/-- Helly covers move forward along graph embeddings whose image holds every
edge. -/
theorem HellyCover.map_emb {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ↪g G')
    (hedge : ∀ a b, G'.Adj a b → a ∈ Set.range f ∧ b ∈ Set.range f)
    {F : Set (Set V)} (hF : HellyCover G F) : HellyCover G' ((fun M => f '' M) '' F) := by
  obtain ⟨hcl, hcov, hH⟩ := hF
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨M, hM, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact f.map_adj_iff.2 (hcl M hM hx hy fun e => hne (e ▸ rfl))
  · intro a b hab
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := hedge a b hab
    obtain ⟨M, hM, hx, hy⟩ := hcov x y (f.map_adj_iff.1 hab)
    exact ⟨f '' M, ⟨M, hM, rfl⟩, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
  · intro S hS hne hpair
    let T : Set (Set V) := {M | M ∈ F ∧ f '' M ∈ S}
    obtain ⟨A, hA⟩ := hne
    obtain ⟨M₀, hM₀, rfl⟩ := hS hA
    obtain ⟨v, hv⟩ := hH T (fun M hM => hM.1) ⟨M₀, hM₀, hA⟩ (fun M hM N hN => by
      obtain ⟨w, ⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩ := hpair _ hM.2 _ hN.2
      rw [f.injective hxy] at hy
      exact ⟨x, hx, hy⟩)
    refine ⟨f v, Set.mem_sInter.2 fun B hB => ?_⟩
    obtain ⟨M, hM, rfl⟩ := hS hB
    exact ⟨v, Set.mem_sInter.1 hv M ⟨hM, hB⟩, rfl⟩

/-- Helly covers move back along graph embeddings when every member lies in the
image. -/
theorem HellyCover.comap_emb {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ↪g G')
    {F : Set (Set W)} (hF : HellyCover G' F) (hrange : ∀ M ∈ F, M ⊆ Set.range f) :
    HellyCover G ((fun M => f ⁻¹' M) '' F) := by
  obtain ⟨hcl, hcov, hH⟩ := hF
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨M, hM, rfl⟩ x hx y hy hne
    exact f.map_adj_iff.1 (hcl M hM hx hy (f.injective.ne hne))
  · intro a b hab
    obtain ⟨M, hM, hx, hy⟩ := hcov (f a) (f b) (f.map_adj_iff.2 hab)
    exact ⟨f ⁻¹' M, ⟨M, hM, rfl⟩, hx, hy⟩
  · intro S hS hne hpair
    let T : Set (Set W) := {M | M ∈ F ∧ f ⁻¹' M ∈ S}
    obtain ⟨A, hA⟩ := hne
    obtain ⟨M₀, hM₀, rfl⟩ := hS hA
    obtain ⟨w, hw⟩ := hH T (fun M hM => hM.1) ⟨M₀, hM₀, hA⟩ (fun M hM N hN => by
      obtain ⟨x, hx, hy⟩ := hpair _ hM.2 _ hN.2
      exact ⟨f x, hx, hy⟩)
    obtain ⟨v, rfl⟩ := hrange M₀ hM₀ (Set.mem_sInter.1 hw M₀ ⟨hM₀, hA⟩)
    refine ⟨v, Set.mem_sInter.2 fun B hB => ?_⟩
    obtain ⟨M, hM, rfl⟩ := hS hB
    exact Set.mem_sInter.1 hw M ⟨hM, hB⟩

end MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition

namespace MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition.Reduction

open Cslib.Complexity.Karp Gadget

variable {n : ℕ} {es : List (ℕ × ℕ)}

/-- The CNF of 3-colorability is satisfiable exactly when the graph is 3-colorable. -/
theorem sat_iff_col (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∃ α : ℕ → Bool, ∀ j < n + 3 * es.length, ∃ i : Fin 3, α (lit n es j i).1 = (lit n es j i).2)
      ↔ ∃ c : ℕ → Fin 3, ColProper c es := by
  have edge (k : ℕ) (hk : k < es.length) (c : Fin 3) (i : Fin 3) :
      lit n es (n + 3 * k + c) i = (3 * (if i = 0 then (es.getD k (0, 0)).1
        else (es.getD k (0, 0)).2) + c, false) := by
    have h₁ : ¬ n + 3 * k + c < n := by omega
    have h₂ : (n + 3 * k + c - n) / 3 = k := by have := c.isLt; omega
    have h₃ : (n + 3 * k + c - n) % 3 = c := by have := c.isLt; omega
    simp only [lit, h₁, ite_false, h₂, h₃]
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨fun v => if α (3 * v) then 0 else if α (3 * v + 1) then 1 else 2, ?_⟩
    rintro ⟨u, w⟩ he
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he
    have hg : es.getD k (0, 0) = (u, w) := by rw [List.getD_eq_getElem _ _ hk, hke]
    obtain ⟨hu, hw⟩ := hb _ he
    -- the color of `v` is a true signal of `v`
    have pick (v : ℕ) (hv : v < n) : ∃ c : Fin 3, α (3 * v + c) = true ∧
        (if α (3 * v) then (0 : Fin 3) else if α (3 * v + 1) then 1 else 2) = c := by
      obtain ⟨i, hi⟩ := hα v (by omega)
      rw [lit_vertex hv] at hi
      by_cases h₀ : α (3 * v) = true
      · exact ⟨0, by simpa using h₀, by simp [h₀]⟩
      by_cases h₁ : α (3 * v + 1) = true
      · exact ⟨1, by simpa using h₁, by simp [h₀, h₁]⟩
      refine ⟨2, ?_, by simp [h₀, h₁]⟩
      fin_cases i <;> simp_all
    obtain ⟨cu, hcu, ecu⟩ := pick u hu
    obtain ⟨cw, hcw, ecw⟩ := pick w hw
    dsimp only
    rw [ecu, ecw]
    intro e
    subst e
    obtain ⟨i, hi⟩ := hα (n + 3 * k + cu) (by have := cu.isLt; omega)
    rw [edge k hk cu i, hg] at hi
    fin_cases i <;> simp_all
  · rintro ⟨c, hc⟩
    refine ⟨fun s => decide ((c (s / 3)).1 = s % 3), fun j hj => ?_⟩
    by_cases hjn : j < n
    · refine ⟨c j, ?_⟩
      rw [lit_vertex hjn]
      have h₁ : (3 * j + (c j).1) / 3 = j := by have := (c j).isLt; omega
      have h₂ : (3 * j + (c j).1) % 3 = (c j).1 := by have := (c j).isLt; omega
      simp [h₁, h₂]
    · have hk : (j - n) / 3 < es.length := by omega
      have ej : j = n + 3 * ((j - n) / 3) + (⟨(j - n) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) := by
        simp only; omega
      set k := (j - n) / 3
      set col : Fin 3 := ⟨(j - n) % 3, Nat.mod_lt _ (by omega)⟩
      have hmem := getD_mem hk
      obtain ⟨⟨u, w⟩, hgd⟩ : ∃ e, es.getD k (0, 0) = e := ⟨_, rfl⟩
      have hcuw := hc _ (hgd ▸ hmem)
      dsimp only at hcuw
      have val (v : ℕ) : (3 * v + col.1) / 3 = v ∧ (3 * v + col.1) % 3 = col.1 := by
        have := col.isLt; omega
      by_cases hu : c u = col
      · refine ⟨1, ?_⟩
        rw [ej, edge k hk col 1, hgd]
        simp only [one_ne_zero, ite_false, (val w).1, (val w).2, decide_eq_false_iff_not]
        intro h
        exact hcuw (hu.trans (Fin.ext h).symm)
      · refine ⟨0, ?_⟩
        rw [ej, edge k hk col 0, hgd]
        simp only [ite_true, (val u).1, (val u).2, decide_eq_false_iff_not]
        exact fun h => hu (Fin.ext h)

theorem adj_valid (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {a b : Lbl}
    (h : (graph (3 * n) (n + 3 * es.length) (lit n es)).Adj a b) : Valid n es a ∧ Valid n es b := by
  rcases a with ⟨s, k⟩ | ⟨j, k⟩ <;> rcases b with ⟨s', k'⟩ | ⟨j', k'⟩
  · obtain ⟨rfl, hs, -⟩ := h; exact ⟨hs, hs⟩
  · obtain ⟨hj, i, rfl, -⟩ := h; exact ⟨lit_lt hb hj i, hj⟩
  · obtain ⟨hj, i, rfl, -⟩ := h; exact ⟨hj, lit_lt hb hj i⟩
  · obtain ⟨rfl, hj, -⟩ := h; exact ⟨hj, hj⟩

theorem fam_valid (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (α : ℕ → Bool) :
    ∀ M ∈ fam (3 * n) (n + 3 * es.length) (lit n es) α, M ⊆ {a | Valid n es a} := by
  intro M hM x hx
  rcases (mem_fam _ _ _ α).1 hM with ⟨s, hs, t, ht, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, i, t, ht, rfl⟩
  · rcases x with ⟨s', k⟩ | ⟨j', k⟩
    · obtain ⟨rfl, -⟩ := hx; exact hs
    · obtain ⟨-, h⟩ := hx; simp [sigTpl_cls _ t ht] at h
  · rcases x with ⟨s', k⟩ | ⟨j', k⟩
    · obtain ⟨-, h⟩ := hx; simp [k6] at h
    · obtain ⟨rfl, -⟩ := hx; exact hj
  · rcases x with ⟨s', k⟩ | ⟨j', k⟩
    · obtain ⟨rfl, -⟩ := hx; exact lit_lt hb hj i
    · obtain ⟨rfl, -⟩ := hx; exact hj

/-- **Correctness of the instance.** For a graph on `n ≥ 1` vertices whose edges are in range
and loop-free, the instance is a clique graph exactly when the graph is 3-colorable. -/
theorem inst_correct (hn : 0 < n) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    cliqueGraphRecognitionDec (MetaMathlibExt.BitstringEncoding.bitEncode (inst n es)) =
      col3Dec (encodeE n es) := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hlit : ∀ j < n + 3 * es.length, ∀ i, (lit n es j i).1 < 3 * n :=
    fun j hj i => lit_lt hb' hj i
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb,
    ← sat_iff_col hb']
  simp only [cliqueGraphRecognitionDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq]
  let emb := SimpleGraph.Embedding.induce
    (G := graph (3 * n) (n + 3 * es.length) (lit n es)) {a | Valid n es a}
  have hemb : Set.range emb = {a | Valid n es a} := Subtype.range_coe
  constructor
  · rintro ⟨-, m', H, ⟨ψ⟩⟩
    refine ⟨hb', ?_⟩
    have h₁ := (hellyCover_cliqueGraph H).map_emb ψ.symm.toEmbedding
      fun a b _ => ⟨⟨ψ a, ψ.symm_apply_apply a⟩, ⟨ψ b, ψ.symm_apply_apply b⟩⟩
    have h₂ := h₁.map_emb (graphIso hb').toEmbedding fun a b _ =>
      ⟨⟨(graphIso hb').symm a, (graphIso hb').apply_symm_apply a⟩,
        ⟨(graphIso hb').symm b, (graphIso hb').apply_symm_apply b⟩⟩
    have h₃ := h₂.map_emb emb fun a b h => by
      rw [hemb]; exact adj_valid hb' h
    exact sat_of_hellyCover hlit h₃
  · rintro ⟨-, α, hα⟩
    refine ⟨inst_wellFormed hb', ?_⟩
    have h₁ := (hellyCover_fam hlit hα).comap_emb emb fun M hM => by
      rw [hemb]; exact fam_valid hb' α M hM
    have h₂ := h₁.map_emb (graphIso hb').symm.toEmbedding fun a b _ =>
      ⟨⟨graphIso hb' a, (graphIso hb').symm_apply_apply a⟩,
        ⟨graphIso hb' b, (graphIso hb').symm_apply_apply b⟩⟩
    exact exists_iso_of_hellyCover (show 0 < 33 * n + 54 * es.length by omega) _ _ h₂

/-! ### The edges in closed form -/

/-- The edge offsets of a vertex block, from its first vertex. -/
def vOff : List (ℕ × ℕ) :=
  (List.finRange 3).flatMap (fun c : Fin 3 =>
      sigEdges.map fun e => (5 * c.1 + e.1.1, 5 * c.1 + e.2.1)) ++
    (clEdges.map (fun e => (15 + e.1.1, 15 + e.2.1)) ++
      (List.finRange 3).flatMap fun i : Fin 3 =>
        (glEdges i true).map fun e => (5 * i.1 + e.1.1, 15 + e.2.1))

/-- The edge offsets of an edge block: a tag (`0` for the block, `1` and `2` for the blocks of
the two ends) and two offsets. -/
def eOff : List (ℕ × ℕ × ℕ) :=
  (List.finRange 3).flatMap fun c : Fin 3 =>
    clEdges.map (fun e => (0, 18 * c.1 + e.1.1, 18 * c.1 + e.2.1)) ++
      (List.finRange 3).flatMap fun i : Fin 3 =>
        (glEdges i false).map fun e => (if i = 0 then 1 else 2, 5 * c.1 + e.1.1, 18 * c.1 + e.2.1)

/-- An edge of an edge block from its offsets: `B` is the first vertex of the block, `U` and `W`
those of the blocks of the two ends. -/
def eShift (U W B : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  ((if t.1 = 0 then B else if t.1 = 1 then U else W) + t.2.1, B + t.2.2)

theorem num_sig3 (v : ℕ) (c : Fin 3) (k : Fin 5) :
    num n (.sig (3 * v + c.1) k) = 33 * v + (5 * c.1 + k.1) := by
  have := c.isLt
  have h₁ : (3 * v + c.1) / 3 = v := by omega
  have h₂ : (3 * v + c.1) % 3 = c.1 := by omega
  simp only [num, h₁, h₂]; omega

theorem num_clv {v : ℕ} (hv : v < n) (k : Fin 18) : num n (.cl v k) = 33 * v + (15 + k.1) := by
  simp only [num, hv, ite_true]; omega

theorem num_cle (k : ℕ) (c : Fin 3) (r : Fin 18) :
    num n (.cl (n + 3 * k + c.1) r) = 33 * n + 54 * k + (18 * c.1 + r.1) := by
  have := c.isLt
  have h₀ : ¬ n + 3 * k + c.1 < n := by omega
  have h₁ : (n + 3 * k + c.1 - n) / 3 = k := by omega
  have h₂ : (n + 3 * k + c.1 - n) % 3 = c.1 := by omega
  simp only [num, h₀, ite_false, h₁, h₂]; omega

theorem lit_edge {k : ℕ} (c i : Fin 3) :
    lit n es (n + 3 * k + c.1) i = (3 * (if i = 0 then (es.getD k (0, 0)).1
      else (es.getD k (0, 0)).2) + c.1, false) := by
  have := c.isLt
  have h₁ : ¬ n + 3 * k + c.1 < n := by omega
  have h₂ : (n + 3 * k + c.1 - n) / 3 = k := by omega
  have h₃ : (n + 3 * k + c.1 - n) % 3 = c.1 := by omega
  simp only [lit, h₁, ite_false, h₂, h₃]

theorem vLbl_map {v : ℕ} (hv : v < n) :
    (vLbl n es v).map (fun p => (num n p.1, num n p.2)) =
      vOff.map (fun e => (33 * v + e.1, 33 * v + e.2)) := by
  simp only [vLbl, clauseLbl, sigLbl, vOff, lit_vertex hv, List.map_append, List.map_flatMap,
    List.map_map]
  congr 1
  · refine List.flatMap_congr fun c _ => List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, num_sig3]
  · congr 1
    · refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp_apply, num_clv hv]
    · refine List.flatMap_congr fun i _ => List.map_congr_left fun e _ => ?_
      simp only [Function.comp_apply, num_sig3, num_clv hv]

theorem eLbl_map {k : ℕ} :
    (eLbl n es k).map (fun p => (num n p.1, num n p.2)) =
      eOff.map (eShift (33 * (es.getD k (0, 0)).1) (33 * (es.getD k (0, 0)).2)
        (33 * n + 54 * k)) := by
  simp only [eLbl, clauseLbl, eOff, List.map_append, List.map_flatMap, List.map_map]
  refine List.flatMap_congr fun c _ => ?_
  congr 1
  · refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, eShift, num_cle, ite_true]
  · refine List.flatMap_congr fun i _ => ?_
    simp only [lit_edge c i]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, eShift, num_cle, num_sig3]
    by_cases hi : i = 0
    · subst hi; simp only [ite_true, one_ne_zero, ite_false]
    · simp only [hi, ite_false, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]

theorem edges_eq :
    (inst n es).2 =
      (List.range n).flatMap (fun v => vOff.map fun e => (33 * v + e.1, 33 * v + e.2)) ++
      (List.range es.length).flatMap (fun k => eOff.map (eShift (33 * (es.getD k (0, 0)).1)
        (33 * (es.getD k (0, 0)).2) (33 * n + 54 * k))) := by
  simp only [inst, rowsLbl, List.map_append, List.map_flatMap]
  congr 1
  · exact List.flatMap_congr fun v hv => vLbl_map (List.mem_range.1 hv)
  · exact List.flatMap_congr fun k _ => eLbl_map

/-! ### Polynomial time -/

section PolyTime

open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

/-- Inputs of the polynomial-time map: a bit string bounding the vertex count, then a graph with
a color bound (a GRAPH COLORING instance). -/
abbrev In := List Bool × (ℕ × List (ℕ × ℕ) × ℕ)

/-- The vertex count of an input, capped by the length of its bit string. -/
def cap (a : In) : ℕ := if a.1.length < a.2.1 then a.1.length else a.2.1

/-- The instance computed from an input. -/
def build (a : In) : CliqueGraphRecognitionInstance :=
  (33 * cap a + 54 * a.2.2.1.length,
    (List.range (cap a)).flatMap (fun v => vOff.map fun e => (33 * v + e.1, 33 * v + e.2)) ++
      (List.range a.2.2.1.length).flatMap fun k =>
        eOff.map (eShift (33 * (a.2.2.1.getD k (0, 0)).1) (33 * (a.2.2.1.getD k (0, 0)).2)
          (33 * cap a + 54 * k)))

theorem build_eq {x : List Bool} {K : ℕ} (h : n ≤ x.length) :
    build (x, (n, es, K)) = inst n es := by
  have hc : cap (x, (n, es, K)) = n := by
    simp only [cap]; split_ifs <;> omega
  rw [build, hc]
  exact Prod.ext rfl edges_eq.symm

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawAdd {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x + g x) :=
  (hf.pair hg).comp BinaryNatArith.natAdd_raw

private theorem rawMul {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x * g x) :=
  (hf.pair hg).comp BinaryNatArith.natMul_raw

private theorem rawGet (d : β) : PolyRaw (fun p : List β × ℕ => p.1[p.2]?.getD d) := by
  have head : PolyRaw (fun l : List β => l.headD d) := by
    refine ⟨fun x => if x.isEmpty then bitEncode d else FrameLoop.firstFrame x,
      FrameLoop.polyIte FrameLoop.polyIsEmpty
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _)
        FrameLoop.polyFirstFrame, ?_⟩
    rintro (_ | ⟨b, l⟩)
    · rfl
    · have hd : (delimit (bitEncode b) ++ bitEncode l).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff]
        intro he
        have := congrArg List.length he
        simp at this
      simpa only [PolyRaw.encode_cons, hd, Bool.false_eq_true, ite_false, List.headD_cons]
        using FrameLoop.firstFrame_delimit (bitEncode b) (bitEncode l)
  refine (PolyRaw.dropTakeOne.comp head).congr fun ⟨l, i⟩ => ?_
  by_cases h : i < l.length
  · rw [List.getElem?_eq_getElem h]
    conv_lhs => rw [List.drop_eq_getElem_cons h]
    rfl
  · have hi : l.length ≤ i := by omega
    simp [List.drop_eq_nil_of_le hi, List.getElem?_eq_none hi]

open PolyRaw (fst snd const pair) in
theorem raw_build : PolyRaw build := by
  have lenP : PolyRaw (fun a : In => a.1.length) := fst.comp PolyRaw.length
  have nP : PolyRaw (fun a : In => a.2.1) := snd.comp fst
  have esP : PolyRaw (fun a : In => a.2.2.1) := snd.comp (snd.comp fst)
  have capP : PolyRaw cap :=
    (PolyRaw.ite ((pair lenP nP).comp PolyRaw.natLt) lenP nP).congr fun a => by simp [cap]
  have hbound (a : In) : cap a ≤ (bitEncode a).length := by
    have h₁ : cap a ≤ a.1.length := by simp only [cap]; split_ifs <;> omega
    have h₂ := PolyRaw.length_le_encode_list a.1
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  have rngV : PolyRaw (fun a : In => List.range (cap a)) :=
    PolyRaw.range capP Polynomial.X fun a => by simpa using hbound a
  have vP : PolyRaw (fun p : In × ℕ => vOff.map fun e => (33 * p.2 + e.1, 33 * p.2 + e.2)) := by
    have b : PolyRaw (fun q : (In × ℕ) × (ℕ × ℕ) => 33 * q.1.2) := rawMul (const 33) (fst.comp snd)
    have inner : PolyRaw (fun q : (In × ℕ) × (ℕ × ℕ) => (33 * q.1.2 + q.2.1, 33 * q.1.2 + q.2.2)) :=
      pair (rawAdd b (snd.comp fst)) (rawAdd b (snd.comp snd))
    exact PolyRaw.listMap (const vOff) inner
  have getP : PolyRaw (fun p : In × ℕ => p.1.2.2.1.getD p.2 (0, 0)) :=
    ((pair (fst.comp esP) snd).comp (rawGet (0, 0))).congr fun p =>
      List.getD_eq_getElem?_getD.symm
  have eP : PolyRaw (fun p : In × ℕ => eOff.map (eShift (33 * (p.1.2.2.1.getD p.2 (0, 0)).1)
      (33 * (p.1.2.2.1.getD p.2 (0, 0)).2) (33 * cap p.1 + 54 * p.2))) := by
    have U : PolyRaw (fun q : (In × ℕ) × (ℕ × ℕ × ℕ) => 33 * (q.1.1.2.2.1.getD q.1.2 (0, 0)).1) :=
      rawMul (const 33) (fst.comp (getP.comp fst))
    have W : PolyRaw (fun q : (In × ℕ) × (ℕ × ℕ × ℕ) => 33 * (q.1.1.2.2.1.getD q.1.2 (0, 0)).2) :=
      rawMul (const 33) (fst.comp (getP.comp snd))
    have B : PolyRaw (fun q : (In × ℕ) × (ℕ × ℕ × ℕ) => 33 * cap q.1.1 + 54 * q.1.2) :=
      rawAdd (rawMul (const 33) (fst.comp (fst.comp capP))) (rawMul (const 54) (fst.comp snd))
    have tag : PolyRaw (fun q : (In × ℕ) × (ℕ × ℕ × ℕ) => q.2.1) := snd.comp fst
    have sel : PolyRaw (fun q : (In × ℕ) × (ℕ × ℕ × ℕ) =>
        if q.2.1 = 0 then 33 * cap q.1.1 + 54 * q.1.2
        else if q.2.1 = 1 then 33 * (q.1.1.2.2.1.getD q.1.2 (0, 0)).1
        else 33 * (q.1.1.2.2.1.getD q.1.2 (0, 0)).2) :=
      (PolyRaw.ite ((pair tag (const 0)).comp PolyRaw.natEq) B
        (PolyRaw.ite ((pair tag (const 1)).comp PolyRaw.natEq) U W)).congr fun q => by simp
    have inner : PolyRaw (fun q : (In × ℕ) × (ℕ × ℕ × ℕ) =>
        eShift (33 * (q.1.1.2.2.1.getD q.1.2 (0, 0)).1) (33 * (q.1.1.2.2.1.getD q.1.2 (0, 0)).2)
          (33 * cap q.1.1 + 54 * q.1.2) q.2) :=
      (pair (rawAdd sel (snd.comp (snd.comp fst))) (rawAdd B (snd.comp (snd.comp snd)))).congr
        fun q => rfl
    exact PolyRaw.listMap (const eOff) inner
  exact (pair (rawAdd (rawMul (const 33) capP) (rawMul (const 54) (esP.comp PolyRaw.length)))
    (PolyRaw.append (PolyRaw.listFlatMap rngV vP)
      (PolyRaw.listFlatMap (esP.comp PolyRaw.rangeLength) eP))).congr fun a => rfl

/-- A bit-string map computing `build`. -/
noncomputable def buildBits : List Bool → List Bool := Classical.choose raw_build

theorem buildBits_spec :
    IsPolyTime buildBits ∧ ∀ a, buildBits (bitEncode a) = bitEncode (build a) :=
  Classical.choose_spec raw_build

/-- The map on graph encodings: the encoding bounds the vertex count of the gadget graph that the
GRAPH COLORING transducer produces, and `build` runs on both. -/
noncomputable def translate (x : List Bool) : List Bool :=
  buildBits (delimit (bitEncode x) ++ GraphColoring.Transducer.convF x)

theorem polyTranslate : IsPolyTime translate :=
  (StreamScan.polyAppend (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode.comp
    StreamScan.polyDelimit) GraphColoring.Transducer.isPolyTime_convF).comp buildBits_spec.1

theorem length_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    (encodeE n es).length = n + 1 + (es.map fun e => e.1 + e.2 + 2).sum := by
  have key : (es.flatMap fun e : ℕ × ℕ => List.replicate e.1 true ++
      false :: (List.replicate e.2 true ++ [false])).length =
      (es.map fun e => e.1 + e.2 + 2).sum := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega
  rw [encodeE, List.length_append, List.length_replicate, List.length_cons, key]
  omega

theorem translate_encodeE (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    translate (encodeE n es) =
      bitEncode (inst (n + 3 * es.length) (GraphColoring.Hardness.gad n es)) := by
  have hlen : n + 3 * es.length ≤ (encodeE n es).length := by
    rw [length_encodeE]
    have : 3 * es.length ≤ (es.map fun e => e.1 + e.2 + 2).sum := by
      induction es with
      | nil => simp
      | cons e es ih =>
        have he := (hb e List.mem_cons_self).2.2
        have := ih fun e' he' => hb e' (List.mem_cons_of_mem _ he')
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    omega
  rw [translate, GraphColoring.Hardness.convF_encodeE, ← PolyRaw.encode_pair, buildBits_spec.2]
  exact congrArg bitEncode (build_eq hlen)

end PolyTime

/-- Every output of the SAT to 3-COLOR reduction is the encoding of a loop-free graph on at least
three vertices whose edges are in range. -/
theorem reduceCol_range_three (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ 3 ≤ n ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  split
  · rename_i φ _
    exact ⟨_, _, rfl, (colGood_colSt φ).three_le,
      fun e he => (colGood_colSt φ).em_lt e (List.mem_reverse.mp he)⟩
  · exact ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], rfl, by decide, by decide⟩

end MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition.Reduction

namespace MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition

open Cslib.Complexity.Karp Reduction

/-- **SAT reduces to CLIQUE GRAPH (clique graph recognition).** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Alcón, Faria, de Figueiredo and Gutierrez (2009). -/
public theorem satDec_polyManyOneRed_cliqueGraphRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cliqueGraphRecognitionDec := by
  refine ⟨translate ∘ reduceCol, isPolyTime_reduceCol.comp polyTranslate, fun x => ?_⟩
  obtain ⟨n, es, hx, hn, hb⟩ := reduceCol_range_three x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  obtain ⟨-, hg⟩ := GraphColoring.Hardness.wellFormed_target hb'
  have hg' : ∀ e ∈ GraphColoring.Hardness.gad n es, e.1 < n + 3 * es.length ∧
      e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hg e he).1, (hg e he).2.1, (hg e he).2.2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, translate_encodeE hb,
    inst_correct (by omega) hg', Bool.eq_iff_iff, col3Dec_encodeE_eq_true,
    col3Dec_encodeE_eq_true]
  have hc := GraphColoring.Hardness.colorable_target_iff hb
  exact ⟨fun h => ⟨fun e he => ⟨(hg' e he).1, (hg' e he).2.1⟩, hc.2 h.2⟩,
    fun h => ⟨hb', hc.1 h.2⟩⟩

end MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition
