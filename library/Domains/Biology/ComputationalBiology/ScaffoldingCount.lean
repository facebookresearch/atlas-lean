/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.Enumerative.LahNumber
import MathlibExt.Combinatorics.Enumerative.LahNumberRecurrence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Counting scaffoldings and the prior adjacency probability

Following Y. Anselmetti, V. Berry, C. Chauve, A. Chateau, E. Tannier and S. Bérard, "Ancestral
gene synteny reconstruction improves extant species scaffolding", BMC Genomics 16 (Suppl 10)
(2015) S11, Methods, this file counts the ways `f(n, p)` of joining `n` linear contigs into `p`
linear chromosomes and derives the a priori probability of an adjacency between contig ends,
with its gene-level correction `ρ` and the resulting bound on the base of the logarithm that turns
it into leaf costs.

## Model

Contig `i : Fin n` has the two extremities `(i, false)` and `(i, true)`. An adjacency is an
unordered pair `s(x, y)` of extremities, and a scaffolding into `p` chromosomes
(`IsScaffolding n p S`) is a finite set `S` of `n - p` adjacencies, each joining extremities of two
different contigs and no two sharing an extremity, whose genome graph `genomeGraph S` (the simple
graph on the extremities whose edges are the contigs and the adjacencies) is acyclic with exactly
`p` connected components. Every extremity lies on its contig and on at most one adjacency, so the
components, the chromosomes, are paths or cycles, and acyclicity makes them all linear.
`scaffoldingCount n p` is `f(n, p)`.

For genes, contig `i` holds the genes `(i, 0), …, (i, m i - 1)` in order, its left extremity
belonging to the first gene and its right extremity to the last (`endGene`), so the single gene
of a contig with `m i = 1` can be joined at either extremity.

## Proof

* Removing an adjacency from a scaffolding into `q` chromosomes gives one into `q + 1` in which
  its two extremities are telomeres of different chromosomes, and joining two such telomeres is
  the inverse operation (`Admissible.erase`, `Admissible.insert`). Each chromosome has exactly two
  telomeres (`Admissible.card_reachable`), so double counting gives
  `(n - q) f(n, q) = 2 q (q + 1) f(n, q + 1)` (`sub_mul_card_scaffoldings`), and with
  `f(n, n) = 1` this is the recurrence of `2 ^ (n - q) L(n, q)` for the unsigned Lah numbers
  (`MetaMathlibExt.sub_mul_unsignedLahNumber`): `f(n, p) = 2 ^ (n - p) L(n, p)`
  (`scaffoldingCount_eq`).
* Relabelling and reversing contigs carries any adjacency between two contigs to any other, so all
  of them lie in equally many scaffoldings, and double counting the `2 (n - p) f(n, p)` ordered
  incidences gives `f(n - 1, p)` scaffoldings for each (`card_filter_mem_scaffoldings`).
* No scaffolding joins two contigs twice, since a second adjacency would close a cycle
  (`Admissible.eq_of_mem_of_fst_eq`), which gives the factor `ρ` for genes.

## Main statement

* `counting_scaffoldings_and_prior_adjacency_probability`.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.ScaffoldingCount

open SimpleGraph Finset
open scoped Nat

variable {n : ℕ}

-- The contig graph on the extremities `Fin n × Bool` of `n` linear contigs: `(i, false)` and
-- `(i, true)` are the two ends of contig `i`, and each contig joins its two ends.
def contigGraph (n : ℕ) : SimpleGraph (Fin n × Bool) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

-- The genome graph of a set `S` of adjacencies: the contig edges together with the adjacencies.
def genomeGraph (S : Finset (Sym2 (Fin n × Bool))) : SimpleGraph (Fin n × Bool) :=
  contigGraph n ⊔ fromEdgeSet (S : Set (Sym2 (Fin n × Bool)))

/-- **Scaffolding of contigs into linear chromosomes.** For `n` linear contigs, contig `i : Fin n`
having the extremities `(i, false)` and `(i, true)`, a finite set `S` of adjacencies, unordered
pairs `s(x, y)` of extremities, is a scaffolding into `p` linear chromosomes if every adjacency of
`S` joins extremities of two different contigs, no extremity lies in two adjacencies of `S`, `S`
has `n - p` elements (truncated subtraction), and the genome graph, the simple graph on the
extremities whose edges are the `n` contigs, each joining its two extremities, and the adjacencies
of `S`, is acyclic and has exactly `p` connected components. The components are the chromosomes,
and acyclicity says that none of them is circular.

Source: Y. Anselmetti, V. Berry, C. Chauve, A. Chateau, E. Tannier and S. Bérard, "Ancestral gene
synteny reconstruction improves extant species scaffolding", BMC Genomics 16 (Suppl 10) (2015)
S11, Methods. -/
def IsScaffolding (n p : ℕ) (S : Finset (Sym2 (Fin n × Bool))) : Prop :=
  (∀ x y, s(x, y) ∈ S → x.1 ≠ y.1) ∧
  (∀ x y z, s(x, y) ∈ S → s(x, z) ∈ S → y = z) ∧
  S.card = n - p ∧
  (genomeGraph S).IsAcyclic ∧
  Nat.card (genomeGraph S).ConnectedComponent = p

/-- **Number of scaffoldings of contigs into linear chromosomes.** `scaffoldingCount n p` is the
number `f(n, p)` of scaffoldings of `n` linear contigs into `p` linear chromosomes, the finite
sets `S` of adjacencies with `IsScaffolding n p S`.

Source: Y. Anselmetti, V. Berry, C. Chauve, A. Chateau, E. Tannier and S. Bérard, "Ancestral gene
synteny reconstruction improves extant species scaffolding", BMC Genomics 16 (Suppl 10) (2015)
S11, Methods. -/
noncomputable def scaffoldingCount (n p : ℕ) : ℕ :=
  Nat.card {S : Finset (Sym2 (Fin n × Bool)) // IsScaffolding n p S}

/-! ### Admissible sets of adjacencies -/

-- The other end of the contig of an extremity.
def partner (x : Fin n × Bool) : Fin n × Bool := (x.1, !x.2)

theorem contigGraph_adj {x y : Fin n × Bool} : (contigGraph n).Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 :=
  Iff.rfl

theorem contigGraph_adj_partner (x : Fin n × Bool) : (contigGraph n).Adj x (partner x) := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [partner, contigGraph_adj]

theorem contigGraph_adj_iff {x y : Fin n × Bool} : (contigGraph n).Adj x y ↔ y = partner x := by
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨i, a⟩ := x
    obtain ⟨j, b⟩ := y
    simp only at h₁ h₂
    subst h₁
    cases a <;> cases b <;> simp_all [partner]
  · rintro rfl
    exact contigGraph_adj_partner x

theorem genomeGraph_adj {S : Finset (Sym2 (Fin n × Bool))} {x y : Fin n × Bool} :
    (genomeGraph S).Adj x y ↔ (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (s(x, y) ∈ S ∧ x ≠ y) := by
  simp [genomeGraph, contigGraph_adj, fromEdgeSet_adj]

instance (S : Finset (Sym2 (Fin n × Bool))) : DecidableRel (genomeGraph S).Adj := fun _ _ =>
  decidable_of_iff _ genomeGraph_adj.symm

-- An admissible set of adjacencies: each joins extremities of two different contigs, no
-- extremity lies in two of them, and the genome graph is acyclic.
structure Admissible (S : Finset (Sym2 (Fin n × Bool))) : Prop where
  ne_fst : ∀ x y, s(x, y) ∈ S → x.1 ≠ y.1
  unique : ∀ x y z, s(x, y) ∈ S → s(x, z) ∈ S → y = z
  acyclic : (genomeGraph S).IsAcyclic

theorem edgeSet_contigGraph (n : ℕ) :
    (contigGraph n).edgeSet = Set.range fun i : Fin n => s((i, false), (i, true)) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeSet, contigGraph_adj, Set.mem_range, Sym2.eq_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨x.1, ?_⟩
      obtain ⟨i, a⟩ := x
      obtain ⟨j, b⟩ := y
      simp only at h₁ h₂
      subst h₁
      cases a <;> cases b <;> simp_all
    · rintro ⟨i, h | h⟩ <;> obtain ⟨rfl, rfl⟩ := h <;> simp

theorem ncard_edgeSet_contigGraph (n : ℕ) : (contigGraph n).edgeSet.ncard = n := by
  rw [edgeSet_contigGraph, Set.ncard_range_of_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  intro i j h
  simpa [Sym2.eq_iff] using h

theorem ncard_edgeSet_genomeGraph {S : Finset (Sym2 (Fin n × Bool))}
    (hne : ∀ x y, s(x, y) ∈ S → x.1 ≠ y.1) :
    (genomeGraph S).edgeSet.ncard = n + S.card := by
  have hdiag : (fromEdgeSet (S : Set (Sym2 (Fin n × Bool)))).edgeSet = S := by
    rw [edgeSet_fromEdgeSet]
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet, Sym2.mk_isDiag_iff,
        and_iff_left_iff_imp]
      rintro h rfl
      exact hne x x h rfl
  rw [genomeGraph, edgeSet_sup, hdiag, Set.ncard_union_eq, ncard_edgeSet_contigGraph,
    Set.ncard_coe_finset]
  rw [Set.disjoint_left]
  intro e he he'
  induction e using Sym2.ind with
  | _ x y =>
    exact hne x y he' ((contigGraph_adj.mp he).1)

theorem Admissible.card_add_card_connectedComponent {S : Finset (Sym2 (Fin n × Bool))}
    (hS : Admissible S) : S.card + Nat.card (genomeGraph S).ConnectedComponent = n := by
  have h := hS.acyclic.ncard_edgeSet_add_card_connectedComponent
  have hV : Nat.card (Fin n × Bool) = 2 * n := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      Fintype.card_bool]
    omega
  rw [ncard_edgeSet_genomeGraph hS.ne_fst, hV] at h
  omega

theorem isScaffolding_iff {p : ℕ} {S : Finset (Sym2 (Fin n × Bool))} :
    IsScaffolding n p S ↔ Admissible S ∧ S.card + p = n := by
  constructor
  · rintro ⟨hne, hu, -, hac, hc⟩
    have hS : Admissible S := ⟨hne, hu, hac⟩
    have := hS.card_add_card_connectedComponent
    exact ⟨hS, by omega⟩
  · rintro ⟨hS, h⟩
    have := hS.card_add_card_connectedComponent
    exact ⟨hS.ne_fst, hS.unique, by omega, hS.acyclic, by omega⟩

/-! ### Telomeres -/

-- An extremity in no adjacency of `S`: an end of a chromosome.
def IsTelomere (S : Finset (Sym2 (Fin n × Bool))) (x : Fin n × Bool) : Prop := ∀ y, s(x, y) ∉ S

instance (S : Finset (Sym2 (Fin n × Bool))) : DecidablePred (IsTelomere S) := fun _ =>
  Fintype.decidableForallFintype

theorem card_filter_mk_mem {S : Finset (Sym2 (Fin n × Bool))}
    (hne : ∀ x y, s(x, y) ∈ S → x.1 ≠ y.1) :
    #{t : (Fin n × Bool) × (Fin n × Bool) | s(t.1, t.2) ∈ S} = 2 * S.card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun t => s(t.1, t.2)) (t := S)
    (fun t ht => by simpa using ht)]
  rw [Finset.sum_congr rfl (g := fun _ => 2), sum_const, smul_eq_mul, mul_comm]
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => hne a b he (h ▸ rfl)
    have hfib : {t ∈ univ.filter (fun t : (Fin n × Bool) × (Fin n × Bool) => s(t.1, t.2) ∈ S) |
        s(t.1, t.2) = s(a, b)} = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨-, h⟩
        exact Sym2.eq_iff.mp h
      · intro h
        have h' := Sym2.eq_iff.mpr h
        exact ⟨h' ▸ he, h'⟩
    rw [hfib, card_pair]
    simp [hab]

theorem card_not_isTelomere {S : Finset (Sym2 (Fin n × Bool))}
    (hne : ∀ x y, s(x, y) ∈ S → x.1 ≠ y.1) (hu : ∀ x y z, s(x, y) ∈ S → s(x, z) ∈ S → y = z) :
    #{x | ¬ IsTelomere S x} = 2 * S.card := by
  classical
  rw [← card_filter_mk_mem hne]
  have himage : (univ.filter fun t : (Fin n × Bool) × (Fin n × Bool) => s(t.1, t.2) ∈ S).image
      Prod.fst = univ.filter (fun x => ¬ IsTelomere S x) := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, IsTelomere, not_forall, not_not]
    constructor
    · rintro ⟨⟨a, b⟩, h, rfl⟩
      exact ⟨b, h⟩
    · rintro ⟨b, h⟩
      exact ⟨(x, b), h, rfl⟩
  rw [← himage, card_image_of_injOn]
  rintro ⟨x, y⟩ h ⟨x', y'⟩ h' (hx : x = x')
  rw [Finset.mem_coe, mem_filter] at h h'
  subst hx
  rw [hu x y y' h.2 h'.2]

theorem card_isTelomere {S : Finset (Sym2 (Fin n × Bool))}
    (hne : ∀ x y, s(x, y) ∈ S → x.1 ≠ y.1) (hu : ∀ x y z, s(x, y) ∈ S → s(x, z) ∈ S → y = z) :
    #{x | IsTelomere S x} = 2 * n - 2 * S.card := by
  have h : #{x | IsTelomere S x} + #{x | ¬ IsTelomere S x} = 2 * n := by
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, mul_comm]
  rw [card_not_isTelomere hne hu] at h
  omega

/-! ### Each chromosome has two telomeres -/

theorem Admissible.two_le_card_reachable {S : Finset (Sym2 (Fin n × Bool))} (hS : Admissible S)
    (x : Fin n × Bool) :
    2 ≤ #{y | IsTelomere S y ∧ (genomeGraph S).Reachable x y} := by
  classical
  set K := (genomeGraph S).connectedComponentMk x with hKdef
  have htree := hS.acyclic.isTree_connectedComponent K
  have hmem : ∀ v, v ∈ K ↔ (genomeGraph S).Reachable x v := fun v => by
    change v ∈ K.supp ↔ _
    rw [ConnectedComponent.mem_supp_iff, hKdef, ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hpartner : ∀ v, v ∈ K → partner v ∈ K := fun v hv =>
    K.mem_supp_of_adj_mem_supp hv
      (by rw [genomeGraph_adj]; exact Or.inl (contigGraph_adj_partner v))
  have hx : x ∈ K := (hmem x).2 (Reachable.refl x)
  have : Nontrivial K := ⟨⟨⟨x, hx⟩, ⟨partner x, hpartner x hx⟩, by
    intro h
    have h' := congrArg (fun w : K => (w : Fin n × Bool).2) h
    simp only [partner] at h'
    cases hb : x.2 <;> simp [hb] at h'⟩⟩
  obtain ⟨u, w, huw, hu1, hw1⟩ := htree.exists_ne_and_degree_eq_one
  have key : ∀ u : K, K.toSimpleGraph.degree u = 1 → IsTelomere S u.1 := by
    rintro ⟨u, hu⟩ hdeg y hy
    have hadj : (genomeGraph S).Adj u y := by
      rw [genomeGraph_adj]
      exact Or.inr ⟨hy, fun h => hS.ne_fst u y hy (h ▸ rfl)⟩
    have hyK : y ∈ K := K.mem_supp_of_adj_mem_supp hu hadj
    have hpK : partner u ∈ K := hpartner u hu
    have h2 : 1 < (K.toSimpleGraph.neighborFinset ⟨u, hu⟩).card := by
      refine Finset.one_lt_card.mpr ⟨⟨partner u, hpK⟩, ?_, ⟨y, hyK⟩, ?_, ?_⟩
      · rw [mem_neighborFinset, ConnectedComponent.toSimpleGraph_adj, genomeGraph_adj]
        exact Or.inl (contigGraph_adj_partner u)
      · rw [mem_neighborFinset, ConnectedComponent.toSimpleGraph_adj]
        exact hadj
      · intro h
        have h' := congrArg (fun w : K => (w : Fin n × Bool).1) h
        exact hS.ne_fst u y hy (by simpa [partner] using h')
    rw [card_neighborFinset_eq_degree] at h2
    omega
  refine Finset.one_lt_card.mpr ⟨u.1, ?_, w.1, ?_, fun h => huw (Subtype.ext h)⟩
  · rw [mem_filter]
    exact ⟨mem_univ _, key u hu1, (hmem u.1).1 u.2⟩
  · rw [mem_filter]
    exact ⟨mem_univ _, key w hw1, (hmem w.1).1 w.2⟩

theorem Admissible.card_reachable {S : Finset (Sym2 (Fin n × Bool))} (hS : Admissible S)
    (x : Fin n × Bool) :
    #{y | IsTelomere S y ∧ (genomeGraph S).Reachable x y} = 2 := by
  classical
  -- the telomeres of the component `K`
  let t : (genomeGraph S).ConnectedComponent → ℕ := fun K =>
    #{y ∈ univ.filter (IsTelomere S) | (genomeGraph S).connectedComponentMk y = K}
  have ht : ∀ v, t ((genomeGraph S).connectedComponentMk v) =
      #{y | IsTelomere S y ∧ (genomeGraph S).Reachable v y} := fun v => by
    simp only [t, filter_filter]
    refine card_bij (fun y _ => y) ?_ (fun _ _ _ _ h => h) ?_
    · intro y hy
      rw [mem_filter] at hy ⊢
      exact ⟨mem_univ _, hy.2.1, (ConnectedComponent.eq.mp hy.2.2).symm⟩
    · intro y hy
      rw [mem_filter] at hy
      exact ⟨y, by rw [mem_filter]; exact ⟨mem_univ _, hy.2.1,
        ConnectedComponent.eq.mpr hy.2.2.symm⟩, rfl⟩
  have hsum : #{y | IsTelomere S y} = ∑ K : (genomeGraph S).ConnectedComponent, t K :=
    card_eq_sum_card_fiberwise (fun y _ => mem_univ _)
  have hT := card_isTelomere hS.ne_fst hS.unique
  have hC := hS.card_add_card_connectedComponent
  rw [Nat.card_eq_fintype_card] at hC
  have hle : ∀ K ∈ (univ : Finset (genomeGraph S).ConnectedComponent), 2 ≤ t K := by
    intro K _
    induction K using ConnectedComponent.ind with
    | _ v => rw [ht]; exact hS.two_le_card_reachable v
  have heq : ∑ _K : (genomeGraph S).ConnectedComponent, (2 : ℕ) =
      ∑ K : (genomeGraph S).ConnectedComponent, t K := by
    rw [sum_const, card_univ, smul_eq_mul, ← hsum, hT]
    omega
  rw [← ht]
  exact ((sum_eq_sum_iff_of_le hle).mp heq _ (mem_univ _)).symm

theorem Admissible.card_joinable {S : Finset (Sym2 (Fin n × Bool))} (hS : Admissible S) :
    #{t : (Fin n × Bool) × (Fin n × Bool) | IsTelomere S t.1 ∧ IsTelomere S t.2 ∧
      ¬ (genomeGraph S).Reachable t.1 t.2} = 2 * (n - S.card) * (2 * (n - S.card) - 2) := by
  have hT := card_isTelomere hS.ne_fst hS.unique
  have hC := hS.card_add_card_connectedComponent
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ.filter (IsTelomere S))
    (fun t ht => by
      rw [Finset.mem_coe, mem_filter] at ht ⊢
      exact ⟨mem_univ _, ht.2.1⟩)]
  rw [sum_congr rfl (g := fun _ => 2 * (n - S.card) - 2), sum_const, smul_eq_mul, hT]
  · congr 1
    omega
  intro x hx
  rw [mem_filter] at hx
  have h1 : #{t ∈ univ.filter (fun t : (Fin n × Bool) × (Fin n × Bool) => IsTelomere S t.1 ∧
      IsTelomere S t.2 ∧ ¬ (genomeGraph S).Reachable t.1 t.2) | t.1 = x} =
      #{y | IsTelomere S y ∧ ¬ (genomeGraph S).Reachable x y} := by
    refine card_nbij' (fun t => t.2) (fun y => (x, y)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      rw [Finset.mem_coe, mem_filter, mem_filter] at h
      rw [Finset.mem_coe, mem_filter]
      obtain ⟨⟨-, -, hb, hr⟩, rfl⟩ := h
      exact ⟨mem_univ _, hb, hr⟩
    · intro y h
      rw [Finset.mem_coe, mem_filter] at h
      rw [Finset.mem_coe, mem_filter, mem_filter]
      exact ⟨⟨mem_univ _, hx.2, h.2⟩, rfl⟩
    · rintro ⟨a, b⟩ h
      rw [Finset.mem_coe, mem_filter] at h
      obtain ⟨-, rfl⟩ := h
      rfl
    · intro y _
      rfl
  have h2 := hS.card_reachable x
  have h3 := card_filter_add_card_filter_not (s := univ.filter (IsTelomere S))
    ((genomeGraph S).Reachable x)
  rw [filter_filter, filter_filter, hT] at h3
  rw [h1]
  omega

/-! ### Adding and removing an adjacency -/

theorem genomeGraph_insert {S : Finset (Sym2 (Fin n × Bool))} {x y : Fin n × Bool} :
    genomeGraph (insert s(x, y) S) = genomeGraph S ⊔ edge x y := by
  ext a b
  simp only [genomeGraph_adj, sup_adj, edge_adj, mem_insert, Sym2.eq_iff]
  tauto

theorem Admissible.erase {S : Finset (Sym2 (Fin n × Bool))} (hS : Admissible S)
    {x y : Fin n × Bool} (h : s(x, y) ∈ S) :
    Admissible (S.erase s(x, y)) ∧ IsTelomere (S.erase s(x, y)) x ∧
      IsTelomere (S.erase s(x, y)) y ∧ ¬ (genomeGraph (S.erase s(x, y))).Reachable x y := by
  have hsub : S.erase s(x, y) ⊆ S := erase_subset _ _
  have hle : genomeGraph (S.erase s(x, y)) ≤ genomeGraph S := by
    intro a b hab
    rw [genomeGraph_adj] at hab ⊢
    rcases hab with hab | ⟨hab, hne⟩
    · exact Or.inl hab
    · exact Or.inr ⟨hsub hab, hne⟩
  refine ⟨⟨fun a b hab => hS.ne_fst a b (hsub hab),
    fun a b c h₁ h₂ => hS.unique a b c (hsub h₁) (hsub h₂), hS.acyclic.anti hle⟩, ?_, ?_, ?_⟩
  · intro z hz
    rw [mem_erase] at hz
    exact hz.1 (by rw [hS.unique x z y hz.2 h])
  · intro z hz
    rw [mem_erase] at hz
    have hyx : s(y, x) ∈ S := by rw [Sym2.eq_swap]; exact h
    exact hz.1 (by rw [hS.unique y z x hz.2 hyx, Sym2.eq_swap])
  · intro hr
    have hxy : x ≠ y := fun e => hS.ne_fst x y h (e ▸ rfl)
    have heq : genomeGraph S = genomeGraph (S.erase s(x, y)) ⊔ edge x y := by
      rw [← genomeGraph_insert, insert_erase h]
    have hacyc := hS.acyclic
    rw [heq] at hacyc
    rcases (isAcyclic_sup_fromEdgeSet_iff.mp hacyc).2 hr with e | hadj
    · exact hxy e
    · rw [genomeGraph_adj] at hadj
      rcases hadj with ⟨h₁, -⟩ | ⟨h₁, -⟩
      · exact hS.ne_fst x y h h₁
      · simp at h₁

theorem Admissible.insert {S : Finset (Sym2 (Fin n × Bool))} (hS : Admissible S)
    {x y : Fin n × Bool} (hx : IsTelomere S x) (hy : IsTelomere S y)
    (hr : ¬ (genomeGraph S).Reachable x y) :
    Admissible (insert s(x, y) S) ∧ s(x, y) ∉ S := by
  have hxy₁ : x.1 ≠ y.1 := by
    intro e
    apply hr
    by_cases hb : x.2 = y.2
    · rw [show x = y from Prod.ext e hb]
    · exact Adj.reachable (by rw [genomeGraph_adj]; exact Or.inl ⟨e, hb⟩)
  refine ⟨⟨?_, ?_, ?_⟩, hx y⟩
  · intro a b hab
    rw [mem_insert] at hab
    rcases hab with e | hab
    · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy₁
      · exact fun h => hxy₁ h.symm
    · exact hS.ne_fst a b hab
  · intro a b c hab hac
    rw [mem_insert] at hab hac
    rcases hab with e₁ | hab <;> rcases hac with e₂ | hac
    · exact Sym2.congr_right.mp (e₁.trans e₂.symm)
    · rcases Sym2.eq_iff.mp e₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hac (hx c)
      · exact absurd hac (hy c)
    · rcases Sym2.eq_iff.mp e₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hab (hx b)
      · exact absurd hab (hy b)
    · exact hS.unique a b c hab hac
  · rw [genomeGraph_insert]
    exact hS.acyclic.sup_edge_of_not_reachable hr

/-! ### The recurrence in the number of chromosomes -/

-- The finite set of scaffoldings of `n` contigs into `p` linear chromosomes.
open Classical in
noncomputable def scaffoldings (n p : ℕ) : Finset (Finset (Sym2 (Fin n × Bool))) :=
  univ.filter (IsScaffolding n p)

theorem mem_scaffoldings {p : ℕ} {S : Finset (Sym2 (Fin n × Bool))} :
    S ∈ scaffoldings n p ↔ IsScaffolding n p S := by
  simp [scaffoldings]

theorem card_scaffoldings (n p : ℕ) : (scaffoldings n p).card = scaffoldingCount n p := by
  classical
  rw [scaffoldingCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1

theorem sub_mul_card_scaffoldings (n q : ℕ) :
    (n - q) * (scaffoldings n q).card = 2 * q * (q + 1) * (scaffoldings n (q + 1)).card := by
  classical
  set A := (scaffoldings n q ×ˢ (univ : Finset ((Fin n × Bool) × (Fin n × Bool)))).filter
    (fun t => s(t.2.1, t.2.2) ∈ t.1) with hAdef
  set B := (scaffoldings n (q + 1) ×ˢ (univ : Finset ((Fin n × Bool) × (Fin n × Bool)))).filter
    (fun t => IsTelomere t.1 t.2.1 ∧ IsTelomere t.1 t.2.2 ∧
      ¬ (genomeGraph t.1).Reachable t.2.1 t.2.2) with hBdef
  have hA : A.card = 2 * (n - q) * (scaffoldings n q).card := by
    have hfib : ∀ S ∈ scaffoldings n q, #{t ∈ A | t.1 = S} = 2 * (n - q) := by
      intro S hS
      have hS' := isScaffolding_iff.mp (mem_scaffoldings.mp hS)
      have h : #{t ∈ A | t.1 = S} =
          #{u : (Fin n × Bool) × (Fin n × Bool) | s(u.1, u.2) ∈ S} := by
        refine card_nbij' (fun t => t.2) (fun u => (S, u)) ?_ ?_ ?_ ?_
        · rintro ⟨S', u⟩ h
          rw [Finset.mem_coe, mem_filter, hAdef, mem_filter] at h
          rw [Finset.mem_coe, mem_filter]
          obtain ⟨⟨-, hu⟩, rfl⟩ := h
          exact ⟨mem_univ _, hu⟩
        · intro u h
          rw [Finset.mem_coe, mem_filter] at h
          rw [Finset.mem_coe, mem_filter, hAdef, mem_filter, mem_product]
          exact ⟨⟨⟨hS, mem_univ _⟩, h.2⟩, rfl⟩
        · rintro ⟨S', u⟩ h
          rw [Finset.mem_coe, mem_filter] at h
          obtain ⟨-, rfl⟩ := h
          rfl
        · intro u _
          rfl
      rw [h, card_filter_mk_mem hS'.1.ne_fst]
      omega
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := scaffoldings n q)
      (fun t ht => by rw [Finset.mem_coe, hAdef, mem_filter, mem_product] at ht; exact ht.1.1),
      sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
  have hB : B.card = 4 * q * (q + 1) * (scaffoldings n (q + 1)).card := by
    have hfib : ∀ S ∈ scaffoldings n (q + 1), #{t ∈ B | t.1 = S} = 4 * q * (q + 1) := by
      intro S hS
      have hS' := isScaffolding_iff.mp (mem_scaffoldings.mp hS)
      have h : #{t ∈ B | t.1 = S} =
          #{u : (Fin n × Bool) × (Fin n × Bool) | IsTelomere S u.1 ∧ IsTelomere S u.2 ∧
            ¬ (genomeGraph S).Reachable u.1 u.2} := by
        refine card_nbij' (fun t => t.2) (fun u => (S, u)) ?_ ?_ ?_ ?_
        · rintro ⟨S', u⟩ h
          rw [Finset.mem_coe, mem_filter, hBdef, mem_filter] at h
          rw [Finset.mem_coe, mem_filter]
          obtain ⟨⟨-, hu⟩, rfl⟩ := h
          exact ⟨mem_univ _, hu⟩
        · intro u h
          rw [Finset.mem_coe, mem_filter] at h
          rw [Finset.mem_coe, mem_filter, hBdef, mem_filter, mem_product]
          exact ⟨⟨⟨hS, mem_univ _⟩, h.2⟩, rfl⟩
        · rintro ⟨S', u⟩ h
          rw [Finset.mem_coe, mem_filter] at h
          obtain ⟨-, rfl⟩ := h
          rfl
        · intro u _
          rfl
      rw [h, hS'.1.card_joinable, show n - S.card = q + 1 by omega,
        show 2 * (q + 1) - 2 = 2 * q by omega]
      ring
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := scaffoldings n (q + 1))
      (fun t ht => by rw [Finset.mem_coe, hBdef, mem_filter, mem_product] at ht; exact ht.1.1),
      sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
  have hAB : A.card = B.card := by
    refine card_nbij' (fun t => (t.1.erase s(t.2.1, t.2.2), t.2))
      (fun t => (Insert.insert s(t.2.1, t.2.2) t.1, t.2)) ?_ ?_ ?_ ?_
    · rintro ⟨S, x, y⟩ h
      dsimp only
      rw [Finset.mem_coe, hAdef, mem_filter, mem_product, mem_scaffoldings,
        isScaffolding_iff] at h
      dsimp only at h
      obtain ⟨⟨⟨hS, hcard⟩, -⟩, hxy⟩ := h
      obtain ⟨hS', hx, hy, hr⟩ := hS.erase hxy
      rw [Finset.mem_coe, hBdef, mem_filter, mem_product, mem_scaffoldings, isScaffolding_iff]
      refine ⟨⟨⟨hS', ?_⟩, mem_univ _⟩, hx, hy, hr⟩
      rw [card_erase_of_mem hxy]
      have : 0 < S.card := card_pos.mpr ⟨_, hxy⟩
      omega
    · rintro ⟨S, x, y⟩ h
      dsimp only
      rw [Finset.mem_coe, hBdef, mem_filter, mem_product, mem_scaffoldings,
        isScaffolding_iff] at h
      dsimp only at h
      obtain ⟨⟨⟨hS, hcard⟩, -⟩, hx, hy, hr⟩ := h
      obtain ⟨hS', hnot⟩ := hS.insert hx hy hr
      rw [Finset.mem_coe, hAdef, mem_filter, mem_product, mem_scaffoldings, isScaffolding_iff]
      refine ⟨⟨⟨hS', ?_⟩, mem_univ _⟩, mem_insert_self _ _⟩
      rw [card_insert_of_notMem hnot]
      omega
    · rintro ⟨S, x, y⟩ h
      rw [Finset.mem_coe, hAdef, mem_filter] at h
      simp only [insert_erase h.2]
    · rintro ⟨S, x, y⟩ h
      rw [Finset.mem_coe, hBdef, mem_filter] at h
      simp only [erase_insert (h.2.1 y)]
  have key : 2 * ((n - q) * (scaffoldings n q).card) =
      2 * (2 * q * (q + 1) * (scaffoldings n (q + 1)).card) := by
    calc 2 * ((n - q) * (scaffoldings n q).card) = A.card := by rw [hA]; ring
      _ = B.card := hAB
      _ = _ := by rw [hB]; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) key

theorem genomeGraph_empty : genomeGraph (∅ : Finset (Sym2 (Fin n × Bool))) = contigGraph n := by
  ext a b
  simp [genomeGraph_adj, contigGraph_adj]

theorem isAcyclic_contigGraph (n : ℕ) : (contigGraph n).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro v w hvw
  rw [isBridge_iff]
  rintro ⟨p⟩
  cases p with
  | nil => exact (contigGraph n).loopless.irrefl v hvw
  | cons hadj _ =>
    rw [deleteEdges_adj] at hadj
    obtain ⟨h₁, h₂⟩ := hadj
    rw [contigGraph_adj_iff] at h₁ hvw
    apply h₂
    rw [h₁, hvw, Set.mem_singleton_iff]

theorem scaffoldings_self (n : ℕ) : scaffoldings n n = {∅} := by
  ext S
  rw [mem_scaffoldings, isScaffolding_iff, mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    exact card_eq_zero.mp (by omega)
  · rintro rfl
    refine ⟨⟨by simp, by simp, ?_⟩, by simp⟩
    rw [genomeGraph_empty]
    exact isAcyclic_contigGraph n

theorem scaffoldings_eq_empty {p : ℕ} (h : n < p) : scaffoldings n p = ∅ := by
  ext S
  rw [mem_scaffoldings, isScaffolding_iff]
  simp only [notMem_empty, iff_false, not_and]
  intro _
  omega

theorem card_scaffoldings_eq (n q : ℕ) :
    (scaffoldings n q).card = 2 ^ (n - q) * MetaMathlibExt.unsignedLahNumber n q := by
  rcases lt_or_ge n q with h | h
  · rw [scaffoldings_eq_empty h, MetaMathlibExt.unsignedLahNumber_eq_zero_of_lt h]
    simp
  obtain ⟨d, rfl⟩ : ∃ d, n = q + d := ⟨n - q, by omega⟩
  induction d generalizing q with
  | zero => simp [scaffoldings_self, MetaMathlibExt.unsignedLahNumber_self]
  | succ d ih =>
    have hrec := sub_mul_card_scaffoldings (q + (d + 1)) q
    have hih := ih (q + 1) (by omega)
    rw [show q + 1 + d = q + (d + 1) by omega] at hih
    rw [hih] at hrec
    have hlah := MetaMathlibExt.sub_mul_unsignedLahNumber (q + (d + 1)) q
    rw [show q + (d + 1) - q = d + 1 by omega] at hrec hlah ⊢
    rw [show q + (d + 1) - (q + 1) = d by omega] at hrec
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < d + 1)
    calc (d + 1) * (scaffoldings (q + (d + 1)) q).card
        = 2 * q * (q + 1) * (2 ^ d * MetaMathlibExt.unsignedLahNumber (q + (d + 1)) (q + 1)) :=
          hrec
      _ = 2 ^ (d + 1) * (q * (q + 1) * MetaMathlibExt.unsignedLahNumber (q + (d + 1)) (q + 1)) := by
          ring
      _ = 2 ^ (d + 1) * ((d + 1) * MetaMathlibExt.unsignedLahNumber (q + (d + 1)) q) := by
          rw [hlah]
      _ = _ := by ring

theorem scaffoldingCount_eq (n p : ℕ) :
    scaffoldingCount n p = 2 ^ (n - p) * MetaMathlibExt.unsignedLahNumber n p := by
  rw [← card_scaffoldings, card_scaffoldings_eq]

theorem scaffoldingCount_eq_factorial {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    scaffoldingCount n p = n ! / p ! * 2 ^ (n - p) * (n - 1).choose (p - 1) := by
  rw [scaffoldingCount_eq]
  rcases le_or_gt p n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    have hL := MetaMathlibExt.unsignedLahNumber_succ_succ_mul_factorial m k
    have hdvd : (k + 1)! ∣ (m + 1)! := Nat.factorial_dvd_factorial h
    have hL' : MetaMathlibExt.unsignedLahNumber (m + 1) (k + 1) =
        (m + 1)! / (k + 1)! * m.choose k := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (k + 1))
      rw [hL, mul_comm ((m + 1)! / (k + 1)!), mul_assoc, Nat.div_mul_cancel hdvd]
    rw [hL', Nat.add_sub_cancel, Nat.add_sub_cancel]
    ring
  · rw [MetaMathlibExt.unsignedLahNumber_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-! ### Relabelling the contigs -/

-- `f` maps the two ends of each contig to the two ends of one contig.
def PreservesContigs (f : (Fin n × Bool) ≃ (Fin n × Bool)) : Prop :=
  ∀ a b, (f a).1 = (f b).1 ↔ a.1 = b.1

theorem PreservesContigs.symm {f : (Fin n × Bool) ≃ (Fin n × Bool)} (hf : PreservesContigs f) :
    PreservesContigs f.symm := fun a b => by
  rw [← hf, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem mem_map_sym2Map {f : (Fin n × Bool) ≃ (Fin n × Bool)} {S : Finset (Sym2 (Fin n × Bool))}
    {a b : Fin n × Bool} :
    s(f a, f b) ∈ S.map f.toEmbedding.sym2Map ↔ s(a, b) ∈ S := by
  rw [mem_map]
  constructor
  · rintro ⟨e, he, hmap⟩
    rw [Function.Embedding.sym2Map_apply, Equiv.coe_toEmbedding] at hmap
    have : e = s(a, b) := by
      apply Sym2.map.injective f.injective
      rw [hmap, Sym2.map_mk]
    exact this ▸ he
  · intro h
    exact ⟨s(a, b), h, by
      rw [Function.Embedding.sym2Map_apply, Equiv.coe_toEmbedding, Sym2.map_mk]⟩

-- The relabelled genome graph is isomorphic to the original one.
def genomeGraphIso {f : (Fin n × Bool) ≃ (Fin n × Bool)} (hf : PreservesContigs f)
    (S : Finset (Sym2 (Fin n × Bool))) :
    genomeGraph S ≃g genomeGraph (S.map f.toEmbedding.sym2Map) where
  toEquiv := f
  map_rel_iff' {a b} := by
    have hc : ∀ a b : Fin n × Bool, (a.1 = b.1 ∧ a.2 ≠ b.2) ↔ (a.1 = b.1 ∧ a ≠ b) := by
      intro a b
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁, fun h => h₂ (h ▸ rfl)⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁, fun h => h₂ (Prod.ext h₁ h)⟩
    simp only [genomeGraph_adj, hc]
    rw [mem_map_sym2Map, hf, f.injective.ne_iff]

theorem Admissible.map {f : (Fin n × Bool) ≃ (Fin n × Bool)} (hf : PreservesContigs f)
    {S : Finset (Sym2 (Fin n × Bool))} (hS : Admissible S) :
    Admissible (S.map f.toEmbedding.sym2Map) := by
  have hsurj : ∀ c, c = f (f.symm c) := fun c => (f.apply_symm_apply c).symm
  refine ⟨?_, ?_, (genomeGraphIso hf S).isAcyclic_iff.mp hS.acyclic⟩
  · intro c d h
    rw [hsurj c, hsurj d, mem_map_sym2Map] at h
    rw [hsurj c, hsurj d, Ne, hf]
    exact hS.ne_fst _ _ h
  · intro c d e h₁ h₂
    rw [hsurj c, hsurj d, mem_map_sym2Map] at h₁
    rw [hsurj c, hsurj e, mem_map_sym2Map] at h₂
    rw [hsurj d, hsurj e, hS.unique _ _ _ h₁ h₂]

theorem map_symm_map {f : (Fin n × Bool) ≃ (Fin n × Bool)} (S : Finset (Sym2 (Fin n × Bool))) :
    (S.map f.toEmbedding.sym2Map).map f.symm.toEmbedding.sym2Map = S := by
  rw [Finset.map_map]
  conv_rhs => rw [← Finset.map_refl (s := S)]
  congr 1
  ext e : 1
  simp only [Function.Embedding.trans_apply, Function.Embedding.sym2Map_apply, Sym2.map_map,
    Equiv.coe_toEmbedding, Equiv.symm_comp_self, Function.Embedding.refl_apply]
  exact congrFun Sym2.map_id e

theorem isScaffolding_map {f : (Fin n × Bool) ≃ (Fin n × Bool)} (hf : PreservesContigs f)
    {p : ℕ} {S : Finset (Sym2 (Fin n × Bool))} :
    IsScaffolding n p (S.map f.toEmbedding.sym2Map) ↔ IsScaffolding n p S := by
  rw [isScaffolding_iff, isScaffolding_iff, card_map]
  refine ⟨fun ⟨h, hc⟩ => ⟨?_, hc⟩, fun ⟨h, hc⟩ => ⟨h.map hf, hc⟩⟩
  have := h.map hf.symm
  rwa [map_symm_map] at this

theorem card_filter_mem_map {f : (Fin n × Bool) ≃ (Fin n × Bool)} (hf : PreservesContigs f)
    (p : ℕ) (x y : Fin n × Bool) :
    #{S ∈ scaffoldings n p | s(f x, f y) ∈ S} = #{S ∈ scaffoldings n p | s(x, y) ∈ S} := by
  have hsymm : f.symm.symm = f := f.symm_symm
  refine card_nbij' (fun S => S.map f.symm.toEmbedding.sym2Map)
    (fun S => S.map f.toEmbedding.sym2Map) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_coe, mem_filter, mem_scaffoldings] at hS ⊢
    refine ⟨(isScaffolding_map hf.symm).mpr hS.1, ?_⟩
    have := (mem_map_sym2Map (f := f.symm) (S := S) (a := f x) (b := f y)).mpr hS.2
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  · intro S hS
    rw [Finset.mem_coe, mem_filter, mem_scaffoldings] at hS ⊢
    exact ⟨(isScaffolding_map hf).mpr hS.1, mem_map_sym2Map.mpr hS.2⟩
  · intro S _
    have := map_symm_map (f := f.symm) S
    rwa [hsymm] at this
  · intro S _
    exact map_symm_map S

-- Relabel contig `i` as `σ i`, reversing it when `τ i`.
def relabel (σ : Equiv.Perm (Fin n)) (τ : Fin n → Bool) : (Fin n × Bool) ≃ (Fin n × Bool) where
  toFun x := (σ x.1, xor (τ x.1) x.2)
  invFun y := (σ.symm y.1, xor (τ (σ.symm y.1)) y.2)
  left_inv x := by simp
  right_inv y := by simp

theorem preservesContigs_relabel (σ : Equiv.Perm (Fin n)) (τ : Fin n → Bool) :
    PreservesContigs (relabel σ τ) := fun a b => by
  simp [relabel]

-- Any adjacency between two contigs can be moved onto any other by relabelling.
theorem exists_relabel {x y x' y' : Fin n × Bool} (hxy : x.1 ≠ y.1) (hxy' : x'.1 ≠ y'.1) :
    ∃ f : (Fin n × Bool) ≃ (Fin n × Bool), PreservesContigs f ∧ f x = x' ∧ f y = y' := by
  set σ₁ := Equiv.swap x.1 x'.1
  have hk : σ₁ y.1 ≠ x'.1 := by
    intro h
    apply hxy
    apply σ₁.injective
    rw [h, Equiv.swap_apply_left]
  set σ := σ₁.trans (Equiv.swap (σ₁ y.1) y'.1)
  have hσx : σ x.1 = x'.1 := by
    simp only [σ, Equiv.trans_apply, σ₁, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hk) hxy'
  have hσy : σ y.1 = y'.1 := by
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left]
  set τ : Fin n → Bool := fun c =>
    if c = x.1 then xor x.2 x'.2 else if c = y.1 then xor y.2 y'.2 else false
  refine ⟨relabel σ τ, preservesContigs_relabel σ τ, ?_, ?_⟩
  · change (σ x.1, xor (τ x.1) x.2) = x'
    have hτ : τ x.1 = xor x.2 x'.2 := by simp [τ]
    rw [hτ, hσx]
    refine Prod.ext rfl ?_
    simp only
    cases x.2 <;> cases x'.2 <;> rfl
  · change (σ y.1, xor (τ y.1) y.2) = y'
    have hτ : τ y.1 = xor y.2 y'.2 := by simp [τ, Ne.symm hxy]
    rw [hτ, hσy]
    refine Prod.ext rfl ?_
    simp only
    cases y.2 <;> cases y'.2 <;> rfl

theorem card_filter_mem_eq {p : ℕ} {x y x' y' : Fin n × Bool} (hxy : x.1 ≠ y.1)
    (hxy' : x'.1 ≠ y'.1) :
    #{S ∈ scaffoldings n p | s(x', y') ∈ S} = #{S ∈ scaffoldings n p | s(x, y) ∈ S} := by
  obtain ⟨f, hf, rfl, rfl⟩ := exists_relabel hxy hxy'
  exact card_filter_mem_map hf p x y

/-! ### Scaffoldings containing a given adjacency -/

theorem card_ne_fst (n : ℕ) :
    #{u : (Fin n × Bool) × (Fin n × Bool) | u.1.1 ≠ u.2.1} = 2 * n * (2 * n - 2) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))]
  rw [sum_congr rfl (g := fun _ => 2 * n - 2), sum_const, smul_eq_mul, card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm n 2]
  intro x _
  have h : #{u ∈ univ.filter (fun u : (Fin n × Bool) × (Fin n × Bool) => u.1.1 ≠ u.2.1) |
      u.1 = x} = #{y : Fin n × Bool | ¬ y.1 = x.1} := by
    refine card_nbij' (fun u => u.2) (fun y => (x, y)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      rw [Finset.mem_coe, mem_filter, mem_filter] at h
      rw [Finset.mem_coe, mem_filter]
      obtain ⟨⟨-, hab⟩, rfl⟩ := h
      exact ⟨mem_univ _, Ne.symm hab⟩
    · intro y h
      rw [Finset.mem_coe, mem_filter] at h
      rw [Finset.mem_coe, mem_filter, mem_filter]
      exact ⟨⟨mem_univ _, Ne.symm h.2⟩, rfl⟩
    · rintro ⟨a, b⟩ h
      rw [Finset.mem_coe, mem_filter] at h
      obtain ⟨-, rfl⟩ := h
      rfl
    · intro y _
      rfl
  rw [h]
  have h2 : #{y : Fin n × Bool | y.1 = x.1} = 2 := by
    have : univ.filter (fun y : Fin n × Bool => y.1 = x.1) = {(x.1, false), (x.1, true)} := by
      ext ⟨i, b⟩
      cases b <;> simp
    rw [this, card_pair (by simp)]
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n × Bool)))
    (fun y => y.1 = x.1)
  rw [h2, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h3
  omega

theorem sum_card_filter_mem (n p : ℕ) :
    ∑ u : (Fin n × Bool) × (Fin n × Bool), #{S ∈ scaffoldings n p | s(u.1, u.2) ∈ S} =
      2 * (n - p) * (scaffoldings n p).card := by
  simp only [card_filter]
  rw [sum_comm]
  rw [sum_congr rfl (g := fun _ => 2 * (n - p)), sum_const, smul_eq_mul, mul_comm]
  intro S hS
  have hS' := isScaffolding_iff.mp (mem_scaffoldings.mp hS)
  rw [← card_filter, card_filter_mk_mem hS'.1.ne_fst]
  omega

theorem mul_scaffoldingCount_pred (n p : ℕ) :
    2 * n * (n - 1) * scaffoldingCount (n - 1) p = (n - p) * scaffoldingCount n p := by
  rw [scaffoldingCount_eq, scaffoldingCount_eq]
  rcases n with _ | m
  · simp
  rw [Nat.add_sub_cancel]
  rcases le_or_gt p m with hp | hp
  · have hlah := MetaMathlibExt.sub_mul_unsignedLahNumber_succ m p
    rw [show m + 1 - p = (m - p) + 1 by omega] at hlah ⊢
    calc 2 * (m + 1) * m * (2 ^ (m - p) * MetaMathlibExt.unsignedLahNumber m p)
        = 2 ^ (m - p + 1) * ((m + 1) * m * MetaMathlibExt.unsignedLahNumber m p) := by ring
      _ = 2 ^ (m - p + 1) * ((m - p + 1) * MetaMathlibExt.unsignedLahNumber (m + 1) p) := by
          rw [hlah]
      _ = _ := by ring
  · rw [MetaMathlibExt.unsignedLahNumber_eq_zero_of_lt hp, show m + 1 - p = 0 by omega]
    simp

theorem card_filter_mem_scaffoldings {p : ℕ} {x y : Fin n × Bool} (hxy : x.1 ≠ y.1) :
    #{S ∈ scaffoldings n p | s(x, y) ∈ S} = scaffoldingCount (n - 1) p := by
  set N := #{S ∈ scaffoldings n p | s(x, y) ∈ S}
  have hn : 2 ≤ n := by
    have := x.1.isLt
    have := y.1.isLt
    have : x.1.val ≠ y.1.val := fun h => hxy (Fin.ext h)
    omega
  have hsum : ∑ u : (Fin n × Bool) × (Fin n × Bool), #{S ∈ scaffoldings n p | s(u.1, u.2) ∈ S} =
      2 * n * (2 * n - 2) * N := by
    rw [sum_congr rfl (g := fun u => if u.1.1 ≠ u.2.1 then N else 0)]
    · rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, card_ne_fst]
    · intro u _
      split_ifs with hu
      · exact card_filter_mem_eq hxy hu
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro S hS hmem
        exact (mem_scaffoldings.mp hS).1 _ _ hmem (not_not.mp hu)
  rw [sum_card_filter_mem, card_scaffoldings] at hsum
  have hpred := mul_scaffoldingCount_pred n p
  have hpos : 0 < 4 * n * (n - 1) := by
    have : 0 < n - 1 := by omega
    positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc 4 * n * (n - 1) * N = 2 * n * (2 * n - 2) * N := by
        rw [show 2 * n - 2 = 2 * (n - 1) by omega]; ring
    _ = 2 * ((n - p) * scaffoldingCount n p) := by rw [← hsum]; ring
    _ = 2 * (2 * n * (n - 1) * scaffoldingCount (n - 1) p) := by rw [hpred]
    _ = _ := by ring

/-! ### Prior adjacency probabilities -/

/-- **Prior adjacency probability of two extremities.** For $n$ linear contigs, $p$ chromosomes and
two extremities $v_1$, $v_2$, the probability $P(v_1 \sim v_2)$ that a uniformly random
scaffolding of the contigs into $p$ chromosomes joins $v_1$ and $v_2$: the number of scaffoldings
that contain the adjacency $v_1 v_2$, divided by the number $f(n, p)$ of all scaffoldings.

Allowing $n$ and $p$ for which no scaffolding exists is introduced here, where the value is $0$ by
the convention $x / 0 = 0$; the $1 \le p \le n$ are the intended ones.

Source: as defined on the repository page
`counting-scaffoldings-and-the-prior-adjacency-probability.md` in the folder
`phylogenetic-scaffolding-by-ancestral-adjacencies/` of
`graph/roadmap/Biology/bioinformatics/genome-rearrangements/`
`median-and-closest-permutation-problems/`, which credits [Y. Anselmetti, V. Berry, C. Chauve,
A. Chateau, E. Tannier, S. Bérard, *Ancestral gene synteny reconstruction improves extant species
scaffolding*][anselmetti2015ancestral] (Methods (partition of adjacencies, a priori adjacency
probability, Lemma 1 and the dynamic programming scheme)) (not read; unverified). -/
noncomputable def adjacencyProbability (n p : ℕ) (v₁ v₂ : Fin n × Bool) : ℝ :=
  Nat.card {S : Finset (Sym2 (Fin n × Bool)) // IsScaffolding n p S ∧ s(v₁, v₂) ∈ S} /
    scaffoldingCount n p

/-- **The quantity $p(S)$ of a genome.** For a genome $S$ of $n$ contigs scaffolded into $p$
chromosomes, $p(S) = (n - p)/(2n(n - 1))$.

Allowing every $n$ and $p$ is introduced here, with $x / 0 = 0$ when $n \le 1$; the page's
$1 \le p < n$ are the intended ones.

Source: as defined on the repository page
`counting-scaffoldings-and-the-prior-adjacency-probability.md` in the folder
`phylogenetic-scaffolding-by-ancestral-adjacencies/` of
`graph/roadmap/Biology/bioinformatics/genome-rearrangements/`
`median-and-closest-permutation-problems/`, which credits [Y. Anselmetti, V. Berry, C. Chauve,
A. Chateau, E. Tannier, S. Bérard, *Ancestral gene synteny reconstruction improves extant species
scaffolding*][anselmetti2015ancestral] (Methods (partition of adjacencies, a priori adjacency
probability, Lemma 1 and the dynamic programming scheme)) (not read; unverified). -/
noncomputable def fragmentation (n p : ℕ) : ℝ := ((n : ℝ) - p) / (2 * n * (n - 1))

theorem natCard_mem_eq_card_filter (n p : ℕ) (P : Finset (Sym2 (Fin n × Bool)) → Prop)
    [DecidablePred P] :
    Nat.card {S : Finset (Sym2 (Fin n × Bool)) // IsScaffolding n p S ∧ P S} =
      #{S ∈ scaffoldings n p | P S} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext S
  simp [mem_scaffoldings]

theorem scaffoldingCount_pos {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) : 0 < scaffoldingCount n p := by
  rw [scaffoldingCount_eq]
  exact Nat.mul_pos (by positivity) (MetaMathlibExt.unsignedLahNumber_pos hp hpn)

theorem scaffoldingCount_self (n : ℕ) : scaffoldingCount n n = 1 := by
  rw [← card_scaffoldings, scaffoldings_self, card_singleton]

theorem scaffoldingCount_eq_zero_of_lt {n p : ℕ} (h : n < p) : scaffoldingCount n p = 0 := by
  rw [← card_scaffoldings, scaffoldings_eq_empty h, card_empty]

theorem scaffoldingCount_zero {n : ℕ} (hn : 1 ≤ n) : scaffoldingCount n 0 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [scaffoldingCount_eq]
  simp [MetaMathlibExt.unsignedLahNumber]

theorem natCard_mem_adjacency {p : ℕ} {v₁ v₂ : Fin n × Bool} (h : v₁.1 ≠ v₂.1) :
    Nat.card {S : Finset (Sym2 (Fin n × Bool)) // IsScaffolding n p S ∧ s(v₁, v₂) ∈ S} =
      scaffoldingCount (n - 1) p := by
  classical
  rw [natCard_mem_eq_card_filter, card_filter_mem_scaffoldings h]

theorem fragmentation_eq {n p : ℕ} (hp : 1 ≤ p) (hpn : p < n) :
    (scaffoldingCount (n - 1) p : ℝ) / scaffoldingCount n p = fragmentation n p := by
  have hpred := mul_scaffoldingCount_pred n p
  have hpos := scaffoldingCount_pos hp hpn.le
  have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hnp : ((n - p : ℕ) : ℝ) = n - p := by rw [Nat.cast_sub hpn.le]
  have h : (2 * n * (n - 1) : ℝ) * scaffoldingCount (n - 1) p = (n - p) * scaffoldingCount n p := by
    have := congrArg (fun k : ℕ => (k : ℝ)) hpred
    push_cast at this
    rw [hn1, hnp] at this
    exact this
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  rw [fragmentation, div_eq_div_iff (by positivity) (by nlinarith)]
  linarith

theorem adjacencyProbability_eq {p : ℕ} {v₁ v₂ : Fin n × Bool} (h : v₁.1 ≠ v₂.1) :
    adjacencyProbability n p v₁ v₂ = scaffoldingCount (n - 1) p / scaffoldingCount n p := by
  rw [adjacencyProbability, natCard_mem_adjacency h]

theorem fragmentation_pos {n p : ℕ} (hp : 1 ≤ p) (hpn : p < n) : 0 < fragmentation n p := by
  have hn : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hp : (p : ℝ) < n := by exact_mod_cast hpn
  rw [fragmentation]
  apply div_pos (by linarith)
  nlinarith

theorem fragmentation_lt_one {n p : ℕ} (hp : 1 ≤ p) (hpn : p < n) : fragmentation n p < 1 := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [fragmentation, div_lt_one (by nlinarith)]
  nlinarith

/-! ### Genes at contig ends -/

-- Contig `i` holds the genes `(i, 0), …, (i, m i - 1)` in order; its left extremity `(i, false)`
-- belongs to the gene `(i, 0)` and its right extremity `(i, true)` to the gene `(i, m i - 1)`.
def endGene (m : Fin n → ℕ) (x : Fin n × Bool) : Fin n × ℕ :=
  (x.1, if x.2 then m x.1 - 1 else 0)

-- The genes `g₁` and `g₂` are adjacent in the data: consecutive genes of one contig.
def DataAdjacent (m : Fin n → ℕ) (g₁ g₂ : Fin n × ℕ) : Prop :=
  g₁.1 = g₂.1 ∧ g₁.2 < m g₁.1 ∧ g₂.2 < m g₂.1 ∧ (g₁.2 + 1 = g₂.2 ∨ g₂.2 + 1 = g₁.2)

-- The genes `g₁` and `g₂` are adjacent in the genome scaffolded by `S`: adjacent in the data, or
-- some extremity of `g₁` is joined by an adjacency of `S` to some extremity of `g₂`.
def GenesAdjacent (m : Fin n → ℕ) (S : Finset (Sym2 (Fin n × Bool))) (g₁ g₂ : Fin n × ℕ) :
    Prop :=
  DataAdjacent m g₁ g₂ ∨ ∃ x y, s(x, y) ∈ S ∧ endGene m x = g₁ ∧ endGene m y = g₂

/-- **Prior adjacency probability of two genes.** For $n$ linear contigs, contig $i$ carrying the
genes $(i, 0), \dots, (i, m_i - 1)$ in order, $p$ chromosomes and two genes $g_1$, $g_2$, the
probability $P(g_1 \sim g_2)$ that $g_1$ and $g_2$ are adjacent in a uniformly random scaffolding
of the contigs into $p$ chromosomes: consecutive genes of one contig, or genes at contig ends whose
extremities the scaffolding joins.

Allowing $n$ and $p$ for which no scaffolding exists is introduced here, where the value is $0$ by
the convention $x / 0 = 0$; the $1 \le p \le n$ are the intended ones. Allowing contigs with
$m_i = 0$, whose two extremities both belong to the pair $(i, 0)$, and pairs that are not genes is
introduced here as well; the page's contigs carry genes, and its $g_1$ and $g_2$ are genes.

Source: as defined on the repository page
`counting-scaffoldings-and-the-prior-adjacency-probability.md` in the folder
`phylogenetic-scaffolding-by-ancestral-adjacencies/` of
`graph/roadmap/Biology/bioinformatics/genome-rearrangements/`
`median-and-closest-permutation-problems/`, which credits [Y. Anselmetti, V. Berry, C. Chauve,
A. Chateau, E. Tannier, S. Bérard, *Ancestral gene synteny reconstruction improves extant species
scaffolding*][anselmetti2015ancestral] (Methods (partition of adjacencies, a priori adjacency
probability, Lemma 1 and the dynamic programming scheme)) (not read; unverified). -/
noncomputable def geneAdjacencyProbability (n p : ℕ) (m : Fin n → ℕ) (g₁ g₂ : Fin n × ℕ) : ℝ :=
  Nat.card {S : Finset (Sym2 (Fin n × Bool)) // IsScaffolding n p S ∧ GenesAdjacent m S g₁ g₂} /
    scaffoldingCount n p

/-- **Correction factor $\rho$ of a gene adjacency.** For two contigs carrying $m_1$ and $m_2$
genes, $\rho = 4$ if both contigs are single genes ($m_1 = m_2 = 1$), $2$ if exactly one is, and
$1$ otherwise.

Allowing contigs with $m = 0$ is introduced here; the page's contigs carry genes.

Source: as defined on the repository page
`counting-scaffoldings-and-the-prior-adjacency-probability.md` in the folder
`phylogenetic-scaffolding-by-ancestral-adjacencies/` of
`graph/roadmap/Biology/bioinformatics/genome-rearrangements/`
`median-and-closest-permutation-problems/`, which credits [Y. Anselmetti, V. Berry, C. Chauve,
A. Chateau, E. Tannier, S. Bérard, *Ancestral gene synteny reconstruction improves extant species
scaffolding*][anselmetti2015ancestral] (Methods (partition of adjacencies, a priori adjacency
probability, Lemma 1 and the dynamic programming scheme)) (not read; unverified). -/
def rho (m₁ m₂ : ℕ) : ℕ := if m₁ = 1 ∧ m₂ = 1 then 4 else if m₁ = 1 ∨ m₂ = 1 then 2 else 1

theorem Admissible.eq_of_mem_of_fst_eq {S : Finset (Sym2 (Fin n × Bool))} (hS : Admissible S)
    {x y x' y' : Fin n × Bool} (h : s(x, y) ∈ S) (h' : s(x', y') ∈ S) (hx : x'.1 = x.1)
    (hy : y'.1 = y.1) : x' = x ∧ y' = y := by
  have hxy := hS.ne_fst x y h
  by_cases hxx : x' = x
  · subst hxx
    exact ⟨rfl, hS.unique _ _ _ h' h⟩
  have hyy : y' ≠ y := by
    rintro rfl
    apply hxx
    have h₁ : s(y', x) ∈ S := by rw [Sym2.eq_swap]; exact h
    have h₂ : s(y', x') ∈ S := by rw [Sym2.eq_swap]; exact h'
    exact hS.unique _ _ _ h₂ h₁
  exfalso
  obtain ⟨-, -, -, hr⟩ := hS.erase h
  apply hr
  have hne : s(x', y') ≠ s(x, y) := by
    intro e
    rcases Sym2.eq_iff.mp e with ⟨e₁, -⟩ | ⟨e₁, -⟩
    · exact hxx e₁
    · exact hxy (hx ▸ e₁ ▸ rfl)
  have h₁ : (genomeGraph (S.erase s(x, y))).Adj x x' := by
    rw [genomeGraph_adj]
    refine Or.inl ⟨hx.symm, fun e => hxx (Prod.ext hx e.symm)⟩
  have h₂ : (genomeGraph (S.erase s(x, y))).Adj x' y' := by
    rw [genomeGraph_adj]
    refine Or.inr ⟨mem_erase.mpr ⟨hne, h'⟩, fun e => ?_⟩
    exact hS.ne_fst _ _ h' (e ▸ rfl)
  have h₃ : (genomeGraph (S.erase s(x, y))).Adj y' y := by
    rw [genomeGraph_adj]
    refine Or.inl ⟨hy, fun e => hyy (Prod.ext hy e)⟩
  exact h₁.reachable.trans (h₂.reachable.trans h₃.reachable)

theorem card_endGene {m : Fin n → ℕ} {i : Fin n} {k : ℕ} (hk : k < m i)
    (hend : k = 0 ∨ k + 1 = m i) :
    #{x : Fin n × Bool | endGene m x = (i, k)} = if m i = 1 then 2 else 1 := by
  have hfilter : univ.filter (fun x : Fin n × Bool => endGene m x = (i, k)) =
      (if k = 0 then {(i, false)} else ∅) ∪ (if k + 1 = m i then {(i, true)} else ∅) := by
    ext ⟨j, b⟩
    simp only [mem_filter, mem_univ, true_and, endGene, Prod.mk.injEq, mem_union]
    cases b <;> by_cases hj : j = i <;> by_cases hk0 : k = 0 <;> by_cases hk1 : k + 1 = m i <;>
      simp_all <;> omega
  rw [hfilter]
  by_cases hm : m i = 1
  · have hk0 : k = 0 := by omega
    rw [ite_eq_left hm, ite_eq_left hk0, ite_eq_left (by omega)]
    rw [card_union_of_disjoint (by simp)]
    simp
  · rw [ite_eq_right hm]
    rcases hend with hk0 | hk1
    · rw [ite_eq_left hk0, ite_eq_right (by omega)]
      simp
    · rw [ite_eq_right (by omega), ite_eq_left hk1]
      simp

theorem rho_eq (a b : ℕ) : rho a b = (if a = 1 then 2 else 1) * (if b = 1 then 2 else 1) := by
  unfold rho
  by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [ha, hb]

theorem card_joined {p : ℕ} {m : Fin n → ℕ} {i j : Fin n} {k₁ k₂ : ℕ} (hij : i ≠ j)
    (hk₁ : k₁ < m i) (hk₂ : k₂ < m j) (hend₁ : k₁ = 0 ∨ k₁ + 1 = m i)
    (hend₂ : k₂ = 0 ∨ k₂ + 1 = m j) :
    #{S ∈ scaffoldings n p | ∃ x y, s(x, y) ∈ S ∧ endGene m x = (i, k₁) ∧ endGene m y = (j, k₂)} =
      rho (m i) (m j) * scaffoldingCount (n - 1) p := by
  classical
  set E₁ := univ.filter (fun x : Fin n × Bool => endGene m x = (i, k₁)) with hE₁
  set E₂ := univ.filter (fun x : Fin n × Bool => endGene m x = (j, k₂)) with hE₂
  have hE : ∀ x ∈ E₁, ∀ y ∈ E₂, x.1 = i ∧ y.1 = j := by
    intro x hx y hy
    rw [hE₁, mem_filter] at hx
    rw [hE₂, mem_filter] at hy
    exact ⟨congrArg Prod.fst hx.2, congrArg Prod.fst hy.2⟩
  have hunion : {S ∈ scaffoldings n p | ∃ x y, s(x, y) ∈ S ∧ endGene m x = (i, k₁) ∧
      endGene m y = (j, k₂)} =
      (E₁ ×ˢ E₂).biUnion (fun u => {S ∈ scaffoldings n p | s(u.1, u.2) ∈ S}) := by
    ext S
    rw [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hS, x, y, hxy, hx, hy⟩
      refine ⟨(x, y), ?_, ?_⟩
      · rw [mem_product, hE₁, hE₂, mem_filter, mem_filter]
        exact ⟨⟨mem_univ _, hx⟩, mem_univ _, hy⟩
      · rw [mem_filter]
        exact ⟨hS, hxy⟩
    · rintro ⟨⟨x, y⟩, hu, hS⟩
      rw [mem_product, hE₁, hE₂, mem_filter, mem_filter] at hu
      rw [mem_filter] at hS
      exact ⟨hS.1, x, y, hS.2, hu.1.2, hu.2.2⟩
  rw [hunion, card_biUnion]
  · rw [sum_congr rfl (g := fun _ => scaffoldingCount (n - 1) p), sum_const, smul_eq_mul,
      card_product, hE₁, hE₂, card_endGene hk₁ hend₁, card_endGene hk₂ hend₂, rho_eq]
    rintro ⟨x, y⟩ hu
    rw [mem_product] at hu
    obtain ⟨hx, hy⟩ := hE x hu.1 y hu.2
    exact card_filter_mem_scaffoldings (by rw [hx, hy]; exact hij)
  · rintro ⟨x, y⟩ hu ⟨x', y'⟩ hu' hne
    rw [Finset.mem_coe, mem_product] at hu hu'
    obtain ⟨hx, hy⟩ := hE x hu.1 y hu.2
    obtain ⟨hx', hy'⟩ := hE x' hu'.1 y' hu'.2
    rw [Function.onFun, Finset.disjoint_left]
    intro S hS hS'
    rw [mem_filter] at hS hS'
    have hadm := (isScaffolding_iff.mp (mem_scaffoldings.mp hS.1)).1
    obtain ⟨e₁, e₂⟩ := hadm.eq_of_mem_of_fst_eq hS.2 hS'.2 (hx'.trans hx.symm)
      (hy'.trans hy.symm)
    exact hne (Prod.ext e₁.symm e₂.symm)

theorem natCard_genesAdjacent {p : ℕ} {m : Fin n → ℕ} {i j : Fin n} {k₁ k₂ : ℕ} (hij : i ≠ j)
    (hk₁ : k₁ < m i) (hk₂ : k₂ < m j) (hend₁ : k₁ = 0 ∨ k₁ + 1 = m i)
    (hend₂ : k₂ = 0 ∨ k₂ + 1 = m j) :
    Nat.card {S : Finset (Sym2 (Fin n × Bool)) //
      IsScaffolding n p S ∧ GenesAdjacent m S (i, k₁) (j, k₂)} =
      rho (m i) (m j) * scaffoldingCount (n - 1) p := by
  classical
  rw [natCard_mem_eq_card_filter, ← card_joined hij hk₁ hk₂ hend₁ hend₂]
  congr 1
  apply filter_congr
  intro S _
  simp only [GenesAdjacent, DataAdjacent]
  constructor
  · rintro (⟨h, -⟩ | h)
    · exact absurd h hij
    · exact h
  · exact Or.inr

/-! ### The base of the logarithm -/

theorem leafCost_lt_iff {P b Br : ℝ} (hP₀ : 0 < P) (hP₁ : P < 1) (hb : 1 < b) (hBr : 0 < Br) :
    -Real.logb b P < -Real.logb b (1 - P) + Br ↔ ((1 - P) / P) ^ (1 / Br) < b := by
  have hQ : 0 < (1 - P) / P := div_pos (by linarith) hP₀
  rw [one_div, Real.rpow_inv_lt_iff_of_pos hQ.le (by linarith) hBr,
    ← Real.logb_lt_iff_lt_rpow hb hQ, Real.logb_div (by linarith) hP₀.ne']
  constructor <;> intro h <;> linarith

/-! ### The page's statement -/

/-- **Counting scaffoldings and the prior adjacency probability.** Consider `n` linear contigs,
contig `i : Fin n` having the two distinct extremities `(i, false)` and `(i, true)`. A
scaffolding of the contigs into `p` linear chromosomes (`IsScaffolding n p S`) is a finite set `S`
of `n - p` adjacencies `s(x, y)`, each between extremities of two different contigs and no two
sharing an extremity, whose genome graph on the extremities, with the contigs and the
adjacencies as edges, is acyclic with exactly `p` connected components, the chromosomes. Let
`f(n, p)` be the number of scaffoldings (`scaffoldingCount n p`). Then:

1. `f(n, p) = 0` when `p > n`, and `f(n, 0) = 0` when `n ≥ 1`.
2. (Lemma.) For `n ≥ 1` and `p ≥ 1`, `f(n, p) = n! / p! · 2 ^ (n - p) · C(n - 1, p - 1)`,
   computed in `ℕ`: for `p ≤ n` the factorial `p!` divides `n!`, and for `p > n` the binomial
   coefficient is `0`.
3. (Prior adjacency probability.) Let `1 ≤ p < n` and let `v₁` and `v₂` be extremities of two
   different contigs. Exactly `f(n - 1, p)` scaffoldings contain the adjacency `s(v₁, v₂)`, and
   the proportion `P(v₁ ∼ v₂)` of scaffoldings that contain it (`adjacencyProbability n p v₁ v₂`),
   the probability that a uniformly random scaffolding contains it, is
   `f(n - 1, p) / f(n, p) = (n - p) / (2 n (n - 1))`.
4. (Genes at contig ends.) Let contig `i` hold the genes `(i, 0), …, (i, m i - 1)` in this order,
   its extremity `(i, false)` belonging to the gene `(i, 0)` and `(i, true)` to `(i, m i - 1)`
   (`endGene`). Two genes are adjacent in a scaffolded genome when they are consecutive genes of
   one contig, an adjacency in the data (`DataAdjacent`), or when an adjacency of the scaffolding
   joins an extremity of one to an extremity of the other (`GenesAdjacent`), and `P(g₁ ∼ g₂)` is
   the proportion of scaffoldings in which `g₁` and `g₂` are adjacent
   (`geneAdjacencyProbability n p m g₁ g₂`). For `1 ≤ p < n` and genes `g₁ = (i, k₁)` and
   `g₂ = (j, k₂)` at ends of two different contigs (`i ≠ j`, `k₁ < m i` with `k₁ = 0` or
   `k₁ + 1 = m i`, and `k₂ < m j` with `k₂ = 0` or `k₂ + 1 = m j`),
   `P(g₁ ∼ g₂) = ρ (n - p) / (2 n (n - 1))`, where `ρ` (`rho (m i) (m j)`) is `4` if both contigs
   are single genes, `2` if exactly one is, and `1` otherwise.
5. (Complete assembly.) For `n = p`, `P(v₁ ∼ v₂) = 0` for all extremities `v₁` and `v₂`, and
   `P(g₁ ∼ g₂)` is `1` when `g₁` and `g₂` are adjacent in the data and `0` otherwise.
6. (Base of the logarithm.) Let `p(S) = (n - p) / (2 n (n - 1))` (`fragmentation n p`). For
   `1 ≤ p < n`, extremities `v₁` and `v₂` of two different contigs, a base `b > 1` and a breakage
   cost `Br > 0`, the leaf costs `c₁ = -log_b P(v₁ ∼ v₂)` and `c₀ = -log_b (1 - P(v₁ ∼ v₂))`
   satisfy `c₁ < c₀ + Br` if and only if `b > ((1 - p(S)) / p(S)) ^ (1 / Br)`.

Source: Y. Anselmetti, V. Berry, C. Chauve, A. Chateau, E. Tannier and S. Bérard, "Ancestral gene
synteny reconstruction improves extant species scaffolding", BMC Genomics 16 (Suppl 10) (2015)
S11, Methods, which defines scaffoldings and `f(n, p)`, proves Lemma 1, takes
`ρ f(n - 1, p) / f(n, p) = ρ (n - p) / (2 n (n - 1))` as the a priori adjacency probability for
`n > p` (with `1` and `0` for `n = p`), and derives the bound on `b`. -/
theorem counting_scaffoldings_and_prior_adjacency_probability :
    (∀ n p : ℕ, n < p → scaffoldingCount n p = 0) ∧
    (∀ n : ℕ, 1 ≤ n → scaffoldingCount n 0 = 0) ∧
    (∀ n p : ℕ, 1 ≤ n → 1 ≤ p →
      scaffoldingCount n p = n ! / p ! * 2 ^ (n - p) * (n - 1).choose (p - 1)) ∧
    (∀ (n p : ℕ) (v₁ v₂ : Fin n × Bool), 1 ≤ p → p < n → v₁.1 ≠ v₂.1 →
      Nat.card {S : Finset (Sym2 (Fin n × Bool)) // IsScaffolding n p S ∧ s(v₁, v₂) ∈ S} =
          scaffoldingCount (n - 1) p ∧
        adjacencyProbability n p v₁ v₂ =
          (scaffoldingCount (n - 1) p : ℝ) / scaffoldingCount n p ∧
        adjacencyProbability n p v₁ v₂ = ((n : ℝ) - p) / (2 * n * (n - 1))) ∧
    (∀ (n p : ℕ) (m : Fin n → ℕ) (i j : Fin n) (k₁ k₂ : ℕ), 1 ≤ p → p < n → i ≠ j →
      k₁ < m i → (k₁ = 0 ∨ k₁ + 1 = m i) → k₂ < m j → (k₂ = 0 ∨ k₂ + 1 = m j) →
      geneAdjacencyProbability n p m (i, k₁) (j, k₂) =
        rho (m i) (m j) * (((n : ℝ) - p) / (2 * n * (n - 1)))) ∧
    (∀ (n : ℕ) (v₁ v₂ : Fin n × Bool), adjacencyProbability n n v₁ v₂ = 0) ∧
    (∀ (n : ℕ) (m : Fin n → ℕ) (g₁ g₂ : Fin n × ℕ),
      (DataAdjacent m g₁ g₂ → geneAdjacencyProbability n n m g₁ g₂ = 1) ∧
      (¬ DataAdjacent m g₁ g₂ → geneAdjacencyProbability n n m g₁ g₂ = 0)) ∧
    (∀ (n p : ℕ) (v₁ v₂ : Fin n × Bool) (b Br : ℝ), 1 ≤ p → p < n → v₁.1 ≠ v₂.1 → 1 < b →
      0 < Br →
      (-Real.logb b (adjacencyProbability n p v₁ v₂) <
          -Real.logb b (1 - adjacencyProbability n p v₁ v₂) + Br ↔
        ((1 - fragmentation n p) / fragmentation n p) ^ (1 / Br) < b)) := by
  refine ⟨fun n p h => scaffoldingCount_eq_zero_of_lt h, fun n hn => scaffoldingCount_zero hn,
    fun n p hn hp => scaffoldingCount_eq_factorial hn hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro n p v₁ v₂ hp hpn h
    refine ⟨natCard_mem_adjacency h, adjacencyProbability_eq h, ?_⟩
    rw [adjacencyProbability_eq h, fragmentation_eq hp hpn, fragmentation]
  · intro n p m i j k₁ k₂ hp hpn hij hk₁ hend₁ hk₂ hend₂
    rw [geneAdjacencyProbability, natCard_genesAdjacent hij hk₁ hk₂ hend₁ hend₂, Nat.cast_mul,
      mul_div_assoc, fragmentation_eq hp hpn, fragmentation]
  · intro n v₁ v₂
    classical
    rw [adjacencyProbability, natCard_mem_eq_card_filter, scaffoldings_self,
      scaffoldingCount_self]
    simp
  · intro n m g₁ g₂
    classical
    have hcard : Nat.card {S : Finset (Sym2 (Fin n × Bool)) //
        IsScaffolding n n S ∧ GenesAdjacent m S g₁ g₂} = if DataAdjacent m g₁ g₂ then 1 else 0 := by
      rw [natCard_mem_eq_card_filter, scaffoldings_self, filter_singleton]
      by_cases hd : DataAdjacent m g₁ g₂
      · have : GenesAdjacent m ∅ g₁ g₂ := Or.inl hd
        rw [ite_eq_left this, ite_eq_left hd, card_singleton]
      · have : ¬ GenesAdjacent m ∅ g₁ g₂ := by
          rintro (h | ⟨x, y, h, -⟩)
          · exact hd h
          · simp at h
        rw [ite_eq_right this, ite_eq_right hd, card_empty]
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · rw [geneAdjacencyProbability, hcard, ite_eq_left hd, scaffoldingCount_self]
      simp
    · rw [geneAdjacencyProbability, hcard, ite_eq_right hd]
      simp
  · intro n p v₁ v₂ b Br hp hpn h hb hBr
    have hP : adjacencyProbability n p v₁ v₂ = fragmentation n p := by
      rw [adjacencyProbability_eq h, fragmentation_eq hp hpn]
    rw [hP]
    exact leafCost_lt_iff (fragmentation_pos hp hpn) (fragmentation_lt_one hp hpn) hb hBr

end Domains.Biology.ComputationalBiology.ScaffoldingCount
