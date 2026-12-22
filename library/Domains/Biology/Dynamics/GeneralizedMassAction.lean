/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.ComplexBalancedGLV
public import MathlibExt.LinearAlgebra.SignVectors
import Domains.Biology.Dynamics.ComplexBalanced

/-!
# Generalized mass action systems and sign vectors

A generalized chemical reaction network (`GeneralizedReactionNetwork n V`) is a directed graph on
the complexes `V` (any set; the edges are finitely many, without self-loops) with two injective
labellings by points of `ℝⁿ`: the complex `y` (the inherited E-graph position `vertex`) and the
kinetic-order complex `ỹ` (`kineticComplex`). With positive rate constants `κ`, the generalized
mass action system has the species formation rate `field κ c = ∑_{(y, y')} κ c^{ỹ} (y' - y)`.
Its kinetic E-graph (`kineticGraph`), with the kinetic-order complexes as vertex positions, is
the fictitious network of the source; its stoichiometric subspace is the kinetic-order subspace
`S̃` (`kineticOrderSubspace`), and its complex balance is the complex balance of the generalized
system. The positive complex-balanced states form the set `Z̃` of all complex balancing
equilibria (`complexBalancingEquilibria`).

A generalized chemical reaction network with arbitrary kinetic orders (`KineticOrderNetwork n V`)
attaches to each complex a kinetic-order complex `kineticOrder` that need not be injective. It has
its own kinetic-order subspace and set of vertex-balancing equilibria (`balancingEquilibria`). A
generalized chemical reaction network is the special case of pairwise distinct kinetic-order
complexes (`toKineticOrderNetwork`), with the same kinetic-order subspace and the same equilibria.

## Main results

Every result below except `kineticOrderSubspace_eq_of_kineticComplex_eq` is for a finite set `V`
of complexes.

* `exists_pos_balanced_iff_isWeaklyReversible`: an E-graph carries positive edge weights balanced
  at every vertex exactly when it is weakly reversible.
* `field_eq_zero_of_isComplexBalanced`: complex balancing states are equilibria.
* `isWeaklyReversible_of_mem_complexBalancingEquilibria`: a network with a complex balancing
  equilibrium for some positive rate constants is weakly reversible.
* `nonempty_complexBalancingEquilibria_of_deficiency_eq_zero`: a weakly reversible network of
  kinetic deficiency zero has a complex balancing equilibrium for all positive rate constants.
* `complexBalancingEquilibria_eq`: for positive rate constants, if `c*` is a complex balancing
  equilibrium, then `Z̃ = {c > 0 | log c - log c* ∈ S̃⊥} = {c* ∘ exp ṽ | ṽ ∈ S̃⊥}`.
* `exists_rates_ne_mem_complexBalancingEquilibria`: a weakly reversible network whose
  stoichiometric subspace `S` and `S̃⊥` share a nonzero sign vector has positive rate constants
  for which some stoichiometric compatibility class holds two distinct complex balancing
  equilibria.
* `subsingleton_complexBalancingEquilibria_of_signVectors_eq`: if `S` and `S̃` have the same sign
  vectors, then for positive rate constants each coset `c' + S` holds at most one complex
  balancing equilibrium.
* `kineticOrderSubspace_eq_of_kineticComplex_eq`, for every set `V` of complexes: classical mass
  action gives `S̃ = S`.
* `existsUnique_complexBalancingEquilibrium_of_kineticOrderSubspace_eq`: if `S̃ = S`, the analogue
  of Horn and Jackson's statement holds: for positive rate constants, once there is a complex
  balancing equilibrium, each class `c' + S` with `c'` positive holds exactly one.

The existence part of the source's main theorem (Theorem 3.10), and the existence and uniqueness
statement for arbitrary kinetic orders, are stated in
`WantedExt.Biology.Dynamics.GeneralizedMassActionWanted`.

## Implementation notes

* The source asks for nonnegative complexes and kinetic-order complexes and for every complex to
  lie in some reaction; nothing proved here needs these assumptions, so they are not part of the
  structure. The results thus cover more networks than the source's, and each Source line says
  which part is derived here.
* Weak reversibility is that of the reaction network of the E-graph with the complexes as
  positions; for finite `V` it passes to the kinetic E-graph, which has the same edges
  (`isWeaklyReversible_kineticGraph`).
* The deficiencies of the source, for weakly reversible networks, are the E-graph deficiencies
  `m - l - s` of the two E-graphs; the source's definitions through `dim (ker Y ∩ im A)` and its
  Proposition 2.19 relating the two are not formalized.
* The description of `Z̃` uses `globalStability` for the kinetic E-graph, and the existence at
  kinetic deficiency zero uses `forall_exists_isComplexBalanced_iff`.
* The analogue of Horn and Jackson's statement for `S̃ = S` uses Birch's theorem
  (`exists_pos_sub_mem_log_orthogonal`). The source credits the classical results of its
  Section 2.1, Theorem 2.11 among them, to Horn, Jackson and Feinberg (p. 4).

## References

* [S. Müller and G. Regensburger, *Generalized mass action systems: Complex balancing equilibria
  and sign vectors of the stoichiometric and kinetic-order subspaces* (arXiv:1209.6488v1,
  Sections 2.2 and 3)][mueller2012generalized]
* [G. Craciun, S. Müller, C. Pantea and P. Y. Yu, *A generalization of Birch's theorem and
  vertex-balanced steady states for generalized mass-action systems* (arXiv:1802.06919v3,
  Sections 2 and 3)][craciun2019generalization]
-/

public section

open Finset

namespace Domains.Biology.Dynamics.GeneralizedMassAction

open Domains.Biology.Dynamics.ComplexBalancedGLV
open MathlibExt.Biology.Dynamics (RealExponentNetwork)

variable {n : ℕ} {V : Type*}

/-! ### Balanced edge weights and weak reversibility -/

section Balanced

variable [DecidableEq V]

/-- For weights `J` balanced at every vertex of the edge set `s`, the weighted sums of any
vertex function over the heads and over the tails of the edges agree. -/
private theorem sum_smul_snd_eq_sum_smul_fst [Finite V] {M : Type*} [AddCommMonoid M]
    [Module ℝ M] (s : Finset (V × V)) (J : V × V → ℝ)
    (h : ∀ v, ∑ e ∈ s.filter (fun e => e.1 = v), J e = ∑ e ∈ s.filter (fun e => e.2 = v), J e)
    (g : V → M) : ∑ e ∈ s, J e • g e.2 = ∑ e ∈ s, J e • g e.1 := by
  have := Fintype.ofFinite V
  have key : ∀ (p : V × V → V) (v : V),
      ∑ e ∈ s.filter (fun e => p e = v), J e • g (p e) =
        (∑ e ∈ s.filter (fun e => p e = v), J e) • g v := by
    intro p v
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2]
  rw [← Finset.sum_fiberwise s (fun e => e.2) (fun e => J e • g e.2),
    ← Finset.sum_fiberwise s (fun e => e.1) (fun e => J e • g e.1)]
  exact Finset.sum_congr rfl fun v _ => by
    rw [key (fun e => e.2) v, key (fun e => e.1) v, h v]

/-- The net inflow `∑_{e.2 = v} f e - ∑_{e.1 = v} f e` at the vertex `v` of weights `f` on the
edge set `s`. -/
private noncomputable def netFlow (s : Finset (V × V)) (f : V × V → ℝ) (v : V) : ℝ :=
  ∑ e ∈ s.filter (fun e => e.2 = v), f e - ∑ e ∈ s.filter (fun e => e.1 = v), f e

private theorem netFlow_add (s : Finset (V × V)) (f g : V × V → ℝ) (v : V) :
    netFlow s (f + g) v = netFlow s f v + netFlow s g v := by
  simp only [netFlow, Pi.add_apply, Finset.sum_add_distrib]
  ring

private theorem netFlow_single {s : Finset (V × V)} {e₀ : V × V} (he₀ : e₀ ∈ s) (v : V) :
    netFlow s (Pi.single e₀ 1) v = (if e₀.2 = v then 1 else 0) - if e₀.1 = v then 1 else 0 := by
  simp only [netFlow, Finset.sum_pi_single', Finset.mem_filter, he₀, true_and]

private theorem netFlow_sum {ι : Type*} (s : Finset (V × V)) (t : Finset ι) (f : ι → V × V → ℝ)
    (v : V) : netFlow s (∑ r ∈ t, f r) v = ∑ r ∈ t, netFlow s (f r) v := by
  simp only [netFlow, Finset.sum_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := s.filter (fun e => e.1 = v))]

/-- A directed path of reactions of the E-graph from the position `a` to the position `b`
carries nonnegative edge weights whose net inflow is `1` at the vertex placed at `b` and `-1` at
the vertex placed at `a` (and `0` elsewhere, or everywhere when `a = b`). -/
private theorem exists_pathFlow (G : EGraph n V) {a b : Fin n → ℝ}
    (h : Relation.ReflTransGen G.network.Reacts a b) :
    ∃ f : V × V → ℝ, (∀ e, 0 ≤ f e) ∧ ∀ v, netFlow G.edges f v =
      (if G.vertex v = b then 1 else 0) - if G.vertex v = a then 1 else 0 := by
  induction h with
  | refl => exact ⟨0, fun _ => le_rfl, fun v => by simp [netFlow]⟩
  | tail _ hbc ih =>
    obtain ⟨f, hf0, hf⟩ := ih
    obtain ⟨r, rfl, rfl⟩ := hbc
    refine ⟨f + Pi.single r.1 1, fun e => add_nonneg (hf0 e) ?_, fun v => ?_⟩
    · by_cases he : e = r.1
      · simp [he]
      · simp [he]
    · rw [netFlow_add, hf v, netFlow_single r.2]
      have h₁ : G.vertex v = G.network.src r ↔ r.1.1 = v :=
        (G.vertex_injective.eq_iff).trans eq_comm
      have h₂ : G.vertex v = G.network.prod r ↔ r.1.2 = v :=
        (G.vertex_injective.eq_iff).trans eq_comm
      simp only [h₁, h₂]
      ring

/-- **Balanced positive weights exactly on weakly reversible networks.** Let $G$ be an E-graph on
finitely many vertices $V$: a directed graph on $V$ with finitely many edges and no self-loops,
whose vertices are placed at distinct points $y_v \in \mathbb{R}^n$, read as the reaction
network with one reaction $y_v \to y_w$ for each edge $(v, w)$. There are weights $J_e > 0$ on
the edges $e$ such that at every vertex $v$ the total weight of the edges $(v, w)$ leaving $v$
equals the total weight of the edges $(u, v)$ entering $v$ exactly when the network is weakly
reversible: for every reaction $y_v \to y_w$ there is a directed path of reactions from $y_w$
back to $y_v$.

Source: [S. Müller and G. Regensburger, *Generalized mass action systems: Complex balancing
equilibria and sign vectors of the stoichiometric and kinetic-order subspaces*
(arXiv:1209.6488v1, Lemma 3.3, p. 11)][mueller2012generalized], stated there for chemical
reaction networks, whose complexes are nonnegative and each lie in some reaction, with the
balance written as $\sum_{y \to y'} k_{y \to y'} (\omega_{y'} - \omega_y) = 0$ for the unit
vectors $\omega_y$; positions with negative coordinates and vertices on no edge are derived
here. -/
theorem exists_pos_balanced_iff_isWeaklyReversible [Finite V] (G : EGraph n V) :
    (∃ J : V × V → ℝ, (∀ e ∈ G.edges, 0 < J e) ∧ ∀ v,
      ∑ e ∈ G.edges.filter (fun e => e.1 = v), J e =
        ∑ e ∈ G.edges.filter (fun e => e.2 = v), J e) ↔
      G.network.IsWeaklyReversible := by
  classical
  constructor
  · rintro ⟨J, hJ, hbal⟩ r
    by_contra hr
    -- the positions reachable from the product of `r`, and their indicator on the vertices
    let R : Set (Fin n → ℝ) := {p | Relation.ReflTransGen G.network.Reacts (G.network.prod r) p}
    let g : V → ℝ := fun v => if G.vertex v ∈ R then 1 else 0
    have hswap := sum_smul_snd_eq_sum_smul_fst G.edges J hbal g
    simp only [smul_eq_mul] at hswap
    have hnn : ∀ e ∈ G.edges, 0 ≤ J e * (g e.2 - g e.1) := by
      intro e he
      by_cases h₁ : G.vertex e.1 ∈ R
      · have h₂ : G.vertex e.2 ∈ R := Relation.ReflTransGen.tail h₁ ⟨⟨e, he⟩, rfl, rfl⟩
        simp [g, h₁, h₂]
      · have hg : 0 ≤ g e.2 := by
          simp only [g]
          split_ifs <;> norm_num
        simp only [g, h₁, ↓reduceIte, sub_zero] at hg ⊢
        exact mul_nonneg (hJ e he).le hg
    have hpos : 0 < ∑ e ∈ G.edges, J e * (g e.2 - g e.1) := by
      refine Finset.sum_pos' hnn ⟨r.1, r.2, ?_⟩
      have h₂ : G.vertex r.1.2 ∈ R := Relation.ReflTransGen.refl
      have h₁ : G.vertex r.1.1 ∉ R := hr
      simp [g, h₁, h₂, hJ r.1 r.2]
    have hzero : ∑ e ∈ G.edges, J e * (g e.2 - g e.1) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
    exact hpos.ne' hzero
  · intro hwr
    -- each reaction closes a directed cycle carrying balanced weights
    have hcyc : ∀ r : G.edges, ∃ f : V × V → ℝ, (∀ e, 0 ≤ f e) ∧ 1 ≤ f r.1 ∧
        ∀ v, netFlow G.edges f v = 0 := by
      intro r
      obtain ⟨f, hf0, hf⟩ := exists_pathFlow G (hwr r)
      refine ⟨f + Pi.single r.1 1, fun e => add_nonneg (hf0 e) ?_, ?_, fun v => ?_⟩
      · by_cases he : e = r.1
        · simp [he]
        · simp [he]
      · simpa using hf0 r.1
      · rw [netFlow_add, hf v, netFlow_single r.2]
        have h₁ : G.vertex v = G.network.src r ↔ r.1.1 = v :=
          (G.vertex_injective.eq_iff).trans eq_comm
        have h₂ : G.vertex v = G.network.prod r ↔ r.1.2 = v :=
          (G.vertex_injective.eq_iff).trans eq_comm
        simp only [h₁, h₂]
        ring
    choose f hf0 hf1 hf using hcyc
    refine ⟨∑ r, f r, fun e he => ?_, fun v => ?_⟩
    · rw [Finset.sum_apply]
      calc (0 : ℝ) < 1 := one_pos
        _ ≤ f ⟨e, he⟩ e := hf1 ⟨e, he⟩
        _ ≤ ∑ r, f r e :=
          Finset.single_le_sum (fun r _ => hf0 r e) (Finset.mem_univ _)
    · have h := netFlow_sum G.edges Finset.univ f v
      simp only [hf, Finset.sum_const_zero] at h
      simp only [netFlow] at h
      linarith

end Balanced

/-! ### Generalized chemical reaction networks -/

/-- **Generalized chemical reaction network.** For $n$ species, a generalized chemical reaction
network on a set $V$ of complexes is a directed graph on $V$ with finitely many edges and no
self-loops, whose edges $(v, w)$ are the reactions, together with two injective maps
$V \to \mathbb{R}^n$: the complex $y_v$ of each $v$ (its stoichiometric coefficients) and its
kinetic-order complex $\tilde y_v$ (the powers to which the rates of the reactions leaving $v$
raise the concentrations).

Source: introduced here, for the generalized chemical reaction networks of [S. Müller and
G. Regensburger, *Generalized mass action systems: Complex balancing equilibria and sign vectors
of the stoichiometric and kinetic-order subspaces* (arXiv:1209.6488v1, Definitions 2.1 and 2.12,
pp. 3 and 7)][mueller2012generalized], which are defined there with finitely many nonnegative
complexes, pairwise distinct nonnegative kinetic-order complexes and every complex in some
reaction. The kinetic-order complexes are pairwise distinct here as in that definition; the other
conditions are not imposed. -/
structure GeneralizedReactionNetwork (n : ℕ) (V : Type*) extends EGraph n V where
  /-- The kinetic-order complex $\tilde y_v \in \mathbb{R}^n$ attached to each complex $v$ of a
  generalized chemical reaction network. -/
  kineticComplex : V → Fin n → ℝ
  kineticComplex_injective : Function.Injective kineticComplex

namespace GeneralizedReactionNetwork

variable (N : GeneralizedReactionNetwork n V)

/-- **Kinetic E-graph of a generalized chemical reaction network.** For a generalized chemical
reaction network with kinetic-order complexes $\tilde y_v$, its kinetic E-graph (a directed graph
whose vertices are placed at distinct points of $\mathbb{R}^n$) has the same vertices and edges,
with each vertex $v$ placed at $\tilde y_v$.

Source: introduced here, for the fictitious network of [S. Müller and
G. Regensburger, *Generalized mass action systems: Complex balancing equilibria and sign vectors
of the stoichiometric and kinetic-order subspaces* (arXiv:1209.6488v1, Section 2.2,
p. 7)][mueller2012generalized], which is defined there as the chemical reaction network on the
kinetic-order complexes with the reactions $\tilde y_v \to \tilde y_w$. -/
def kineticGraph : EGraph n V where
  vertex := N.kineticComplex
  vertex_injective := N.kineticComplex_injective
  edges := N.edges
  fst_ne_snd := N.fst_ne_snd

-- Unfolds `kineticGraph`: its positions are the kinetic-order complexes.
theorem kineticGraph_vertex : N.kineticGraph.vertex = N.kineticComplex := by
  rw [kineticGraph]

-- Unfolds `kineticGraph`: its edges are the reactions.
theorem kineticGraph_edges : N.kineticGraph.edges = N.edges := by
  rw [kineticGraph]

/-- **Kinetic-order subspace.** For a generalized chemical reaction network with kinetic-order
complexes $\tilde y_v \in \mathbb{R}^n$, the kinetic-order subspace is the span
$\tilde S \subseteq \mathbb{R}^n$ of the differences $\tilde y_w - \tilde y_v$ over the
reactions $(v, w)$.

Source: introduced here, for the kinetic-order subspace of [S. Müller and G. Regensburger,
*Generalized mass action systems: Complex balancing equilibria and sign vectors of the
stoichiometric and kinetic-order subspaces* (arXiv:1209.6488v1, Definition 2.13,
p. 7)][mueller2012generalized], which is defined there for networks with nonnegative complexes
and kinetic-order complexes in which every complex lies in some reaction. -/
def kineticOrderSubspace : Submodule ℝ (Fin n → ℝ) :=
  N.kineticGraph.network.stoichiometricSubspace

-- Unfolds `kineticOrderSubspace`.
theorem kineticOrderSubspace_def :
    N.kineticOrderSubspace = N.kineticGraph.network.stoichiometricSubspace := by
  rw [kineticOrderSubspace]

/-- **Species formation rate under generalized mass action kinetics.** For a generalized chemical
reaction network with complexes $y_v$ and kinetic-order complexes $\tilde y_v$ in
$\mathbb{R}^n$, rate constants $\kappa$ and $c \in \mathbb{R}^n$, the species formation rate is
$\sum_{(v, w)} \kappa_{(v, w)}\, c^{\tilde y_v} (y_w - y_v)$, summed over the reactions
$(v, w)$. Here $c^{\tilde y} = \prod_i c_i^{\tilde y_i}$ is a product of real powers:
$t^a = e^{a \ln t}$ for $t > 0$, $0^0 = 1$, $0^a = 0$ for $a \ne 0$, and
$(-t)^a = t^a \cos(a \pi)$ for $t > 0$. The generalized mass action system is the differential
equation $\dot c$ equal to this rate.

Source: introduced here, for the species formation rate of [S. Müller and G. Regensburger,
*Generalized mass action systems: Complex balancing equilibria and sign vectors of the
stoichiometric and kinetic-order subspaces* (arXiv:1209.6488v1, Definitions 2.14 and 2.15,
pp. 7–8)][mueller2012generalized], which is defined there for positive rate constants,
nonnegative $c$ and networks with nonnegative complexes and kinetic-order complexes in which
every complex lies in some reaction. -/
noncomputable def field (κ : V × V → ℝ) (c : Fin n → ℝ) : Fin n → ℝ :=
  ∑ e ∈ N.edges, (κ e * ∏ i, c i ^ N.kineticComplex e.1 i) • (N.vertex e.2 - N.vertex e.1)

-- Unfolds `field`.
theorem field_def (κ : V × V → ℝ) (c : Fin n → ℝ) : N.field κ c =
    ∑ e ∈ N.edges, (κ e * ∏ i, c i ^ N.kineticComplex e.1 i) • (N.vertex e.2 - N.vertex e.1) := by
  rw [field]

/-- **Classical mass action.** If every kinetic-order complex of a generalized chemical reaction
network equals its complex, $\tilde y_v = y_v$, then the kinetic-order subspace (the span of the
differences $\tilde y_w - \tilde y_v$) equals the stoichiometric subspace (the span of the
reaction vectors $y_w - y_v$), both spans taken over the reactions $(v, w)$.

Source: [S. Müller and G. Regensburger, *Generalized mass action systems: Complex balancing
equilibria and sign vectors of the stoichiometric and kinetic-order subspaces*
(arXiv:1209.6488v1, p. 11)][mueller2012generalized], stated there for classical mass action
systems, whose complexes are nonnegative and each lie in some reaction; the other networks are
derived here. -/
theorem kineticOrderSubspace_eq_of_kineticComplex_eq (h : N.kineticComplex = N.vertex) :
    N.kineticOrderSubspace = N.network.stoichiometricSubspace := by
  simp only [kineticOrderSubspace, kineticGraph, EGraph.network,
    RealExponentNetwork.stoichiometricSubspace, h]

-- Weak reversibility of the network with the complexes as positions passes to the kinetic
-- E-graph, which has the same edges.
theorem isWeaklyReversible_kineticGraph [Finite V] (hwr : N.network.IsWeaklyReversible) :
    N.kineticGraph.network.IsWeaklyReversible := by
  classical
  exact (exists_pos_balanced_iff_isWeaklyReversible N.kineticGraph).1
    ((exists_pos_balanced_iff_isWeaklyReversible N.toEGraph).2 hwr)

section

variable [DecidableEq V]

/-- **Complex balancing equilibria.** For a generalized chemical reaction network with kinetic-order
complexes $\tilde y_v \in \mathbb{R}^n$ and rate constants $\kappa$, the set $\tilde Z$ of all
complex balancing equilibria consists of the $c \in \mathbb{R}^n$ with positive coordinates at
which every complex $v$ is balanced: the sum of $\kappa_{(v, w)}\, c^{\tilde y_v}$ over the
reactions $(v, w)$ leaving $v$ equals the sum of $\kappa_{(u, v)}\, c^{\tilde y_u}$ over the
reactions $(u, v)$ entering $v$, where $c^{\tilde y} = \prod_i c_i^{\tilde y_i}$.

Source: introduced here, for the complex balancing equilibria of [S. Müller and G. Regensburger,
*Generalized mass action systems: Complex balancing equilibria and sign vectors of the
stoichiometric and kinetic-order subspaces* (arXiv:1209.6488v1, Definition 2.16,
p. 8)][mueller2012generalized], which are defined there for positive rate constants and networks
with nonnegative complexes and kinetic-order complexes in which every complex lies in some
reaction. -/
def complexBalancingEquilibria (κ : V × V → ℝ) : Set (Fin n → ℝ) :=
  {c | (∀ i, 0 < c i) ∧ N.kineticGraph.IsComplexBalanced κ c}

-- Unfolds `complexBalancingEquilibria`.
theorem mem_complexBalancingEquilibria_iff (κ : V × V → ℝ) (c : Fin n → ℝ) :
    c ∈ N.complexBalancingEquilibria κ ↔ (∀ i, 0 < c i) ∧ N.kineticGraph.IsComplexBalanced κ c :=
  Iff.rfl

/-- **Complex balancing states are equilibria.** Let a generalized chemical reaction network on
finitely many complexes have complexes $y_v$ and kinetic-order complexes $\tilde y_v$ in
$\mathbb{R}^n$, let $\kappa$ be rate constants, and let $c \in \mathbb{R}^n$ balance every
complex $v$: the sum of $\kappa_{(v, w)}\, c^{\tilde y_v}$ over the reactions $(v, w)$ leaving
$v$ equals the sum of $\kappa_{(u, v)}\, c^{\tilde y_u}$ over the reactions $(u, v)$ entering
$v$. Then the species formation rate
$\sum_{(v, w)} \kappa_{(v, w)}\, c^{\tilde y_v} (y_w - y_v)$ vanishes at $c$. Here
$c^{\tilde y} = \prod_i c_i^{\tilde y_i}$ is a product of real powers: $t^a = e^{a \ln t}$ for
$t > 0$, $0^0 = 1$, $0^a = 0$ for $a \ne 0$, and $(-t)^a = t^a \cos(a \pi)$ for $t > 0$.

Source: [S. Müller and G. Regensburger, *Generalized mass action systems: Complex balancing
equilibria and sign vectors of the stoichiometric and kinetic-order subspaces*
(arXiv:1209.6488v1, Section 2.2, p. 8)][mueller2012generalized], stated there for positive $c$,
positive rate constants and networks with nonnegative complexes and kinetic-order complexes in
which every complex lies in some reaction; the other cases are derived here. -/
theorem field_eq_zero_of_isComplexBalanced [Finite V] {κ : V × V → ℝ} {c : Fin n → ℝ}
    (h : N.kineticGraph.IsComplexBalanced κ c) : N.field κ c = 0 := by
  simp only [field, smul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.2 (sum_smul_snd_eq_sum_smul_fst N.edges _ h N.vertex)

/-- **Complex balance forces weak reversibility.** Let a generalized chemical reaction network on
finitely many complexes, with complexes $y_v$ and kinetic-order complexes $\tilde y_v$ in
$\mathbb{R}^n$, have a complex balancing equilibrium for some positive rate constants $\kappa$:
a $c \in \mathbb{R}^n$ with positive coordinates such that at every complex $v$ the sum of
$\kappa_{(v, w)}\, c^{\tilde y_v}$ over the reactions $(v, w)$ leaving $v$ equals the sum of
$\kappa_{(u, v)}\, c^{\tilde y_u}$ over the reactions $(u, v)$ entering $v$, where
$c^{\tilde y} = \prod_i c_i^{\tilde y_i}$. Then the network is weakly reversible: for every
reaction $y_v \to y_w$ there is a directed path of reactions from $y_w$ back to $y_v$.

Source: [S. Müller and G. Regensburger, *Generalized mass action systems: Complex balancing
equilibria and sign vectors of the stoichiometric and kinetic-order subspaces*
(arXiv:1209.6488v1, Proposition 2.18, p. 9)][mueller2012generalized], stated there for networks
with nonnegative complexes and kinetic-order complexes in which every complex lies in some
reaction; networks whose complexes or kinetic-order complexes have negative coordinates, or that
have complexes in no reaction, are derived here. -/
theorem isWeaklyReversible_of_mem_complexBalancingEquilibria [Finite V] {κ : V × V → ℝ}
    (hκ : ∀ e ∈ N.edges, 0 < κ e) {c : Fin n → ℝ} (hc : c ∈ N.complexBalancingEquilibria κ) :
    N.network.IsWeaklyReversible :=
  (exists_pos_balanced_iff_isWeaklyReversible N.toEGraph).1
    ⟨fun e => κ e * ∏ i, c i ^ N.kineticComplex e.1 i,
      fun e he => mul_pos (hκ e he) (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hc.1 i) _),
      hc.2⟩

/-- **Complex balancing equilibria exist at kinetic deficiency zero.** Let a generalized chemical
reaction network with $m$ complexes $y_v$ and kinetic-order complexes $\tilde y_v$ in
$\mathbb{R}^n$ be weakly reversible (for every reaction $y_v \to y_w$ there is a directed path
of reactions from $y_w$ back to $y_v$), and let its kinetic deficiency
$\tilde\delta = m - l - \dim \tilde S$ vanish, where $l$ counts the linkage classes (the
connected components of the undirected reaction graph) and $\tilde S$ is the kinetic-order
subspace, the span of the differences $\tilde y_w - \tilde y_v$ over the reactions $(v, w)$.
Then for all positive rate constants $\kappa$ there is a complex balancing equilibrium: a
$c \in \mathbb{R}^n$ with positive coordinates such that at every complex $v$ the sum of
$\kappa_{(v, w)}\, c^{\tilde y_v}$ over the reactions $(v, w)$ leaving $v$ equals the sum of
$\kappa_{(u, v)}\, c^{\tilde y_u}$ over the reactions $(u, v)$ entering $v$, where
$c^{\tilde y} = \prod_i c_i^{\tilde y_i}$.

Source: [S. Müller and G. Regensburger, *Generalized mass action systems: Complex balancing
equilibria and sign vectors of the stoichiometric and kinetic-order subspaces*
(arXiv:1209.6488v1, Propositions 2.19 and 2.20, p. 9)][mueller2012generalized], stated there for
networks with nonnegative complexes and kinetic-order complexes in which every complex lies in
some reaction, the kinetic deficiency being defined there as
$\dim(\ker \tilde Y \cap \operatorname{im} A)$, which Proposition 2.19 gives as
$m - l - \dim \tilde S$ for weakly reversible networks; networks whose complexes or
kinetic-order complexes have negative coordinates, or that have complexes in no reaction, are
derived here. -/
theorem nonempty_complexBalancingEquilibria_of_deficiency_eq_zero [Fintype V]
    (hwr : N.network.IsWeaklyReversible) (hδ : N.kineticGraph.deficiency = 0) {κ : V × V → ℝ}
    (hκ : ∀ e ∈ N.edges, 0 < κ e) : (N.complexBalancingEquilibria κ).Nonempty :=
  forall_exists_isComplexBalanced_iff.2 ⟨N.isWeaklyReversible_kineticGraph hwr, hδ⟩ κ hκ

/-- Complex balance of an E-graph at `c` makes its mass-action field vanish at `c`. -/
private theorem massActionField_eq_zero [Finite V] (G : EGraph n V) {κ : V × V → ℝ}
    {c : Fin n → ℝ} (h : G.IsComplexBalanced κ c) :
    G.network.massActionField (fun e => κ e.1) c = 0 := by
  have hsum := sum_smul_snd_eq_sum_smul_fst G.edges _ h G.vertex
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hsum
  simp only [← smul_sub] at hsum
  rw [← hsum, ← Finset.sum_coe_sort G.edges]
  rfl

/-- **Complex balancing equilibria form a log-linear set.** Let a generalized chemical reaction
network on finitely many complexes have kinetic-order complexes $\tilde y_v \in \mathbb{R}^n$
and kinetic-order subspace $\tilde S$, the span of the differences $\tilde y_w - \tilde y_v$
over the reactions $(v, w)$. Let $\kappa$ be positive rate constants and let $c^*$ be a complex
balancing equilibrium: a $c \in \mathbb{R}^n$ with positive coordinates such that at every
complex $v$ the sum of $\kappa_{(v, w)}\, c^{\tilde y_v}$ over the reactions $(v, w)$ leaving
$v$ equals the sum of $\kappa_{(u, v)}\, c^{\tilde y_u}$ over the reactions $(u, v)$ entering
$v$, where $c^{\tilde y} = \prod_i c_i^{\tilde y_i}$. Then the set $\tilde Z$ of all complex
balancing equilibria is $\{c \in \mathbb{R}^n_{>0} : \ln c - \ln c^* \in \tilde S^\perp\}$, and
it is also $\{c^* \circ e^{\tilde v} : \tilde v \in \tilde S^\perp\}$. Here $\tilde S^\perp$ is
the orthogonal complement for the dot product, logarithms are taken coordinatewise, and
$c^* \circ e^{\tilde v}$ has coordinates $c^*_i e^{\tilde v_i}$.

Source: [S. Müller and G. Regensburger, *Generalized mass action systems: Complex balancing
equilibria and sign vectors of the stoichiometric and kinetic-order subspaces*
(arXiv:1209.6488v1, Proposition 2.21, p. 10)][mueller2012generalized], stated there for networks
with nonnegative complexes and kinetic-order complexes in which every complex lies in some
reaction; networks whose complexes or kinetic-order complexes have negative coordinates, or that
have complexes in no reaction, are derived here. -/
theorem complexBalancingEquilibria_eq [Finite V] {κ : V × V → ℝ} (hκ : ∀ e ∈ N.edges, 0 < κ e)
    {cstar : Fin n → ℝ} (hcstar : cstar ∈ N.complexBalancingEquilibria κ) :
    N.complexBalancingEquilibria κ = {c | (∀ i, 0 < c i) ∧
        (fun i => Real.log (c i) - Real.log (cstar i)) ∈
          N.kineticOrderSubspace.orthogonalBilin (dotProductBilin ℝ ℝ)} ∧
      N.complexBalancingEquilibria κ =
        {c | ∃ v ∈ N.kineticOrderSubspace.orthogonalBilin (dotProductBilin ℝ ℝ),
          c = fun i => cstar i * Real.exp (v i)} := by
  obtain ⟨h₁, h₂, -⟩ := globalStability (G := N.kineticGraph) hκ hcstar.1 hcstar.2
  have horth : ∀ μ : Fin n → ℝ,
      μ ∈ N.kineticOrderSubspace.orthogonalBilin (dotProductBilin ℝ ℝ) ↔
        ∀ v ∈ N.kineticGraph.network.stoichiometricSubspace, μ ⬝ᵥ v = 0 := by
    intro μ
    simp only [Submodule.mem_orthogonalBilin, dotProductBilin_apply_apply, kineticOrderSubspace,
      dotProduct_comm]
  have hfirst : N.complexBalancingEquilibria κ = {c | (∀ i, 0 < c i) ∧
      (fun i => Real.log (c i) - Real.log (cstar i)) ∈
        N.kineticOrderSubspace.orthogonalBilin (dotProductBilin ℝ ℝ)} := by
    ext c
    refine ⟨fun ⟨hc, hcb⟩ => ⟨hc, (horth _).2 ((h₁ c hc).1 ?_)⟩,
      fun ⟨hc, hlog⟩ => ⟨hc, (h₂ c hc ((h₁ c hc).2 ((horth _).1 hlog))).1⟩⟩
    funext k
    simp [EGraph.glvField, massActionField_eq_zero _ hcb]
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  ext c
  constructor
  · rintro ⟨hc, hlog⟩
    refine ⟨_, hlog, funext fun i => ?_⟩
    rw [Real.exp_sub, Real.exp_log (hc i), Real.exp_log (hcstar.1 i)]
    field_simp [(hcstar.1 i).ne']
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fun i => mul_pos (hcstar.1 i) (Real.exp_pos _), ?_⟩
    convert hv using 1
    funext i
    rw [Real.log_mul (hcstar.1 i).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring

/-- **Rate constants with two complex balancing equilibria in one class.** Let a generalized
chemical reaction network on finitely many complexes, with complexes $y_v$ and kinetic-order
complexes $\tilde y_v$ in $\mathbb{R}^n$, be weakly reversible: for every reaction $y_v \to y_w$
there is a directed path of reactions from $y_w$ back to $y_v$. Let $S$ be its stoichiometric
subspace (the span of the reaction vectors $y_w - y_v$) and $\tilde S$ its kinetic-order
subspace (the span of the differences $\tilde y_w - \tilde y_v$), and suppose
$\sigma(S) \cap \sigma(\tilde S^\perp) \ne \{0\}$, where $\tilde S^\perp$ is the orthogonal
complement of $\tilde S$ for the dot product and $\sigma(U)$ is the set of sign vectors
(coordinatewise signs) of the vectors of a subspace $U$. Then for some positive rate constants
$\kappa$ there are a $c' \in \mathbb{R}^n$ with positive coordinates and two distinct complex
balancing equilibria in $c' + S$, a complex balancing equilibrium being a $c \in \mathbb{R}^n$
with positive coordinates such that at every complex $v$ the sum of
$\kappa_{(v, w)}\, c^{\tilde y_v}$ over the reactions $(v, w)$ leaving $v$ equals the sum of
$\kappa_{(u, v)}\, c^{\tilde y_u}$ over the reactions $(u, v)$ entering $v$, where
$c^{\tilde y} = \prod_i c_i^{\tilde y_i}$.

Source: [S. Müller and G. Regensburger, *Generalized mass action systems: Complex balancing
equilibria and sign vectors of the stoichiometric and kinetic-order subspaces*
(arXiv:1209.6488v1, Proposition 3.2, p. 11)][mueller2012generalized], stated there for networks
with nonnegative complexes and kinetic-order complexes in which every complex lies in some
reaction; networks whose complexes or kinetic-order complexes have negative coordinates, or that
have complexes in no reaction, are derived here. -/
theorem exists_rates_ne_mem_complexBalancingEquilibria [Finite V]
    (hwr : N.network.IsWeaklyReversible)
    (hσ : N.network.stoichiometricSubspace.signVectors ∩
      (N.kineticOrderSubspace.orthogonalBilin (dotProductBilin ℝ ℝ)).signVectors ≠ {0}) :
    ∃ κ : V × V → ℝ, (∀ e ∈ N.edges, 0 < κ e) ∧ ∃ c' : Fin n → ℝ, (∀ i, 0 < c' i) ∧
      ∃ c₁ ∈ N.complexBalancingEquilibria κ, ∃ c₂ ∈ N.complexBalancingEquilibria κ,
        c₁ ≠ c₂ ∧ c₁ - c' ∈ N.network.stoichiometricSubspace ∧
          c₂ - c' ∈ N.network.stoichiometricSubspace := by
  have h := mt (Submodule.forall_subsingleton_iff_signVectors_inter_eq _ _).1 hσ
  push Not at h
  obtain ⟨cstar, c', hcstar, hc', hns⟩ := h
  obtain ⟨c₁, ⟨-, h₁, v₁, hv₁, rfl⟩, c₂, ⟨-, h₂, v₂, hv₂, rfl⟩, hne⟩ := hns
  obtain ⟨J, hJ, hbal⟩ := (exists_pos_balanced_iff_isWeaklyReversible N.toEGraph).2 hwr
  have hprod : ∀ e : V × V, 0 < ∏ i, cstar i ^ N.kineticComplex e.1 i := fun e =>
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hcstar i) _
  let κ : V × V → ℝ := fun e => J e / ∏ i, cstar i ^ N.kineticComplex e.1 i
  have hκ : ∀ e ∈ N.edges, 0 < κ e := fun e he => div_pos (hJ e he) (hprod e)
  have hterm : ∀ e, κ e * ∏ i, cstar i ^ N.kineticComplex e.1 i = J e := fun e =>
    div_mul_cancel₀ _ (hprod e).ne'
  have hcb : cstar ∈ N.complexBalancingEquilibria κ := by
    refine ⟨hcstar, fun v => ?_⟩
    have := hbal v
    simp only [kineticGraph]
    simpa only [hterm] using this
  have hZ := (N.complexBalancingEquilibria_eq hκ hcb).2
  refine ⟨κ, hκ, c', hc', _, ?_, _, ?_, hne, h₁, h₂⟩
  · rw [hZ]
    exact ⟨v₁, hv₁, rfl⟩
  · rw [hZ]
    exact ⟨v₂, hv₂, rfl⟩

/-- **At most one complex balancing equilibrium per class under equal sign vectors.** Let a
generalized chemical reaction network on finitely many complexes, with complexes $y_v$ and
kinetic-order complexes $\tilde y_v$ in $\mathbb{R}^n$, have stoichiometric subspace $S$ (the
span of the reaction vectors $y_w - y_v$) and kinetic-order subspace $\tilde S$ (the span of the
differences $\tilde y_w - \tilde y_v$) with $\sigma(S) = \sigma(\tilde S)$, where $\sigma(U)$ is
the set of sign vectors (coordinatewise signs) of the vectors of a subspace $U$. Then for all
positive rate constants $\kappa$ and every $c' \in \mathbb{R}^n$, at most one complex balancing
equilibrium lies in $c' + S$, a complex balancing equilibrium being a $c \in \mathbb{R}^n$ with
positive coordinates such that at every complex $v$ the sum of
$\kappa_{(v, w)}\, c^{\tilde y_v}$ over the reactions $(v, w)$ leaving $v$ equals the sum of
$\kappa_{(u, v)}\, c^{\tilde y_u}$ over the reactions $(u, v)$ entering $v$, where
$c^{\tilde y} = \prod_i c_i^{\tilde y_i}$.

Source: [S. Müller and G. Regensburger, *Generalized mass action systems: Complex balancing
equilibria and sign vectors of the stoichiometric and kinetic-order subspaces*
(arXiv:1209.6488v1, p. 11)][mueller2012generalized], stated there for the stoichiometric
compatibility classes of positive $c'$ and for networks with nonnegative complexes and
kinetic-order complexes in which every complex lies in some reaction; the other cosets
$c' + S$ and the other networks are derived here. -/
theorem subsingleton_complexBalancingEquilibria_of_signVectors_eq [Finite V] {κ : V × V → ℝ}
    (hκ : ∀ e ∈ N.edges, 0 < κ e)
    (hσ : N.network.stoichiometricSubspace.signVectors = N.kineticOrderSubspace.signVectors)
    (c' : Fin n → ℝ) :
    {c | c ∈ N.complexBalancingEquilibria κ ∧
      c - c' ∈ N.network.stoichiometricSubspace}.Subsingleton := by
  rintro c₁ ⟨hc₁, h₁⟩ c₂ ⟨hc₂, h₂⟩
  have h0 : N.network.stoichiometricSubspace.signVectors ∩
      (N.kineticOrderSubspace.orthogonalBilin (dotProductBilin ℝ ℝ)).signVectors = {0} := by
    rw [hσ]
    exact N.kineticOrderSubspace.signVectors_inter_signVectors_orthogonalBilin
  have huniq := (Submodule.forall_subsingleton_iff_signVectors_inter_eq _ _).2 h0 c₁ c₁
    hc₁.1 hc₁.1
  have hZ := (N.complexBalancingEquilibria_eq hκ hc₁).2
  rw [hZ] at hc₂
  obtain ⟨v₂, hv₂, hc₂eq⟩ := hc₂
  refine huniq ⟨fun i => (hc₁.1 i).le, by simp, 0, Submodule.zero_mem _, by simp⟩
    ⟨?_, ?_, v₂, hv₂, hc₂eq⟩
  · rw [hc₂eq]
    exact fun i => (mul_pos (hc₁.1 i) (Real.exp_pos _)).le
  · have := Submodule.sub_mem _ h₂ h₁
    rwa [sub_sub_sub_cancel_right] at this

/-- **One complex balancing equilibrium per class when the two subspaces agree.** Let a generalized
chemical reaction network on finitely many complexes, with complexes $y_v$ and kinetic-order
complexes $\tilde y_v$ in $\mathbb{R}^n$, have stoichiometric subspace $S$ (the span of the
reaction vectors $y_w - y_v$) equal to its kinetic-order subspace (the span of the differences
$\tilde y_w - \tilde y_v$), as for classical mass action, $\tilde y = y$. If, for positive rate
constants $\kappa$, it has a complex balancing equilibrium, then for every $c' \in \mathbb{R}^n$
with positive coordinates exactly one complex balancing equilibrium lies in $c' + S$, a complex
balancing equilibrium being a $c \in \mathbb{R}^n$ with positive coordinates such that at every
complex $v$ the sum of $\kappa_{(v, w)}\, c^{\tilde y_v}$ over the reactions $(v, w)$ leaving
$v$ equals the sum of $\kappa_{(u, v)}\, c^{\tilde y_u}$ over the reactions $(u, v)$ entering
$v$, where $c^{\tilde y} = \prod_i c_i^{\tilde y_i}$.

Source: derived here; for mass action systems it is [S. Müller and G. Regensburger, *Generalized
mass action systems: Complex balancing equilibria and sign vectors of the stoichiometric and
kinetic-order subspaces* (arXiv:1209.6488v1, Theorem 2.11, p. 6)][mueller2012generalized]. -/
theorem existsUnique_complexBalancingEquilibrium_of_kineticOrderSubspace_eq [Finite V]
    {κ : V × V → ℝ}
    (hκ : ∀ e ∈ N.edges, 0 < κ e) (hS : N.kineticOrderSubspace = N.network.stoichiometricSubspace)
    (hZ : (N.complexBalancingEquilibria κ).Nonempty) {c' : Fin n → ℝ} (hc' : ∀ i, 0 < c' i) :
    ∃! c, c ∈ N.complexBalancingEquilibria κ ∧ c - c' ∈ N.network.stoichiometricSubspace := by
  obtain ⟨cstar, hcstar⟩ := hZ
  obtain ⟨c, hc, hcS, hlog⟩ :=
    MathlibExt.Biology.Dynamics.ComplexBalanced.exists_pos_sub_mem_log_orthogonal
      N.network.stoichiometricSubspace hcstar.1 hc'
  have hcZ : c ∈ N.complexBalancingEquilibria κ := by
    rw [(N.complexBalancingEquilibria_eq hκ hcstar).1]
    refine ⟨hc, ?_⟩
    simp only [Submodule.mem_orthogonalBilin, dotProductBilin_apply_apply, hS]
    intro v hv
    rw [dotProduct_comm]
    exact hlog v hv
  refine ⟨c, ⟨hcZ, hcS⟩, fun d hd => ?_⟩
  exact N.subsingleton_complexBalancingEquilibria_of_signVectors_eq hκ (by rw [hS]) c' hd
    ⟨hcZ, hcS⟩

end

end GeneralizedReactionNetwork

/-! ### Networks whose kinetic-order complexes may repeat -/

/-- **Generalized chemical reaction network with arbitrary kinetic orders.** For $n$ species, a
generalized chemical reaction network with arbitrary kinetic orders on a set $V$ of complexes is a
directed graph on $V$ with finitely many edges and no self-loops, whose edges $(v, w)$ are the
reactions, together with an injective map $V \to \mathbb{R}^n$, giving the complex $y_v$ of each
$v$, and a map $V \to \mathbb{R}^n$, not necessarily injective, giving its kinetic-order complex
$\tilde y_v$.

Source: introduced here, for the generalized mass action systems of the ATLAS roadmap page
*Sign-vector criterion for unique complex balancing equilibria of generalized mass action
systems*, whose kinetic-order complexes are arbitrary vectors of $\mathbb{R}^n$, and for the
generalized reaction networks of [G. Craciun, S. Müller, C. Pantea and P. Y. Yu, *A generalization
of Birch's theorem and vertex-balanced steady states for generalized mass-action systems*
(arXiv:1802.06919v3, Definition 2.1 and the remarks after it, p. 4)][craciun2019generalization],
whose maps to complexes and to kinetic-order complexes need not be injective; here the complexes
are pairwise distinct. -/
structure KineticOrderNetwork (n : ℕ) (V : Type*) extends EGraph n V where
  /-- The kinetic-order complex $\tilde y_v \in \mathbb{R}^n$ attached to each complex $v$ of a
  generalized chemical reaction network with arbitrary kinetic orders. -/
  kineticOrder : V → Fin n → ℝ

namespace KineticOrderNetwork

variable (N : KineticOrderNetwork n V)

/-- **Kinetic-order subspace for arbitrary kinetic orders.** For a generalized chemical reaction
network with arbitrary kinetic orders and kinetic-order complexes $\tilde y_v \in \mathbb{R}^n$,
the kinetic-order subspace is the span $\tilde S \subseteq \mathbb{R}^n$ of the differences
$\tilde y_w - \tilde y_v$ over the reactions $(v, w)$.

Source: introduced here, for the kinetic-order subspace of [G. Craciun, S. Müller, C. Pantea and
P. Y. Yu, *A generalization of Birch's theorem and vertex-balanced steady states for generalized
mass-action systems* (arXiv:1802.06919v3, p. 7)][craciun2019generalization], which is defined there
for networks in which every complex is the source of some reaction. -/
def kineticOrderSubspace : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range fun e : N.edges => N.kineticOrder e.1.2 - N.kineticOrder e.1.1)

-- Unfolds `kineticOrderSubspace`.
theorem kineticOrderSubspace_def : N.kineticOrderSubspace = Submodule.span ℝ
    (Set.range fun e : N.edges => N.kineticOrder e.1.2 - N.kineticOrder e.1.1) := by
  rw [kineticOrderSubspace]

section

variable [DecidableEq V]

/-- **Vertex-balancing equilibria.** For a generalized chemical reaction network with arbitrary
kinetic orders, kinetic-order complexes $\tilde y_v \in \mathbb{R}^n$ and rate constants
$\kappa$, the set $\tilde Z$ of all vertex-balancing equilibria consists of the
$c \in \mathbb{R}^n$ with positive coordinates at which every complex $v$ is balanced: the sum of
$\kappa_{(v, w)}\, c^{\tilde y_v}$ over the reactions $(v, w)$ leaving $v$ equals the sum of
$\kappa_{(u, v)}\, c^{\tilde y_u}$ over the reactions $(u, v)$ entering $v$, where
$c^{\tilde y} = \prod_i c_i^{\tilde y_i}$.

Source: introduced here, for the vertex-balanced steady states of [G. Craciun, S. Müller,
C. Pantea and P. Y. Yu, *A generalization of Birch's theorem and vertex-balanced steady states for
generalized mass-action systems* (arXiv:1802.06919v3, Definition 3.1 and Eq. (12),
p. 10)][craciun2019generalization], which are defined there for positive rate constants. -/
def balancingEquilibria (κ : V × V → ℝ) : Set (Fin n → ℝ) :=
  {c | (∀ i, 0 < c i) ∧ ∀ v,
    ∑ e ∈ N.edges.filter (fun e => e.1 = v), κ e * ∏ i, c i ^ N.kineticOrder e.1 i =
      ∑ e ∈ N.edges.filter (fun e => e.2 = v), κ e * ∏ i, c i ^ N.kineticOrder e.1 i}

-- Unfolds `balancingEquilibria`.
theorem mem_balancingEquilibria_iff (κ : V × V → ℝ) (c : Fin n → ℝ) :
    c ∈ N.balancingEquilibria κ ↔ (∀ i, 0 < c i) ∧ ∀ v,
      ∑ e ∈ N.edges.filter (fun e => e.1 = v), κ e * ∏ i, c i ^ N.kineticOrder e.1 i =
        ∑ e ∈ N.edges.filter (fun e => e.2 = v), κ e * ∏ i, c i ^ N.kineticOrder e.1 i :=
  Iff.rfl

end

end KineticOrderNetwork

namespace GeneralizedReactionNetwork

variable (N : GeneralizedReactionNetwork n V)

/-- **A generalized chemical reaction network as one with arbitrary kinetic orders.** A
generalized chemical reaction network, whose kinetic-order complexes are pairwise distinct, gives
the generalized chemical reaction network with arbitrary kinetic orders that has the same
complexes, reactions and kinetic-order complexes.

Source: derived here. -/
def toKineticOrderNetwork : KineticOrderNetwork n V where
  toEGraph := N.toEGraph
  kineticOrder := N.kineticComplex

-- Unfolds `toKineticOrderNetwork`: the same E-graph of complexes and reactions.
theorem toKineticOrderNetwork_toEGraph : N.toKineticOrderNetwork.toEGraph = N.toEGraph := by
  rw [toKineticOrderNetwork]

-- Unfolds `toKineticOrderNetwork`: the same kinetic-order complexes.
theorem toKineticOrderNetwork_kineticOrder :
    N.toKineticOrderNetwork.kineticOrder = N.kineticComplex := by
  rw [toKineticOrderNetwork]

-- The kinetic-order subspace is unchanged.
theorem toKineticOrderNetwork_kineticOrderSubspace :
    N.toKineticOrderNetwork.kineticOrderSubspace = N.kineticOrderSubspace := by
  unfold toKineticOrderNetwork KineticOrderNetwork.kineticOrderSubspace kineticOrderSubspace
    kineticGraph EGraph.network RealExponentNetwork.stoichiometricSubspace
    RealExponentNetwork.reactionVector
  rfl

-- The vertex-balancing equilibria are the complex balancing equilibria.
theorem toKineticOrderNetwork_balancingEquilibria [DecidableEq V] (κ : V × V → ℝ) :
    N.toKineticOrderNetwork.balancingEquilibria κ = N.complexBalancingEquilibria κ := by
  unfold toKineticOrderNetwork KineticOrderNetwork.balancingEquilibria complexBalancingEquilibria
    kineticGraph EGraph.IsComplexBalanced
  rfl

end GeneralizedReactionNetwork

end Domains.Biology.Dynamics.GeneralizedMassAction
