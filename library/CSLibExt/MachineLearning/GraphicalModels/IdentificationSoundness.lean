/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.CComponentCriterion
public import CSLibExt.MachineLearning.GraphicalModels.IdentificationAlgorithm
public import MathlibExt.Probability.FiniteWeight
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Soundness of the ID algorithm

Let `b` be a Bayesian network with a set `L` of latent nodes, `G` its latent projection onto the
observed nodes, `σ` a topological order of `G`, and `X`, `Y` disjoint sets of observed nodes. If
the identification algorithm `ADMG.ID` (Shpitser and Pearl, AAAI 2006, Fig. 3, lines 1-7)
returns an expression `e` for the effect `P_x(y)` and the observed law of `b` is strictly
positive, then `e`, evaluated against the observed law, equals `P_x(y)` at every observed
assignment. This is Theorem 5 of Shpitser and Pearl (AAAI 2006): "Whenever ID returns an
expression for P_x(y), it is correct." The effect `P_x(y)` is `BayesNet.doMarginal`: the
probability that the observed nodes of `Y` take the values `y` after `do(X = x)` on the observed
nodes of `X`, the latent nodes summed out, with `x` and `y` read off one full observed
assignment.

## Main definitions

* `BayesNet.doMarginal L X Y v` (defined with `observedLaw` and `qFactor` in
  `CComponentFactorization`): the effect `P_x(y)` at the observed assignment `v`.

## Main results

* `BayesNet.ID_sound`: soundness of `ADMG.ID` for every finite network with latent set `L`.
* `BayesNet.ID_sound_of_mem_tianClass`: the same on `BayesNet.tianClass L G`, the networks
  whose latent projection is `G`, whose observed law is strictly positive, and in which no
  latent node is a descendant of an observed node (Tian and Pearl's 2002 semi-Markovian
  hypothesis, which the exogenous background variables of the AAAI 2006 source satisfy);
  `BayesNet.ID_sound` needs no such hypothesis at all.
* `BayesNet.identifiedOn_doMarginal_of_ID_eq_ok`: a successful run of `ADMG.ID` identifies
  `P_x(y)` from the observed law on that class (`IdentifiedOn`).
* `BayesNet.idRec_sound`: the invariant behind these results: a call of `ADMG.idRec` on a vertex
  set `D` whose current law evaluates to the Q-factor `Q[D]` returns an expression for
  `Σ_{(D ∖ X) ∖ Y} Q[D ∖ X]`, the effect of `do(X)` on `Y` in the sub-model on `D`.
* The line identities `BayesNet.marginal_qFactor_restrict` (lines 2 and 3),
  `BayesNet.qFactor_eq_prod_cComponentsIn` (line 4) and `BayesNet.condChain_eval_qFactor`
  (lines 6 and 7), and `BayesNet.doMarginal_eq_marginal_qFactor`, which writes `P_x(y)` as
  `Σ_{(V ∖ X) ∖ Y} Q[V ∖ X]`.
* `IdExpr.eval_prodList` and `ADMG.condChain_eval`: how the products and conditional chains
  that ID returns evaluate.

## Hypotheses and scope

* `σ` is a topological order of the latent projection (the source's `π`), `X` and `Y` are
  disjoint (part of the source's definition of the effect, Definition 2), and the observed law is
  strictly positive at every assignment. The source (p. 1220) does not assume a positive law; it
  asks for two conditions instead: every conditioning event it uses has positive probability, and
  `P(x | Pa(X) ∖ X) > 0` for every action `do(x)` it considers, without which `P_x` is not well
  defined. Strict positivity of the observed law implies both, so the hypothesis here is
  stronger. Without positivity, or without a topological order, the conclusion fails. For the
  chain `X → Y` in which `X` is constant, `ADMG.ID` returns `P(y | x)`, which evaluates to `0`
  (real division by `0`) at the other value of `X`, while `P_x(y)` is the table entry of `Y` at
  `x`, which need not be `0`. For the chain `X → Y` with a fair `X` and `σ` listing `Y` before
  `X`, line 6 returns `P(y)` in place of `P(y | x)`, which differs from `P_x(y)` whenever `Y`
  depends on `X`.
* All variables, latent or observed, take values in one finite type `α`; the source allows a
  finite domain for each variable.
* `BayesNet.ID_sound` holds for every finite network with latent set `L` whose latent projection
  is the input graph, with no semi-Markovian hypothesis. `BayesNet.ID_sound_of_mem_tianClass`
  specializes it to `tianClass`, whose extra condition (no latent node a descendant of an
  observed node) is Tian and Pearl's 2002 semi-Markovian hypothesis (AAAI-02, p. 569). The
  models of the AAAI 2006 source satisfy it, since their unobservable variables, distributed by
  `P(U)`, are not determined by any other variable (p. 1220). The stronger normal form in which
  each latent node is a root with exactly two observed children is the convention of Tian and
  Pearl's technical report R-290-L (p. 6), not of the AAAI 2006 source.
* Failure outputs carry no claim. When `ADMG.ID` returns `.error (F, F')` (line 5), nothing is
  stated: neither that `(F, F')` is a hedge nor that `P_x(y)` is not identified. Completeness
  (Theorem 6 and Corollary 2 of the source) is not formalized; the test file shows a run that
  fails on the bow graph.

## Proof route

Every line is justified by c-component (Q-factor) factorization alone, through the identities of
`CComponentFactorization` (Tian and Pearl 2002, and Lemmas 3 and 4 of its companion technical
report R-290-L); no rule of the do-calculus is used. The source proves line 3 (Lemma 6) by rule 3
of the do-calculus; here line 3 is the ancestral marginalization
`BayesNet.marginal_qFactor_of_ancestral` inside `D ∖ X`.

## References

* I. Shpitser and J. Pearl, *Identification of Joint Interventional Distributions in Recursive
  Semi-Markovian Causal Models*, Proceedings of the Twenty-First National Conference on
  Artificial Intelligence (AAAI-06), AAAI Press (2006), 1219–1226. Locators in this file use the
  numbering of these proceedings. The result is Theorem 5 (p. 1225) with Lemmas 3–8 (p. 1224):
  Lemma 3 (termination), Lemma 4 (line 4), Lemma 5 (line 2), Lemma 6 (line 3), Lemma 7 (line 6)
  and Lemma 8 (line 7); the proof of Theorem 5 adds the base case of line 1. The causal model,
  finite domains, the positivity convention and the submodel `M_x` are set out in prose on
  pp. 1220–1221; Definition 2 (p. 1221) defines the identifiability of an effect, and Theorem 2
  (p. 1221) is the bow arc graph. The UCLA Cognitive Systems Laboratory technical report R-327
  of the same paper numbers differently: its Definitions 1–3 are the causal model, the submodel
  and identifiability, its Theorem 1 is the bow arc graph, and its Lemmas 2–6 (pp. 5–6) cover
  termination and lines 4, 2, 3 and 7, with line 6 in the proof of Theorem 5. Fig. 3 and
  Theorem 5 agree in both.
* I. Shpitser and J. Pearl, *Identification of Conditional Interventional Distributions*,
  Proceedings of the Twenty-Second Conference on Uncertainty in Artificial Intelligence
  (UAI-06), AUAI Press (2006), 437–444; technical report R-329. Section 4 (pp. 3–4) restates the
  result without proof; Sections 1–3 supply only notation, the positivity convention and the
  definition of identifiability.
* J. Tian and J. Pearl, *A General Identification Condition for Causal Effects*, Proceedings of
  the Eighteenth National Conference on Artificial Intelligence (AAAI-02), AAAI Press (2002),
  567–573, with its companion technical report R-290-L, for the Q-factor identities.
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels

namespace IdExpr

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]

/-- **Evaluating a product of ID expressions.** For finite types `V` and `α` and a real-valued
weight `p` on the assignments `x : V → α`, the product `IdExpr.prodList l` of a list `l` of
expressions evaluates at `x` to the product of the evaluations at `x` of the members of `l` (the
empty product being `1`). -/
theorem eval_prodList (p : (V → α) → ℝ) (l : List (IdExpr V)) (x : V → α) :
    (IdExpr.prodList l).eval p x = (l.map fun e => e.eval p x).prod := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      change e.eval p x * (prodList l).eval p x = _
      rw [ih, List.map_cons, List.prod_cons]

end IdExpr

namespace ADMG

open MetaMathlibExt.FiniteWeight

universe u

variable {V : Type*} [Fintype V] [DecidableEq V] (G : ADMG V)
  (σ : V ≃ Fin (Fintype.card V))

/-! ### Evaluating the outputs of lines 4, 6 and 7 -/

/-- **Evaluating the conditional chain of lines 6 and 7 of ID.** Let `V` and `α` be finite
types, `p` a real-valued weight on the assignments `x : V → α`, `σ` an order of `V`, `D` and `S`
vertex sets and `P` an expression, and write `q` for the evaluation of `P` against `p`. The
conditional chain `condChain σ D S P` of lines 6 and 7 of ID (Shpitser and Pearl, AAAI 2006,
Fig. 3) evaluates at `x` to the product over `i ∈ S` of the ratios `q(v_i, v_{<i}) / q(v_{<i})`,
where `v_{<i}` are the vertices of `D` before `i` in `σ` and each term is the marginal of `q` that
fixes those vertices, and every vertex outside `D`, at their values in `x`. A ratio with
denominator `0` is `0` (real division). -/
theorem condChain_eval {α : Type*} [Fintype α] (D S : Finset V) (P : IdExpr V)
    (p : (V → α) → ℝ) (x : V → α) :
    (condChain σ D S P).eval p x = ∏ i ∈ S,
      marginal (P.eval p) (↑({i} ∪ D.filter fun u => σ u < σ i) ∪ (↑D)ᶜ) x /
        marginal (P.eval p) (↑(D.filter fun u => σ u < σ i) ∪ (↑D)ᶜ) x := by
  rw [condChain, IdExpr.eval_prodList, List.map_map, Finset.prod_map_toList]
  apply Finset.prod_congr rfl
  intro i _
  rfl

/-- The `do` block of line 4 of ID returns an expression only through a successful first step:
if `m >>= fun b => pure (g b)` is `.ok e`, then `m` is `.ok b` for some `b` with `e = g b`. -/
private theorem exists_of_bind_pure_eq_ok {ε : Type*} {β γ : Type u} {m : Except ε β} {g : β → γ}
    {e : γ} (h : (m >>= fun b => pure (g b)) = Except.ok e) : ∃ b, m = .ok b ∧ e = g b := by
  cases m with
  | error err => simp at h
  | ok b => exact ⟨b, rfl, by simpa using h.symm⟩

/-! ### Ancestral sets and c-components inside a vertex set -/

omit [Fintype V] [DecidableEq V] in
/-- The ancestral set `An(Y)` of `G[D]` used by line 2 of ID lies in `D`. -/
private theorem ancIn_subset (D Y : Finset V) : G.ancIn D Y ⊆ D := by
  classical
  unfold ancIn
  exact Finset.filter_subset _ _

omit [Fintype V] [DecidableEq V] in
/-- The ancestral set `An(Y)` of `G[D]` (line 2 of ID) is closed under the parents in `D` of its
vertices. -/
private theorem ancIn_closed {D Y : Finset V} {u w : V} (huw : G.dir u w) (hu : u ∈ D)
    (hw : w ∈ G.ancIn D Y) : u ∈ G.ancIn D Y := by
  classical
  unfold ancIn at hw ⊢
  simp only [Finset.mem_filter] at hw ⊢
  obtain ⟨hwD, y, hyY, hchain⟩ := hw
  exact ⟨hu, y, hyY, Relation.ReflTransGen.head ⟨hu, hwD, huw⟩ hchain⟩

omit [Fintype V] [DecidableEq V] in
/-- The ancestral set `An(Y)` of `G[D]` with the arrows into `X` deleted (line 3 of ID) is
closed under the parents in `D` of its vertices outside `X`. -/
private theorem ancCut_closed {D X Y : Finset V} {u w : V} (huw : G.dir u w) (hu : u ∈ D)
    (hw : w ∈ G.ancCut D X Y) (hwX : w ∉ X) : u ∈ G.ancCut D X Y := by
  classical
  unfold ancCut at hw ⊢
  simp only [Finset.mem_filter] at hw ⊢
  obtain ⟨hwD, y, hyY, hchain⟩ := hw
  exact ⟨hu, y, hyY, Relation.ReflTransGen.head ⟨⟨hu, hwD, huw⟩, hwX⟩ hchain⟩

omit [Fintype V] in
/-- No bidirected edge joins a c-component of `G[H]` (Shpitser and Pearl, AAAI 2006,
Definition 3) to the rest of `H`. -/
private theorem not_adj_of_mem_cComponentsIn {H S : Finset V} (hS : S ∈ G.cComponentsIn H)
    {u w : V} (hu : u ∈ S) (hw : w ∈ H \ S) : ¬ G.bidir.Adj u w := by
  classical
  rw [cComponentsIn, Finset.mem_image] at hS
  obtain ⟨v, -, rfl⟩ := hS
  rw [Finset.mem_sdiff] at hw
  refine fun hadj => hw.2 ?_
  simp only [compIn, Finset.mem_filter, mem_cComponent_iff] at hu ⊢
  exact ⟨hw.1, hu.2.trans (SimpleGraph.Adj.reachable
    ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hadj.ne, .inl ⟨hu.1, hw.1, hadj⟩⟩))⟩

end ADMG

namespace BayesNet

open Finset MetaMathlibExt.FiniteWeight

variable {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
  (b : BayesNet α n) (L : Finset (Fin n))

/-! ### The lines of ID as Q-factor identities -/

/-- **Ancestral restriction of an effect.** Let a Bayesian network whose nodes take values in a
finite nonempty type have latent node set `L`, and let `A ⊆ H` and `Y` be sets of observed nodes
such that every parent in `H` of a node of `A`, in the latent projection, lies in `A`, and
`H ∩ Y ⊆ A`. Then at every observed assignment `v`, the sum of the Q-factor `Q[H]` over the
values of the nodes of `H ∖ Y` equals the sum of `Q[A]` over the values of the nodes of
`A ∖ Y`, the other nodes fixed at their values in `v`. This justifies lines 2 and 3 of ID
(Shpitser and Pearl, AAAI 2006, Lemmas 5 and 6) through Lemma 3 of Tian and Pearl's technical
report R-290-L, with no semi-Markovian hypothesis; the source proves line 3 by rule 3 of the
do-calculus instead. -/
theorem marginal_qFactor_restrict {H A Y : Finset {i : Fin n // i ∉ L}} (hAH : A ⊆ H)
    (hanc : ∀ ⦃u w⦄, (b.latentProjection L).dir u w → u ∈ H → w ∈ A → u ∈ A)
    (hYA : H ∩ Y ⊆ A) (v : {i : Fin n // i ∉ L} → α) :
    marginal (b.qFactor L H) (↑(H \ Y))ᶜ v = marginal (b.qFactor L A) (↑(A \ Y))ᶜ v := by
  classical
  have hU : (↑(A \ Y) : Set {i : Fin n // i ∉ L})ᶜ ∪ (↑(H \ A))ᶜ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, mem_coe, mem_sdiff, Set.mem_univ]
    tauto
  have hI : (↑(A \ Y) : Set {i : Fin n // i ∉ L})ᶜ ∩ (↑(H \ A))ᶜ = (↑(H \ Y))ᶜ := by
    ext x
    have h1 := @hAH x
    have h2 := @hYA x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, mem_coe, mem_sdiff, mem_inter] at h2 ⊢
    tauto
  rw [← hI, ← marginal_marginal_of_union_eq_univ _ hU,
    funext (marginal_qFactor_of_ancestral b L hAH hanc)]

/-- **C-component factorization inside a vertex set.** For a Bayesian network whose nodes take
values in a finite nonempty type, with latent node set `L`, a set `H` of observed nodes and an
observed assignment `v`, the Q-factor `Q[H](v)` is the product of the Q-factors `Q[S](v)` over
the c-components `S` of the subgraph of the latent projection induced on `H`. This is line 4 of
ID (Shpitser and Pearl, AAAI 2006, Lemma 4), with no semi-Markovian hypothesis. -/
theorem qFactor_eq_prod_cComponentsIn (H : Finset {i : Fin n // i ∉ L})
    (v : {i : Fin n // i ∉ L} → α) :
    b.qFactor L H v = ∏ S ∈ (b.latentProjection L).cComponentsIn H, b.qFactor L S v := by
  classical
  obtain ⟨-, hsub, hdisj, hU⟩ := (b.latentProjection L).cComponentsIn_partition H
  exact qFactor_eq_prod_of_not_adj b L _ (fun S hS T hT => hdisj S hS T hT) hU
    (fun T hT T' hT' hne u hu w hw => ADMG.not_adj_of_mem_cComponentsIn _ hT hu
      (mem_sdiff.2 ⟨hsub T' hT' hw, fun h => disjoint_left.1 (hdisj T hT T' hT' hne) h hw⟩)) v

/-- **The conditional chain of a c-component.** Let a Bayesian network whose nodes take values in
a finite nonempty type have latent node set `L`, let `σ` be a topological order of its latent
projection, let `S` be a c-component of the subgraph of the projection induced on a set `D` of
observed nodes, and let `P` be an expression that evaluates, against the observed law, to the
Q-factor `Q[D]` at every observed assignment. Then at every observed assignment `v` of positive
observed probability, the conditional chain of `P` over `S` along `σ` inside `D` (lines 6 and 7
of ID) evaluates to `Q[S](v)`. This covers Lemmas 7 and 8 of Shpitser and Pearl (AAAI 2006),
through Lemma 1 of Tian and Pearl (2002) applied in the subgraph on `D`. -/
theorem condChain_eval_qFactor
    {σ : {i : Fin n // i ∉ L} ≃ Fin (Fintype.card {i : Fin n // i ∉ L})}
    (hσ : ∀ ⦃u w⦄, (b.latentProjection L).dir u w → σ u < σ w)
    {D S : Finset {i : Fin n // i ∉ L}} (hS : S ∈ (b.latentProjection L).cComponentsIn D)
    {P : IdExpr {i : Fin n // i ∉ L}}
    (hP : ∀ w, P.eval (b.observedLaw L) w = b.qFactor L D w)
    {v : {i : Fin n // i ∉ L} → α} (hv : 0 < b.observedLaw L v) :
    (ADMG.condChain σ D S P).eval (b.observedLaw L) v = b.qFactor L S v := by
  classical
  have hSD := ((b.latentProjection L).cComponentsIn_partition D).2.1 S hS
  have hset (C : Finset {i : Fin n // i ∉ L}) :
      (↑C : Set {i : Fin n // i ∉ L}) ∪ (↑D)ᶜ = (↑(D \ C))ᶜ := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, mem_coe, mem_sdiff]
    tauto
  have hanc i ⦃u w⦄ (huw : (b.latentProjection L).dir u w) (hu : u ∈ D)
      (hw : w = i ∨ w ∈ D.filter fun u => σ u < σ i) : u ∈ D.filter fun u => σ u < σ i := by
    refine mem_filter.2 ⟨hu, ?_⟩
    rcases hw with rfl | hw
    exacts [hσ huw, (hσ huw).trans (mem_filter.1 hw).2]
  rw [ADMG.condChain_eval, funext hP, prod_congr rfl fun i hi => by
    rw [hset, hset, marginal_qFactor_of_ancestral b L
        (union_subset (singleton_subset_iff.2 (hSD hi)) (filter_subset _ _))
        (fun u w huw hu hw => mem_union_right _ (hanc i huw hu (by simpa using hw))) v,
      marginal_qFactor_of_ancestral b L (filter_subset _ _)
        (fun u w huw hu hw => hanc i huw hu (.inr hw)) v], prod_div_distrib,
    ← qFactor_mul_prod_qFactor_pred b L hSD
      (fun u hu w hw => ADMG.not_adj_of_mem_cComponentsIn _ hS hu hw) σ v]
  exact mul_div_cancel_right₀ _ (prod_pos fun i _ => qFactor_pos b L hv _).ne'

/-- **Restriction of the effect of `do(X)` to a subset (lines 2 and 3 of ID).** Let a Bayesian
network whose nodes take values in a finite nonempty type have latent node set `L`, and let
`C ⊆ D`, `X` and `Y` be sets of observed nodes with `Y ⊆ C` and `X`, `Y` disjoint, such that
every parent in `D`, in the latent projection, of a node of `C` outside `X` lies in `C`. Then at
every observed assignment `v`, the sum of `Q[C ∖ X]` over the values of the nodes of
`(C ∖ X) ∖ Y` equals the sum of `Q[D ∖ X]` over the values of the nodes of `(D ∖ X) ∖ Y`. -/
private theorem marginal_qFactor_sdiff_restrict {C D X Y : Finset {i : Fin n // i ∉ L}}
    (hCD : C ⊆ D) (hYC : Y ⊆ C) (hXY : Disjoint X Y)
    (hCcl : ∀ ⦃u w⦄, (b.latentProjection L).dir u w → u ∈ D → w ∈ C → w ∉ X → u ∈ C)
    (v : {i : Fin n // i ∉ L} → α) :
    marginal (b.qFactor L (C \ X)) (↑((C \ X) \ Y))ᶜ v
      = marginal (b.qFactor L (D \ X)) (↑((D \ X) \ Y))ᶜ v := by
  refine (marginal_qFactor_restrict b L (sdiff_subset_sdiff hCD subset_rfl) ?_ ?_ v).symm
  · intro u w huw hu hw
    rw [mem_sdiff] at hu hw ⊢
    exact ⟨hCcl huw hu.1 hw.1 hw.2, hu.2⟩
  · intro y hy
    have hyY := (mem_inter.1 hy).2
    exact mem_sdiff.2 ⟨hYC hyY, disjoint_right.1 hXY hyY⟩

/-! ### The recursion invariant -/

/-- **The recursion invariant of ID.** Let a Bayesian network whose nodes take values in a finite
nonempty type have latent node set `L`, let `σ` be a topological order of its latent projection,
and suppose the observed law is strictly positive at every observed assignment. Let `D` be a set
of observed nodes, `X` and `Y` disjoint subsets of `D`, and `P` an expression that evaluates,
against the observed law, to the Q-factor `Q[D]` at every observed assignment. If the recursion
`idRec` of ID, called on `Y`, `X`, `D` and `P`, returns an expression `e`, then at every observed
assignment `v`, `e` evaluates to the sum of `Q[D ∖ X]` over the values of the nodes of
`(D ∖ X) ∖ Y`: the effect of `do(X)` on `Y` in the sub-model on `D`. Nothing is claimed when
`idRec` fails. This is the induction behind Theorem 5 of Shpitser and Pearl (AAAI 2006), with
their Lemmas 4, 5, 6 and 8 for the recursive calls. -/
theorem idRec_sound
    {σ : {i : Fin n // i ∉ L} ≃ Fin (Fintype.card {i : Fin n // i ∉ L})}
    (hσ : ∀ ⦃u w⦄, (b.latentProjection L).dir u w → σ u < σ w)
    (hpos : ∀ v, 0 < b.observedLaw L v)
    {Y X D : Finset {i : Fin n // i ∉ L}} {P e : IdExpr {i : Fin n // i ∉ L}}
    (hP : ∀ v, P.eval (b.observedLaw L) v = b.qFactor L D v)
    (hXD : X ⊆ D) (hYD : Y ⊆ D) (hXY : Disjoint X Y)
    (h : (b.latentProjection L).idRec σ Y X D P = .ok e) (v : {i : Fin n // i ∉ L} → α) :
    e.eval (b.observedLaw L) v = marginal (b.qFactor L (D \ X)) (↑((D \ X) \ Y))ᶜ v := by
  classical
  fun_induction ADMG.idRec (b.latentProjection L) σ Y X D P generalizing e v with
  | case1 Y D P =>
    cases h
    simp only [IdExpr.eval, funext hP, sdiff_empty]
  | case2 Y X D P hne hA ih =>
    obtain ⟨hXA, hYA, hXYA⟩ := (ADMG.idRec_invariants (b.latentProjection L) hXD hYD hXY).1
    have hAD := ADMG.ancIn_subset (b.latentProjection L) D Y
    have hcl ⦃u w⦄ := ADMG.ancIn_closed (b.latentProjection L) (D := D) (Y := Y) (u := u) (w := w)
    rw [ih (fun w => ?_) hXA hYA hXYA h, sdiff_inter_self_right]
    · exact marginal_qFactor_sdiff_restrict b L hAD hYA hXY
        (fun u w huw hu hw _ => hcl huw hu hw) v
    · simp only [IdExpr.eval, funext hP]
      exact marginal_qFactor_of_ancestral b L hAD hcl w
  | case3 Y X D P hne hA' hW ih =>
    obtain ⟨hXD', hYD', hXY'⟩ := (ADMG.idRec_invariants (b.latentProjection L) hXD hYD hXY).2.1
    have hCD : (b.latentProjection L).ancCut D X Y ⊆ D := by
      unfold ADMG.ancCut
      exact filter_subset _ _
    have hDW : D \ (X ∪ (D \ X) \ (b.latentProjection L).ancCut D X Y) =
        (b.latentProjection L).ancCut D X Y \ X := by
      ext a
      have haD := @hCD a
      simp only [mem_sdiff, mem_union]
      tauto
    rw [ih hP hXD' hYD' hXY' h, hDW]
    exact marginal_qFactor_sdiff_restrict b L hCD (ADMG.subset_ancCut _ hYD) hXY
      (fun u w huw hu hw hwX => ADMG.ancCut_closed _ huw hu hw hwX) v
  | case4 Y X D P hne hA' hW' hT ih =>
    obtain ⟨es, hmap, rfl⟩ := ADMG.exists_of_bind_pure_eq_ok h
    rw [List.mapM_eq_ok_iff_forall₂] at hmap
    have hE : (IdExpr.prodList es).eval (b.observedLaw L) = b.qFactor L (D \ X) := by
      funext w
      rw [IdExpr.eval_prodList, qFactor_eq_prod_cComponentsIn, ← prod_map_toList,
        ← List.attach_map_val (f := fun S => b.qFactor L S w)]
      congr 1
      clear h
      generalize ((b.latentProjection L).cComponentsIn (D \ X)).toList.attach = l at hmap
      induction hmap with
      | nil => rfl
      | @cons S e l es he _ ihl =>
        obtain ⟨h1, h2, h3⟩ := (ADMG.idRec_invariants (b.latentProjection L) hXD hYD hXY).2.2.1 S.1
          (mem_toList.1 S.2)
        rw [List.map_cons, List.map_cons, ihl, ih S hP h1 h2 h3 he, Finset.sdiff_sdiff_eq_self h2,
          Finset.sdiff_self, coe_empty, Set.compl_empty, marginal_univ]
    simp only [IdExpr.eval, hE, union_comm Y, ← sdiff_sdiff_left]
  | case5 => cases h
  | case6 Y X D P hne hA' hW' hT' hD' h6 =>
    cases h
    simp only [IdExpr.eval, funext fun w => condChain_eval_qFactor b L hσ h6 hP (hpos w)]
  | case7 Y X D P hne hA' hW' hT' hD' h6' hne7 S' ih =>
    have hmem : D \ X ∈ (b.latentProjection L).cComponentsIn (D \ X) := of_not_not hT'
    have hv : hne7.choose ∈ D \ X := hne7.choose_spec
    have hSmem : S' ∈ (b.latentProjection L).cComponentsIn D :=
      mem_image.2 ⟨_, sdiff_subset hv, rfl⟩
    obtain ⟨hXA, hYA, hXYA⟩ :=
      (ADMG.idRec_invariants (b.latentProjection L) hXD hYD hXY).2.2.2.1 hmem _ hv
    rw [ih (fun w => condChain_eval_qFactor b L hσ hSmem hP (hpos w)) hXA hYA hXYA h,
      sdiff_inter_self_right, subset_antisymm
        (sdiff_subset_sdiff (ADMG.compIn_subset (b.latentProjection L) D _) subset_rfl)
        fun a ha => mem_sdiff.2 ⟨ADMG.line7_compIn_subset _ hmem hv ha, (mem_sdiff.1 ha).2⟩]

/-! ### Soundness of ID -/

omit [Fintype α] in
private theorem ids_aux_extendObs_apply (w : {i : Fin n // i ∉ L} → α)
    (u : {i : Fin n // i ∉ L}) : extendObs L w (u : Fin n) = w u := by
  unfold extendObs
  rw [dite_eq_right u.2]

/-- **The effect as a marginal of a Q-factor.** For a Bayesian network whose nodes take values in
a finite nonempty type, with latent node set `L`, sets `X` and `Y` of observed nodes and an
observed assignment `v`, the effect `P_x(y)` read at `v` equals the sum of the Q-factor
`Q[O ∖ X]` over the values of the nodes of `(O ∖ X) ∖ Y`, the other observed nodes fixed at
their values in `v`, where `O` is the set of all observed nodes. No disjointness of `X` and `Y`
is assumed. -/
theorem doMarginal_eq_marginal_qFactor (X Y : Finset {i : Fin n // i ∉ L})
    (v : {i : Fin n // i ∉ L} → α) :
    b.doMarginal L X Y v = marginal (b.qFactor L (univ \ X)) (↑((univ \ X) \ Y))ᶜ v := by
  classical
  -- on observed nodes, agreeing with the extension of `w` is agreeing with `w`
  have hmem (S : Finset {i : Fin n // i ∉ L}) (w : {i : Fin n // i ∉ L} → α) (z : Fin n → α) :
      (∀ i ∈ (↑(S.map (Function.Embedding.subtype _)) : Set (Fin n)), z i = extendObs L w i) ↔
        ∀ u ∈ S, z u = w u := by
    simp only [mem_coe, mem_map, forall_exists_index, and_imp]
    exact ⟨fun h u hu => (h _ u hu rfl).trans (ids_aux_extendObs_apply L w u),
      fun h _ u hu e => e ▸ (h u hu).trans (ids_aux_extendObs_apply L w u).symm⟩
  -- the joint after `do(X)` depends on the observed assignment only through its values on `X`
  have hJ (o : {i : Fin n // i ∉ L} → α) (ho : ∀ u ∈ X, o u = v u) :
      (b.mutilateSet (X.map (Function.Embedding.subtype _)) (extendObs L o)).joint =
        (b.mutilateSet (X.map (Function.Embedding.subtype _)) (extendObs L v)).joint := by
    funext z
    simp only [joint_mutilateSet]
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ X.map (Function.Embedding.subtype _)
    · obtain ⟨u, hu, rfl⟩ := mem_map.1 hj
      simp only [Function.Embedding.subtype_apply, ids_aux_extendObs_apply, ho u hu]
    · simp only [hj, ite_false]
  simp only [doMarginal, qFactor, marginal, hmem,
    show (univ \ X)ᶜ = X by ext; simp]
  rw [filter_congr_decidable _ (fun o : {i : Fin n // i ∉ L} → α =>
    ∀ w ∈ (↑((univ \ X) \ Y) : Set {i : Fin n // i ∉ L})ᶜ, o w = v w) _]
  -- both sides equal the sum over the `z` agreeing with `v` on `Y \ X`
  trans ∑ z : Fin n → α with ∀ u ∈ Y \ X, z u = v u,
    (b.mutilateSet (X.map (Function.Embedding.subtype _)) (extendObs L v)).joint z
  · refine sum_subset (fun z => ?_) fun z hz hz' => ?_
    · simp only [mem_filter, mem_univ, true_and, mem_sdiff]
      exact fun h u hu => h u hu.1
    · simp only [mem_filter, mem_univ, true_and, not_forall] at hz hz'
      obtain ⟨u, huY, hne⟩ := hz'
      have huX : u ∈ X := by_contra fun h => hne (hz u (mem_sdiff.2 ⟨huY, h⟩))
      rw [joint_mutilateSet]
      exact prod_eq_zero (mem_univ (u : Fin n)) (by simp [huX, hne, u.2, ids_aux_extendObs_apply])
  · symm
    refine (sum_congr rfl fun o ho => sum_congr rfl fun z _ =>
      congrFun (hJ o fun u hu => ?_) z).trans ?_
    · exact (mem_filter.1 ho).2 u (by simp [hu])
    refine (sum_comm' (t' := {z : Fin n → α | ∀ u ∈ Y \ X, z u = v u})
      (s' := fun z => {fun u => if u ∈ X then v u else z u}) fun o z => ?_).trans ?_
    · simp only [mem_filter, mem_univ, true_and, mem_singleton, funext_iff, Set.mem_compl_iff,
        mem_coe, mem_sdiff]
      grind
    · simp only [sum_singleton]

/-- **Soundness of the ID algorithm.** Let a Bayesian network whose nodes take values in a finite
nonempty type have latent node set `L`, let `σ` be a topological order of its latent projection
onto the observed nodes, and suppose the observed law is strictly positive at every observed
assignment. Let `X` and `Y` be disjoint sets of observed nodes. If the ID algorithm (Shpitser and
Pearl, AAAI 2006, Fig. 3), run on the latent projection with the order `σ`, returns an expression
`e` for the effect of `do(X)` on `Y`, then `e`, evaluated against the observed law, equals the
effect `P_x(y)` at every observed assignment `v`, with `x` and `y` the values of `v` on `X` and
`Y`. No semi-Markovian hypothesis is needed. When ID returns a failure pair `(F, F')` instead,
nothing is claimed: neither that `(F, F')` is a hedge nor that `P_x(y)` is not identified.

Source: I. Shpitser and J. Pearl, *Identification of Joint Interventional Distributions in
Recursive Semi-Markovian Causal Models*, AAAI 2006 (technical report R-327), Theorem 5.
<https://ftp.cs.ucla.edu/pub/stat_ser/r327.pdf>

Source: I. Shpitser and J. Pearl, *Identification of Conditional Interventional Distributions*,
UAI 2006 (technical report R-329), Section 4, where the result is restated.
<https://ftp.cs.ucla.edu/pub/stat_ser/r329-uai.pdf> -/
theorem ID_sound
    {σ : {i : Fin n // i ∉ L} ≃ Fin (Fintype.card {i : Fin n // i ∉ L})}
    (hσ : ∀ ⦃u w⦄, (b.latentProjection L).dir u w → σ u < σ w)
    (hpos : ∀ v, 0 < b.observedLaw L v)
    {Y X : Finset {i : Fin n // i ∉ L}} (hXY : Disjoint X Y) {e : IdExpr {i : Fin n // i ∉ L}}
    (h : (b.latentProjection L).ID σ Y X = .ok e) (v : {i : Fin n // i ∉ L} → α) :
    e.eval (b.observedLaw L) v = b.doMarginal L X Y v := by
  have : DecidableEq α := fun a b => Classical.propDecidable (a = b)
  have hP : ∀ w : {i : Fin n // i ∉ L} → α,
      IdExpr.obs.eval (b.observedLaw L) w = b.qFactor L Finset.univ w :=
    fun w => (congrFun (qFactor_univ b L) w).symm
  have hrec : (b.latentProjection L).idRec σ Y X Finset.univ IdExpr.obs = .ok e := h
  have h1 := idRec_sound b L hσ hpos hP (Finset.subset_univ X) (Finset.subset_univ Y)
    hXY hrec v
  have h2 := doMarginal_eq_marginal_qFactor b L X Y v
  exact h1.trans h2.symm

/-- **Soundness of the ID algorithm for a fixed causal diagram.** Let `G` be an acyclic directed
mixed graph on the observed nodes of a latent set `L`, with a topological order `σ`, and let `X`
and `Y` be disjoint sets of observed nodes. If the ID algorithm, run on `G` with the order `σ`,
returns an expression `e` for the effect of `do(X)` on `Y`, then for every Bayesian network of
`tianClass L G` (node values in one finite nonempty type, no latent node a descendant of an
observed node, latent projection `G`, observed law strictly positive at every observed
assignment), `e` evaluated against that network's observed law equals its effect `P_x(y)` at
every observed assignment. The descendant condition is Tian and Pearl's 2002 semi-Markovian
hypothesis (AAAI-02, p. 569), which `ID_sound` shows is not needed. Nothing is claimed when ID
returns a failure pair. -/
theorem ID_sound_of_mem_tianClass {G : ADMG {i : Fin n // i ∉ L}}
    {σ : {i : Fin n // i ∉ L} ≃ Fin (Fintype.card {i : Fin n // i ∉ L})}
    (hσ : ∀ ⦃u w⦄, G.dir u w → σ u < σ w)
    {Y X : Finset {i : Fin n // i ∉ L}} (hXY : Disjoint X Y) {e : IdExpr {i : Fin n // i ∉ L}}
    (h : G.ID σ Y X = .ok e) {c : BayesNet α n} (hc : c ∈ tianClass L G)
    (v : {i : Fin n // i ∉ L} → α) :
    e.eval (c.observedLaw L) v = c.doMarginal L X Y v := by
  obtain ⟨-, hproj, hpos⟩ := hc
  subst hproj
  exact ID_sound c L hσ hpos hXY h v

/-- **A successful run of ID identifies the effect.** Let `G` be an acyclic directed mixed graph on
the observed nodes of a latent set `L`, with a topological order `σ`, and let `X` and `Y` be
disjoint sets of observed nodes. If the ID algorithm, run on `G` with the order `σ`, returns an
expression, then the effect `P_x(y)` is identified from the observed law on `tianClass L G`: any
two networks of that class with the same observed law have the same effect at every observed
assignment (the identifiability of Shpitser and Pearl, AAAI 2006, Definition 2). -/
theorem identifiedOn_doMarginal_of_ID_eq_ok {G : ADMG {i : Fin n // i ∉ L}}
    {σ : {i : Fin n // i ∉ L} ≃ Fin (Fintype.card {i : Fin n // i ∉ L})}
    (hσ : ∀ ⦃u w⦄, G.dir u w → σ u < σ w)
    {Y X : Finset {i : Fin n // i ∉ L}} (hXY : Disjoint X Y) {e : IdExpr {i : Fin n // i ∉ L}}
    (h : G.ID σ Y X = .ok e) :
    IdentifiedOn (tianClass (α := α) L G) (fun c : BayesNet α n => c.observedLaw L)
      (fun c => c.doMarginal L X Y) := by
  refine IdentifiedOn.of_eq_comp (fun p v => e.eval p v) ?_
  intro c hc
  show c.doMarginal L X Y = fun v => e.eval (c.observedLaw L) v
  funext v
  exact (ID_sound_of_mem_tianClass L hσ hXY h hc v).symm

end BayesNet

end Cslib.MachineLearning.GraphicalModels
