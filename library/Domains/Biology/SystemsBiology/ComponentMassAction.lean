/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.SystemsBiology.LinearEliminationSteadyState
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Ring

/-! # From mass-action reactions to the connected-component equations

In a non-interacting component each complex contains at most one component species, with
coefficient one. For an open component, represent an absent species by its auxiliary vertex at
activity one. Reactions with neither endpoint in the eliminated species contribute only to the
core equations. Thus every remaining reaction has a source and destination vertex of a single
component and two core complexes. This is a presentation by reactions, not by an assumed
Laplacian identity. Repeated edges and loops are allowed.
-/

@[expose] public section

namespace SystemsBiology.LinearElimination

open MvPolynomial Finset Matrix
open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted (rateMatrix)

/-- One mass-action reaction `a + s → b + t` in component coordinates: a unit component
reactant and product (possibly the auxiliary vertex), core exponent vectors, and rate constant.

Sources: Feliu and Wiuf (2012), §§4, 8, Lemma 8.3, https://doi.org/10.1137/110847305. -/
structure Transfer (C V : Type*) where
  /-- The unit component reactant, or the auxiliary vertex for an inflow.

Sources: Feliu and Wiuf (2012), §8, Lemma 8.3. -/
  src : V
  /-- The unit component product, or the auxiliary vertex for an outflow.

Sources: Feliu and Wiuf (2012), §8, Lemma 8.3. -/
  dst : V
  /-- Core stoichiometric coefficients of the reactant complex.

Sources: Feliu and Wiuf (2012), §4, equation (4.2). -/
  reactant : C →₀ ℕ
  /-- Core stoichiometric coefficients of the product complex.

Sources: Feliu and Wiuf (2012), §4, equation (4.2). -/
  product : C →₀ ℕ
  /-- Nonnegative rate constant; a zero-rate reaction contributes no labelled edge.

Sources: Feliu and Wiuf (2012), §4; allowing inactive reactions is a generalization. -/
  rate : NNReal

namespace Transfer

variable {C V R : Type*} [DecidableEq V]

/-- A family of transfers is the reaction network on core and component vertices with reactant
and product exponents as specified, and unit exponent at each transfer's component endpoint.

Sources: Feliu and Wiuf (2012), §§3–4, §8, Lemma 8.3. -/
def network (T : R → Transfer C V) : ReactionNetwork (C ⊕ V) R where
  src r := Sum.elim (T r).reactant (fun i => if i = (T r).src then 1 else 0)
  prod r := Sum.elim (T r).product (fun i => if i = (T r).dst then 1 else 0)

/-- Collect the finitely many transfers by ordered endpoint pair, adding their rate-weighted
core monomials. Supply a root and either a nonnegative cut total or the open normalization.

Sources: Feliu and Wiuf (2012), §8, Lemma 8.3 and equations (8.2)–(8.4). -/
noncomputable def component [Fintype R] (T : R → Transfer C V) (r₀ : V) (total : Option NNReal) :
    Component C V where
  weight i j := ∑ r, if (T r).src = i ∧ (T r).dst = j then
    monomial (T r).reactant ((T r).rate : ℝ) else 0
  coeff_nonneg i j m := by
    classical
    rw [coeff_sum]
    apply sum_nonneg
    intro r _
    split_ifs
    · rw [coeff_monomial]; split_ifs <;> positivity
    · simp
  root := r₀
  cutTotal := total

private theorem flow (W : V → V → ℝ) [Fintype V] (u : V → ℝ) (j : V) :
    (u ᵥ* rateMatrix W) j = (∑ i, u i * W i j) - u j * ∑ i, W j i := by
  classical
  change (∑ i, u i * rateMatrix W i j) = _
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ (fun i => u i * W i j) (mem_univ j),
    ← add_sum_erase _ (W j) (mem_univ j)]
  have he : ∑ i ∈ univ.erase j, u i * rateMatrix W i j = ∑ i ∈ univ.erase j, u i * W i j := by
    apply sum_congr rfl
    intro i hi
    simp [rateMatrix, ne_of_mem_erase hi]
  rw [he]
  simp only [rateMatrix, ↓reduceIte]
  ring

/-- For finite core, vertex and reaction types, the component coordinates of the actual
mass-action vector field of the transfers are the row action of their collected generator.
The identity holds at arbitrary real assignments, even on the boundary and for self-loops.

Sources: Feliu and Wiuf (2012), §8, Lemma 8.3 and equations (8.2)–(8.4). -/
theorem massAction_eq_generator [Fintype C] [Fintype V] [Fintype R] (T : R → Transfer C V)
    (r₀ : V) (total : Option NNReal) (y : C → ℝ) (u : V → ℝ) (j : V) :
    (network T).massActionField (fun r => (T r).rate) (Sum.elim y u) (.inr j) =
      (u ᵥ* (component T r₀ total).generator y) j := by
  classical
  let q := fun r => (↑(T r).rate : ℝ) * ∏ c, y c ^ (T r).reactant c
  let W := fun i j => eval y ((component T r₀ total).weight i j)
  have hW (i j : V) : W i j = ∑ r, if (T r).src = i ∧ (T r).dst = j then q r else 0 := by
    simp only [W, component, eval_sum]
    apply sum_congr rfl
    intro r _
    by_cases h : (T r).src = i ∧ (T r).dst = j <;> simp [h, eval_monomial, q]
  have hin : (∑ i, u i * W i j) = ∑ r, if (T r).dst = j then u (T r).src * q r else 0 := by
    simp_rw [hW, Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    by_cases h : (T r).dst = j <;> simp [h, mul_ite]
  have hout : (∑ i, W j i) = ∑ r, if (T r).src = j then q r else 0 := by
    simp_rw [hW]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    by_cases h : (T r).src = j <;> simp [h]
  change _ = (u ᵥ* rateMatrix W) j
  rw [flow, hin, hout, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  have hprod : (∏ i : V, u i ^ (if i = (T r).src then 1 else 0 : ℕ)) = u (T r).src := by
    simpa only [eq_comm, mem_univ, ite_true] using Finset.prod_pow_boole univ u (T r).src
  simp only [network, Sum.elim_inr, Fintype.prod_sum_type, Sum.elim_inl, hprod]
  have flip (v : V) : (if j = v then 1 else 0 : ℕ) = (if v = j then 1 else 0) := by
    by_cases h : v = j
    · subst v; rfl
    · simp [h, Ne.symm h]
  simp only [flip]
  by_cases hs : (T r).src = j <;> by_cases hd : (T r).dst = j <;>
    simp [hs, hd, q] <;> ring

/-- In a finite reaction block, impose the mass-action equations for the real species, not for
the auxiliary vertex. A cut fixes its nonnegative total, while in an open component the root
has activity one and is not a species. The other coordinates are unconstrained in sign here.

Sources: Feliu and Wiuf (2012), §§8–9, Propositions 8.9, 8.11 and Theorem 9.1. -/
def Steady [Fintype C] [Fintype V] [Fintype R] (T : R → Transfer C V)
    (r₀ : V) (total : Option NNReal) (y : C → ℝ) (u : V → ℝ) : Prop :=
  (∀ j, (total.isSome = true ∨ j ≠ r₀) →
    (network T).massActionField (fun r => (T r).rate) (Sum.elim y u) (.inr j) = 0) ∧
    match total with | some t => ∑ j, u j = t | none => u r₀ = 1

private theorem steady_iff [Fintype C] [Fintype V] [Fintype R] (T : R → Transfer C V)
    (r₀ : V) (total : Option NNReal) (y : C → ℝ) (u : V → ℝ) (hy : ∀ c, 0 < y c) :
    Steady T r₀ total y u ↔ (component T r₀ total).Balanced y u := by
  let B := component T r₀ total
  have hs : ∑ j, (u ᵥ* B.generator y) j = 0 := by
    simp only [vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (B.rate_valid hy).sum_row, mul_zero, sum_const_zero]
  unfold Steady Component.Balanced
  simp only [massAction_eq_generator (r₀ := r₀) (total := total)]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · intro h
    funext j
    by_cases hj : j = r₀
    · subst j
      rw [← add_sum_erase _ _ (mem_univ r₀)] at hs
      have hrest : ∑ i ∈ univ.erase r₀, (u ᵥ* B.generator y) i = 0 :=
        sum_eq_zero fun i hi => h i (Or.inr (ne_of_mem_erase hi))
      simpa [hrest] using hs
    · exact h j (Or.inr hj)
  · exact fun h j _ => congrFun h j

end Transfer

private noncomputable def fieldPoly {S R Z : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (k : R → ℝ) (p : S → Z) (i : S) : MvPolynomial Z ℝ :=
  ∑ r, MvPolynomial.C (k r) * (∏ s, X (p s) ^ N.src r s) *
    MvPolynomial.C ((N.prod r i : ℝ) - N.src r i)

private theorem eval_fieldPoly {S R Z : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (k : R → ℝ) (p : S → Z) (i : S) (z : Z → ℝ) :
    eval z (fieldPoly N k p i) = N.massActionField k (z ∘ p) i := by
  simp [fieldPoly, ReactionNetwork.massActionField]

/-- **Mass-action steady-state elimination (Feliu–Wiuf).** In a finite connected-component
presentation, each non-core reaction transfers one vertex to one vertex of the *same* component
with arbitrary core reactant and product complexes. An open component represents a missing
endpoint by its auxiliary root; it imposes no species equation there. Each block has a labelled
spanning tree towards its specified root. Core-only reactions form `N₀`; `L` contains the
remaining polynomial constraints (in particular each conservation law minus its fixed total).
For every strictly positive core assignment, the nonnegative full steady states satisfying all
these constraints are exactly the graph of the component tree ratios over a polynomial zero
set in the core alone. The auxiliary activities in this presentation are uniquely fixed at one.

Sources: Feliu and Wiuf, SIAM J. Appl. Math. 72 (2012), §§8–9, Theorem 9.1,
https://doi.org/10.1137/110847305. We specialize to positive concentrations for all retained
species. In the paper only $C_\alpha^c$ must be positive: equation (8.1) selects the outside species
that interact with or produce an eliminated species, not necessarily every retained species. -/
theorem massAction_componentElimination {C I R₀ E : Type*} {V R : I → Type*}
    [Fintype C] [Fintype I] [Fintype R₀] [∀ b, Fintype (V b)] [∀ b, DecidableEq (V b)]
    [∀ b, Fintype (R b)] (T : ∀ b, R b → Transfer C (V b)) (root : ∀ b, V b)
    (total : I → Option NNReal)
    (ht : ∀ b, (Transfer.component (T b) (root b) (total b)).HasRootedTree)
    (N₀ : ReactionNetwork C R₀) (k₀ : R₀ → ℝ) (L : E → MvPolynomial (C ⊕ Sigma V) ℝ) :
    let B := fun b => Transfer.component (T b) (root b) (total b)
    ∃ reduced : C ⊕ E → MvPolynomial C ℝ, ∀ (y : C → ℝ) (u : Sigma V → ℝ) (_hy : ∀ c, 0 < y c),
      ((∀ s, 0 ≤ u s) ∧ (∀ b, Transfer.Steady (T b) (root b) (total b) y (fun j => u ⟨b,j⟩)) ∧
        (∀ c, N₀.massActionField k₀ y c + ∑ b, (Transfer.network (T b)).massActionField
          (fun r => (T b r).rate) (Sum.elim y (fun j => u ⟨b,j⟩)) (.inl c) = 0) ∧
        ∀ e, eval (Sum.elim y u) (L e) = 0) ↔
      ((∀ e, eval y (reduced e) = 0) ∧ ∀ s, u s =
        eval y ((B s.1).numerator s.2) / eval y (B s.1).denominator) := by
  classical
  let B := fun b => Transfer.component (T b) (root b) (total b)
  let embed (b : I) : C ⊕ V b → C ⊕ Sigma V := Sum.map id (Sigma.mk b)
  let P : C ⊕ E → MvPolynomial (C ⊕ Sigma V) ℝ := Sum.elim
    (fun c => fieldPoly N₀ k₀ Sum.inl c + ∑ b, fieldPoly (Transfer.network (T b))
      (fun r => (T b r).rate) (embed b) (.inl c)) L
  obtain ⟨red, hred⟩ := connectedComponentElimination B ht P
  refine ⟨red, fun y u hy => ?_⟩
  rw [← hred y u hy]
  have hlocal b := Transfer.steady_iff (T b) (root b) (total b) y (fun j => u ⟨b,j⟩) hy
  have hcore (c : C) : eval (Sum.elim y u) (P (.inl c)) = N₀.massActionField k₀ y c +
      ∑ b, (Transfer.network (T b)).massActionField (fun r => (T b r).rate)
        (Sum.elim y (fun j => u ⟨b,j⟩)) (.inl c) := by
    simp only [P, Sum.elim_inl, eval_add, eval_sum, eval_fieldPoly]
    congr 1
    apply sum_congr rfl
    intro b _
    have he : Sum.elim y u ∘ embed b = Sum.elim y (fun j => u ⟨b,j⟩) := by
      funext z
      cases z <;> rfl
    rw [he]
  constructor
  · rintro ⟨hn, hb, hc, hl⟩
    refine ⟨hn, fun b => (hlocal b).1 (hb b), ?_⟩
    rintro (c | e)
    · exact (hcore c).trans (hc c)
    · exact hl e
  · rintro ⟨hn, hb, hp⟩
    exact ⟨hn, fun b => (hlocal b).2 (hb b), fun c => (hcore c).symm.trans (hp (.inl c)),
      fun e => hp (.inr e)⟩

end SystemsBiology.LinearElimination
