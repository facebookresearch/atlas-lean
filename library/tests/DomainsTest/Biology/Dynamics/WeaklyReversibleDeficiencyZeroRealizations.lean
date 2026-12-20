/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Dynamics.WeaklyReversibleDeficiencyZeroRealizations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Tests for weakly reversible deficiency-zero realizations.

Complexes in `ℝⁿ`, on one species `X` unless stated:

* `halfRev` is the E-graph `0 ⇌ ½X`: weakly reversible of deficiency zero, with field
  `(1 - √x) / 2` at unit rate constants.
* `halfBurst` is `0 → X`, `½X → 0`: not weakly reversible, but realizable by `halfRev` and
  `WR₀`-realizable. Every `WR₀` E-graph realizing it has the edges of `halfRev`, a realization
  by `halfRev` at positive rates `κ` puts `2 κ 0` on `0 → ½X`, and each positive class of
  `halfRev` contains exactly one positive zero of its field.
* On two species, `0 → A` is not realizable by `0 → A`, `0 → B` although its reaction cone at
  `0` lies in the cone of the second network.

Natural-number complexes (`NatComplexes`):

* `inOut` is the inflow-outflow network `0 ⇌ X`: weakly reversible of deficiency zero.
* `burst` is `0 → 2X`, `X → 0`: not weakly reversible, but realizable by `inOut` with the
  inflow rate doubled, and `WR₀`-realizable. Some `WR₀` network realizing it has the reactions
  of `inOut` between distinct complexes, every `WR₀` realization of it has the reaction
  `0 → X`, and each positive class of `inOut` contains exactly one positive equilibrium of it
  for all positive rate constants. -/

namespace DomainsTest.Biology.Dynamics.WeaklyReversibleDeficiencyZeroRealizations

/-! ### Complexes in `ℝⁿ` -/

section RealComplexes

open Domains.Biology.Dynamics.WeaklyReversibleDeficiencyZeroRealizations
open MathlibExt.Biology.Dynamics (RealExponentNetwork)
open Domains.Biology.Dynamics.ComplexBalancedGLV (EGraph)

/-- The E-graph `0 ⇌ ½X` on one species: vertex `v` sits at `v / 2`, with the edges `(0, 1)` and
`(1, 0)`. -/
noncomputable def halfRev : EGraph 1 (Fin 2) where
  vertex v _ := (v.val : ℝ) / 2
  vertex_injective a b h := by
    have := congrFun h 0
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num at this
  edges := {(0, 1), (1, 0)}
  fst_ne_snd e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide

/-- The edge `0 → ½X` of `halfRev`. -/
def e₀₁ : halfRev.edges := ⟨(0, 1), by simp [halfRev]⟩

/-- The edge `½X → 0` of `halfRev`. -/
def e₁₀ : halfRev.edges := ⟨(1, 0), by simp [halfRev]⟩

/-- At every state `x` and for all rate constants `l`, the field of `halfRev` is
`l(0 → ½X) / 2 - l(½X → 0) √x / 2`; for `x < 0` both sides use Lean's conventions `√x = 0` and
`x ^ (1 / 2 : ℝ) = 0`. -/
theorem halfRev_massActionField (l : halfRev.edges → ℝ) (x : Fin 1 → ℝ) :
    halfRev.network.massActionField l x = fun _ => l e₀₁ / 2 - l e₁₀ * √(x 0) / 2 := by
  have huniv : (Finset.univ : Finset halfRev.edges) = {e₀₁, e₁₀} := by
    ext ⟨e, he⟩
    simp only [halfRev, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [e₀₁, e₁₀]
  funext s
  fin_cases s
  rw [RealExponentNetwork.massActionField, huniv,
    Finset.sum_pair (by simp [e₀₁, e₁₀, Subtype.ext_iff])]
  simp [EGraph.network, RealExponentNetwork.reactionVector, halfRev, e₀₁, e₁₀,
    Real.sqrt_eq_rpow]
  ring

/-- **A fractional complex.** With unit rate constants, the field of `halfRev`, the E-graph
`0 ⇌ ½X`, is `(1 - √x) / 2` at every state `x`; for `x < 0` both sides use Lean's conventions
`√x = 0` and `x ^ (1 / 2 : ℝ) = 0`. -/
example (x : Fin 1 → ℝ) :
    halfRev.network.massActionField (fun _ => 1) x = fun _ => (1 - √(x 0)) / 2 := by
  rw [halfRev_massActionField]
  funext _
  ring

/-- `halfRev` is weakly reversible of deficiency zero. -/
theorem halfRev_isWR0 : IsWR0 halfRev := by
  refine ⟨fun ⟨e, he⟩ => ?_, ?_⟩
  · simp only [halfRev, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact .single ⟨e₁₀, rfl, rfl⟩
    · exact .single ⟨e₀₁, rfl, rfl⟩
  · have hadj : (SimpleGraph.fromRel fun u v : Fin 2 => (u, v) ∈ halfRev.edges).Adj 0 1 := by
      simp [SimpleGraph.fromRel_adj, halfRev]
    have hcomp : Nat.card (SimpleGraph.fromRel
        fun u v : Fin 2 => (u, v) ∈ halfRev.edges).ConnectedComponent = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨SimpleGraph.Preconnected.subsingleton_connectedComponent fun u v => ?_,
        inferInstance⟩
      fin_cases u <;> fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact hadj.reachable
      · exact hadj.symm.reachable
      · exact SimpleGraph.Reachable.refl _
    have hdim : Module.finrank ℝ halfRev.network.stoichiometricSubspace = 1 := by
      set v := halfRev.network.reactionVector e₀₁ with hv
      have hv0 : v ≠ 0 := fun h => by
        have := congrFun h 0
        simp [v, RealExponentNetwork.reactionVector, EGraph.network, halfRev, e₀₁] at this
      have hS : halfRev.network.stoichiometricSubspace = Submodule.span ℝ {v} := by
        refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2
          (Set.singleton_subset_iff.2 (Submodule.subset_span ⟨e₀₁, rfl⟩)))
        rintro _ ⟨⟨e, he⟩, rfl⟩
        simp only [halfRev, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Submodule.subset_span (Set.mem_singleton _)
        · have e₁ : halfRev.network.reactionVector e₁₀ = (-1 : ℝ) • v := by
            funext s
            fin_cases s
            simp [v, RealExponentNetwork.reactionVector, EGraph.network, halfRev, e₀₁, e₁₀]
          exact e₁ ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      rw [hS, finrank_span_singleton hv0]
    simp only [EGraph.deficiency, hdim, hcomp]
    simp

/-- The network `0 → X` (reaction `0`), `½X → 0` (reaction `1`) on one species. -/
noncomputable def halfBurst : RealExponentNetwork (Fin 1) (Fin 2) where
  src r _ := if r = 0 then 0 else 1 / 2
  prod r _ := if r = 0 then 1 else 0

/-- On the positive orthant, the field of `halfBurst` at rates `κ` is that of `halfRev` at the
rates `2 κ 0` on `0 → ½X` and `κ 1` on `½X → 0`. -/
theorem isRealization_halfBurst_halfRev (κ : Fin 2 → ℝ) :
    IsRealization halfBurst κ halfRev.network
      (fun e => if e = e₀₁ then 2 * κ 0 else κ 1) := by
  intro x _
  rw [halfRev_massActionField]
  funext s
  fin_cases s
  simp [RealExponentNetwork.massActionField, RealExponentNetwork.reactionVector, halfBurst,
    Fin.sum_univ_two, Real.sqrt_eq_rpow, e₀₁, e₁₀, Subtype.ext_iff]
  ring

/-- `halfBurst` is realizable by `halfRev`. -/
theorem halfBurst_isRealizableBy_halfRev : IsRealizableBy halfBurst halfRev.network := by
  intro κ hκ
  refine ⟨_, fun e => ?_, isRealization_halfBurst_halfRev κ⟩
  split_ifs
  · exact mul_pos two_pos (hκ 0)
  · exact hκ 1

-- Adapted from the test `parallelNet_not_isWeaklyReversible` (DomainsTest, DeficiencyZero/API).
/-- **Non-vacuity.** `halfBurst` is not weakly reversible. -/
example : ¬ halfBurst.IsWeaklyReversible := by
  intro h
  rcases Relation.ReflTransGen.cases_head (h 0) with h1 | ⟨c, ⟨r, hr, -⟩, -⟩
  · have := congrFun h1 0
    simp [halfBurst] at this
  · have := congrFun hr 0
    fin_cases r <;> norm_num [halfBurst] at this

/-- **Non-vacuity.** `halfBurst` is `WR₀`-realizable although it is not weakly reversible. -/
theorem halfBurst_isWR0Realizable : IsWR0Realizable halfBurst := by
  intro κ hκ
  obtain ⟨κ', hκ', h⟩ := halfBurst_isRealizableBy_halfRev κ hκ
  exact ⟨Fin 2, inferInstance, halfRev, κ', halfRev_isWR0, hκ', h⟩

/-- Every `WR₀` E-graph on one species, with a vertex type in `Type`, by which `halfBurst` is
realizable has, for all `y` and `y'` in `ℝ¹`, an edge from `y` to `y'` exactly when `halfRev`
does. -/
example {V : Type} [Fintype V] (G : EGraph 1 V) (hG : IsWR0 G)
    (hreal : IsRealizableBy halfBurst G.network) (y y' : Fin 1 → ℝ) :
    G.network.Reacts y y' ↔ halfRev.network.Reacts y y' := by
  obtain ⟨V₀, _, G₀, hG₀, hreal₀, huniq⟩ :=
    existsUnique_isRealizableBy_of_isWR0Realizable.{0, 0} halfBurst_isWR0Realizable
  rw [huniq V G hG hreal, ← huniq (Fin 2) halfRev halfRev_isWR0 halfBurst_isRealizableBy_halfRev]

/-- Uniqueness at fixed rate constants: if `halfRev` with positive rate constants `l` realizes
`halfBurst` at positive rates `κ`, then `l` puts `2 κ 0` on the edge `0 → ½X`. -/
example {κ : Fin 2 → ℝ} (hκ : ∀ r, 0 < κ r) {l : halfRev.edges → ℝ} (hl : ∀ e, 0 < l e)
    (h : IsRealization halfBurst κ halfRev.network l) : l e₀₁ = 2 * κ 0 := by
  have hl' : ∀ e, 0 < (fun e => if e = e₀₁ then 2 * κ 0 else κ 1) e := fun e => by
    dsimp only
    split_ifs
    · exact mul_pos two_pos (hκ 0)
    · exact hκ 1
  have h' : IsRealization halfRev.network (fun e => if e = e₀₁ then 2 * κ 0 else κ 1)
      halfRev.network l := fun x hx =>
    (h x hx).trans (isRealization_halfBurst_halfRev κ x hx).symm
  have key := (wr0Realization_unique halfRev_isWR0 halfRev_isWR0 hl' hl h'
    (halfRev.vertex 0) (halfRev.vertex 1)).2
  have hfilter : Finset.univ.filter (fun e : halfRev.edges => halfRev.network.src e =
      halfRev.vertex 0 ∧ halfRev.network.prod e = halfRev.vertex 1) = {e₀₁} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      EGraph.network, halfRev.vertex_injective.eq_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Subtype.ext (Prod.ext h₁ h₂)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  simp only [hfilter, Finset.sum_singleton, ↓reduceIte] at key
  exact key.symm

/-- **The deficiency-zero conclusion for `halfBurst`.** For all positive rate constants and every
positive state `x₀`, there is exactly one positive zero `x` of the field of `halfBurst` with
`x - x₀` in the stoichiometric subspace of `halfRev`. -/
example {κ : Fin 2 → ℝ} (hκ : ∀ r, 0 < κ r) {x₀ : Fin 1 → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃! x : Fin 1 → ℝ, (∀ s, 0 < x s) ∧ x - x₀ ∈ halfRev.network.stoichiometricSubspace ∧
      halfBurst.massActionField κ x = 0 :=
  existsUnique_equilibrium_of_isRealizableBy halfRev_isWR0 halfBurst_isRealizableBy_halfRev hκ
    hx₀

/-- The single inflow `0 → A` on the species `A = 0`, `B = 1`. -/
def inflowA : RealExponentNetwork (Fin 2) (Fin 1) := ⟨fun _ _ => 0, fun _ s => 1 - s.val⟩

/-- The two inflows `0 → A` (reaction `0`) and `0 → B` (reaction `1`). -/
def inflowAB : RealExponentNetwork (Fin 2) (Fin 2) :=
  ⟨fun _ _ => 0, fun r s => if s = r then 1 else 0⟩

/-- **Boundary.** The reaction cone of `0 → A` at `0` lies in that of `0 → A`, `0 → B`, but
`0 → A` is not realizable by `0 → A`, `0 → B`. -/
example : reactionCone inflowA 0 ≤ reactionCone inflowAB 0 ∧
    ¬ IsRealizableBy inflowA inflowAB := by
  refine ⟨Submodule.span_le.2 ?_, fun h => ?_⟩
  · rintro _ ⟨⟨r, hr⟩, rfl⟩
    fin_cases r
    exact Submodule.subset_span ⟨⟨0, rfl⟩, funext fun s => by
      fin_cases s <;> simp [inflowA, inflowAB, RealExponentNetwork.reactionVector]⟩
  · obtain ⟨k, hk, hkk⟩ := h (fun _ => 1) fun _ => one_pos
    have := congrFun (hkk (fun _ => 1) fun _ => one_pos) 1
    simp [RealExponentNetwork.massActionField, RealExponentNetwork.reactionVector, inflowA,
      inflowAB] at this
    linarith [hk 1]

end RealComplexes

/-! ### Natural-number complexes -/

section NatComplexes

open MathlibExt.Biology.Dynamics.ComplexBalanced ReactionNetwork
open Domains.Biology.Dynamics.WeaklyReversibleDeficiencyZeroRealizations.NatComplexes

/-- The inflow-outflow network `0 → X` (reaction `0`), `X → 0` (reaction `1`): reaction `r` has
`r` copies of `X` as source and `1 - r` as product. -/
def inOut : ReactionNetwork (Fin 1) (Fin 2) := ⟨fun r _ => r.val, fun r _ => 1 - r.val⟩

/-- The network `0 → 2X` (reaction `0`), `X → 0` (reaction `1`). -/
def burst : ReactionNetwork (Fin 1) (Fin 2) := ⟨fun r _ => r.val, fun r _ => 2 - 2 * r.val⟩

/-- `inOut` is weakly reversible. -/
theorem inOut_isWeaklyReversible : inOut.IsWeaklyReversible := by
  intro r
  refine .single ⟨1 - r, ?_, ?_⟩ <;> fin_cases r <;> rfl

/-- `inOut` has deficiency zero. -/
theorem inOut_deficiency : inOut.deficiency = 0 := by
  refine (deficiency_eq_zero_iff inOut).2 fun α hα η => ?_
  have h := congrFun hα 0
  simp only [inOut, Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at h
  simp only [inOut, Fin.sum_univ_two]
  norm_num at h ⊢
  linear_combination (η (fun _ => 1) - η (fun _ => 0)) * h

/-- `inOut` is weakly reversible of deficiency zero (a notation, not a declaration). -/
local notation "inOutWR0" =>
  (And.intro inOut_isWeaklyReversible inOut_deficiency : IsWR0 inOut)

/-- On the positive orthant, the field of `burst` at rates `(κ₀, κ₁)` is that of `inOut` at rates
`(2 κ₀, κ₁)`. -/
theorem isRealization_burst_inOut (κ : Fin 2 → ℝ) :
    IsRealization burst κ inOut ![2 * κ 0, κ 1] := by
  intro x _
  funext s
  fin_cases s
  simp [massActionField, burst, inOut, Fin.sum_univ_two]
  ring

/-- `burst` is realizable by `inOut`. -/
theorem burst_isRealizableBy_inOut : IsRealizableBy burst inOut := by
  intro κ hκ
  refine ⟨![2 * κ 0, κ 1], fun r => ?_, isRealization_burst_inOut κ⟩
  fin_cases r
  · simpa using mul_pos two_pos (hκ 0)
  · simpa using hκ 1

-- Adapted from the test `parallelNet_not_isWeaklyReversible` (DomainsTest, DeficiencyZero/API).
/-- **Non-vacuity.** `burst` is not weakly reversible. -/
example : ¬ burst.IsWeaklyReversible := by
  intro h
  have h0 := h 0
  simp only [burst] at h0
  rcases Relation.ReflTransGen.cases_head h0 with h1 | ⟨c, ⟨r, hr, -⟩, -⟩
  · have := congrFun h1 0
    simp at this
  · have := congrFun hr 0
    simp only at this
    omega

/-- **Non-vacuity.** `burst` is `WR₀`-realizable although it is not weakly reversible. -/
theorem burst_isWR0Realizable : IsWR0Realizable burst := by
  intro κ hκ
  obtain ⟨κ', hκ', h⟩ := burst_isRealizableBy_inOut κ hκ
  exact ⟨Fin 2, inferInstance, inOut, κ', inOutWR0, hκ', h⟩

/-- Some `WR₀` network realizing `burst` has, between distinct complexes, the reactions of
`inOut`. -/
example : ∃ (ρ' : Type) (_ : Fintype ρ') (N' : ReactionNetwork (Fin 1) ρ'), IsWR0 N' ∧
    IsRealizableBy burst N' ∧
      ∀ y y' : Fin 1 → ℕ, y ≠ y' → (inOut.Reacts y y' ↔ N'.Reacts y y') := by
  have key : ∃ (ρ' : Type) (_ : Fintype ρ') (N' : ReactionNetwork (Fin 1) ρ'), IsWR0 N' ∧
      IsRealizableBy burst N' ∧ ∀ (ρ'' : Type) [Fintype ρ''] (N'' : ReactionNetwork (Fin 1) ρ''),
        IsWR0 N'' → IsRealizableBy burst N'' →
          ∀ y y' : Fin 1 → ℕ, y ≠ y' → (N''.Reacts y y' ↔ N'.Reacts y y') :=
    existsUnique_isRealizableBy_of_isWR0Realizable burst_isWR0Realizable
  obtain ⟨ρ', _, N', hN', hreal, huniq⟩ := key
  exact ⟨ρ', inferInstance, N', hN', hreal, huniq (Fin 2) inOut inOutWR0
    burst_isRealizableBy_inOut⟩

/-- Every weakly reversible deficiency-zero realization of `burst`, at any positive rate
constants, has the inflow `0 → X`, as `inOut` does. -/
example {κ : Fin 2 → ℝ} (hκ : ∀ r, 0 < κ r) {ρ₂ : Type*} [Fintype ρ₂]
    {N₂ : ReactionNetwork (Fin 1) ρ₂} {k₂ : ρ₂ → ℝ} (hN₂ : IsWR0 N₂) (hk₂ : ∀ r, 0 < k₂ r)
    (h₂ : IsRealization burst κ N₂ k₂) : N₂.Reacts (fun _ => 0) (fun _ => 1) := by
  obtain ⟨k₁, hk₁, h₁⟩ := burst_isRealizableBy_inOut (fun _ => 1) fun _ => one_pos
  refine (wr0Realization_reacts_iff_of_isWR0Realizable burst_isWR0Realizable
    (fun _ => one_pos) hκ inOutWR0 hk₁ h₁ hN₂ hk₂ h₂ (by decide)).1 ⟨0, rfl, rfl⟩

/-- Uniqueness at fixed rate constants: if `inOut` with positive rate constants `k` realizes
`burst` at positive rates `κ`, then the rate constants of `inOut` on the reactions `0 → X` add up
to `2 κ 0`. -/
example {κ : Fin 2 → ℝ} (hκ : ∀ r, 0 < κ r) {k : Fin 2 → ℝ} (hk : ∀ r, 0 < k r)
    (h : IsRealization burst κ inOut k) :
    ∑ r ∈ Finset.univ.filter (fun r => inOut.src r = (fun _ => 0) ∧ inOut.prod r = (fun _ => 1)),
      k r = 2 * κ 0 := by
  have hk' : ∀ r, 0 < (![2 * κ 0, κ 1] : Fin 2 → ℝ) r := fun r => by
    fin_cases r
    · simpa using mul_pos two_pos (hκ 0)
    · simpa using hκ 1
  have h' : IsRealization inOut ![2 * κ 0, κ 1] inOut k :=
    (fun x hx => (h x hx).trans (isRealization_burst_inOut κ x hx).symm)
  have := (wr0Realization_unique inOutWR0 inOutWR0 hk' hk h'
    (y := fun _ => 0) (y' := fun _ => 1) (by decide)).2
  rw [← this, Finset.sum_filter, Fin.sum_univ_two]
  simp [inOut, funext_iff]

/-- **The deficiency-zero conclusion for `burst`.** For all positive rate constants, every
positive class of `inOut` contains exactly one positive equilibrium of `burst`. -/
example {κ : Fin 2 → ℝ} (hκ : ∀ r, 0 < κ r) {x₀ : Fin 1 → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃! x : Fin 1 → ℝ, (∀ s, 0 < x s) ∧ x - x₀ ∈ inOut.stoichiometricSubspace ∧
      burst.massActionField κ x = 0 :=
  (localAsymptoticStability_of_isRealizableBy inOutWR0 burst_isRealizableBy_inOut hκ hx₀).1

end NatComplexes

end DomainsTest.Biology.Dynamics.WeaklyReversibleDeficiencyZeroRealizations
