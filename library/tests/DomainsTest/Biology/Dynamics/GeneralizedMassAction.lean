/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.Dynamics.GeneralizedMassAction
import Mathlib.Tactic.FinCases

/-! # Generalized mass action systems: examples

* A one-species reversible pair `A ⇌ 2A` with kinetic-order complexes `A/2` and `3A/2`. Its
  stoichiometric subspace `S` equals the span of its kinetic-order differences, and both have all
  three sign vectors `(-)`, `(0)` and `(+)`. With unit rate constants, every class `c' + S` with
  `c'` positive holds exactly one complex balancing equilibrium, and the species formation rate
  vanishes at the all-ones state.
* The autocatalytic mechanism `A + 2B ⇌ B + C` with kinetic-order complexes `A + B` and `2B + C`
  (the network (4.2) of Müller and Regensburger's Section 4): the stoichiometric subspace `S` and
  the orthogonal complement `S̃⊥` of the kinetic-order subspace share a nonzero sign vector, and
  some positive rate constants give two distinct complex balancing equilibria in one class
  `c' + S` with `c'` positive.
* The network `A + B ⇌ C` with kinetic-order complexes `2A + B` and `C` (the network (4.1) of
  Müller and Regensburger's Section 4, with `a = 2`, `b = c = 1`): with unit rate constants,
  every hypothesis of the source's Theorem 3.10 that does not involve `c'` holds.
* The pair `A ⇌ B` with kinetic-order complexes `(-1, 0)` and `(-3, 1)`, which have negative
  coordinates: with unit rate constants, every hypothesis of the source's Theorem 3.10 that does
  not involve `c'` holds except the nonnegativity of the kinetic-order complexes, which fails, and
  every coset `c' + S` of the stoichiometric subspace `S` holds at most one complex balancing
  equilibrium. As a network with arbitrary kinetic orders, with unit rate constants, it has
  nonnegative complexes, a vertex-balancing equilibrium, stoichiometric and kinetic-order
  subspaces with the same sign vectors, and `(+, +)` among the sign vectors of `S⊥`.
* The chain `2A ⇌ A + B ⇌ 2B` with kinetic-order complexes `4A`, `4A` and `2B`, two of which
  coincide, as a network with arbitrary kinetic orders: with unit rate constants, it has
  nonnegative complexes, a vertex-balancing equilibrium, stoichiometric and kinetic-order
  subspaces with the same sign vectors, and `(+, +)` among the sign vectors of `S⊥`.
-/

open Domains.Biology.Dynamics.GeneralizedMassAction
open Domains.Biology.Dynamics.ComplexBalancedGLV (EGraph)
open MathlibExt.Biology.Dynamics (RealExponentNetwork)

namespace DomainsTest.Biology.Dynamics.GeneralizedMassAction

/-- The reversible pair `y₀ ⇌ y₁` with kinetic-order complexes `k₀` and `k₁`. -/
private noncomputable def pairNetwork {n : ℕ} (y₀ y₁ k₀ k₁ : Fin n → ℝ) (hy : y₀ ≠ y₁)
    (hk : k₀ ≠ k₁) : GeneralizedReactionNetwork n (Fin 2) where
  vertex := ![y₀, y₁]
  vertex_injective := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hy
    · exact absurd h.symm hy
    · rfl
  edges := {(0, 1), (1, 0)}
  fst_ne_snd := by decide
  kineticComplex := ![k₀, k₁]
  kineticComplex_injective := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hk
    · exact absurd h.symm hk
    · rfl

section Pair

variable {n : ℕ} {y₀ y₁ k₀ k₁ : Fin n → ℝ} (hy : y₀ ≠ y₁) (hk : k₀ ≠ k₁)

include hy hk in
/-- A reversible pair is weakly reversible. -/
private theorem pairNetwork_isWeaklyReversible :
    (pairNetwork y₀ y₁ k₀ k₁ hy hk).network.IsWeaklyReversible := by
  -- unit weights are balanced at both complexes
  refine (exists_pos_balanced_iff_isWeaklyReversible _).1 ⟨fun _ => 1, fun _ _ => one_pos, ?_⟩
  intro v
  fin_cases v <;> simp [pairNetwork, Finset.filter_insert, Finset.filter_singleton]

include hy hk in
/-- With unit rate constants, the all-ones state is a complex balancing equilibrium. -/
private theorem one_mem_pairNetwork :
    (fun _ => 1) ∈ (pairNetwork y₀ y₁ k₀ k₁ hy hk).complexBalancingEquilibria (fun _ => 1) := by
  refine ⟨fun _ => one_pos, fun v => ?_⟩
  fin_cases v <;>
    simp [GeneralizedReactionNetwork.kineticGraph, pairNetwork, Finset.filter_insert,
      Finset.filter_singleton]

include hy hk in
/-- The reaction vector `y₁ - y₀` lies in the stoichiometric subspace. -/
private theorem sub_mem_pairNetwork :
    y₁ - y₀ ∈ (pairNetwork y₀ y₁ k₀ k₁ hy hk).network.stoichiometricSubspace :=
  Submodule.subset_span ⟨⟨(0, 1), by simp [pairNetwork]⟩, rfl⟩

end Pair

/-! ### One species: `A ⇌ 2A` with kinetic-order complexes `A/2` and `3A/2` -/

/-- The pair `A ⇌ 2A`, with kinetic-order complexes `A/2` and `3A/2`. -/
private noncomputable def oneSpecies : GeneralizedReactionNetwork 1 (Fin 2) :=
  pairNetwork ![1] ![2] ![1 / 2] ![3 / 2] (by simp) (by norm_num)

/-- The kinetic-order subspace equals the stoichiometric subspace. -/
private theorem oneSpecies_kineticOrderSubspace :
    oneSpecies.kineticOrderSubspace = oneSpecies.network.stoichiometricSubspace := by
  have h : oneSpecies.kineticGraph.network.reactionVector = oneSpecies.network.reactionVector := by
    funext ⟨e, he⟩ i
    change e ∈ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) at he
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    fin_cases i
    rcases he with rfl | rfl <;>
      simp [RealExponentNetwork.reactionVector, EGraph.network,
        GeneralizedReactionNetwork.kineticGraph, oneSpecies, pairNetwork] <;>
      norm_num
  rw [GeneralizedReactionNetwork.kineticOrderSubspace, RealExponentNetwork.stoichiometricSubspace,
    h]
  rfl

/-- The stoichiometric subspace has every sign vector: `(-)`, `(0)` and `(+)`. -/
private theorem oneSpecies_signVectors :
    oneSpecies.network.stoichiometricSubspace.signVectors = Set.univ := by
  refine Set.eq_univ_of_forall fun τ => ?_
  have hmem : (![2] - ![1] : Fin 1 → ℝ) ∈ oneSpecies.network.stoichiometricSubspace :=
    sub_mem_pairNetwork _ _
  rw [Submodule.mem_signVectors_iff]
  refine ⟨((τ 0 : SignType) : ℝ) • (![2] - ![1]), Submodule.smul_mem _ _ hmem, ?_⟩
  have hcast : ∀ s : SignType, SignType.sign (s : ℝ) = s := by
    intro s
    cases s <;> simp
  funext i
  fin_cases i
  norm_num [hcast]

/-- The kinetic-order subspace has the same sign vectors. -/
example : oneSpecies.kineticOrderSubspace.signVectors = Set.univ := by
  rw [oneSpecies_kineticOrderSubspace, oneSpecies_signVectors]

/-- With unit rate constants, every class `c' + S` of `A ⇌ 2A`, with `S` its stoichiometric
subspace and `c'` positive, holds exactly one complex balancing equilibrium. -/
example {c' : Fin 1 → ℝ} (hc' : ∀ i, 0 < c' i) :
    ∃! c, c ∈ oneSpecies.complexBalancingEquilibria (fun _ => 1) ∧
      c - c' ∈ oneSpecies.network.stoichiometricSubspace :=
  oneSpecies.existsUnique_complexBalancingEquilibrium_of_kineticOrderSubspace_eq
    (fun _ _ => one_pos) oneSpecies_kineticOrderSubspace ⟨_, one_mem_pairNetwork _ _⟩ hc'

/-- With unit rate constants, the species formation rate vanishes at the all-ones state. -/
example : oneSpecies.field (fun _ => 1) (fun _ => 1) = 0 :=
  oneSpecies.field_eq_zero_of_isComplexBalanced (one_mem_pairNetwork _ _).2

/-! ### The network (4.2): `A + 2B ⇌ B + C` with kinetic-order complexes `A + B` and `2B + C` -/

/-- The autocatalytic mechanism `A + 2B ⇌ B + C`, with kinetic-order complexes `A + B` and
`2B + C`. -/
private noncomputable def autocatalytic : GeneralizedReactionNetwork 3 (Fin 2) :=
  pairNetwork ![1, 2, 0] ![0, 1, 1] ![1, 1, 0] ![0, 2, 1]
    (fun h => by simpa using congrFun h 0) (fun h => by simpa using congrFun h 0)

/-- The stoichiometric subspace `S` and the orthogonal complement `S̃⊥` of the kinetic-order
subspace share a nonzero sign vector. -/
private theorem autocatalytic_signVectors :
    autocatalytic.network.stoichiometricSubspace.signVectors ∩
      (autocatalytic.kineticOrderSubspace.orthogonalBilin (dotProductBilin ℝ ℝ)).signVectors ≠
        {0} := by
  -- the shared sign vector is `(-, -, +)`
  intro h
  have hmem : (![-1, -1, 1] : Fin 3 → SignType) ∈
      autocatalytic.network.stoichiometricSubspace.signVectors ∩
        (autocatalytic.kineticOrderSubspace.orthogonalBilin (dotProductBilin ℝ ℝ)).signVectors := by
    rw [Set.mem_inter_iff, Submodule.mem_signVectors_iff, Submodule.mem_signVectors_iff]
    refine ⟨⟨_, sub_mem_pairNetwork _ _, ?_⟩, ⟨![-1, -2, 1], ?_, ?_⟩⟩
    · funext i
      fin_cases i <;> norm_num
    · simp only [GeneralizedReactionNetwork.kineticOrderSubspace,
        RealExponentNetwork.stoichiometricSubspace, Submodule.mem_orthogonalBilin_span,
        Set.forall_mem_range, dotProductBilin_apply_apply]
      rintro ⟨e, he⟩
      change e ∈ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) at he
      rw [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;>
        simp [RealExponentNetwork.reactionVector, EGraph.network,
          GeneralizedReactionNetwork.kineticGraph, autocatalytic, pairNetwork, dotProduct,
          Fin.sum_univ_three] <;>
        norm_num
    · funext i
      fin_cases i <;> norm_num
  rw [h] at hmem
  have := congrFun hmem 0
  simp at this

/-- Some positive rate constants give `A + 2B ⇌ B + C` two distinct complex balancing equilibria
in one class `c' + S`, with `S` its stoichiometric subspace and `c'` positive. -/
example : ∃ κ : Fin 2 × Fin 2 → ℝ, (∀ e ∈ autocatalytic.edges, 0 < κ e) ∧
    ∃ c' : Fin 3 → ℝ, (∀ i, 0 < c' i) ∧
      ∃ c₁ ∈ autocatalytic.complexBalancingEquilibria κ,
        ∃ c₂ ∈ autocatalytic.complexBalancingEquilibria κ,
          c₁ ≠ c₂ ∧ c₁ - c' ∈ autocatalytic.network.stoichiometricSubspace ∧
            c₂ - c' ∈ autocatalytic.network.stoichiometricSubspace :=
  autocatalytic.exists_rates_ne_mem_complexBalancingEquilibria
    (pairNetwork_isWeaklyReversible _ _) autocatalytic_signVectors

/-! ### The network (4.1): `A + B ⇌ C` with kinetic-order complexes `2A + B` and `C` -/

/-- The network `A + B ⇌ C`, with kinetic-order complexes `2A + B` and `C`. -/
private noncomputable def binding : GeneralizedReactionNetwork 3 (Fin 2) :=
  pairNetwork ![1, 1, 0] ![0, 0, 1] ![2, 1, 0] ![0, 0, 1]
    (fun h => by simpa using congrFun h 0) (fun h => by simpa using congrFun h 0)

/-- Scaling the coordinates by positive factors keeps the sign vectors of a subspace. -/
private theorem signVectors_map_mulLeft {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (U : Submodule ℝ (Fin n → ℝ)) :
    (U.map (LinearMap.mulLeft ℝ d)).signVectors = U.signVectors := by
  ext τ
  rw [Submodule.mem_signVectors_iff, Submodule.mem_signVectors_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, funext fun i => by simp [sign_mul, sign_pos (hd i)]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, funext fun i => by simp [sign_mul, sign_pos (hd i)]⟩

/-- The kinetic-order subspace is the stoichiometric subspace scaled coordinatewise by
`(2, 1, 1)`. -/
private theorem binding_kineticOrderSubspace :
    binding.kineticOrderSubspace =
      binding.network.stoichiometricSubspace.map (LinearMap.mulLeft ℝ ![2, 1, 1]) := by
  have h : binding.kineticGraph.network.reactionVector =
      LinearMap.mulLeft ℝ ![2, 1, 1] ∘ binding.network.reactionVector := by
    funext ⟨e, he⟩ i
    change e ∈ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) at he
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> fin_cases i <;>
      simp [RealExponentNetwork.reactionVector, EGraph.network,
        GeneralizedReactionNetwork.kineticGraph, binding, pairNetwork]
  rw [RealExponentNetwork.stoichiometricSubspace, Submodule.map_span, ← Set.range_comp,
    GeneralizedReactionNetwork.kineticOrderSubspace, RealExponentNetwork.stoichiometricSubspace, h]
  rfl

/-- With unit rate constants, `A + B ⇌ C` with kinetic-order complexes `2A + B` and `C` satisfies
every hypothesis of the source's Theorem 3.10 that does not involve `c'`. -/
example : (∀ v i, 0 ≤ binding.vertex v i) ∧ (∀ v i, 0 ≤ binding.kineticComplex v i) ∧
    (∀ v, ∃ e ∈ binding.edges, e.1 = v ∨ e.2 = v) ∧
    (∀ e ∈ binding.edges, (0 : ℝ) < (fun _ => 1) e) ∧
    (binding.complexBalancingEquilibria (fun _ => 1)).Nonempty ∧
    binding.network.stoichiometricSubspace.signVectors = binding.kineticOrderSubspace.signVectors ∧
    (fun _ => SignType.pos) ∈
      (binding.network.stoichiometricSubspace.orthogonalBilin
        (dotProductBilin ℝ ℝ)).signVectors := by
  refine ⟨?_, ?_, ?_, fun _ _ => one_pos, ⟨_, one_mem_pairNetwork _ _⟩, ?_, ?_⟩
  · intro v i
    fin_cases v <;> fin_cases i <;> simp [binding, pairNetwork]
  · intro v i
    fin_cases v <;> fin_cases i <;> simp [binding, pairNetwork]
  · intro v
    fin_cases v
    · exact ⟨(0, 1), by simp [binding, pairNetwork], Or.inl rfl⟩
    · exact ⟨(1, 0), by simp [binding, pairNetwork], Or.inl rfl⟩
  · rw [binding_kineticOrderSubspace, signVectors_map_mulLeft]
    intro i
    fin_cases i <;> norm_num
  · rw [Submodule.mem_signVectors_iff]
    refine ⟨![1, 1, 2], ?_, ?_⟩
    · simp only [RealExponentNetwork.stoichiometricSubspace,
        Submodule.mem_orthogonalBilin_span, Set.forall_mem_range, dotProductBilin_apply_apply]
      rintro ⟨e, he⟩
      change e ∈ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) at he
      rw [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;>
        simp [RealExponentNetwork.reactionVector, EGraph.network, binding, pairNetwork,
          dotProduct, Fin.sum_univ_three] <;>
        norm_num
    · funext i
      fin_cases i <;> norm_num

/-! ### `A ⇌ B` with kinetic-order complexes `(-1, 0)` and `(-3, 1)` -/

/-- The pair `A ⇌ B`, with kinetic-order complexes `(-1, 0)` and `(-3, 1)`. -/
private noncomputable def negativeOrders : GeneralizedReactionNetwork 2 (Fin 2) :=
  pairNetwork ![1, 0] ![0, 1] ![-1, 0] ![-3, 1]
    (fun h => by simpa using congrFun h 0) (fun h => by simpa using congrFun h 1)

/-- The kinetic-order subspace is the stoichiometric subspace scaled coordinatewise by
`(2, 1)`. -/
private theorem negativeOrders_kineticOrderSubspace :
    negativeOrders.kineticOrderSubspace =
      negativeOrders.network.stoichiometricSubspace.map (LinearMap.mulLeft ℝ ![2, 1]) := by
  have h : negativeOrders.kineticGraph.network.reactionVector =
      LinearMap.mulLeft ℝ ![2, 1] ∘ negativeOrders.network.reactionVector := by
    funext ⟨e, he⟩ i
    change e ∈ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) at he
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> fin_cases i <;>
      simp [RealExponentNetwork.reactionVector, EGraph.network,
        GeneralizedReactionNetwork.kineticGraph, negativeOrders, pairNetwork] <;>
      norm_num
  rw [RealExponentNetwork.stoichiometricSubspace, Submodule.map_span, ← Set.range_comp,
    GeneralizedReactionNetwork.kineticOrderSubspace, RealExponentNetwork.stoichiometricSubspace, h]
  rfl

/-- The stoichiometric and kinetic-order subspaces have the same sign vectors. -/
private theorem negativeOrders_signVectors :
    negativeOrders.network.stoichiometricSubspace.signVectors =
      negativeOrders.kineticOrderSubspace.signVectors := by
  rw [negativeOrders_kineticOrderSubspace, signVectors_map_mulLeft]
  intro i
  fin_cases i <;> norm_num

/-- The sign vector `(+, +)` is a sign vector of the orthogonal complement of the stoichiometric
subspace of `A ⇌ B` with kinetic-order complexes `(-1, 0)` and `(-3, 1)`. -/
private theorem negativeOrders_pos : (fun _ => SignType.pos) ∈
    (negativeOrders.network.stoichiometricSubspace.orthogonalBilin
      (dotProductBilin ℝ ℝ)).signVectors := by
  rw [Submodule.mem_signVectors_iff]
  refine ⟨![1, 1], ?_, ?_⟩
  · simp only [RealExponentNetwork.stoichiometricSubspace,
      Submodule.mem_orthogonalBilin_span, Set.forall_mem_range, dotProductBilin_apply_apply]
    rintro ⟨e, he⟩
    change e ∈ ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) at he
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;>
      simp [RealExponentNetwork.reactionVector, EGraph.network, negativeOrders, pairNetwork,
        dotProduct, Fin.sum_univ_two]
  · funext i
    fin_cases i <;> norm_num

/-- With unit rate constants, `A ⇌ B` with kinetic-order complexes `(-1, 0)` and `(-3, 1)`
satisfies every hypothesis of the source's Theorem 3.10 that does not involve `c'` except the
nonnegativity of the kinetic-order complexes, which fails. -/
example : (∀ v i, 0 ≤ negativeOrders.vertex v i) ∧
    ¬ (∀ v i, 0 ≤ negativeOrders.kineticComplex v i) ∧
    (∀ v, ∃ e ∈ negativeOrders.edges, e.1 = v ∨ e.2 = v) ∧
    (∀ e ∈ negativeOrders.edges, (0 : ℝ) < (fun _ => 1) e) ∧
    (negativeOrders.complexBalancingEquilibria (fun _ => 1)).Nonempty ∧
    negativeOrders.network.stoichiometricSubspace.signVectors =
      negativeOrders.kineticOrderSubspace.signVectors ∧
    (fun _ => SignType.pos) ∈
      (negativeOrders.network.stoichiometricSubspace.orthogonalBilin
        (dotProductBilin ℝ ℝ)).signVectors := by
  refine ⟨?_, ?_, ?_, fun _ _ => one_pos, ⟨_, one_mem_pairNetwork _ _⟩, negativeOrders_signVectors,
    negativeOrders_pos⟩
  · intro v i
    fin_cases v <;> fin_cases i <;> simp [negativeOrders, pairNetwork]
  · intro h
    have := h 0 0
    norm_num [negativeOrders, pairNetwork] at this
  · intro v
    fin_cases v
    · exact ⟨(0, 1), by simp [negativeOrders, pairNetwork], Or.inl rfl⟩
    · exact ⟨(1, 0), by simp [negativeOrders, pairNetwork], Or.inl rfl⟩

/-- With unit rate constants, every coset `c' + S` of `A ⇌ B` with kinetic-order complexes
`(-1, 0)` and `(-3, 1)`, with `S` its stoichiometric subspace, holds at most one complex
balancing equilibrium. -/
example (c' : Fin 2 → ℝ) :
    {c | c ∈ negativeOrders.complexBalancingEquilibria (fun _ => 1) ∧
      c - c' ∈ negativeOrders.network.stoichiometricSubspace}.Subsingleton :=
  negativeOrders.subsingleton_complexBalancingEquilibria_of_signVectors_eq (fun _ _ => one_pos)
    negativeOrders_signVectors c'

/-! ### Networks with arbitrary kinetic orders -/

/-- With unit rate constants, `A ⇌ B` with kinetic-order complexes `(-1, 0)` and `(-3, 1)`, as a
network with arbitrary kinetic orders, has nonnegative complexes, positive rate constants, a
vertex-balancing equilibrium, stoichiometric and kinetic-order subspaces with the same sign
vectors, and the sign vector `(+, +)` in the sign vectors of the orthogonal complement of its
stoichiometric subspace. -/
example : (∀ v i, 0 ≤ negativeOrders.toKineticOrderNetwork.vertex v i) ∧
    (∀ e ∈ negativeOrders.toKineticOrderNetwork.edges, (0 : ℝ) < (fun _ => 1) e) ∧
    (negativeOrders.toKineticOrderNetwork.balancingEquilibria (fun _ => 1)).Nonempty ∧
    negativeOrders.toKineticOrderNetwork.network.stoichiometricSubspace.signVectors =
      negativeOrders.toKineticOrderNetwork.kineticOrderSubspace.signVectors ∧
    (fun _ => SignType.pos) ∈
      (negativeOrders.toKineticOrderNetwork.network.stoichiometricSubspace.orthogonalBilin
        (dotProductBilin ℝ ℝ)).signVectors := by
  rw [GeneralizedReactionNetwork.toKineticOrderNetwork_balancingEquilibria,
    GeneralizedReactionNetwork.toKineticOrderNetwork_kineticOrderSubspace,
    GeneralizedReactionNetwork.toKineticOrderNetwork_toEGraph]
  refine ⟨fun v i => ?_, fun _ _ => one_pos, ⟨_, one_mem_pairNetwork _ _⟩,
    negativeOrders_signVectors, negativeOrders_pos⟩
  fin_cases v <;> fin_cases i <;> simp [negativeOrders, pairNetwork]

/-- The chain `2A ⇌ A + B ⇌ 2B`, with kinetic-order complexes `4A`, `4A` and `2B`. -/
private noncomputable def repeatedOrders : KineticOrderNetwork 2 (Fin 3) where
  vertex := ![![2, 0], ![1, 1], ![0, 2]]
  vertex_injective := by
    intro a b h
    have h0 := congrFun h 0
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num at h0
  edges := {(0, 1), (1, 0), (1, 2), (2, 1)}
  fst_ne_snd := by decide
  kineticOrder := ![![4, 0], ![4, 0], ![0, 2]]

/-- The stoichiometric subspace of `2A ⇌ A + B ⇌ 2B` is spanned by `(-1, 1)`. -/
private theorem repeatedOrders_stoichiometricSubspace :
    repeatedOrders.network.stoichiometricSubspace = ℝ ∙ ![-1, 1] := by
  apply le_antisymm
  · rw [RealExponentNetwork.stoichiometricSubspace, Submodule.span_le]
    rintro _ ⟨⟨e, he⟩, rfl⟩
    change e ∈ ({(0, 1), (1, 0), (1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨1, by
        ext i; fin_cases i <;>
          norm_num [RealExponentNetwork.reactionVector, EGraph.network, repeatedOrders]⟩
    · exact ⟨-1, by
        ext i; fin_cases i <;>
          norm_num [RealExponentNetwork.reactionVector, EGraph.network, repeatedOrders]⟩
    · exact ⟨1, by
        ext i; fin_cases i <;>
          norm_num [RealExponentNetwork.reactionVector, EGraph.network, repeatedOrders]⟩
    · exact ⟨-1, by
        ext i; fin_cases i <;>
          norm_num [RealExponentNetwork.reactionVector, EGraph.network, repeatedOrders]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨⟨(0, 1), by simp [repeatedOrders]⟩, by
      ext i; fin_cases i <;>
        norm_num [RealExponentNetwork.reactionVector, EGraph.network, repeatedOrders]⟩

/-- The kinetic-order subspace of `2A ⇌ A + B ⇌ 2B` is spanned by `(-4, 2)`. -/
private theorem repeatedOrders_kineticOrderSubspace :
    repeatedOrders.kineticOrderSubspace = ℝ ∙ ![-4, 2] := by
  rw [KineticOrderNetwork.kineticOrderSubspace_def]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨e, he⟩, rfl⟩
    change e ∈ ({(0, 1), (1, 0), (1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨0, by ext i; fin_cases i <;> norm_num [repeatedOrders]⟩
    · exact ⟨0, by ext i; fin_cases i <;> norm_num [repeatedOrders]⟩
    · exact ⟨1, by ext i; fin_cases i <;> norm_num [repeatedOrders]⟩
    · exact ⟨-1, by ext i; fin_cases i <;> norm_num [repeatedOrders]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨⟨(1, 2), by simp [repeatedOrders]⟩, by
      ext i; fin_cases i <;> norm_num [repeatedOrders]⟩

/-- The stoichiometric and kinetic-order subspaces of `2A ⇌ A + B ⇌ 2B` have the same sign
vectors. -/
private theorem repeatedOrders_signVectors :
    repeatedOrders.network.stoichiometricSubspace.signVectors =
      repeatedOrders.kineticOrderSubspace.signVectors := by
  have h : (ℝ ∙ (![-1, 1] : Fin 2 → ℝ)).map (LinearMap.mulLeft ℝ ![4, 2]) = ℝ ∙ ![-4, 2] := by
    rw [Submodule.map_span, Set.image_singleton]
    congr 2
    ext i
    fin_cases i <;> norm_num
  rw [repeatedOrders_stoichiometricSubspace, repeatedOrders_kineticOrderSubspace, ← h,
    signVectors_map_mulLeft]
  intro i
  fin_cases i <;> norm_num

/-- The sign vector `(+, +)` is a sign vector of the orthogonal complement of the stoichiometric
subspace of `2A ⇌ A + B ⇌ 2B`. -/
private theorem repeatedOrders_pos : (fun _ => SignType.pos) ∈
    (repeatedOrders.network.stoichiometricSubspace.orthogonalBilin
      (dotProductBilin ℝ ℝ)).signVectors := by
  rw [repeatedOrders_stoichiometricSubspace, Submodule.mem_signVectors_iff]
  refine ⟨![1, 1], ?_, ?_⟩
  · simp only [Submodule.mem_orthogonalBilin_span, Set.mem_singleton_iff, forall_eq,
      dotProductBilin_apply_apply]
    simp [dotProduct, Fin.sum_univ_two]
  · funext i
    fin_cases i <;> norm_num

/-- With unit rate constants, the all-ones state is a vertex-balancing equilibrium of
`2A ⇌ A + B ⇌ 2B`. -/
private theorem one_mem_repeatedOrders :
    (fun _ => 1) ∈ repeatedOrders.balancingEquilibria (fun _ => 1) := by
  rw [KineticOrderNetwork.mem_balancingEquilibria_iff]
  refine ⟨fun _ => one_pos, fun v => ?_⟩
  fin_cases v <;> simp [repeatedOrders, Finset.filter_insert, Finset.filter_singleton]

/-- With unit rate constants, the chain `2A ⇌ A + B ⇌ 2B` with kinetic-order complexes `4A`, `4A`
and `2B`, two of which coincide, has nonnegative complexes, positive rate constants, a
vertex-balancing equilibrium, stoichiometric and kinetic-order subspaces with the same sign
vectors, and the sign vector `(+, +)` in the sign vectors of the orthogonal complement of its
stoichiometric subspace. -/
example : repeatedOrders.kineticOrder 0 = repeatedOrders.kineticOrder 1 ∧
    (∀ v i, 0 ≤ repeatedOrders.vertex v i) ∧
    (∀ e ∈ repeatedOrders.edges, (0 : ℝ) < (fun _ => 1) e) ∧
    (repeatedOrders.balancingEquilibria (fun _ => 1)).Nonempty ∧
    repeatedOrders.network.stoichiometricSubspace.signVectors =
      repeatedOrders.kineticOrderSubspace.signVectors ∧
    (fun _ => SignType.pos) ∈
      (repeatedOrders.network.stoichiometricSubspace.orthogonalBilin
        (dotProductBilin ℝ ℝ)).signVectors := by
  refine ⟨rfl, fun v i => ?_, fun _ _ => one_pos, ⟨_, one_mem_repeatedOrders⟩,
    repeatedOrders_signVectors, repeatedOrders_pos⟩
  fin_cases v <;> fin_cases i <;> simp [repeatedOrders]

end DomainsTest.Biology.Dynamics.GeneralizedMassAction
