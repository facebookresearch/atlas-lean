/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ChildSelectionUnstableCores
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # Tests for unstable cores of Child-Selection matrices

The autocatalytic reaction $X \to 2X$ has the $1 \times 1$ Child-Selection matrix $(1)$, an
unstable-positive feedback and a D-unstable core with the single, simple, real positive eigenvalue
$1$. For the exchange $Y \to X$, $X \to Y$, the Child-Selection bijection that reverses the order
has sign $-1$. Adding the outflow $X \to \emptyset$ to $X \to 2X$ makes the network consistent;
Michaelis–Menten and generalized mass-action kinetics are then parameter-rich kinetic models on it,
and both admit instability. -/

namespace DomainsTest.Biology.Dynamics.ChildSelectionUnstableCores

open MathlibExt.Biology.Dynamics (RealExponentNetwork)
open Domains.Biology.Dynamics.ChildSelectionUnstableCores

/-- The autocatalytic reaction $X \to 2X$. -/
def autocatalysis : RealExponentNetwork (Fin 1) (Fin 1) where
  src _ _ := 1
  prod _ _ := 2

/-- The Child-Selection triple of $X \to 2X$: the species $X$ selects its reaction. -/
def selfSelection : ChildSelection autocatalysis where
  species := Finset.univ
  select _ := 0
  injective _ _ _ := Subtype.ext (Subsingleton.elim _ _)
  isReactant _ := by norm_num [autocatalysis]

theorem card_species : Fintype.card selfSelection.species = 1 := rfl

theorem matrix_apply (m l : selfSelection.species) : selfSelection.matrix m l = 1 := by
  simp only [ChildSelection.matrix, stoichiometricMatrix, Matrix.of_apply,
    RealExponentNetwork.reactionVector, Pi.sub_apply, autocatalysis]
  norm_num

theorem det_matrix : selfSelection.matrix.det = 1 := by
  rw [Matrix.det_eq_elem_of_card_eq_one card_species ⟨0, Finset.mem_univ 0⟩, matrix_apply]

/-- The Child-Selection matrix of $X \to 2X$ is an unstable-positive feedback. -/
theorem isUnstablePositiveFeedback : selfSelection.IsUnstablePositiveFeedback := by
  have hdet : 0 < (-1) ^ (Fintype.card selfSelection.species + 1) * selfSelection.matrix.det := by
    rw [card_species, det_matrix]
    norm_num
  refine ⟨⟨?_, fun s hs => ?_⟩, by rwa [← Fintype.card_coe]⟩
  · obtain ⟨μ, hμ, hspec⟩ := Matrix.exists_pos_mem_spectrum_of_neg_one_pow_succ_mul_det_pos hdet
    exact Matrix.isHurwitzUnstable_of_pos_mem_spectrum hμ hspec
  · have hempty : s = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      apply hs
      ext j
      simp only [Finset.mem_univ, iff_true]
      rwa [Subsingleton.elim j i]
    subst hempty
    exact Matrix.not_isHurwitzUnstable_of_isEmpty _

/-- The Child-Selection triple of $X \to 2X$ is a D-unstable core. -/
example : selfSelection.IsDUnstableCore := by
  refine ⟨isUnstablePositiveFeedback.1.1.isDUnstable, fun s hs => ?_⟩
  have hempty : s = ∅ := by
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    apply hs
    ext j
    simp only [Finset.mem_univ, iff_true]
    rwa [Subsingleton.elim j i]
  subst hempty
  rintro ⟨d, -, hd⟩
  exact Matrix.not_isHurwitzUnstable_of_isEmpty _ hd

/-- $1$ is a real eigenvalue of the Child-Selection matrix of $X \to 2X$. -/
theorem one_mem_spectrum : (1 : ℝ) ∈ spectrum ℝ selfSelection.matrix := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
    Matrix.det_eq_elem_of_card_eq_one card_species ⟨0, Finset.mem_univ 0⟩]
  simp [matrix_apply]

/-- Every real positive eigenvalue of the Child-Selection matrix of $X \to 2X$ is $1$, and it is a
simple root of the characteristic polynomial. -/
example : ∀ μ : ℝ, 0 < μ → μ ∈ spectrum ℝ selfSelection.matrix →
    μ = 1 ∧ selfSelection.matrix.charpoly.rootMultiplicity μ = 1 := by
  intro μ hμ hspec
  obtain ⟨ν, -, huniq⟩ := isUnstablePositiveFeedback.existsUnique_pos_mem_spectrum
  have h1 := huniq 1 ⟨one_pos, one_mem_spectrum⟩
  exact ⟨(huniq μ ⟨hμ, hspec⟩).trans h1.symm,
    isUnstablePositiveFeedback.1.rootMultiplicity_eq_one hμ hspec⟩

/-- The Child-Selection matrix of $X \to 2X$ is irreducible. -/
example : MetaMathlibExt.Matrix.IsSupportIrreducible selfSelection.matrix :=
  isUnstablePositiveFeedback.1.isSupportIrreducible

/-- For the Child-Selection triple of $X \to 2X$ and every constant positive reactivity $c$, the
elementary Cauchy–Binet component has positive determinant and is Hurwitz-unstable. -/
example (c : ℝ) (hc : 0 < c) :
    0 < (selfSelection.component fun _ _ => c).det ∧
      (selfSelection.component fun _ _ => c).IsHurwitzUnstable := by
  have h := isUnstablePositiveFeedback.neg_one_pow_mul_det_component_pos
    (R := fun _ _ => c) fun _ => hc
  have hc1 : selfSelection.species.card = 1 := rfl
  rw [hc1] at h
  exact ⟨by simpa using h, isUnstablePositiveFeedback.isHurwitzUnstable_component fun _ => hc⟩

/-- The exchange $Y \to X$ (reaction $0$) and $X \to Y$ (reaction $1$), with $X = 0$, $Y = 1$. -/
def exchange : RealExponentNetwork (Fin 2) (Fin 2) where
  src j m := if m = Equiv.swap 0 1 j then 1 else 0
  prod j m := if m = j then 1 else 0

/-- Each species selects the reaction that consumes it: $J(X) = 1$ and $J(Y) = 0$. -/
def swapSelection : ChildSelection exchange where
  species := Finset.univ
  select m := Equiv.swap 0 1 m.1
  injective _ _ h := Subtype.ext ((Equiv.swap 0 1).injective h)
  isReactant m := by simp [exchange]

/-- The Child-Selection bijection of `swapSelection` has sign $-1$. -/
example : Equiv.Perm.sign swapSelection.permutation = -1 := by
  have hc : swapSelection.species.card = 2 := rfl
  have hne : swapSelection.permutation ≠ 1 := by
    intro h1
    have hpos : ∀ a, swapSelection.positionMap a = a := fun a => by
      have := congrArg (fun σ : Equiv.Perm _ => σ a) h1
      simpa [ChildSelection.permutation] using this
    let a0 : Fin swapSelection.species.card := ⟨0, by rw [hc]; norm_num⟩
    let a1 : Fin swapSelection.species.card := ⟨1, by rw [hc]; norm_num⟩
    have hlt : a0 < a1 := Fin.mk_lt_mk.mpr zero_lt_one
    have hmono :=
      (swapSelection.reactions.orderEmbOfFin swapSelection.card_reactions).strictMono hlt
    rw [← hpos a0, ← hpos a1, swapSelection.orderEmbOfFin_positionMap,
      swapSelection.orderEmbOfFin_positionMap] at hmono
    have hsp := (swapSelection.species.orderIsoOfFin rfl).strictMono hlt
    set p := swapSelection.species.orderIsoOfFin rfl a0
    set p' := swapSelection.species.orderIsoOfFin rfl a1
    have hp : p.1 = 0 ∧ p'.1 = 1 := by
      have : p.1 < p'.1 := hsp
      omega
    simp only [swapSelection] at hmono
    rw [hp.1, hp.2] at hmono
    simp at hmono
  have hsupp : swapSelection.permutation.support.card = 2 := by
    have h1 : swapSelection.permutation.support.card ≤ 2 :=
      (Finset.card_le_univ _).trans (by rw [Fintype.card_fin, hc])
    have h2 : swapSelection.permutation.support.card ≠ 0 := by
      rwa [ne_eq, Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff]
    have h3 := Equiv.Perm.card_support_ne_one swapSelection.permutation
    omega
  exact (Equiv.Perm.card_support_eq_two.mp hsupp).sign_eq

/-- $X \to 2X$ together with the outflow $X \to \emptyset$. -/
def autocatalysisWithOutflow : RealExponentNetwork (Fin 1) (Fin 2) where
  src _ _ := 1
  prod j _ := if j = 0 then 2 else 0

theorem stoichiometricMatrix_withOutflow :
    stoichiometricMatrix autocatalysisWithOutflow = !![1, -1] := by
  ext m j
  fin_cases m
  fin_cases j <;> norm_num [stoichiometricMatrix, RealExponentNetwork.reactionVector,
    autocatalysisWithOutflow]

/-- $X \to 2X$, $X \to \emptyset$ is consistent. -/
theorem isConsistent_withOutflow : IsConsistent autocatalysisWithOutflow := by
  -- Both reactions at unit rate balance.
  refine ⟨fun _ => 1, fun _ => one_pos, ?_⟩
  rw [stoichiometricMatrix_withOutflow]
  ext m
  fin_cases m
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem src_nonneg_withOutflow : ∀ j m, 0 ≤ autocatalysisWithOutflow.src j m := fun _ _ => by
  norm_num [autocatalysisWithOutflow]

/-- Michaelis–Menten kinetics is a parameter-rich kinetic model on $X \to 2X$, $X \to \emptyset$. -/
example : IsKineticModel autocatalysisWithOutflow (michaelisMenten autocatalysisWithOutflow) ∧
    IsParameterRich autocatalysisWithOutflow (michaelisMenten autocatalysisWithOutflow) :=
  ⟨isKineticModel_michaelisMenten src_nonneg_withOutflow,
    isParameterRich_michaelisMenten src_nonneg_withOutflow isConsistent_withOutflow⟩

/-- So is generalized mass-action kinetics. -/
example : IsKineticModel autocatalysisWithOutflow
      (generalizedMassAction autocatalysisWithOutflow) ∧
    IsParameterRich autocatalysisWithOutflow (generalizedMassAction autocatalysisWithOutflow) :=
  ⟨isKineticModel_generalizedMassAction _,
    isParameterRich_generalizedMassAction isConsistent_withOutflow⟩

/-- The reactivities $2$ for the autocatalysis and $1$ for the outflow. -/
def reactivities : Matrix (Fin 2) (Fin 1) ℝ := !![2; 1]

theorem isReactivityPattern_reactivities :
    IsReactivityPattern autocatalysisWithOutflow reactivities := by
  intro j m
  fin_cases j <;> fin_cases m <;> norm_num [autocatalysisWithOutflow, reactivities]

/-- With these reactivities the Jacobian $SR = (1)$ is Hurwitz-unstable. -/
theorem isHurwitzUnstable_jacobian :
    (stoichiometricMatrix autocatalysisWithOutflow * reactivities).IsHurwitzUnstable := by
  have hdet : 0 < (-1) ^ (Fintype.card (Fin 1) + 1) *
      (stoichiometricMatrix autocatalysisWithOutflow * reactivities).det := by
    rw [stoichiometricMatrix_withOutflow, Matrix.det_fin_one]
    simp [reactivities, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨μ, hμ, hspec⟩ := Matrix.exists_pos_mem_spectrum_of_neg_one_pow_succ_mul_det_pos hdet
  exact Matrix.isHurwitzUnstable_of_pos_mem_spectrum hμ hspec

/-- Every parameter-rich family of rate functions on $X \to 2X$, $X \to \emptyset$ admits
instability. -/
theorem admitsInstability_of_isParameterRich {P : Type*}
    {r : P → (Fin 1 → ℝ) → Fin 2 → ℝ} (hr : IsParameterRich autocatalysisWithOutflow r) :
    AdmitsInstability autocatalysisWithOutflow r := by
  obtain ⟨p, heq, hR⟩ := hr (fun _ => 1) (fun _ => one_pos) reactivities
    isReactivityPattern_reactivities
  refine ⟨p, fun _ => 1, fun _ => one_pos, heq, ?_⟩
  rw [jacobian, hR]
  exact isHurwitzUnstable_jacobian

/-- Generalized mass-action kinetics on $X \to 2X$, $X \to \emptyset$ admits instability. -/
example : AdmitsInstability autocatalysisWithOutflow
    (generalizedMassAction autocatalysisWithOutflow) :=
  admitsInstability_of_isParameterRich
    (isParameterRich_generalizedMassAction isConsistent_withOutflow)

/-- Michaelis–Menten kinetics on $X \to 2X$, $X \to \emptyset$ admits instability. -/
example : AdmitsInstability autocatalysisWithOutflow (michaelisMenten autocatalysisWithOutflow) :=
  admitsInstability_of_isParameterRich
    (isParameterRich_michaelisMenten src_nonneg_withOutflow isConsistent_withOutflow)

end DomainsTest.Biology.Dynamics.ChildSelectionUnstableCores
