/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Dynamics.LotkaVolterraCommunities
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for communities and their stability in Lotka–Volterra systems
-/

namespace DomainsTest.Biology.Dynamics.LotkaVolterraCommunities

open Matrix Filter
open scoped Topology
open Domains.Biology.Dynamics.LotkaVolterraCommunities
open MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra (lvField)
open Domains.Biology.StatisticalGenetics.TwinConcordanceSusceptibility (susceptibleGenotypes)

/-! Communities of two concrete states. -/

example : community (![1, 0, 2] : Fin 3 → ℝ) = {0, 2} := by
  ext i
  fin_cases i <;> simp [community, susceptibleGenotypes]

example : community (0 : Fin 3 → ℝ) = ∅ := by
  ext i
  simp [community, susceptibleGenotypes]

/-! One species with `p' = p (2 - p)`: the states `0` and `2` are equilibria, `1` is not. -/

local notation "a₁" => (![2] : Fin 1 → ℝ)
local notation "B₁" => (!![1] : Matrix (Fin 1) (Fin 1) ℝ)

example : IsEquilibrium a₁ B₁ ![2] := by
  refine ⟨fun i => by fin_cases i; norm_num, fun i _ => ?_⟩
  fin_cases i
  simp [mulVec, dotProduct]

example : IsEquilibrium a₁ B₁ 0 := ⟨fun _ => le_rfl, fun _ h => absurd h (lt_irrefl _)⟩

example : ¬ IsEquilibrium a₁ B₁ ![1] := by
  rintro ⟨-, h⟩
  have := h 0 (by norm_num)
  norm_num [mulVec, dotProduct] at this

-- The community matrix of the equilibrium `2` is the `1 × 1` matrix `-2`, so it is internally
-- stable, and with a single species it is strictly stable.
private theorem strictlyStable_two : IsStrictlyStable a₁ B₁ ![2] := by
  have hc : community (![2] : Fin 1 → ℝ) = Finset.univ := by
    ext i
    fin_cases i
    simp [community, susceptibleGenotypes]
  have hM : (-(diagonal (fun i : community (![2] : Fin 1 → ℝ) => (![2] : Fin 1 → ℝ) i) *
      Matrix.submatrix B₁ ((↑) : community (![2] : Fin 1 → ℝ) → Fin 1) (↑))) =
      (-2 : ℝ) • (1 : Matrix (community (![2] : Fin 1 → ℝ)) (community (![2] : Fin 1 → ℝ)) ℝ) := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    obtain ⟨i, hi⟩ := i
    fin_cases i
    simp
  refine ⟨⟨⟨fun i => by fin_cases i; norm_num, fun i _ => ?_⟩, ?_⟩, Finset.subset_univ _, ?_⟩
  · fin_cases i
    simp [mulVec, dotProduct]
  · rw [hM]
    exact isHurwitz_smul_one (by norm_num)
  · intro i _ hi
    exact absurd (by rw [hc]; exact Finset.mem_univ i) hi

-- At the equilibrium `2` the Jacobian is the `1 × 1` matrix `-2`.
example : jacobian a₁ B₁ ![2] = !![-2] := by
  have hB : B₁ *ᵥ ![2] = ![2] := by
    ext i
    fin_cases i
    simp [mulVec, dotProduct]
  have ha : a₁ - B₁ *ᵥ ![2] = 0 := by
    rw [hB]
    ext i
    fin_cases i
    simp
  rw [jacobian, ha, show (diagonal 0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 from diagonal_zero, zero_sub]
  ext i j
  fin_cases i
  fin_cases j
  simp

-- The constant curve at the equilibrium `2` is a solution.
example : IsSolution a₁ B₁ (fun _ => ![2]) := by
  intro t _
  have h0 : lvField a₁ (-B₁) ![2] = 0 := by
    ext i
    fin_cases i
    norm_num [lvField]
  rw [h0]
  exact (hasDerivAt_const t _).hasDerivWithinAt

/-! Two species with growth rates `-1` and `B = 0`: the state `0` is strictly stable. -/

example : IsStrictlyStable (fun _ : Fin 2 => -1) 0 0 := by
  have : IsEmpty (community (0 : Fin 2 → ℝ)) :=
    ⟨fun x => by simpa [community, susceptibleGenotypes] using x.2⟩
  refine ⟨⟨⟨fun _ => le_rfl, fun _ h => absurd h (lt_irrefl _)⟩, ?_⟩, Finset.subset_univ _, ?_⟩
  · intro μ hμ
    simp [spectrum.of_subsingleton] at hμ
  · intro i _ _
    simp

/-! Two species that do not interact, each with `p_i' = p_i (1 - p_i)`. The state `(1, 0)` is
`{0}`-stable but not strictly stable. -/

local notation "a₂" => (![1, 1] : Fin 2 → ℝ)

private theorem internallyStable_one_zero : IsInternallyStable a₂ 1 ![1, 0] := by
  have hM : (-(diagonal (fun i : community (![1, 0] : Fin 2 → ℝ) => (![1, 0] : Fin 2 → ℝ) i) *
      (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix ((↑) : community (![1, 0] : Fin 2 → ℝ) → Fin 2)
        (↑))) =
      (-1 : ℝ) • (1 : Matrix (community (![1, 0] : Fin 2 → ℝ))
        (community (![1, 0] : Fin 2 → ℝ)) ℝ) := by
    have hsub : Subsingleton (community (![1, 0] : Fin 2 → ℝ)) := by
      constructor
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [community, susceptibleGenotypes, Finset.mem_filter, Finset.mem_univ, true_and]
        at hi hj
      fin_cases i <;> fin_cases j <;> simp_all
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    obtain ⟨i, hi⟩ := i
    simp only [community, susceptibleGenotypes, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    fin_cases i
    · simp
    · simp at hi
  refine ⟨⟨fun i => by fin_cases i <;> norm_num, fun i hi => ?_⟩, ?_⟩
  · fin_cases i
    · simp
    · simp at hi
  · rw [hM]
    exact isHurwitz_smul_one (by norm_num)

example : IsQStable a₂ 1 {0} ![1, 0] := by
  refine ⟨internallyStable_one_zero, ?_, ?_⟩
  · intro i hi
    simp only [community, susceptibleGenotypes, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    fin_cases i
    · simp
    · simp at hi
  · intro i hi hni
    simp only [Finset.mem_singleton] at hi
    subst hi
    simp [community, susceptibleGenotypes] at hni

example : ¬ IsStrictlyStable a₂ 1 ![1, 0] := by
  rintro ⟨-, -, h⟩
  have := h 1 (Finset.mem_univ _) (by simp [community, susceptibleGenotypes])
  norm_num at this

/-! One species with `p' = -p²` (`a = 0`, `B = 1`), and `Q` that species: the equilibrium `0` is
saturated but not stable against invasion. -/

example : IsQSaturated (0 : Fin 1 → ℝ) 1 Finset.univ 0 :=
  ⟨⟨fun _ => le_rfl, fun _ h => absurd h (lt_irrefl _)⟩, Finset.subset_univ _,
    fun _ _ _ => by simp⟩

example : ¬ IsQStable (0 : Fin 1 → ℝ) 1 Finset.univ 0 := by
  rintro ⟨-, -, h⟩
  have := h 0 (Finset.mem_univ _) (by simp [community, susceptibleGenotypes])
  simp at this

/-! D-stability and internal D-stability. -/

example : IsDStable (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro d hd
  have : diagonal d * (-1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (-d 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [this]
  exact isHurwitz_smul_one (by linarith [hd 0])

-- The one-species equilibrium `2` is internally D-stable: its `1 × 1` matrix `-B_II = -1` is.
example : IsInternallyDStable a₁ B₁ ![2] := by
  refine ⟨⟨fun i => by fin_cases i; norm_num, fun i _ => ?_⟩, fun d hd => ?_⟩
  · fin_cases i
    simp [mulVec, dotProduct]
  · have hsub : Subsingleton (community (![2] : Fin 1 → ℝ)) := by
      constructor
      rintro ⟨i, _⟩ ⟨j, _⟩
      fin_cases i
      fin_cases j
      rfl
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : community (![2] : Fin 1 → ℝ),
        i₀ = ⟨0, by simp [community, susceptibleGenotypes]⟩ :=
      ⟨_, rfl⟩
    have hM : diagonal d * (-(Matrix.submatrix B₁ ((↑) : community (![2] : Fin 1 → ℝ) → Fin 1)
        (↑))) = (-d i₀) • (1 : Matrix (community (![2] : Fin 1 → ℝ))
          (community (![2] : Fin 1 → ℝ)) ℝ) := by
      ext i j
      have hij : i = j := Subsingleton.elim i j
      subst hij
      have hi : i = i₀ := Subsingleton.elim i i₀
      subst hi
      simp
    rw [hM]
    exact isHurwitz_smul_one (by linarith [hd i₀])

/-! The `1 × 1` zero matrix does not attract. -/

example : ¬ IsLinearlyAttracting (0 : Matrix (Fin 1) (Fin 1) ℝ) Set.univ := by
  intro h
  have := h (fun _ => 1)
    (fun t _ => by simpa using (hasDerivAt_const t (1 : Fin 1 → ℝ)).hasDerivWithinAt)
    (Set.mem_univ _)
  rw [tendsto_const_nhds_iff] at this
  exact one_ne_zero (congrFun this 0)

/-! The bound on strictly stable, internally D-stable equilibria, under the exclusion principle for
internally D-stable communities as a hypothesis: if every equilibrium that is `Q`-stable for the
community `Q` of an internally D-stable equilibrium `q` equals `q`, then strictly stable,
internally D-stable equilibria with nested communities are equal, and there are finitely many of
them, at most `choose N ⌊N/2⌋`. -/

section Sperner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
-- Sperner's bound: a set of states in which any two with nested communities are equal is finite,
-- with at most `choose N ⌊N/2⌋` elements, since its communities form an antichain.
private theorem ncard_le_choose_of_antichain {S : Set (ι → ℝ)}
    (h : ∀ p ∈ S, ∀ q ∈ S, community p ⊆ community q → p = q) :
    S.Finite ∧ S.ncard ≤ (Fintype.card ι).choose (Fintype.card ι / 2) := by
  classical
  have hinj : Set.InjOn community S := fun p hp q hq hpq => h p hp q hq hpq.le
  have hfin : S.Finite := Set.Finite.of_finite_image (Set.toFinite _) hinj
  refine ⟨hfin, ?_⟩
  have hanti : IsAntichain (· ⊆ ·) (SetLike.coe (hfin.toFinset.image community)) := by
    intro s hs t ht hst hle
    simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image] at hs ht
    obtain ⟨p, hp, rfl⟩ := hs
    obtain ⟨q, hq, rfl⟩ := ht
    exact hst (congrArg community (h p hp q hq hle))
  have hcard : (hfin.toFinset.image community).card = S.ncard := by
    rw [Finset.card_image_of_injOn (by simpa using hinj), Set.ncard_eq_toFinset_card S hfin]
  rw [← hcard]
  exact hanti.sperner

-- If every equilibrium that is `Q`-stable for the community `Q` of an internally D-stable
-- equilibrium `q` equals `q`, then strictly stable, internally D-stable equilibria with nested
-- communities are equal, and there are finitely many of them, at most `choose N ⌊N/2⌋`.
example {a : ι → ℝ} {B : Matrix ι ι ℝ}
    (hexcl : ∀ q, IsInternallyDStable a B q → ∀ p, IsQStable a B (community q) p → p = q) :
    (∀ p q, IsStrictlyStable a B p → IsInternallyDStable a B p → IsStrictlyStable a B q →
        IsInternallyDStable a B q → community p ⊆ community q → p = q) ∧
      {p | IsStrictlyStable a B p ∧ IsInternallyDStable a B p}.Finite ∧
      {p | IsStrictlyStable a B p ∧ IsInternallyDStable a B p}.ncard ≤
        (Fintype.card ι).choose (Fintype.card ι / 2) := by
  have hanti : ∀ p q, IsStrictlyStable a B p → IsInternallyDStable a B p →
      IsStrictlyStable a B q → IsInternallyDStable a B q → community p ⊆ community q →
        p = q := by
    intro p q hp _ _ hqD hpq
    exact hexcl q hqD p ⟨hp.1, hpq, fun i _ hi => hp.2.2 i (Finset.mem_univ i) hi⟩
  exact ⟨hanti, ncard_le_choose_of_antichain fun p hp q hq hpq =>
    hanti p q hp.1 hp.2 hq.1 hq.2 hpq⟩

end Sperner

/-! Sperner's bound for the three states `Pi.single i 1` of three species, whose communities `{i}`
are incomparable: at most `3` states. -/

example : (Set.range fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℝ)).ncard ≤ 3 := by
  have hc (i : Fin 3) : community (Pi.single i 1 : Fin 3 → ℝ) = {i} := by
    ext j
    by_cases h : j = i
    · subst h
      simp [community, susceptibleGenotypes]
    · simp [community, susceptibleGenotypes, Pi.single_apply, h]
  have h := (ncard_le_choose_of_antichain
    (S := Set.range fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℝ)) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      rw [hc, hc, Finset.singleton_subset_singleton] at hij
      rw [hij])).2
  simpa using h

end DomainsTest.Biology.Dynamics.LotkaVolterraCommunities
