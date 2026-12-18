/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijn
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Tactic.Linarith

/-!
# Tests for ℓ-gram profile vectors and restricted de Bruijn graphs

Concrete positive and negative examples over the binary alphabet `Fin 2` with gram length
`ℓ = 2` (`k = 1`): the allowed set `S₀ = {01, 11, 10}` (no `00`), whose restricted de Bruijn
graph has the nodes `0` and `1`, the arcs `0 → 1`, `1 → 1`, `1 → 0` and the cycle lengths `1`
and `2`; the closed word `0110` and the words `0111`, `1101`, `1111` and `0010`.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.ProfileVectorsDeBruijn

open Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijn

/-- The allowed `2`-grams `01`, `11` and `10` over `{0, 1}`. -/
abbrev S₀ : Finset (Fin 2 → Fin 2) := {![0, 1], ![1, 1], ![1, 0]}

/-- Two loops `00` and `11`: a restricted de Bruijn graph that is not strongly connected. -/
abbrev S₁ : Finset (Fin 2 → Fin 2) := {![0, 0], ![1, 1]}

/-- The closed word `0110` of length `4 = 3 + 1`. -/
abbrev x₀ : Fin (3 + 1) → Fin 2 := ![0, 1, 1, 0]

/-- The word `0111`, which is not closed. -/
abbrev x₁ : Fin (3 + 1) → Fin 2 := ![0, 1, 1, 1]

/-- The word `1101`, with the same `2`-gram profile as `0110`. -/
abbrev x₂ : Fin (3 + 1) → Fin 2 := ![1, 1, 0, 1]

/-- The word `1111`. -/
abbrev x₃ : Fin (3 + 1) → Fin 2 := ![1, 1, 1, 1]

/-- The word `0010`, which contains the forbidden `2`-gram `00`. -/
abbrev x₄ : Fin (3 + 1) → Fin 2 := ![0, 0, 1, 0]

instance (S : Finset (Fin 2 → Fin 2)) (N : ℕ) (x : Fin (N + 1) → Fin 2) :
    Decidable (AllGramsIn S N x) := by
  unfold AllGramsIn; infer_instance

instance (N : ℕ) (x : Fin (N + 1) → Fin 2) : Decidable (IsClosedWord 1 N x) := by
  unfold IsClosedWord; infer_instance

instance (S : Finset (Fin 2 → Fin 2)) (z z' : Fin 1 → Fin 2) : Decidable (Arc S z z') := by
  unfold Arc; infer_instance

/-! ### Grams, profiles and closed words -/

example : gram 1 3 x₀ ⟨1, by decide⟩ = ![1, 1] := by decide
example : gram 1 3 x₀ ⟨0, by decide⟩ ≠ ![1, 1] := by decide
example : gram 1 3 x₀ ⟨2, by decide⟩ = ![1, 0] := by decide

example : profile 1 3 x₀ ![0, 1] = 1 := by decide
example : profile 1 3 x₃ ![1, 1] = 3 := by decide
example : profile 1 3 x₀ ![0, 0] = 0 := by decide
example : ∑ w, profile 1 3 x₀ w = 3 := sum_profile 3 x₀

example : AllGramsIn S₀ 3 x₀ := by decide
example : AllGramsIn S₀ 3 x₃ := by decide
example : ¬ AllGramsIn S₀ 3 x₄ := by decide

example : firstNode 1 3 x₁ = ![0] := by decide
example : lastNode 1 3 x₁ = ![1] := by decide
example : firstNode 1 3 x₁ ≠ lastNode 1 3 x₁ := by decide
example : IsClosedWord 1 3 x₀ := by decide
example : ¬ IsClosedWord 1 3 x₁ := by decide

example : restrictedProfile S₀ 3 x₀ = fun _ => 1 := by decide
example : restrictedProfile S₀ 3 x₃ ≠ fun _ => 1 := by decide
example : restrictedProfile S₀ 3 x₂ = restrictedProfile S₀ 3 x₀ := by decide
example : ∑ s : S₀, restrictedProfile S₀ 3 x₀ s = 3 :=
  sum_restrictedProfile S₀ (by decide)

/-! ### Sets of attainable profiles and profile classes -/

/-- No word of length `4` whose `2`-grams lie in `S₀` has the zero restricted profile. -/
theorem zero_not_mem_profiles : (0 : S₀ → ℤ) ∉ profiles S₀ 3 := by
  rintro ⟨x, hx, h⟩
  have := sum_restrictedProfile S₀ hx
  simp [h] at this

example : (fun _ => 1) ∈ profiles S₀ 3 := ⟨x₀, by decide, by decide⟩
example : (fun _ => 1) ∈ closedProfiles S₀ 3 := ⟨x₀, by decide, by decide, by decide⟩
example : (0 : S₀ → ℤ) ∉ closedProfiles S₀ 3 :=
  fun ⟨x, hx, _, h⟩ => zero_not_mem_profiles ⟨x, hx, h⟩
example : (fun _ => 1) ∈ profilesFrom S₀ 3 ![1] := ⟨x₂, by decide, by decide, by decide⟩
example : (0 : S₀ → ℤ) ∉ profilesFrom S₀ 3 ![1] :=
  fun ⟨x, hx, _, h⟩ => zero_not_mem_profiles ⟨x, hx, h⟩
example : (fun _ => 1) ∈ profilesTo S₀ 3 ![1] := ⟨x₂, by decide, by decide, by decide⟩
example : (0 : S₀ → ℤ) ∉ profilesTo S₀ 3 ![1] :=
  fun ⟨x, hx, _, h⟩ => zero_not_mem_profiles ⟨x, hx, h⟩
example : (fun _ => 1) ∈ profilesFromTo S₀ 3 ![0] ![0] :=
  ⟨x₀, by decide, by decide, by decide, by decide⟩
example : (0 : S₀ → ℤ) ∉ profilesFromTo S₀ 3 ![0] ![0] :=
  fun ⟨x, hx, _, _, h⟩ => zero_not_mem_profiles ⟨x, hx, h⟩

/-! The profile of `0111` separates the first-node and last-node conditions. -/

example : restrictedProfile S₀ 3 x₁ ∈ profilesFrom S₀ 3 ![0] := ⟨x₁, by decide, by decide, rfl⟩
example : restrictedProfile S₀ 3 x₁ ∈ profilesTo S₀ 3 ![1] := ⟨x₁, by decide, by decide, rfl⟩
example : restrictedProfile S₀ 3 x₁ ∉ profilesFrom S₀ 3 ![1] := by
  rintro ⟨x, hx, hf, h⟩; revert x; decide
example : restrictedProfile S₀ 3 x₁ ∉ profilesTo S₀ 3 ![0] := by
  rintro ⟨x, hx, hf, h⟩; revert x; decide
example : restrictedProfile S₀ 3 x₁ ∉ profilesFromTo S₀ 3 ![0] ![0] := by
  rintro ⟨x, hx, hf, hl, h⟩; revert x; decide
example : restrictedProfile S₀ 3 x₁ ∉ closedProfiles S₀ 3 := fun h =>
  absurd (closedProfiles_subset_nonnegSolutions S₀ 3 h).1 (by decide)

/-- The class of a word of length `4` whose `2`-grams lie in `S₀`. -/
abbrev cls (x : Fin (3 + 1) → Fin 2) (hx : AllGramsIn S₀ 3 x) : ProfileClass S₀ 3 :=
  Quotient.mk _ ⟨x, hx⟩

example : cls x₀ (by decide) = cls x₂ (by decide) :=
  Quotient.sound (show restrictedProfile S₀ 3 x₀ = restrictedProfile S₀ 3 x₂ by decide)
example : cls x₀ (by decide) ≠ cls x₃ (by decide) := by
  intro h
  have h' : restrictedProfile S₀ 3 x₀ = restrictedProfile S₀ 3 x₃ := Quotient.exact h
  exact absurd h' (by decide)
example : Nat.card (ProfileClass S₀ 3) = (profiles S₀ 3).ncard := card_profileClass S₀ 3

/-! ### The restricted de Bruijn graph -/

example : nodes S₀ = {![0], ![1]} := by decide
example : ![0] ∉ nodes ({![1, 1]} : Finset (Fin 2 → Fin 2)) := by decide

example : Arc S₀ ![0] ![1] := by decide
example : Arc S₀ ![1] ![1] := by decide
example : ¬ Arc S₀ ![0] ![0] := by decide

private theorem node_cases (z : Fin 1 → Fin 2) : z = ![0] ∨ z = ![1] := by
  revert z
  decide

/-- `D(S₀)` is strongly connected: `0 → 1`, `1 → 0` and `1 → 1` are arcs. -/
theorem isStronglyConnected_S₀ : IsStronglyConnected S₀ := by
  intro z _ z' _
  rcases node_cases z with rfl | rfl <;> rcases node_cases z' with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by decide)
  · exact Relation.ReflTransGen.single (by decide)
  · exact Relation.ReflTransGen.refl

/-- In `D(S₁)` (two loops) the node `1` cannot be reached from the node `0`. -/
theorem not_isStronglyConnected_S₁ : ¬ IsStronglyConnected S₁ := by
  intro h
  have key : ∀ z, Relation.ReflTransGen (Arc S₁) ![0] z → z = ![0] := by
    intro z hz
    induction hz with
    | refl => rfl
    | tail _ hab ih =>
      subst ih
      obtain ⟨s, hs, h1, h2⟩ := hab
      rw [← h2]
      have : s = ![0, 0] ∨ s = ![1, 1] := by simpa using hs
      rcases this with rfl | rfl
      · decide
      · exact absurd h1 (by decide)
  exact absurd (key _ (h ![0] (by decide) ![1] (by decide))) (by decide)

example : incidence S₀ ⟨![1], by decide⟩ ⟨![0, 1], by decide⟩ = 1 := by decide
example : incidence S₀ ⟨![0], by decide⟩ ⟨![0, 1], by decide⟩ = -1 := by decide
example : incidence S₀ ⟨![1], by decide⟩ ⟨![1, 1], by decide⟩ = 0 := by decide
example : incidence S₀ ⟨![0], by decide⟩ ⟨![1, 1], by decide⟩ = 0 := by decide

example : constraintMatrix S₀ (Sum.inl ()) ⟨![1, 1], by decide⟩ = 1 := by decide
example : constraintMatrix S₀ (Sum.inr ⟨![1], by decide⟩) ⟨![1, 0], by decide⟩ = -1 := by
  decide
example : rhs S₀ (Sum.inl ()) = 1 := rfl
example : rhs S₀ (Sum.inr ⟨![0], by decide⟩) = 0 := rfl

/-! ### The integer point sets -/

/-- The vector with entry `1` at `01` and `10` and `0` at the loop `11`. -/
def u₁ : S₀ → ℤ := fun s => if (s : Fin 2 → Fin 2) = ![1, 1] then 0 else 1

/-- An unbalanced vector with total `3`: two arcs `0 → 1`, one arc `1 → 0`. -/
def u₂ : S₀ → ℤ := fun s => if (s : Fin 2 → Fin 2) = ![0, 1] then 2 else
  if (s : Fin 2 → Fin 2) = ![1, 0] then 1 else 0

/-- A vector with `A(S₀) u₃ = b` and a negative entry `-1` at the loop `11`. -/
def u₃ : S₀ → ℤ := fun s => if (s : Fin 2 → Fin 2) = ![1, 1] then -1 else 1

example : (constraintMatrix S₀).mulVec u₃ = (1 : ℤ) • rhs S₀ := by decide
example : u₃ ∉ nonnegSolutions S₀ 1 := fun h =>
  absurd ((h.2 : ∀ s, (0 : S₀ → ℤ) s ≤ u₃ s) ⟨![1, 1], by decide⟩) (by decide)
example : (fun _ => 1) ∈ nonnegSolutions S₀ 3 := ⟨by decide, fun _ => zero_le_one⟩
example : (fun _ => 1) ∉ nonnegSolutions S₀ 2 := fun h => absurd h.1 (by decide)
example : u₁ ∈ nonnegSolutions S₀ 2 := ⟨by decide, by decide⟩
example : u₂ ∉ nonnegSolutions S₀ 3 := fun h => absurd h.1 (by decide)
example : (fun _ => 1) ∈ posSolutions S₀ 3 := ⟨by decide, fun _ => zero_lt_one⟩
example : u₁ ∉ posSolutions S₀ 2 := fun h => absurd (h.2 ⟨![1, 1], by decide⟩) (by decide)
example : (fun _ => 1) ∈ closedProfiles S₀ 3 :=
  posSolutions_subset_closedProfiles S₀ isStronglyConnected_S₀ (by decide)
    ⟨by decide, fun _ => zero_lt_one⟩
example : restrictedProfile S₀ 3 x₀ ∈ nonnegSolutions S₀ 3 :=
  closedProfiles_subset_nonnegSolutions S₀ 3 ⟨x₀, by decide, by decide, rfl⟩

/-! ### Cycles -/

theorem isCycleLength_S₀_one : IsCycleLength S₀ 1 :=
  ⟨by decide, ![![1]], fun i j _ => Subsingleton.elim i j, by decide⟩

theorem isCycleLength_S₀_two : IsCycleLength S₀ 2 :=
  ⟨by decide, ![![0], ![1]], by decide, by decide⟩

example : ¬ IsCycleLength S₀ 0 := fun h => absurd h.1 (by decide)

theorem not_isCycleLength_S₀_three : ¬ IsCycleLength S₀ 3 := by
  intro h
  have := h.le_card_nodes
  exact absurd this (by decide)

example : cycleLcm S₀ = 2 := by
  classical
  have h : ((Finset.range ((nodes S₀).card + 1)).filter (IsCycleLength S₀)) = {1, 2} := by
    have hc : (nodes S₀).card = 2 := by decide
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, hc, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hcyc⟩
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
      · exact absurd hcyc.1 (by decide)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨by decide, isCycleLength_S₀_one⟩
      · exact ⟨by decide, isCycleLength_S₀_two⟩
  unfold cycleLcm
  calc _ = ({1, 2} : Finset ℕ).lcm id := by congr 1
    _ = 2 := by decide

/-! ### The complete de Bruijn graph -/

example : IsStronglyConnected (Finset.univ : Finset (Fin 3 → Fin 2)) := isStronglyConnected_univ

example : (Finset.univ : Finset (Fin 2 → Fin 2)).card -
    (nodes (Finset.univ : Finset (Fin 2 → Fin 2))).card = 2 := by
  rw [card_univ_sub_card_nodes_univ]
  decide

/-! ### Quasipolynomials and the order symbol -/

example : IsQuasiPolynomial (fun n => (n : ℚ)) 1 1 0 :=
  ⟨fun _ => Polynomial.X, fun _ _ => by simp, ⟨0, by decide, by simp⟩, fun n _ => by simp⟩

/-- The parity function `n ↦ n mod 2` is a quasipolynomial of degree `0` and period `2`. -/
theorem isQuasiPolynomial_parity : IsQuasiPolynomial (fun n => ((n % 2 : ℕ) : ℚ)) 0 2 0 := by
  refine ⟨fun r => Polynomial.C (r : ℚ), fun r _ => Polynomial.degree_C_le,
    ⟨1, by decide, by simp⟩, fun n _ => by simp⟩

/-- The identity function is no quasipolynomial of degree `0` and period `1`. -/
theorem not_isQuasiPolynomial_id : ¬ IsQuasiPolynomial (fun n => (n : ℚ)) 0 1 0 := by
  rintro ⟨P, hdeg, -, hf⟩
  have hc := Polynomial.eq_C_of_degree_le_zero (hdeg 0 (by decide))
  have h0 := hf 0 le_rfl
  have h1 := hf 1 (by decide)
  simp only [Nat.zero_mod, Nat.cast_zero, Nat.cast_one] at h0 h1
  rw [hc, Polynomial.eval_C] at h0 h1
  linarith

example : IsThetaPrime 1 (fun n => (n : ℝ)) (fun n => (n : ℝ)) :=
  ⟨Asymptotics.isBigO_refl _ _, 1, by decide, 1, by norm_num,
    Filter.Eventually.of_forall fun n _ => by simp⟩

/-- A constant is not `Θ'(n)`. -/
theorem not_isThetaPrime_const : ¬ IsThetaPrime 1 (fun _ => (1 : ℝ)) (fun n => (n : ℝ)) := by
  rintro ⟨-, L, hL, c, hc, h⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 h
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / c)
  have hn := hN₀ (L * (N₀ + M + 1)) (by nlinarith)
  have hdvd : L ∣ L * (N₀ + M + 1) - 1 + 1 := by
    rw [Nat.sub_add_cancel (by nlinarith)]
    exact dvd_mul_right _ _
  have h1 := hn hdvd
  have hLM : (M : ℝ) + 1 ≤ ((L * (N₀ + M + 1) : ℕ) : ℝ) := by
    have : M + 1 ≤ L * (N₀ + M + 1) := by nlinarith
    exact_mod_cast this
  have : 1 < c * (M + 1) := by
    rw [div_lt_iff₀ hc] at hM
    nlinarith
  nlinarith

end DomainsTest.Biology.ComputationalBiology.ProfileVectorsDeBruijn
