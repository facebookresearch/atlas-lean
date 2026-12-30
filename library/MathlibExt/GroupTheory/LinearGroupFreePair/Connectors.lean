/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LinearGroupFreePair.Limits
public import MathlibExt.GroupTheory.LinearGroupFreePair.Cones
import Mathlib.Tactic

/-!
# Four maps with prescribed ranks of products

Suppose the representation admits simultaneous avoidance of finitely
many zero products in both orientations. Starting with a nonzero pair
of mutually annihilating joint limits, we construct four limits of
rescaled signed generators. Each opposite product vanishes and each
of the twelve other products has the rank of its right factor.
-/

open Filter Topology

namespace MathlibExt.GroupTheory.LinearGroupFreePair

variable {G K : Type*} [Group G] [Field K] {n : ℕ}

/-- Every finite family of pairs of nonzero matrices admits one group
element such that inserting its matrix or the matrix of its inverse
between the members of each pair always gives a nonzero product. -/
@[expose] public def Separates (ρ : G →* Mat n K) : Prop :=
  ∀ {ι : Type} [Finite ι] (A B : ι → Mat n K), (∀ i, A i ≠ 0) → (∀ i, B i ≠ 0) →
    ∃ g : G, ∀ i, A i * ρ g * B i ≠ 0 ∧ A i * ρ g⁻¹ * B i ≠ 0

private theorem choose_positions {ρ : G →* Mat n K} (h : Separates ρ)
    (F : Letter → Mat n K) (hn : ∀ i, F i ≠ 0) (s : Finset Letter) :
    ∃ p : Letter → G, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      F (opposite i) * ρ (p i)⁻¹ * (ρ (p j) * F j) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 1, by simp⟩
  | @insert k s _ ih =>
    obtain ⟨p, hp⟩ := ih
    let A : Letter ⊕ Letter → Mat n K :=
      Sum.elim (fun i ↦ F (opposite i) * ρ (p i)⁻¹) (fun _ ↦ F (opposite k))
    let B : Letter ⊕ Letter → Mat n K :=
      Sum.elim (fun _ ↦ F k) (fun j ↦ ρ (p j) * F j)
    have ha : ∀ i, A i ≠ 0 := by
      rintro (i | i)
      · exact mt ((Group.isUnit (p i)⁻¹).map ρ).mul_left_eq_zero.mp (hn _)
      · exact hn _
    have hb : ∀ i, B i ≠ 0 := by
      rintro (i | i)
      · exact hn _
      · exact mt ((Group.isUnit (p i)).map ρ).mul_right_eq_zero.mp (hn _)
    obtain ⟨g, hg⟩ := h A B ha hb
    refine ⟨Function.update p k g, fun i hi j hj hij ↦ ?_⟩
    by_cases ei : i = k
    · subst i
      rw [Function.update_self, Function.update_of_ne (Ne.symm hij)]
      exact (hg (.inr j)).2
    rw [Function.update_of_ne ei]
    by_cases ej : j = k
    · subst j
      rw [Function.update_self, ← mul_assoc _ (ρ g)]
      exact (hg (.inl i)).1
    rw [Function.update_of_ne ej]
    exact hp i ((Finset.mem_insert.mp hi).resolve_left ei) j
      ((Finset.mem_insert.mp hj).resolve_left ej) hij

/-- Under simultaneous avoidance, choose a left factor for each letter
and take the inverse of the opposite letter's factor on the right.
For any four nonzero matrices this makes every allowed product nonzero. -/
public theorem Separates.positions {ρ : G →* Mat n K} (h : Separates ρ)
    (F : Letter → Mat n K) (hn : ∀ i, F i ≠ 0) :
    ∃ p : Letter → G, ∀ i j, j ≠ opposite i →
      (ρ (p j) * F j * ρ (p (opposite j))⁻¹) *
        (ρ (p i) * F i * ρ (p (opposite i))⁻¹) ≠ 0 := by
  obtain ⟨p, hp⟩ := choose_positions h F hn Finset.univ
  refine ⟨p, fun i j hij ↦ ?_⟩
  have he : opposite j ≠ i := fun e ↦ hij (by simp [← e])
  have ht := hp (opposite j) (Finset.mem_univ _) i (Finset.mem_univ _) he
  rw [opposite_opposite] at ht
  rw [← mul_assoc, ne_eq, ((Group.isUnit _).map ρ).mul_left_eq_zero,
    mul_assoc (ρ (p j)), mul_assoc (ρ (p j)), ((Group.isUnit _).map ρ).mul_right_eq_zero]
  exact ht

section Limits

variable {𝕂 : Type*} [NormedField 𝕂] {ρ : G →* Mat n 𝕂}

/-- A sequence of pairs realizes four signed limits up to nonzero
rescaling, with both generators taken at the same index. -/
@[expose] public def SignedLimits (ρ : G →* Mat n 𝕂) (L : Letter → Mat n 𝕂) : Prop :=
  ∃ g : ℕ → Fin 2 → G, ∀ i : Letter, ∃ a : ℕ → 𝕂, (∀ k, a k ≠ 0) ∧
    Tendsto (fun k ↦ a k • ρ (signed (g k) i)) atTop (𝓝 (L i))

private theorem translate_limits {A B : Mat n 𝕂} (h : JointLimit ρ A B)
    (p : Letter → G) :
    SignedLimits ρ (fun i ↦ ρ (p i) * (bif i.2 then A else B) * ρ (p (opposite i))⁻¹) := by
  obtain ⟨g, a, b, ha, hb, h₁, h₂⟩ := h
  refine ⟨fun k j ↦ p (j, true) * g k * (p (j, false))⁻¹, ?_⟩
  rintro ⟨i, _ | _⟩
  · refine ⟨b, hb, ?_⟩
    have he := ((tendsto_const_nhds (x := ρ (p (i, false)))).mul h₂).mul
      (tendsto_const_nhds (x := ρ (p (i, true))⁻¹))
    simpa [signed, opposite, mul_inv_rev, Matrix.mul_smul, Matrix.smul_mul, mul_assoc] using he
  · refine ⟨a, ha, ?_⟩
    have he := ((tendsto_const_nhds (x := ρ (p (i, true)))).mul h₁).mul
      (tendsto_const_nhds (x := ρ (p (i, false))⁻¹))
    simpa [signed, opposite, Matrix.mul_smul, Matrix.smul_mul] using he

/-- Given simultaneous avoidance and a pair of nonzero mutually
annihilating joint limits, construct four nonzero signed limits.
Each opposite product is zero, and each other product has the
rank of its right factor. -/
public theorem Separates.signed_limits (h : Separates ρ)
    (hp : ∃ A B, AnnihilatingPair ρ A B) :
    ∃ L : Letter → Mat n 𝕂, SignedLimits ρ L ∧ (∀ i, L i ≠ 0) ∧
      (∀ i, L (opposite i) * L i = 0) ∧
      ∀ i j, j ≠ opposite i → (L j * L i).rank = (L i).rank := by
  obtain ⟨A, B, hab, hr⟩ := exists_minimal_pair hp
  obtain ⟨t, ht⟩ := h (fun _ : Unit ↦ A) (fun _ ↦ B) (fun _ ↦ hab.left) (fun _ ↦ hab.right)
  obtain ⟨hc, h₁, h₂⟩ := hab.compress hr t (ht ()).1 (ht ()).2
  let F : Letter → Mat n 𝕂 := fun i ↦ bif i.2 then A * ρ t * B else A * ρ t⁻¹ * B
  have hF (i : Letter) : AnnihilatingPair ρ (F i) (F (opposite i)) := by
    rcases i with ⟨i, _ | _⟩
    · exact hc.symm
    · exact hc
  have hR (i : Letter) : (F i).rank = A.rank := by
    rcases i with ⟨i, _ | _⟩
    · exact h₂
    · exact h₁
  obtain ⟨p, hp⟩ := h.positions F (fun i ↦ (hF i).left)
  let L (i : Letter) := ρ (p i) * F i * ρ (p (opposite i))⁻¹
  have hL (i : Letter) : AnnihilatingPair ρ (L i) (L (opposite i)) := by
    simpa only [L, inv_inv, opposite_opposite] using
      (hF i).translate (p i) (p (opposite i))⁻¹
  refine ⟨L, translate_limits hc.joint p, fun i ↦ (hL i).left, fun i ↦ (hL i).backward, ?_⟩
  intro i j hij
  have he : opposite i ≠ opposite (opposite j) := by simpa using Ne.symm hij
  have hprod := (hL j).mul (hL i) (hp i j hij) (hp _ _ he)
  exact le_antisymm (Matrix.rank_mul_le_right _ _)
    ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
      ((hR i).le.trans (hr _ _ hprod))))

end Limits

end MathlibExt.GroupTheory.LinearGroupFreePair
