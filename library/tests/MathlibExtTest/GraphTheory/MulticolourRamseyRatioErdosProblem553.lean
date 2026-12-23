/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.MulticolourRamseyRatioErdosProblem553

/-!
# Tests for `R(3, 3, n)` versus `R(3, n)`

The values `R(3, 3, 0) = 0`, `R(3, 3, 1) = 1` and `R(3, 3, 2) = R(3, 3) = 6` check the definition of
`ramseyThreeThree`. The two theorems are then used through their statements alone.
-/

namespace MathlibExtTest.GraphTheory.MulticolourRamseyRatioErdosProblem553

open Filter SimpleGraph
open MathlibExt.GraphTheory.MulticolourRamseyRatioErdosProblem553Wanted

/-- The property whose least instance is `ramseyThreeThree n`. -/
private abbrev Forces (m n : ℕ) : Prop :=
  ∀ c : Sym2 (Fin m) → Fin 3, HasMonoTriangle c 0 ∨ HasMonoTriangle c 1 ∨ HasMonoClique c 2 n

example : ramseyThreeThree 0 = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl fun _ => Or.inr (Or.inr ⟨∅, by simp, by simp⟩))

example : ramseyThreeThree 1 = 1 := by
  refine le_antisymm (Nat.sInf_le fun _ => Or.inr (Or.inr ⟨{0}, by simp, by simp⟩))
    (Nat.one_le_iff_ne_zero.mpr fun h => ?_)
  rcases Nat.sInf_eq_zero.mp h with h | h
  · rcases h fun _ => 0 with ⟨x, -⟩ | ⟨x, -⟩ | ⟨S, hS, -⟩
    · exact x.elim0
    · exact x.elim0
    · simp [Finset.eq_empty_of_isEmpty S] at hS
  · exact Set.notMem_empty 1 (h ▸ fun _ => Or.inr (Or.inr ⟨{0}, by simp, by simp⟩))

/-- Sides of a pentagon in colour `0`, diagonals in colour `1`, on the first `m` vertices. -/
private def pentagon (m : ℕ) : Sym2 (Fin m) → Fin 3 :=
  Sym2.lift ⟨fun x y => if (x.val + 4 * y.val) % 5 ∈ [1, 4] then 0 else 1, fun x y => by
    dsimp only
    split_ifs <;> grind⟩

private lemma not_hasMonoTriangle_pentagon :
    ∀ m < 6, ¬ HasMonoTriangle (pentagon m) 0 ∧ ¬ HasMonoTriangle (pentagon m) 1 := by
  unfold HasMonoTriangle pentagon
  decide

private lemma forces_six_two : Forces 6 2 := by
  intro c
  by_contra! h
  obtain ⟨h₀, h₁, h₂⟩ := h
  let G : SimpleGraph (Fin 6) :=
    { Adj := fun x y => x ≠ y ∧ c s(x, y) = 0
      symm := ⟨fun x y h => ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have hG : G.CliqueFree 3 := fun T hT => by
    obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp hT
    exact h₀ ⟨x, y, z, hxy.1, hyz.1, hxz.1, hxy.2, hyz.2, hxz.2⟩
  have hc (x y : Fin 6) (h : Gᶜ.Adj x y) : c s(x, y) = 1 := by
    have h₀ : c s(x, y) ≠ 0 := fun h' => h.2 ⟨h.1, h'⟩
    have h₂ : c s(x, y) ≠ 2 := fun h' => h₂ ⟨{x, y}, Finset.card_pair h.1, by
      simp [h', h.1, Sym2.eq_swap ▸ h']⟩
    omega
  have hG' : Gᶜ.CliqueFree 3 := fun T hT => by
    obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp hT
    exact h₁ ⟨x, y, z, hxy.1, hyz.1, hxz.1, hc x y hxy, hc y z hyz, hc x z hxz⟩
  simpa using card_lt_six_of_cliqueFree_three_three hG hG'

example : ramseyThreeThree 2 = 6 := by
  refine le_antisymm (Nat.sInf_le forces_six_two) (le_csInf ⟨6, forces_six_two⟩ fun m hm => ?_)
  by_contra! hlt
  rcases hm (pentagon m) with h | h | ⟨S, hS, h⟩
  · exact (not_hasMonoTriangle_pentagon m hlt).1 h
  · exact (not_hasMonoTriangle_pentagon m hlt).2 h
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS
    have h₂ := h x (by simp) y (by simp) hxy
    simp only [pentagon, Sym2.lift_mk] at h₂
    split at h₂ <;> simp at h₂

/-- Every constant multiple of `R(3, n)` is eventually at most `R(3, 3, n)`. -/
example (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * graphRamsey 3 n ≤ ramseyThreeThree n := by
  filter_upwards [ramseyThreeThreeRatioTendsToInfinity_holds.eventually_ge_atTop C] with n hn
  rcases Nat.eq_zero_or_pos (graphRamsey 3 n) with h | h
  · simp [h]
  · exact (le_div_iff₀ (by exact_mod_cast h)).mp hn

/-- `R(3, 3, n)` grows faster than `n ^ 2`. -/
example : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 ≤ ramseyThreeThree n := by
  obtain ⟨c, hc, h⟩ := exists_mul_le_ramseyThreeThree
  filter_upwards [h, eventually_gt_atTop 1,
    (Real.isLittleO_pow_log_id_atTop (n := 6)).natCast_atTop.bound hc] with n hn hn₁ hlog
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn₁)
  have hlog : Real.log n ^ 6 ≤ c * n := by simpa [abs_of_pos hL] using hlog
  refine le_trans ?_ hn
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc (n : ℝ) ^ 2 * Real.log n ^ 6 ≤ n ^ 2 * (c * n) := by gcongr
    _ = c * n ^ 3 := by ring

/--
info: 'MathlibExt.GraphTheory.MulticolourRamseyRatioErdosProblem553Wanted.ramseyThreeThreeRatioTendsToInfinity_holds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ramseyThreeThreeRatioTendsToInfinity_holds

end MathlibExtTest.GraphTheory.MulticolourRamseyRatioErdosProblem553
