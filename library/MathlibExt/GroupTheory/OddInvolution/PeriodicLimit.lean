/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Parity

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.SetTheory.Cardinal.Free
import MathlibExt.GroupTheory.OddInvolution.CentralSign

/-!
# Passing from finite prefixes to a periodic group

In the free group on three generators, quotient by the words that eventually
evaluate to one. The product of the three squares survives at every stage.
Each word has one fixed odd exponent whose power is central of square one
at every sufficiently late stage, hence also in the quotient.
-/

namespace MathlibExt.GroupTheory.OddInvolution

open Filter

section Limit

variable {F : Type} [Group F] {P : ℕ → Type} [∀ n, Group (P n)]

private def eventualKernel (q : ∀ n, F →* P n) : Subgroup F where
  carrier := {x | ∀ᶠ n in atTop, q n x = 1}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    exact (Eventually.and hx hy).mono fun n h => by rw [map_mul, h.1, h.2, one_mul]
  inv_mem' := by
    intro x hx
    exact Eventually.mono hx fun n h => by rw [map_inv, h, inv_one]

private instance instNormalEventualKernel (q : ∀ n, F →* P n) : (eventualKernel q).Normal where
  conj_mem x hx g := Eventually.mono hx fun n h => by simp [map_mul, h]

private lemma quotient_eq (q : ∀ n, F →* P n) (x y : F) :
    QuotientGroup.mk' (eventualKernel q) x = QuotientGroup.mk' (eventualKernel q) y ↔
      ∀ᶠ n in atTop, q n x = q n y := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  change QuotientGroup.mk (x * y⁻¹) = (1 : F ⧸ eventualKernel q) ↔ _
  rw [QuotientGroup.eq_one_iff]
  change (∀ᶠ n in atTop, q n (x * y⁻¹) = 1) ↔ _
  simp only [map_mul, map_inv, mul_inv_eq_one]

private lemma central_power (q : ∀ n, F →* P n)
    (h : ∀ x : F, ∃ m : ℕ, Odd m ∧ ∀ᶠ n in atTop, (q n x ^ m) ^ 2 = 1 ∧
      ∀ y : P n, q n x ^ m * y = y * q n x ^ m) :
    ∀ a : F ⧸ eventualKernel q, ∃ m : ℕ, Odd m ∧ (a ^ m) ^ 2 = 1 ∧
      ∀ b, a ^ m * b = b * a ^ m := by
  intro a
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (eventualKernel q) a
  obtain ⟨m, hm, he⟩ := h x
  refine ⟨m, hm, ?_, ?_⟩
  · rw [← map_pow, ← map_pow, ← map_one (QuotientGroup.mk' (eventualKernel q)), quotient_eq]
    exact he.mono fun n hn => by simpa using hn.1
  · intro b
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (eventualKernel q) b
    rw [← map_pow, ← map_mul, ← map_mul, quotient_eq]
    exact he.mono fun n hn => by simpa using hn.2 (q n y)

end Limit

private abbrev F := FreeGroup (Fin 3)

private lemma models (w : ℕ → F) :
    ∃ m : ℕ → ℕ, (∀ i, Odd (m i)) ∧ ∀ n : ℕ,
      ∃ (E : Type) (_ : Group E) (μ : F →* E), μ threeSquares ≠ 1 ∧
        ∀ v ∈ insert threeSquares ((fun i => w i ^ m i) '' Set.Iio n),
          μ v ^ 2 = 1 ∧ ∀ a, μ v * a = a * μ v := by
  obtain ⟨m, hm, h⟩ := exists_odd_exponents threeSquares w
  refine ⟨m, hm, fun n => ?_⟩
  obtain ⟨P, gp, fin, ho, π, hr, hk, hs⟩ := h n
  let : Fintype P := Fintype.ofFinite _
  let g : Fin 3 → P := fun i => π (FreeGroup.of i)
  have he : FreeGroup.lift g = π := FreeGroup.ext_hom _ _ fun i => by rw [FreeGroup.lift_apply_of]
  refine ⟨Lamps P (ZMod 2), inferInstance, ?_⟩
  apply finite_stage g w m n ho
  · rwa [he]
  · rwa [he]
  · rwa [he]

/-- There is a group with a nonidentity product of three squares whose square is one,
in which every element has an odd power that is central and has square one. -/
public theorem exists_three_squares :
    ∃ (E : Type) (_ : Group E) (a b c : E),
      a ^ 2 * b ^ 2 * c ^ 2 ≠ 1 ∧ (a ^ 2 * b ^ 2 * c ^ 2) ^ 2 = 1 ∧
      ∀ x : E, ∃ m : ℕ, Odd m ∧ (x ^ m) ^ 2 = 1 ∧ ∀ y, x ^ m * y = y * x ^ m := by
  obtain ⟨w, hw⟩ := exists_surjective_nat F
  obtain ⟨m, hm, h⟩ := models w
  choose P gp q hn hz using h
  let K := eventualKernel q
  let π := QuotientGroup.mk' K
  have hne : π threeSquares ≠ 1 := by
    intro he
    have hy : ∀ᶠ n in atTop, q n threeSquares = 1 :=
      (QuotientGroup.eq_one_iff _).mp he
    obtain ⟨n, h'⟩ := hy.exists
    exact hn n h'
  have hs : (π threeSquares) ^ 2 = 1 := by
    rw [← map_pow, ← map_one π]
    apply (quotient_eq q _ _).mpr
    exact Eventually.of_forall fun n => by
      rw [map_pow, map_one]
      exact (hz n threeSquares (Or.inl rfl)).1
  refine ⟨F ⧸ K, inferInstance, π (FreeGroup.of 0), π (FreeGroup.of 1), π (FreeGroup.of 2),
    ?_, ?_, ?_⟩
  · simpa only [threeSquares, map_mul, map_pow] using hne
  · simpa only [threeSquares, map_mul, map_pow] using hs
  · apply central_power q
    intro x
    obtain ⟨i, rfl⟩ := hw x
    refine ⟨m i, hm i, ?_⟩
    filter_upwards [eventually_ge_atTop (i + 1)] with n hni
    rw [← map_pow]
    exact hz n _ (Or.inr ⟨i, hni, rfl⟩)

end MathlibExt.GroupTheory.OddInvolution
