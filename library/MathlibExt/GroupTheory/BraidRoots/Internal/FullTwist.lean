/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Action

/-!
# The full twist acts by conjugation with the boundary product

The full twist `ftw` acts on the free group as conjugation by the boundary product.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroup hiding map_one map_mul map_inv
open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)
open CoxeterMatrix.ArtinGroup.Internal (descending halfTwist centralTwist)

/-- The product `σ_{m-1} ⋯ σ_0`, with out-of-range generators equal to `1`. -/
private def dsc (n m : ℕ) : BraidGroup n := descending n m

private theorem dsc_zero (n : ℕ) : dsc n 0 = 1 := rfl

private theorem dsc_succ (n m : ℕ) : dsc n (m + 1) = sg n m * dsc n m := rfl

/-- The recursive braid `halfTwist n m`, a half twist on the first `m + 1` strands when `m < n`. -/
private def hft (n m : ℕ) : BraidGroup n := halfTwist n m

private theorem hft_zero (n : ℕ) : hft n 0 = 1 := rfl

private theorem hft_succ (n m : ℕ) : hft n (m + 1) = hft n m * dsc n (m + 1) := rfl

/-- The full twist. -/
abbrev ftw (n : ℕ) : BraidGroup n := centralTwist n

private theorem ftw_eq (n : ℕ) : ftw n = hft n (n - 1) ^ 2 := rfl

private theorem act_dsc {n m : ℕ} (hm : m ≤ n - 1) :
    act n (dsc n m) (gx n 0) = pp n m * gx n m * (pp n m)⁻¹ ∧
    (∀ k < m, act n (dsc n m) (gx n (k + 1)) = gx n k) ∧
    ∀ j, m < j → act n (dsc n m) (gx n j) = gx n j := by
  induction m with
  | zero =>
    refine ⟨by simp [dsc_zero, pp], by omega, fun j _ => by simp [dsc_zero]⟩
  | succ m ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (by omega)
    have hm' : m < n - 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [dsc_succ, map_mul, MulAut.mul_apply, h₁, map_mul, map_mul, map_inv,
      act_sg_pp hm' (by omega),
        act_sg_gx hm', ite_eq_left rfl, pp]
      group
    · intro k hk
      rw [dsc_succ, map_mul, MulAut.mul_apply]
      by_cases hkm : k = m
      · subst hkm
        rw [h₃ _ (by omega), act_sg_gx hm', ite_eq_right (by omega), ite_eq_left rfl]
      · rw [h₂ k (by omega), act_sg_gx hm', ite_eq_right (by omega), ite_eq_right (by omega)]
    · intro j hj
      rw [dsc_succ, map_mul, MulAut.mul_apply, h₃ j (by omega), act_sg_gx hm',
        ite_eq_right (by omega),
        ite_eq_right (by omega)]

private theorem act_hft {n m : ℕ} (hm : m ≤ n - 1) :
    (∀ k ≤ m, act n (hft n m) (gx n k) = pp n (m - k) * gx n (m - k) * (pp n (m - k))⁻¹) ∧
    (∀ j, m < j → act n (hft n m) (gx n j) = gx n j) ∧
    act n (hft n m) (pp n (m + 1)) = pp n (m + 1) := by
  induction m with
  | zero =>
    refine ⟨fun k hk => ?_, fun j _ => by simp [hft_zero], by simp [hft_zero]⟩
    have : k = 0 := by omega
    subst this
    simp [hft_zero, pp]
  | succ m ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (by omega)
    obtain ⟨d₁, d₂, d₃⟩ := act_dsc (n := n) hm
    have key : ∀ k ≤ m + 1, act n (hft n (m + 1)) (gx n k) =
        pp n (m + 1 - k) * gx n (m + 1 - k) * (pp n (m + 1 - k))⁻¹ := by
      intro k hk
      rw [hft_succ, map_mul, MulAut.mul_apply]
      cases k with
      | zero =>
        rw [d₁, map_mul, map_mul, map_inv, h₃, h₂ _ (by omega), Nat.sub_zero]
      | succ k =>
        rw [d₂ k (by omega), h₁ k (by omega), show m + 1 - (k + 1) = m - k by omega]
    have key₂ : ∀ j, m + 1 < j → act n (hft n (m + 1)) (gx n j) = gx n j := by
      intro j hj
      rw [hft_succ, map_mul, MulAut.mul_apply, d₃ j hj, h₂ j (by omega)]
    refine ⟨key, key₂, ?_⟩
    -- the partial products telescope
    have tel : ∀ j ≤ m + 2, act n (hft n (m + 1)) (pp n j) =
      pp n (m + 2) * (pp n (m + 2 - j))⁻¹ := by
      intro j hj
      induction j with
      | zero => rw [pp, map_one, Nat.sub_zero, mul_inv_cancel]
      | succ j ihj =>
        have e : m + 2 - j = (m + 1 - j) + 1 := by omega
        have e' : m + 2 - (j + 1) = m + 1 - j := by omega
        rw [pp, map_mul, ihj (by omega), key j (by omega), e, e',
          show pp n (m + 1 - j + 1) = pp n (m + 1 - j) * gx n (m + 1 - j) from rfl]
        group
    have := tel (m + 2) le_rfl
    rw [Nat.sub_self, pp, inv_one, mul_one] at this
    exact this

private theorem act_hft_pp {n m : ℕ} (hm : m ≤ n - 1) {j : ℕ} (hj : j ≤ m + 1) :
    act n (hft n m) (pp n j) = pp n (m + 1) * (pp n (m + 1 - j))⁻¹ := by
  obtain ⟨h₁, _, _⟩ := act_hft (n := n) hm
  induction j with
  | zero => rw [pp, map_one, Nat.sub_zero, mul_inv_cancel]
  | succ j ihj =>
    have e : m + 1 - j = (m - j) + 1 := by omega
    have e' : m + 1 - (j + 1) = m - j := by omega
    rw [pp, map_mul, ihj (by omega), h₁ j (by omega), e, e',
      show pp n (m - j + 1) = pp n (m - j) * gx n (m - j) from rfl]
    group

/-- The full twist acts as conjugation by the boundary product. -/
theorem act_ftw (n : ℕ) : act n (ftw n) = MulAut.conj (bd n) := by
  apply aut_ext_gx
  intro k hk
  obtain ⟨h₁, _, _⟩ := act_hft (n := n) (m := n - 1) le_rfl
  have hn : n - 1 + 1 = n := by omega
  rw [ftw_eq, pow_two, map_mul, MulAut.mul_apply, h₁ k (by omega), map_mul, map_mul, map_inv,
    act_hft_pp le_rfl (by omega), h₁ _ (by omega), hn, MulAut.conj_apply,
    show n - 1 - (n - 1 - k) = k by omega, show n - (n - 1 - k) = k + 1 by omega]
  rw [show pp n (k + 1) = pp n k * gx n k from rfl]
  group

/-- Powers of the full twist act by conjugation with powers of the boundary product. -/
theorem act_ftw_zpow (n : ℕ) (m : ℤ) (x : Fr n) :
    act n (ftw n ^ m) x = bd n ^ m * x * (bd n ^ m)⁻¹ := by
  rw [map_zpow, act_ftw, ← map_zpow, MulAut.conj_apply]

end MathlibExt.GroupTheory.BraidRoots.Internal
