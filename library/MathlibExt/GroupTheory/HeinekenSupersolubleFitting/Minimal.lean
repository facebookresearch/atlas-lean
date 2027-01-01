/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Central

/-!
# A noncentral minimal normal subgroup of the concrete semidirect product
-/

@[expose] public section

namespace HeinekenWitness

/-- Embed the central line of `P` in the semidirect product. -/
def line : C →* H := SemidirectProduct.inl.comp lineP
/-- The image in `H` of the central line of the normal eleven-group. -/
abbrev N : Subgroup H := line.range

/-- The central-line embedding in `H` is injective. -/
theorem line_injective : Function.Injective line := by
  intro x y h
  exact Multiplicative.toAdd.injective (central_inj (congrArg (fun g : H => g.left.t) h))

/-- The image of the line has order eleven. -/
theorem card_N : Nat.card N = 11 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective line_injective).toEquiv]
  change Nat.card (ZMod 11) = 11
  simp

/-- The scaling action preserves the line, so its image is normal in `H`. -/
theorem N_normal : N.Normal := by
  constructor
  rintro _ ⟨u, rfl⟩ h
  refine ⟨Multiplicative.ofAdd (s h.right * u.toAdd), ?_⟩
  symm
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply SemidirectProduct.ext
  · change h.left * scale h.right (zP u.toAdd) = zP (s h.right * u.toAdd) * scale 1 h.left
    rw [scale_one, ← zP_comm]
    apply congrArg (h.left * ·)
    ext <;> simp [scale, zP, weight_central]
  · change h.right * 1 = 1 * h.right
    simp

/-- The explicit positive order of `H` implies finiteness. -/
instance instFiniteH : Finite H := Nat.finite_of_card_ne_zero (by rw [card_H]; decide)

/-- The nontrivial normal line contains no smaller nontrivial normal subgroup of `H`. -/
theorem N_minimal : N.Normal ∧ N ≠ ⊥ ∧
    ∀ M : Subgroup H, M.Normal → M ≠ ⊥ → M ≤ N → M = N := by
  refine ⟨N_normal, ?_, ?_⟩
  · intro hbot
    have hz := N.eq_bot_iff_card.mp hbot
    rw [card_N] at hz
    contradiction
  · intro M _ hM hle
    have hd := Subgroup.card_dvd_of_le hle
    rw [card_N, Nat.dvd_prime (by decide : Nat.Prime 11)] at hd
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [card_N,
      hd.resolve_left (M.eq_bot_iff_card.not.mp hM)])

/-- The generator of the five-group acts nontrivially on the line in `H`. -/
theorem N_noncentral : ¬ N ≤ Subgroup.center H := by
  intro h
  have hc := Subgroup.mem_center_iff.mp (h (show line (Multiplicative.ofAdd 1) ∈ N from ⟨_, rfl⟩))
  exact (by decide : (SemidirectProduct.inr (Multiplicative.ofAdd 1 : Q) : H) *
    line (Multiplicative.ofAdd 1) ≠ line (Multiplicative.ofAdd 1) *
    SemidirectProduct.inr (Multiplicative.ofAdd 1 : Q)) (hc _)

/-- Embedding `P` in `H` sends its center onto `N`. -/
theorem center_image : (Subgroup.center P).map (SemidirectProduct.inl : P →* H) = N := by
  rw [center_P, MonoidHom.map_range]
  rfl

end HeinekenWitness
