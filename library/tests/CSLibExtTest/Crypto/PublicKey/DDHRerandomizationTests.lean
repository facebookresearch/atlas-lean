/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.DDHRerandomization
import Mathlib.Algebra.Group.TypeTags.Finite

/-! # Regression checks for the rerandomization of DDH triples

In the group `Multiplicative (ZMod 5)` of prime order 5 with generator `g = ofAdd 1`, the triple
`(g ^ 2, g ^ 3, g ^ 1)` is a Diffie–Hellman triple (`2 * 3 = 1` in `ZMod 5`) and
`(g ^ 2, g ^ 3, g ^ 2)` is not. -/

namespace Cslib.Crypto.PublicKey.DDHRerandomization

open Cslib.Probability.PMF

private abbrev G₅ := Multiplicative (ZMod 5)
private abbrev g : G₅ := Multiplicative.ofAdd 1

private instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem generating (X : G₅) : X ∈ Subgroup.zpowers g := by
  refine Subgroup.mem_zpowers_iff.mpr ⟨X.toAdd.val, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow, show (g.toAdd : ZMod 5) = 1 from rfl, zsmul_one, Int.cast_natCast,
    ZMod.natCast_zmod_val]

private theorem order_five : Fintype.card G₅ = 5 := by simp [G₅, ZMod.card]

local notation "E" => (gpow g : ZMod 5 → G₅)

private theorem E_injective : Function.Injective E := by
  intro a b h
  exact (gpowEquiv generating order_five).injective (by simpa only [gpowEquiv_apply] using h)

private theorem hg : g ^ 5 = 1 := by
  have h := pow_card_eq_one (x := g)
  rw [order_five] at h
  exact h

private theorem dh : IsDHTriple 5 g (E 2) (E 3) (E 1) :=
  ⟨2, 3, rfl, rfl, congrArg E (by decide)⟩

private theorem not_dh : ¬ IsDHTriple 5 g (E 2) (E 3) (E 2) := by
  rw [isDHTriple_iff generating order_five]
  rintro ⟨r, hr, h⟩
  rw [← gpow_mul hg] at h
  have hr' : r = 3 := (E_injective hr).symm
  subst hr'
  exact absurd (E_injective h) (by decide)

-- The Diffie–Hellman case: brute force over the 25 exponent pairs finds 5 of them on each
-- point `(g ^ r, u ^ r)`, and none elsewhere; the theorem gives probability `1/5`.
example : (Finset.univ.filter fun st : ZMod 5 × ZMod 5 =>
    (E st.1 * gpow (E 3) st.2, gpow (E 2) st.1 * gpow (E 1) st.2) =
      (E 4, gpow (E 2) (4 : ZMod 5))).card = 5 := by
  decide

example : (Finset.univ.filter fun st : ZMod 5 × ZMod 5 =>
    (E st.1 * gpow (E 3) st.2, gpow (E 2) st.1 * gpow (E 1) st.2) = (E 4, E 0)).card = 0 := by
  decide

example : (rerandomize 5 g (E 2) (E 3) (E 1)).map (fun p => (E 2, p.1, p.2)) =
    (uniformOfFintype (ZMod 5)).map fun r => (E 2, E r, gpow (E 2) r) :=
  (rerandomize_spec generating order_five).1 _ _ _ dh

example : rerandomize 5 g (E 2) (E 3) (E 1) (E 4, gpow (E 2) (4 : ZMod 5)) = 1 / 5 := by
  rw [rerandomize_eq_of_isDHTriple hg dh, PMF.map_apply, tsum_eq_single 4]
  · simp [ZMod.card]
  · intro r hr
    have : (E 4, gpow (E 2) (4 : ZMod 5)) ≠ (E r, gpow (E 2) r) := fun h =>
      hr (E_injective (Prod.mk.inj h).1).symm
    simp [this]

-- The other case: every pair `(v*, w*)` has exactly one exponent pair, probability `1/25`.
example : (Finset.univ.filter fun st : ZMod 5 × ZMod 5 =>
    (E st.1 * gpow (E 3) st.2, gpow (E 2) st.1 * gpow (E 2) st.2) = (E 4, E 0)).card = 1 := by
  decide

example (a b : G₅) : rerandomize 5 g (E 2) (E 3) (E 2) (a, b) = 1 / 25 := by
  rw [(rerandomize_spec generating order_five).2.1 _ _ _ not_dh, uniformOfFintype_apply]
  simp

-- Families for the experiment form: `(u, 1, 1)` is a Diffie–Hellman triple for every `u`,
-- and `(u, g, u * g)` never is (it would need `α + 1 = α`).
private theorem dh_one (u : G₅) : IsDHTriple 5 g u 1 1 := by
  rw [isDHTriple_iff generating order_five]
  exact ⟨0, by simp, by simp⟩

private theorem not_dh_mul (u : G₅) : ¬ IsDHTriple 5 g u g (u * g) := by
  obtain ⟨α, rfl⟩ : ∃ α, E α = u :=
    ⟨(gpowEquiv generating order_five).symm u, by
      rw [← gpowEquiv_apply generating order_five, Equiv.apply_symm_apply]⟩
  rw [isDHTriple_iff generating order_five]
  rintro ⟨r, hr, h⟩
  have hE1 : E 1 = g := by rw [gpow, ZMod.val_one, pow_one]
  have hr1 : r = 1 := (E_injective (hE1.trans hr)).symm
  subst hr1
  have h' : E (α + 1) = E (α * 1) := by
    rw [gpow_add hg, gpow_mul hg, hE1]
    exact h
  have := E_injective h'
  rw [mul_one, add_eq_left] at this
  exact one_ne_zero this

example (D : G₅ → G₅ → G₅ → Bool → Bool) :
    ((uniformOfFintype G₅).bind fun u => (rerandomize 5 g u 1 1).bind fun p =>
      (uniformOfFintype Bool).map fun s => D u p.1 p.2 s) = ElGamal.ddhReal 5 g D :=
  (rerandomize_spec generating order_five).2.2.1 D (fun _ => 1) (fun _ => 1) dh_one

example (D : G₅ → G₅ → G₅ → Bool → Bool) :
    ((uniformOfFintype G₅).bind fun u => (rerandomize 5 g u g (u * g)).bind fun p =>
      (uniformOfFintype Bool).map fun s => D u p.1 p.2 s) = ElGamal.ddhRand 5 g D :=
  (rerandomize_spec generating order_five).2.2.2 D (fun _ => g) (fun u => u * g) not_dh_mul

end Cslib.Crypto.PublicKey.DDHRerandomization
