/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Action

/-!
# The center of the normal eleven-group
-/

@[expose] public section

namespace HeinekenWitness

/-- The additive group of the eleven-element field, written multiplicatively. -/
abbrev C := Multiplicative F

/-- The tuple supported on a central multiple of eleven in the long coordinate. -/
def zP (u : F) : P := ⟨0, 0, 0, central u⟩

/-- The homomorphism parametrizing the central line in `P`. -/
def lineP : C →* P where
  toFun u := zP u.toAdd
  map_one' := by rfl
  map_mul' u v := by
    change zP (u.toAdd + v.toAdd) = product (zP u.toAdd) (zP v.toAdd)
    ext <;> simp [product, zP, bump]

/-- The element with long coordinate one and all short coordinates zero. -/
def c : P := ⟨0, 0, 0, 1⟩
/-- The element with first short coordinate two and all other coordinates zero. -/
def b : P := ⟨2, 0, 0, 0⟩
/-- The first difference under conjugation of `b` by `c`. -/
def d₁ : P := ⟨0, 2, 2, central 2⟩
/-- The next difference, obtained by conjugating `d₁` by `c`. -/
def d₂ : P := ⟨0, 0, 4, central 1⟩

/-- Conjugating successively by `c` gives differences `d₁`, `d₂`, and `c ^ 11 = zP 1`. -/
theorem chain : c⁻¹ * b * c = b * d₁ ∧ c⁻¹ * d₁ * c = d₁ * d₂ ∧
    c⁻¹ * d₂ * c = d₂ * c ^ 11 ∧ c ^ 11 = zP 1 := by decide

/-- Different field parameters give different multiples of eleven modulo 121. -/
theorem central_inj : Function.Injective central := by
  change ∀ ⦃x y : F⦄, central x = central y → x = y
  decide

/-- Every element of `P` commutes with each parametrized central element. -/
theorem zP_comm (u : F) (x : P) : x * zP u = zP u * x := by
  change product x (zP u) = product (zP u) x
  ext <;> simp [product, zP, bump, add_comm]

/-- The kernel of reduction modulo eleven consists of the embedded central parameters. -/
theorem central_preimage (t : R) (h : red t = 0) : ∃ u : F, central u = t := by
  have hv : (t.val : F) = 0 := calc
    (t.val : F) = red (t.val : R) := (map_natCast red t.val).symm
    _ = 0 := by rwa [ZMod.natCast_zmod_val]
  have hdiv := (ZMod.natCast_eq_zero_iff t.val 11).1 hv
  refine ⟨(t.val / 11 : ℕ), ?_⟩
  change 11 * ((((t.val / 11 : ℕ) : F).val : ℕ) : R) = t
  have ht : t.val / 11 < 11 := by have hlt := t.val_lt; omega
  rw [ZMod.val_natCast_of_lt ht]
  calc
    _ = ((11 * (t.val / 11) : ℕ) : R) := by simp
    _ = t := by rw [Nat.mul_div_cancel' hdiv, ZMod.natCast_zmod_val]

/-- The center of `P` is precisely the image of the central line. -/
theorem center_P : Subgroup.center P = lineP.range := by
  ext x
  constructor
  · intro hx
    have hcg := Subgroup.mem_center_iff.mp hx c
    have hbg := Subgroup.mem_center_iff.mp hx b
    have h₁ := congrArg P.d hcg
    change 0 + red x.t * 0 + x.d = x.d + red 1 * x.b + 0 at h₁
    have hb : x.b = 0 := by simpa using h₁.symm
    have h₂ := congrArg P.e hcg
    change 0 + 2 * red x.t * 0 + red x.t ^ 2 * 0 + x.e =
      x.e + 2 * red 1 * x.d + red 1 ^ 2 * x.b + 0 at h₂
    have cancel₂ : ∀ v : F, 2 * v = 0 → v = 0 := by decide
    have cancel₃ : ∀ v : F, 3 * v = 0 → v = 0 := by decide
    have hd : x.d = 0 := cancel₂ _ (by simpa [hb] using h₂.symm)
    have h₃ := congrArg P.t hcg
    change 1 + x.t + central (bump (red x.t) c) = x.t + 1 + central (bump (red 1) x) at h₃
    have heq : central (3 * x.e) = 0 := by simpa [c, bump, hb, hd, add_comm] using h₃.symm
    have he : x.e = 0 := by
      rw [← central.map_zero] at heq
      exact cancel₃ _ (central_inj heq)
    have h₄ := congrArg P.d hbg
    change 0 + red x.t * 2 + x.d = x.d + red 0 * x.b + 0 at h₄
    have hr : red x.t = 0 := cancel₂ _ (by simpa [hd, mul_comm] using h₄)
    obtain ⟨u, hu⟩ := central_preimage x.t hr
    exact ⟨Multiplicative.ofAdd u, P.ext hb.symm hd.symm he.symm hu⟩
  · rintro ⟨u, rfl⟩
    exact Subgroup.mem_center_iff.mpr (zP_comm u.toAdd)

end HeinekenWitness
