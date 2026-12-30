/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.RigidLine
import MathlibExt.NumberTheory.DirichletCharacter.GaloisCharacter

/-!
# A valuation ring from strictly rigid elements

Let `ℓ > 3` be a prime, `c : F → W` a map from a field to a commutative group with `w ^ ℓ = 1` for
every `w`, multiplicative on nonzero elements and with `c (-1) = 1`, and `Λ` a subgroup of `W` such
that every nonzero `x` with `c x ∉ Λ` satisfies `c (1 + x) ∈ {1, c x}`. If some nonzero `x₀` has
`c x₀ ∉ Λ`, there is a nontrivial valuation subring of `F` with `c (1 + x) = 1` for every nonzero
`x` of its maximal ideal. Consequently such a valuation subring exists for every map `c` with the
properties `IsRigidClassMap` that takes independent values at two nonzero elements.
-/

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

variable {F W : Type*} [Field F] [CommGroup W]

-- The hypotheses: `c` is multiplicative on nonzero elements, `c (-1) = 1`, every `v : W` has
-- `v ^ ℓ = 1`, and `c (1 + x)` is `1` or `c x` for every nonzero `x` with `c x ∉ Λ`.
structure IsStrictOutside (c : F → W) (Λ : Subgroup W) (ℓ : ℕ) : Prop where
  map_mul : ∀ x y : F, x ≠ 0 → y ≠ 0 → c (x * y) = c x * c y
  map_neg_one : c (-1) = 1
  pow_eq_one : ∀ v : W, v ^ ℓ = 1
  strict : ∀ x : F, x ≠ 0 → c x ∉ Λ → c (1 + x) = 1 ∨ c (1 + x) = c x

-- For a prime `ℓ` and a commutative group in which every `v` has `v ^ ℓ = 1`, a subgroup that
-- contains `w ^ k` for some `k` prime to `ℓ` contains `w`.
theorem mem_of_pow_mem {ℓ : ℕ} [Fact ℓ.Prime] (hW : ∀ v : W, v ^ ℓ = 1) {Λ : Subgroup W} {w : W}
    {k : ℕ} (hk : ¬ ℓ ∣ k) (hwk : w ^ k ∈ Λ) : w ∈ Λ := by
  have hcop : Nat.Coprime k ℓ :=
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hk))
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k * m % ℓ = 1 := by
    refine ⟨((k : ZMod ℓ)⁻¹).val, ?_⟩
    have h1 : ((k * ((k : ZMod ℓ)⁻¹).val : ℕ) : ZMod ℓ) = ((1 : ℕ) : ZMod ℓ) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact ZMod.coe_mul_inv_eq_one k hcop
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rw [h1, Nat.mod_eq_of_lt (Nat.Prime.one_lt Fact.out)]
  have : w = (w ^ k) ^ m := by
    rw [← pow_mul, pow_eq_pow_mod _ (hW w), hm, pow_one]
  rw [this]
  exact Λ.pow_mem hwk m

omit [CommGroup W] in
private theorem inv_one_add_mem (A : ValuationSubring F) {x : F} (hxi : x⁻¹ ∉ A) :
    (1 + x)⁻¹ ∈ A := by
  have hv : A.valuation x < 1 := A.mem_nonunits_iff.mp (A.mem_nonunits_iff_or.mpr (Or.inr hxi))
  rw [← A.valuation_le_one_iff, map_inv₀,
    Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_one]), Valuation.map_one, inv_one]

omit [CommGroup W] in
private theorem mul_one_add_div {X a : F} (hX : X ≠ 0) : X * (1 + a / X) = X + a := by
  field_simp

namespace IsStrictOutside

variable {c : F → W} {Λ : Subgroup W} {ℓ : ℕ} (h : IsStrictOutside c Λ ℓ)
include h

-- The class map `c` sends `1` to `1`.
theorem map_one : c 1 = 1 := by
  have := h.map_mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at this
  exact (mul_eq_left.mp this.symm)

-- On nonzero elements, `c` commutes with inverses.
theorem map_inv {x : F} (hx : x ≠ 0) : c x⁻¹ = (c x)⁻¹ := by
  have := h.map_mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, h.map_one] at this
  exact eq_inv_of_mul_eq_one_right this.symm

-- On nonzero elements, `c` commutes with quotients.
theorem map_div {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : c (x / y) = c x * (c y)⁻¹ := by
  rw [div_eq_mul_inv, h.map_mul _ _ hx (inv_ne_zero hy), h.map_inv hy]

-- For `x ≠ 0`, `c` takes the same value at `x` and `-x`.
theorem map_neg {x : F} (hx : x ≠ 0) : c (-x) = c x := by
  rw [neg_eq_neg_one_mul, h.map_mul _ _ (neg_ne_zero.mpr one_ne_zero) hx, h.map_neg_one,
    one_mul]

-- An element whose class lies outside `Λ` is not `-1`.
theorem one_add_ne_zero {x : F} (hx : c x ∉ Λ) : 1 + x ≠ 0 := by
  intro h0
  apply hx
  rw [show x = -1 by linear_combination h0, h.map_neg_one]
  exact Λ.one_mem

omit [Field F] h in
-- An element outside `Λ` is not `1`.
theorem ne_one_of_not_mem {w : W} (hw : w ∉ Λ) : w ≠ 1 := by
  rintro rfl; exact hw Λ.one_mem

-- For a prime `ℓ`, powers with exponent prime to `ℓ` of an element outside `Λ` are outside `Λ`.
theorem pow_not_mem [Fact ℓ.Prime] {w : W} (hw : w ∉ Λ) {k : ℕ} (hk : ¬ ℓ ∣ k) :
    w ^ k ∉ Λ := fun hwk => hw (mem_of_pow_mem h.pow_eq_one hk hwk)

-- The nonzero elements `x` with `c x ∉ Λ` and `c (1 + x) = 1`.
def P (c : F → W) (Λ : Subgroup W) : Set F := {x | x ≠ 0 ∧ c x ∉ Λ ∧ c (1 + x) = 1}

-- The inverse of an element of `P` is not in `P`.
theorem inv_not_mem_P {x : F} (hx : x ∈ P c Λ) : x⁻¹ ∉ P c Λ := by
  obtain ⟨hx0, hxΛ, hx1⟩ := hx
  rintro ⟨-, -, h1⟩
  have e : 1 + x⁻¹ = (1 + x) * x⁻¹ := by rw [add_mul, one_mul, mul_inv_cancel₀ hx0, add_comm]
  rw [e, h.map_mul _ _ (h.one_add_ne_zero hxΛ) (inv_ne_zero hx0), hx1, one_mul,
    h.map_inv hx0, inv_eq_one] at h1
  exact ne_one_of_not_mem hxΛ h1

-- For `x ≠ 0` with `c x ∉ Λ`, either `x` or `x⁻¹` lies in `P`.
theorem inv_mem_P {x : F} (hx0 : x ≠ 0) (hxΛ : c x ∉ Λ) (hx : x ∉ P c Λ) : x⁻¹ ∈ P c Λ := by
  have hne : c (1 + x) ≠ 1 := fun e => hx ⟨hx0, hxΛ, e⟩
  have hcx : c (1 + x) = c x := (h.strict x hx0 hxΛ).resolve_left hne
  refine ⟨inv_ne_zero hx0, ?_, ?_⟩
  · rw [h.map_inv hx0]; exact fun hm => hxΛ (by simpa using Λ.inv_mem hm)
  · have e : 1 + x⁻¹ = (1 + x) * x⁻¹ := by rw [add_mul, one_mul, mul_inv_cancel₀ hx0, add_comm]
    rw [e, h.map_mul _ _ (h.one_add_ne_zero hxΛ) (inv_ne_zero hx0), hcx, h.map_inv hx0,
      mul_inv_cancel]

-- For an odd prime `ℓ`, the square of an element outside `Λ` is outside `Λ`.
theorem sq_not_mem [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {w : W} (hw : w ∉ Λ) : w ^ 2 ∉ Λ :=
  h.pow_not_mem hw fun hd => hℓ2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)

-- For an odd prime `ℓ`, the set `P` is closed under negation.
theorem neg_mem_P [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {x : F} (hx : x ∈ P c Λ) : -x ∈ P c Λ := by
  obtain ⟨hx0, hxΛ, hx1⟩ := hx
  have hn0 : -x ≠ 0 := neg_ne_zero.mpr hx0
  have hnΛ : c (-x) ∉ Λ := by rw [h.map_neg hx0]; exact hxΛ
  refine ⟨hn0, hnΛ, ?_⟩
  rcases h.strict (-x) hn0 hnΛ with e | e
  · exact e
  exfalso
  have hx2 : -(x * x) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hx0 hx0)
  have hc2 : c (-(x * x)) = c x ^ 2 := by
    rw [h.map_neg (mul_ne_zero hx0 hx0), h.map_mul _ _ hx0 hx0, sq]
  have hx2Λ : c (-(x * x)) ∉ Λ := by rw [hc2]; exact h.sq_not_mem hℓ2 hxΛ
  have hprod : c (1 + -(x * x)) = c x := by
    have e' : 1 + -(x * x) = (1 + -x) * (1 + x) := by ring
    rw [e', h.map_mul _ _ (h.one_add_ne_zero hnΛ) (h.one_add_ne_zero hxΛ), e, hx1, mul_one,
      h.map_neg hx0]
  rcases h.strict _ hx2 hx2Λ with e2 | e2
  · rw [hprod] at e2; exact ne_one_of_not_mem hxΛ e2
  · rw [hprod, hc2, sq, left_eq_mul] at e2; exact ne_one_of_not_mem hxΛ e2

-- For nonzero `a` and `b` with `c (b / a) ∉ Λ`, the sum `a + b` is nonzero and has the class of `a`
-- or that of `b`.
theorem add_class {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : c (b / a) ∉ Λ) :
    a + b ≠ 0 ∧ (c (a + b) = c a ∨ c (a + b) = c b) := by
  have hba0 : b / a ≠ 0 := div_ne_zero hb ha
  have e : a + b = a * (1 + b / a) := by field_simp
  have h1 := h.one_add_ne_zero hab
  refine ⟨by rw [e]; exact mul_ne_zero ha h1, ?_⟩
  rw [e, h.map_mul _ _ ha h1]
  rcases h.strict _ hba0 hab with e1 | e1
  · left; rw [e1, mul_one]
  · right; rw [e1, h.map_div hb ha, mul_comm (c b), mul_inv_cancel_left]

-- For `a` and `b` in `P` with `c (a * b) ∉ Λ` and `c (b / a) ∉ Λ`, the product `a * b` lies in `P`.
theorem mul_mem_P_of_div {a b : F} (ha : a ∈ P c Λ) (hb : b ∈ P c Λ)
    (hab : c (a * b) ∉ Λ) (hdiv : c (b / a) ∉ Λ) : a * b ∈ P c Λ := by
  obtain ⟨ha0, haΛ, ha1⟩ := ha
  obtain ⟨hb0, hbΛ, hb1⟩ := hb
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  by_contra hn
  have hne : c (1 + a * b) ≠ 1 := fun e => hn ⟨hab0, hab, e⟩
  have hc : c (1 + a * b) = c (a * b) := (h.strict _ hab0 hab).resolve_left hne
  obtain ⟨hs0, hs⟩ := h.add_class ha0 hb0 hdiv
  have ht0 := h.one_add_ne_zero hab
  set z := (a + b) / (1 + a * b) with hz
  have hz0 : z ≠ 0 := div_ne_zero hs0 ht0
  have hcz : c z = c (a + b) * (c a * c b)⁻¹ := by
    rw [hz, h.map_div hs0 ht0, hc, h.map_mul _ _ ha0 hb0]
  have hzΛ : c z ∉ Λ := by
    rw [hcz]
    rcases hs with e | e <;> rw [e]
    · rw [mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      exact fun hm => hbΛ (by simpa using Λ.inv_mem hm)
    · rw [mul_inv, mul_comm (c a)⁻¹, mul_inv_cancel_left]
      exact fun hm => haΛ (by simpa using Λ.inv_mem hm)
  have e : (1 + a) * (1 + b) = (1 + a * b) * (1 + z) := by
    rw [hz]; field_simp; ring
  have key := congrArg c e
  rw [h.map_mul _ _ (h.one_add_ne_zero haΛ) (h.one_add_ne_zero hbΛ), ha1, hb1, one_mul,
    h.map_mul _ _ ht0 (h.one_add_ne_zero hzΛ), hc, h.map_mul _ _ ha0 hb0] at key
  rcases h.strict z hz0 hzΛ with e1 | e1
  · rw [e1, mul_one, ← h.map_mul _ _ ha0 hb0] at key
    exact ne_one_of_not_mem hab key.symm
  · rw [e1, hcz, mul_comm (c (a + b)), mul_inv_cancel_left] at key
    rcases hs with e2 | e2 <;> rw [e2] at key
    · exact ne_one_of_not_mem haΛ key.symm
    · exact ne_one_of_not_mem hbΛ key.symm

-- For a prime `ℓ ≠ 3`, the set `P` is closed under products whose class lies outside `Λ`.
theorem mul_mem_P [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) {a b : F} (ha : a ∈ P c Λ) (hb : b ∈ P c Λ)
    (hab : c (a * b) ∉ Λ) : a * b ∈ P c Λ := by
  by_cases hdiv : c (b / a) ∈ Λ
  swap
  · exact h.mul_mem_P_of_div ha hb hab hdiv
  have ha0 := ha.1
  have haΛ := ha.2.1
  have hb0 := hb.1
  have hbΛ := hb.2.1
  by_contra hn
  have hi := h.inv_mem_P (mul_ne_zero ha0 hb0) hab hn
  have hprod : a * (a * b)⁻¹ = b⁻¹ := by field_simp
  have hbinv : c (a * (a * b)⁻¹) ∉ Λ := by
    rw [hprod, h.map_inv hb0]; exact fun hm => hbΛ (by simpa using Λ.inv_mem hm)
  have hq : c ((a * b)⁻¹ / a) ∉ Λ := by
    rw [h.map_div (inv_ne_zero (mul_ne_zero ha0 hb0)) ha0, h.map_inv (mul_ne_zero ha0 hb0),
      h.map_mul _ _ ha0 hb0]
    rw [h.map_div hb0 ha0] at hdiv
    intro hm
    have h3 : c a ^ 3 ∉ Λ := h.pow_not_mem haΛ fun hd =>
      hℓ3 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp hd)
    apply h3
    have : c a ^ 3 = ((c a * c b)⁻¹ * (c a)⁻¹)⁻¹ * (c b * (c a)⁻¹)⁻¹ := by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_pow]
      abel
    rw [this]
    exact Λ.mul_mem (Λ.inv_mem hm) (Λ.inv_mem hdiv)
  have := h.mul_mem_P_of_div ha hi hbinv hq
  rw [hprod] at this
  exact h.inv_not_mem_P hb this

-- For `z` and `y` in `P` with `c (z / y) ∉ Λ`, the product `(1 + z) * y` lies in `P`.
theorem one_add_mul_mem_P_of_div {z y : F} (hz : z ∈ P c Λ) (hy : y ∈ P c Λ)
    (hzy : c (z / y) ∉ Λ) : (1 + z) * y ∈ P c Λ := by
  obtain ⟨hz0, hzΛ, hz1⟩ := hz
  obtain ⟨hy0, hyΛ, hy1⟩ := hy
  have h1z := h.one_add_ne_zero hzΛ
  have hs0 : (1 + z) * y ≠ 0 := mul_ne_zero h1z hy0
  have hcs : c ((1 + z) * y) = c y := by rw [h.map_mul _ _ h1z hy0, hz1, one_mul]
  have hsΛ : c ((1 + z) * y) ∉ Λ := by rw [hcs]; exact hyΛ
  refine ⟨hs0, hsΛ, ?_⟩
  by_contra hne
  have hc : c (1 + (1 + z) * y) = c y := by
    rw [← hcs]; exact (h.strict _ hs0 hsΛ).resolve_left hne
  have h1s := h.one_add_ne_zero hsΛ
  set u := z / (1 + (1 + z) * y) with hu
  have hu0 : u ≠ 0 := div_ne_zero hz0 h1s
  have hcu : c u = c z * (c y)⁻¹ := by rw [hu, h.map_div hz0 h1s, hc]
  have huΛ : c u ∉ Λ := by rw [hcu, ← h.map_div hz0 hy0]; exact hzy
  have e : (1 + y) * (1 + z) = (1 + (1 + z) * y) * (1 + u) := by
    rw [hu, mul_one_add_div h1s]; ring
  have key := congrArg c e
  rw [h.map_mul _ _ (h.one_add_ne_zero hyΛ) h1z, hy1, hz1, one_mul,
    h.map_mul _ _ h1s (h.one_add_ne_zero huΛ), hc] at key
  rcases h.strict u hu0 huΛ with e1 | e1
  · rw [e1, mul_one] at key; exact ne_one_of_not_mem hyΛ key.symm
  · rw [e1, hcu, mul_comm (c z), mul_inv_cancel_left] at key
    exact ne_one_of_not_mem hzΛ key.symm

-- For a prime `ℓ > 3` and `z` and `y` in `P`, the product `(1 + z) * y` lies in `P`.
theorem one_add_mul_mem_P [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3) {z y : F}
    (hz : z ∈ P c Λ) (hy : y ∈ P c Λ) : (1 + z) * y ∈ P c Λ := by
  by_cases hzy : c (z / y) ∈ Λ
  swap
  · exact h.one_add_mul_mem_P_of_div hz hy hzy
  have hz0 := hz.1
  have hzΛ := hz.2.1
  have hy0 := hy.1
  have hyΛ := hy.2.1
  have hpΛ : c (y * z) ∉ Λ := by
    rw [h.map_mul _ _ hy0 hz0]
    rw [h.map_div hz0 hy0] at hzy
    intro hm
    apply h.sq_not_mem hℓ2 hyΛ
    have : c y ^ 2 = (c y * c z) * (c z * (c y)⁻¹)⁻¹ := by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_pow]
      abel
    rw [this]
    exact Λ.mul_mem hm (Λ.inv_mem hzy)
  have hp := h.mul_mem_P hℓ3 hy hz hpΛ
  set p := y * z with hpdef
  have hp0 := hp.1
  have hpΛ' := hp.2.1
  have hp1 := hp.2.2
  have h1p := h.one_add_ne_zero hpΛ'
  have hnp0 : -p ≠ 0 := neg_ne_zero.mpr hp0
  have hp' : -p / (1 + p) ∈ P c Λ := by
    refine ⟨div_ne_zero hnp0 h1p, ?_, ?_⟩
    · rw [h.map_div hnp0 h1p, h.map_neg hp0, hp1, inv_one, mul_one]; exact hpΛ'
    · rw [show 1 + -p / (1 + p) = (1 + p)⁻¹ by
        exact eq_inv_of_mul_eq_one_left (by rw [add_mul, one_mul, div_mul_cancel₀ _ h1p]; ring),
        h.map_inv h1p, hp1, inv_one]
  have hdiv : c (-p / (1 + p) / y) ∉ Λ := by
    rw [h.map_div hp'.1 hy0, h.map_div hnp0 h1p, h.map_neg hp0, hp1, inv_one, mul_one, hpdef,
      h.map_mul _ _ hy0 hz0, mul_comm (c y), mul_assoc, mul_inv_cancel, mul_one]
    exact hzΛ
  have hA := h.one_add_mul_mem_P_of_div hp' hy hdiv
  have e2 : (1 + -p / (1 + p)) * y = y / (1 + p) := by
    rw [show 1 + -p / (1 + p) = (1 + p)⁻¹ by
      exact eq_inv_of_mul_eq_one_left (by rw [add_mul, one_mul, div_mul_cancel₀ _ h1p]; ring),
      inv_mul_eq_div]
  rw [e2] at hA
  have h1z := h.one_add_ne_zero hzΛ
  refine ⟨mul_ne_zero h1z hy0, by rw [h.map_mul _ _ h1z hy0, hz.2.2, one_mul]; exact hyΛ, ?_⟩
  have e3 : 1 + (1 + z) * y = (1 + p) * (1 + y / (1 + p)) := by
    rw [mul_one_add_div h1p, hpdef]; ring
  rw [e3, h.map_mul _ _ h1p (h.one_add_ne_zero hA.2.1), hp1, hA.2.2, one_mul]

-- For an odd prime `ℓ` and `z` with `c z ∈ Λ`, if `1 + z` is nonzero and its class lies outside
-- `Λ`, then `1 + z` lies in `P`.
theorem one_add_mem_P_of_mem [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {z : F} (hzΛ : c z ∈ Λ)
    (h1z : 1 + z ≠ 0) (h1zΛ : c (1 + z) ∉ Λ) : 1 + z ∈ P c Λ := by
  by_contra hn
  have hi := h.neg_mem_P hℓ2 (h.inv_mem_P h1z h1zΛ hn)
  have hz0 : z ≠ 0 := by
    rintro rfl; rw [add_zero, h.map_one] at h1zΛ; exact h1zΛ Λ.one_mem
  have e : 1 + -(1 + z)⁻¹ = z / (1 + z) := by
    rw [eq_div_iff h1z, add_mul, one_mul, neg_mul, inv_mul_cancel₀ h1z]; ring
  have := hi.2.2
  rw [e, h.map_div hz0 h1z] at this
  apply h1zΛ
  rw [← mul_inv_eq_one.mp this]
  exact hzΛ

-- The candidate valuation ring: `0`, the elements of `P`, and the nonzero elements with class in
-- `Λ` that multiply `P` into itself.
def O (c : F → W) (Λ : Subgroup W) : Set F :=
  {x | x = 0 ∨ x ∈ P c Λ ∨ (x ≠ 0 ∧ c x ∈ Λ ∧ ∀ y ∈ P c Λ, x * y ∈ P c Λ)}

omit h in
-- The set `O` contains `0`.
theorem zero_mem_O : (0 : F) ∈ O c Λ := Or.inl rfl

omit h in
-- The set `P` lies in `O`.
theorem P_subset_O {x : F} (hx : x ∈ P c Λ) : x ∈ O c Λ := Or.inr (Or.inl hx)

omit h in
-- A nonzero element with class in `Λ` that multiplies `P` into itself lies in `O`.
theorem mem_O_of_mem {x : F} (hx0 : x ≠ 0) (hxΛ : c x ∈ Λ)
    (hP : ∀ y ∈ P c Λ, x * y ∈ P c Λ) : x ∈ O c Λ := Or.inr (Or.inr ⟨hx0, hxΛ, hP⟩)

-- For a prime `ℓ > 3`: if `z` and `1 + z` are nonzero with classes in `Λ` and `z` multiplies `P`
-- into itself, then `1 + z` multiplies `P` into itself.
theorem one_add_mul_mem_P_of_mem_O [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3) {z : F}
    (hz0 : z ≠ 0) (hzΛ : c z ∈ Λ) (hzP : ∀ y ∈ P c Λ, z * y ∈ P c Λ) (h1z : 1 + z ≠ 0)
    (h1zΛ : c (1 + z) ∈ Λ) {y : F} (hy : y ∈ P c Λ) : (1 + z) * y ∈ P c Λ := by
  have hy0 := hy.1
  have hyΛ := hy.2.1
  have hy1 := hy.2.2
  have hb := hzP y hy
  have hs0 : (1 + z) * y ≠ 0 := mul_ne_zero h1z hy0
  have hcs : c ((1 + z) * y) = c (1 + z) * c y := h.map_mul _ _ h1z hy0
  have hsΛ : c ((1 + z) * y) ∉ Λ := by
    rw [hcs]; exact fun hm => hyΛ ((Λ.mul_mem_cancel_left h1zΛ).mp hm)
  refine ⟨hs0, hsΛ, ?_⟩
  by_contra hne
  have hc : c (1 + (1 + z) * y) = c ((1 + z) * y) := (h.strict _ hs0 hsΛ).resolve_left hne
  have h1s := h.one_add_ne_zero hsΛ
  have habΛ : c (y * (z * y)) ∉ Λ := by
    rw [h.map_mul _ _ hy0 hb.1, h.map_mul _ _ hz0 hy0]
    intro hm
    apply h.sq_not_mem hℓ2 hyΛ
    have : c y ^ 2 = (c y * (c z * c y)) * (c z)⁻¹ := by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_pow]
      abel
    rw [this]
    exact Λ.mul_mem hm (Λ.inv_mem hzΛ)
  have hab := h.mul_mem_P hℓ3 hy hb habΛ
  set w := y * (z * y) / (1 + (1 + z) * y) with hw
  have hw0 : w ≠ 0 := div_ne_zero hab.1 h1s
  have hcw : c w = c (y * (z * y)) * (c ((1 + z) * y))⁻¹ := by
    rw [hw, h.map_div hab.1 h1s, hc]
  have hwΛ : c w ∉ Λ := by
    rw [hcw, hcs, h.map_mul _ _ hy0 hb.1, h.map_mul _ _ hz0 hy0]
    intro hm
    apply hyΛ
    have : c y = (c y * (c z * c y) * (c (1 + z) * c y)⁻¹) * (c z)⁻¹ * c (1 + z) := by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    rw [this]
    exact Λ.mul_mem (Λ.mul_mem hm (Λ.inv_mem hzΛ)) h1zΛ
  have e : (1 + y) * (1 + z * y) = (1 + (1 + z) * y) * (1 + w) := by
    rw [hw, mul_one_add_div h1s]; ring
  have key := congrArg c e
  rw [h.map_mul _ _ (h.one_add_ne_zero hyΛ) (h.one_add_ne_zero hb.2.1), hy1, hb.2.2, one_mul,
    h.map_mul _ _ h1s (h.one_add_ne_zero hwΛ), hc] at key
  rcases h.strict w hw0 hwΛ with e1 | e1
  · rw [e1, mul_one] at key; exact ne_one_of_not_mem hsΛ key.symm
  · rw [e1, hcw, mul_comm (c (y * (z * y))), mul_inv_cancel_left] at key
    exact ne_one_of_not_mem habΛ key.symm

-- The set `O` contains `1`.
theorem one_mem_O : (1 : F) ∈ O c Λ :=
  mem_O_of_mem one_ne_zero (by rw [h.map_one]; exact Λ.one_mem) fun y hy => by rwa [one_mul]

-- For an odd prime `ℓ`, the set `O` is closed under negation.
theorem neg_mem_O [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {x : F} (hx : x ∈ O c Λ) : -x ∈ O c Λ := by
  rcases hx with rfl | hx | ⟨hx0, hxΛ, hxP⟩
  · rw [neg_zero]; exact zero_mem_O
  · exact P_subset_O (h.neg_mem_P hℓ2 hx)
  · refine mem_O_of_mem (neg_ne_zero.mpr hx0) (by rw [h.map_neg hx0]; exact hxΛ) fun y hy => ?_
    rw [neg_mul, ← mul_neg]
    exact hxP _ (h.neg_mem_P hℓ2 hy)

-- For a prime `ℓ > 3`, the set `O` is closed under products.
theorem mul_mem_O [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3) {x y : F} (hx : x ∈ O c Λ)
    (hy : y ∈ O c Λ) : x * y ∈ O c Λ := by
  rcases hx with rfl | hx | ⟨hx0, hxΛ, hxP⟩
  · rw [zero_mul]; exact zero_mem_O
  · rcases hy with rfl | hy | ⟨hy0, hyΛ, hyP⟩
    · rw [mul_zero]; exact zero_mem_O
    · by_cases hxy : c (x * y) ∈ Λ
      swap
      · exact P_subset_O (h.mul_mem_P hℓ3 hx hy hxy)
      refine mem_O_of_mem (mul_ne_zero hx.1 hy.1) hxy fun z hz => ?_
      rw [h.map_mul _ _ hx.1 hy.1] at hxy
      have hcl : c (x * y * z) ∉ Λ := by
        rw [h.map_mul _ _ (mul_ne_zero hx.1 hy.1) hz.1, h.map_mul _ _ hx.1 hy.1]
        exact fun hm => hz.2.1 ((Λ.mul_mem_cancel_left hxy).mp hm)
      by_cases hxz : c (x * z) ∈ Λ
      · have hyz : c (y * z) ∉ Λ := by
          rw [h.map_mul _ _ hy.1 hz.1]
          rw [h.map_mul _ _ hx.1 hz.1] at hxz
          intro hm
          apply h.sq_not_mem hℓ2 hx.2.1
          have : c x ^ 2 = (c x * c y) * (c x * c z) * (c y * c z)⁻¹ := by
            apply Additive.ofMul.injective
            simp only [ofMul_mul, ofMul_inv, ofMul_pow]
            abel
          rw [this]
          exact Λ.mul_mem (Λ.mul_mem hxy hxz) (Λ.inv_mem hm)
        rw [mul_assoc] at hcl ⊢
        exact h.mul_mem_P hℓ3 hx (h.mul_mem_P hℓ3 hy hz hyz) hcl
      · rw [show x * y * z = x * z * y by ring] at hcl ⊢
        exact h.mul_mem_P hℓ3 (h.mul_mem_P hℓ3 hx hz hxz) hy hcl
    · rw [mul_comm]; exact P_subset_O (hyP x hx)
  · rcases hy with rfl | hy | ⟨hy0, hyΛ, hyP⟩
    · rw [mul_zero]; exact zero_mem_O
    · exact P_subset_O (hxP y hy)
    · refine mem_O_of_mem (mul_ne_zero hx0 hy0)
        (by rw [h.map_mul _ _ hx0 hy0]; exact Λ.mul_mem hxΛ hyΛ) fun z hz => ?_
      rw [mul_assoc]
      exact hxP _ (hyP z hz)

-- For a prime `ℓ > 3`, every element or its inverse lies in `O`.
theorem mem_or_inv_mem_O [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3) (x : F) :
    x ∈ O c Λ ∨ x⁻¹ ∈ O c Λ := by
  by_cases hx0 : x = 0
  · left; rw [hx0]; exact zero_mem_O
  by_cases hxΛ : c x ∈ Λ
  swap
  · rcases em (x ∈ P c Λ) with hP | hP
    · exact Or.inl (P_subset_O hP)
    · exact Or.inr (P_subset_O (h.inv_mem_P hx0 hxΛ hP))
  by_cases hP : ∀ y ∈ P c Λ, x * y ∈ P c Λ
  · exact Or.inl (mem_O_of_mem hx0 hxΛ hP)
  right
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ P c Λ, x * y ∉ P c Λ := by
    by_contra hn
    exact hP fun y hy => by_contra fun h' => hn ⟨y, hy, h'⟩
  have hy0 : y ≠ 0 := hy.1
  have hxy0 : x * y ≠ 0 := mul_ne_zero hx0 hy.1
  have hxyΛ : c (x * y) ∉ Λ := by
    rw [h.map_mul _ _ hx0 hy.1]
    exact fun hm => hy.2.1 ((Λ.mul_mem_cancel_left hxΛ).mp hm)
  have hi := h.inv_mem_P hxy0 hxyΛ hxy
  refine mem_O_of_mem (inv_ne_zero hx0) (by rw [h.map_inv hx0]; exact Λ.inv_mem hxΛ)
    fun z hz => ?_
  have e1 : x⁻¹ * z = (x * y)⁻¹ * z * y := by field_simp
  have e2 : x⁻¹ * z = (x * y)⁻¹ * (y * z) := by field_simp
  have hcl : c (x⁻¹ * z) ∉ Λ := by
    rw [h.map_mul _ _ (inv_ne_zero hx0) hz.1, h.map_inv hx0]
    exact fun hm => hz.2.1 ((Λ.mul_mem_cancel_left (Λ.inv_mem hxΛ)).mp hm)
  by_cases h1 : c ((x * y)⁻¹ * z) ∈ Λ
  · by_cases h2 : c (y * z) ∈ Λ
    · exfalso
      apply h.sq_not_mem hℓ2 hz.2.1
      have : c z ^ 2 = c ((x * y)⁻¹ * z) * c (y * z) * c x := by
        rw [h.map_mul _ _ (inv_ne_zero hxy0) hz.1, h.map_inv hxy0, h.map_mul _ _ hx0 hy.1,
          h.map_mul _ _ hy.1 hz.1]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv, ofMul_pow]
        abel
      rw [this]
      exact Λ.mul_mem (Λ.mul_mem h1 h2) hxΛ
    · rw [e2] at hcl ⊢
      exact h.mul_mem_P hℓ3 hi (h.mul_mem_P hℓ3 hy hz h2) hcl
  · rw [e1] at hcl ⊢
    exact h.mul_mem_P hℓ3 (h.mul_mem_P hℓ3 hi hz h1) hy hcl

-- For a prime `ℓ > 3`, the set `O` is closed under adding `1`.
theorem one_add_mem_O [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3) {z : F} (hz : z ∈ O c Λ) :
    1 + z ∈ O c Λ := by
  rcases hz with rfl | hz | ⟨hz0, hzΛ, hzP⟩
  · rw [add_zero]; exact h.one_mem_O
  · exact mem_O_of_mem (h.one_add_ne_zero hz.2.1) (by rw [hz.2.2]; exact Λ.one_mem)
      fun y hy => h.one_add_mul_mem_P hℓ2 hℓ3 hz hy
  · by_cases h1z : 1 + z = 0
    · rw [h1z]; exact zero_mem_O
    by_cases h1zΛ : c (1 + z) ∈ Λ
    · exact mem_O_of_mem h1z h1zΛ fun y hy =>
        h.one_add_mul_mem_P_of_mem_O hℓ2 hℓ3 hz0 hzΛ hzP h1z h1zΛ hy
    · exact P_subset_O (h.one_add_mem_P_of_mem hℓ2 hzΛ h1z h1zΛ)

-- For a prime `ℓ > 3`, the set `O` is closed under sums.
theorem add_mem_O [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3) {x y : F} (hx : x ∈ O c Λ)
    (hy : y ∈ O c Λ) : x + y ∈ O c Λ := by
  by_cases hx0 : x = 0
  · rwa [hx0, zero_add]
  rcases h.mem_or_inv_mem_O hℓ2 hℓ3 (y / x) with hq | hq
  · have := h.mul_mem_O hℓ2 hℓ3 hx (h.one_add_mem_O hℓ2 hℓ3 hq)
    rwa [mul_one_add_div hx0] at this
  · by_cases hy0 : y = 0
    · rwa [hy0, add_zero]
    rw [inv_div] at hq
    have := h.mul_mem_O hℓ2 hℓ3 hy (h.one_add_mem_O hℓ2 hℓ3 hq)
    rwa [mul_one_add_div hy0, add_comm] at this

-- For a prime `ℓ > 3`, the set `O` as a valuation subring.
def valuationSubring [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3) : ValuationSubring F where
  carrier := O c Λ
  mul_mem' := h.mul_mem_O hℓ2 hℓ3
  one_mem' := h.one_mem_O
  add_mem' := h.add_mem_O hℓ2 hℓ3
  zero_mem' := zero_mem_O
  neg_mem' := h.neg_mem_O hℓ2
  mem_or_inv_mem' := h.mem_or_inv_mem_O hℓ2 hℓ3

-- A valuation ring from strictly rigid elements. For a prime `ℓ > 3`, if `c x₀ ∉ Λ` for some
-- nonzero `x₀`, some valuation subring `A ≠ ⊤` has `c (1 + x) = 1` for every nonzero `x` of its
-- maximal ideal.
theorem exists_valuationSubring [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3) {x₀ : F}
    (hx₀ : x₀ ≠ 0) (hx₀Λ : c x₀ ∉ Λ) :
    ∃ A : ValuationSubring F, A ≠ ⊤ ∧ ∀ x : F, x⁻¹ ∉ A → c (1 + x) = 1 := by
  set A := h.valuationSubring hℓ2 hℓ3 with hA
  have hmem : ∀ x, x ∈ A ↔ x ∈ O c Λ := fun x => Iff.rfl
  refine ⟨A, ?_, ?_⟩
  · obtain ⟨p, hp⟩ : ∃ p, p ∈ P c Λ := by
      by_cases hP : x₀ ∈ P c Λ
      · exact ⟨x₀, hP⟩
      · exact ⟨x₀⁻¹, h.inv_mem_P hx₀ hx₀Λ hP⟩
    intro htop
    have hpi : p⁻¹ ∈ O c Λ := by rw [← hmem, htop]; exact ValuationSubring.mem_top _
    rcases hpi with h0 | hP | ⟨-, hΛ, -⟩
    · exact inv_ne_zero hp.1 h0
    · exact h.inv_not_mem_P hp hP
    · rw [h.map_inv hp.1] at hΛ
      exact hp.2.1 (by simpa using Λ.inv_mem hΛ)
  · intro x hxi
    have hx0 : x ≠ 0 := by rintro rfl; rw [inv_zero] at hxi; exact hxi A.zero_mem
    have hx : x ∈ O c Λ := by
      rw [← hmem]
      exact (A.mem_or_inv_mem x).resolve_right hxi
    rw [hmem] at hxi
    rcases hx with h0 | hP | ⟨-, hxΛ, -⟩
    · exact absurd h0 hx0
    · exact hP.2.2
    have hxiΛ : c x⁻¹ ∈ Λ := by rw [h.map_inv hx0]; exact Λ.inv_mem hxΛ
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ P c Λ, x⁻¹ * y ∉ P c Λ := by
      by_contra hn
      exact hxi (mem_O_of_mem (inv_ne_zero hx0) hxiΛ fun y hy =>
        by_contra fun h' => hn ⟨y, hy, h'⟩)
    have hy0 := hy.1
    have hxy0 : x⁻¹ * y ≠ 0 := mul_ne_zero (inv_ne_zero hx0) hy0
    have hxyΛ : c (x⁻¹ * y) ∉ Λ := by
      rw [h.map_mul _ _ (inv_ne_zero hx0) hy0]
      exact fun hm => hy.2.1 ((Λ.mul_mem_cancel_left hxiΛ).mp hm)
    have ha := h.inv_mem_P hxy0 hxyΛ hxy
    set a := (x⁻¹ * y)⁻¹ with hadef
    have hxa : x = a * y := by rw [hadef]; field_simp
    have hx1 : x ≠ -1 := by
      rintro rfl
      apply hxi
      rw [inv_neg, inv_one]
      exact h.neg_mem_O hℓ2 h.one_mem_O
    have ht0 : 1 + x ≠ 0 := fun e => hx1 (by linear_combination e)
    have hdiv : c (y / a) ∉ Λ := by
      rw [h.map_div hy0 ha.1, hadef, h.map_inv hxy0, h.map_mul _ _ (inv_ne_zero hx0) hy0,
        h.map_inv hx0]
      intro hm
      apply h.sq_not_mem hℓ2 hy.2.1
      have : c y ^ 2 = (c y * ((c x)⁻¹ * c y)⁻¹⁻¹) * c x := by
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv, ofMul_pow]
        abel
      rw [this]
      exact Λ.mul_mem hm hxΛ
    obtain ⟨hs0, hs⟩ := h.add_class ha.1 hy0 hdiv
    have hsΛ : c (a + y) ∉ Λ := by
      rcases hs with e | e <;> rw [e]
      exacts [ha.2.1, hy.2.1]
    set u := (a + y) / (1 + x) with hu
    have hu0 : u ≠ 0 := div_ne_zero hs0 ht0
    have e : (1 + a) * (1 + y) = (1 + x) * (1 + u) := by
      rw [hu, mul_one_add_div ht0, hxa]; ring
    have key := congrArg c e
    rw [h.map_mul _ _ (h.one_add_ne_zero ha.2.1) (h.one_add_ne_zero hy.2.1), ha.2.2, hy.2.2,
      one_mul] at key
    have hcu : c u = c (a + y) * (c (1 + x))⁻¹ := h.map_div hs0 ht0
    by_cases huΛ : c u ∈ Λ
    · exfalso
      have h1xΛ : c (1 + x) ∉ Λ := by
        intro hm
        apply hsΛ
        have : c (a + y) = c u * c (1 + x) := by rw [hcu, inv_mul_cancel_right]
        rw [this]
        exact Λ.mul_mem huΛ hm
      have hP1 := h.one_add_mem_P_of_mem hℓ2 hxΛ ht0 h1xΛ
      have hunit : (1 + x)⁻¹ ∈ A := inv_one_add_mem A (by rwa [hmem])
      rw [hmem] at hunit
      rcases hunit with h0 | hP | ⟨-, hΛ, -⟩
      · exact inv_ne_zero ht0 h0
      · exact h.inv_not_mem_P hP1 hP
      · rw [h.map_inv ht0] at hΛ
        exact h1xΛ (by simpa using Λ.inv_mem hΛ)
    · rw [h.map_mul _ _ ht0 (h.one_add_ne_zero huΛ)] at key
      rcases h.strict u hu0 huΛ with e1 | e1
      · rw [e1, mul_one] at key; exact key.symm
      · exfalso
        rw [e1, hcu, mul_comm (c (a + y)), mul_inv_cancel_left] at key
        exact ne_one_of_not_mem hsΛ key.symm

end IsStrictOutside

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

variable {F W : Type*} [Field F] [CommGroup W] {ℓ : ℕ} [Fact ℓ.Prime] {c : F → W}

-- For a prime `ℓ` and a commutative group in which every `v` has `v ^ ℓ = 1`, two powers of one
-- element are not independent modulo `ℓ`.
theorem not_indepMod_of_mem_zpowers (hW : ∀ v : W, v ^ ℓ = 1) {g u v : W}
    (hu : u ∈ Subgroup.zpowers g) (hv : v ∈ Subgroup.zpowers g) : ¬ IndepMod ℓ u v := by
  intro hind
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hfin : IsOfFinOrder g :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨ℓ, (Fact.out : ℓ.Prime).pos, hW g⟩
  obtain ⟨i, rfl⟩ := (hfin.mem_powers_iff_mem_zpowers).mpr hu
  obtain ⟨j, rfl⟩ := (hfin.mem_powers_iff_mem_zpowers).mpr hv
  have hi : g ^ i = g ^ ((i : ZMod ℓ)).val :=
    (MetaMathlibExt.DirichletGalois.pow_val_natCast (hW g) i).symm
  have hj : g ^ j = g ^ ((j : ZMod ℓ)).val :=
    (MetaMathlibExt.DirichletGalois.pow_val_natCast (hW g) j).symm
  simp only at hind
  rw [hi, hj] at hind
  have e : ∀ a b : ZMod ℓ, (g ^ a.val) ^ b.val = AddChar.zmodChar ℓ (hW g) (a * b) := fun a b => by
    rw [AddChar.zmodChar_apply, ZMod.val_mul, ← pow_eq_pow_mod _ (hW g), pow_mul]
  have key := hind (j : ZMod ℓ) (-(i : ZMod ℓ)) (by
    rw [e, e, ← AddChar.map_add_eq_mul, mul_neg, mul_comm, add_neg_cancel,
      AddChar.map_zero_eq_one])
  have hi0 : (i : ZMod ℓ) = 0 := neg_eq_zero.mp key.2
  have := (hind 1 0 (by simp [hi0])).1
  exact one_ne_zero this

-- For a prime `ℓ > 3`, a field with a rigid class map `c` that has independent values at two
-- nonzero elements has a valuation subring `A ≠ ⊤` with `c (1 + x) = 1` for every nonzero `x` of
-- the maximal ideal of `A`.
public theorem exists_valuationSubring_of_isRigidClassMap (hc : IsRigidClassMap c ℓ) (hℓ2 : ℓ ≠ 2)
    (hℓ3 : ℓ ≠ 3) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : IndepMod ℓ (c a) (c b)) :
    ∃ A : ValuationSubring F, A ≠ ⊤ ∧ ∀ x : F, x⁻¹ ∉ A → c (1 + x) = 1 := by
  classical
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hW := hc.pow_eq_one
  have hca : c a ≠ 1 := fun h1 => one_ne_zero
    (hab 1 0 (by rw [h1, one_pow, ZMod.val_zero, pow_zero, one_mul])).1
  by_cases hN : ∃ s : F, s ≠ 0 ∧ c s ≠ 1 ∧ c (1 + s) ≠ 1 ∧ c (1 + s) ≠ c s
  · obtain ⟨s₁, hs₁0, hcs₁, hs₁a, hs₁b⟩ := hN
    set Λ := Subgroup.zpowers (c s₁)
    have hstrict : IsStrictOutside c Λ ℓ := by
      refine ⟨hc.map_mul, hc.map_neg_one, hW, fun x hx0 hxΛ => ?_⟩
      by_contra hnot
      push Not at hnot
      refine false_of_indepMod_of_nonstrict hc hs₁0 hx0 ?_ hs₁a hs₁b hnot.1 hnot.2
      intro m n hmn
      have hm : m = 0 := by
        by_contra hm
        apply hxΛ
        refine mem_of_pow_mem hW (k := m.val) (fun hd => hm ?_) ?_
        · exact (ZMod.val_eq_zero m).mp (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt m))
        · rw [mul_eq_one_iff_eq_inv.mp hmn]
          exact Λ.inv_mem (Λ.pow_mem (Subgroup.mem_zpowers _) _)
      refine ⟨hm, ?_⟩
      rw [hm, ZMod.val_zero, pow_zero, one_mul] at hmn
      by_contra hn
      apply hcs₁
      have := mem_of_pow_mem hW (Λ := ⊥) (k := n.val)
        (fun hd => hn ((ZMod.val_eq_zero n).mp (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt n))))
        (by rw [hmn]; exact Subgroup.one_mem _)
      exact Subgroup.mem_bot.mp this
    have hx₀ : ∃ x₀ : F, x₀ ≠ 0 ∧ c x₀ ∉ Λ := by
      by_contra hno
      push Not at hno
      exact not_indepMod_of_mem_zpowers hW (hno a ha) (hno b hb) hab
    obtain ⟨x₀, hx₀0, hx₀Λ⟩ := hx₀
    exact hstrict.exists_valuationSubring hℓ2 hℓ3 hx₀0 hx₀Λ
  · push Not at hN
    have hstrict : IsStrictOutside c ⊥ ℓ := by
      refine ⟨hc.map_mul, hc.map_neg_one, hW, fun x hx0 hxΛ => ?_⟩
      have hcx : c x ≠ 1 := fun h1 => hxΛ (by rw [h1]; exact Subgroup.one_mem _)
      by_contra hnot
      push Not at hnot
      exact hnot.2 (hN x hx0 hcx hnot.1)
    exact hstrict.exists_valuationSubring hℓ2 hℓ3 ha (fun hm => hca (Subgroup.mem_bot.mp hm))

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
