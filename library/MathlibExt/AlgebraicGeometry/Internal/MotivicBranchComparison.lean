/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicGeneratorOrder
public import MathlibExt.AlgebraicGeometry.Internal.MotivicWeightOrder

/-!
# The obstruction at one multiple fibre

For a curve field over algebraically closed constants, compare two given power expansions at a
common branch. We use a valuation trivial on the first coefficient copy and the divisibility of the
weight value on the second, together with the nonpower and automorphism obstructions.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Elliptic WithZero Polynomial IntermediateField

variable {k B K : Type} [Field k] [Field B] [Field K] [Algebra k B] [Algebra k K]
  {v : DV K} {i j : B →ₐ[k] K} {w : B}

private theorem radical_order {s u : K} (hs : v s = exp (-5)) {m : ℕ}
    (he : v (s ^ m * u ^ 5) = 1) : v u = exp (m : ℤ) := by
  have hu : v u ≠ 0 := by
    intro h
    rw [map_mul, map_pow v u, h, zero_pow (by decide : 5 ≠ 0), mul_zero] at he
    exact zero_ne_one he
  rw [map_mul, map_pow, map_pow, hs, ← exp_log hu, ← exp_nsmul, ← exp_nsmul,
    ← exp_add, ← exp_zero, exp_injective.eq_iff, nsmul_eq_mul, nsmul_eq_mul] at he
  rw [← exp_log hu]
  congr 1
  norm_num at he
  omega

private theorem normalised_identity {x y s A u U : K} (hs : s ≠ 0) (hu : u ≠ 0)
    (hx : x = s * u ^ 5) (hy : y = A ^ 2 * U ^ 5) :
    y = x ^ 2 * (A / s) ^ 2 * (U / u ^ 2) ^ 5 := by
  rw [hx, hy]
  field_simp

/-- Let `B` be a curve field over algebraically closed `k` with non-fifth-power `w` whose class no
`k`-automorphism squares. Assume compatible power expansions at `f X` and `g X`. Let `v` be trivial
on `k` and `i B`, with `v (j w)` a fifth power of a value on `j B`. If `f X`, `g X`, `s` and `A`
have order five and `A / s ∈ k⟮f X⟯`, the equations `i w = s * u ^ 5` and `j w = A ^ 2 * U ^ 5` are
incompatible. -/
theorem incompatible_at_branch [IsAlgClosed k] (hB : CurveField k B)
    (hw : ∀ r, r ^ 5 ≠ w) (ho : ∀ (e : B ≃ₐ[k] B) (r : B), e w ≠ w ^ 2 * r ^ 5)
    (hv : TrivialOn k v) (hi : ConstantCopy v i) (hdiv : ∃ b, v (j w) = v (j b) ^ 5)
    {f g : B[X] →+* K} (hf : ∀ b, f (C b) = i b) (hg : ∀ b, g (C b) = j b)
    (ht : v (f X) = exp (-5)) (hp : v (g X) = exp (-5))
    {s A u U : K} (hs : v s = exp (-5)) (hA : v A = exp (-5))
    (hm : A / s ∈ k⟮f X⟯) (hx : i w = s * u ^ 5) (hy : j w = A ^ 2 * U ^ 5)
    (hex : PowerExpansion f u) (hey : PowerExpansion g U) : False := by
  have hw₀ : w ≠ 0 := fun h => hw 0 (by simp [h])
  have hs₀ := (Valuation.ne_zero_iff v).mp (hs.trans_ne exp_pos.ne')
  have hu : u ≠ 0 := by
    intro h
    exact (_root_.map_ne_zero i).mpr hw₀ (hx.trans (by simp [h]))
  have h₁ : v u = exp (1 : ℤ) := by
    apply radical_order (u := u) (m := 1) hs
    rw [pow_one, ← hx, hi _ hw₀]
  have his := section_of_expansion hi hf ht h₁ (.inl rfl) hex
  have hratio : v (A / s) = 1 := by rw [v.map_div, hA, hs, div_self exp_pos.ne']
  obtain ⟨c, hc, hc'⟩ := scalar_residue hv ht hratio hm
  refine no_residue_comparison his ?_ hw ho (normalised_identity hs₀ hu hx hy) hc hc' hdiv
  rcases restriction_cases hv hB j with hj | hj
  · have h₂ : v U = exp (2 : ℤ) := by
      apply radical_order (m := 2) hA
      rw [← hy, hj w hw₀]
    exact .inl (section_of_expansion hj hg hp h₂ (.inr (.inl rfl)) hey)
  · exact .inr hj

/-- Rescale the second twist equation by a nonzero factor `D`, replacing `s` by `s * D⁵` and `U` by
`U / D²`. -/
theorem normalise_at_pole {x s U D : K} (hd : D ≠ 0) (he : x = s ^ 2 * U ^ 5) :
    x = (s * D ^ 5) ^ 2 * (U / D ^ 2) ^ 5 := by
  rw [he]
  field_simp

/-- A monic polynomial generator for the second twist, used at non-branch values. -/
theorem second_monic {x s U : K} (he : x = s ^ 2 * U ^ 5) (hx : x ≠ 0) :
    (s * U ^ 2) ^ 5 = s * x ^ 2 ∧ U = (s * U ^ 2) ^ 3 / (s * x) := by
  have hs : s ≠ 0 := fun h => hx (he.trans (by simp [h]))
  constructor
  · rw [he]; ring
  · rw [eq_div_iff (mul_ne_zero hs hx), he]; ring

/-- For a valuation trivial on `k`, with `a` and `ellipticWeight a` nonzero, the value of the
embedded normalised weight is the fifth power of a value from the embedded cubic field. -/
theorem restricted_weight {a : k} (j : CubicField a →ₐ[k] K) (hv : TrivialOn k v) (ha : a ≠ 0)
    (hw : ellipticWeight a ≠ 0) :
    ∃ b : CubicField a, v (j (ellipticWeight a / algebraMap k (CubicField a) a)) = v (j b) ^ 5 := by
  let v' : DV (CubicField a) := v.comap j.toRingHom
  let x := Xf (model a)
  let y := Yf (model a)
  let i := algebraMap k (CubicField a)
  have ha' : v' (i a) = 1 := by
    change v (j (algebraMap k (CubicField a) a)) = 1
    rw [j.commutes]
    exact hv.eq_one a ha
  have he : y ^ 2 + (1 + i a) * x * y + i a ^ 2 * y - (x ^ 3 + i a * x ^ 2) = 0 := by
    have he' := image_equation (model a) AlgEquiv.refl
    rw [WeierstrassCurve.Affine.equation_iff'] at he'
    have hr : y ^ 2 + i (1 + a) * x * y + i (a ^ 2) * y -
        (x ^ 3 + i a * x ^ 2 + i 0 * x + i 0) = 0 := he'
    rw [map_add, map_one, map_pow, map_zero, zero_mul, add_zero, add_zero] at hr
    exact hr
  obtain ⟨b, hb⟩ := weight_value v' ha' he hw
  refine ⟨b, ?_⟩
  change v' (ellipticWeight a / i a) = v' b ^ 5
  rw [v'.map_div, ha', div_one]
  exact hb

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
