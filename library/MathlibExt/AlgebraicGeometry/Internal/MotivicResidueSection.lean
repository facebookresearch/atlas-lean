/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicCompare

/-!
# Comparing two presentations of a residue field

A coefficient field in a valued field is a section when it is trivially valued and every
integral element is congruent to one of its elements. Two such sections determine an
isomorphism. This formulation avoids changing the algebra structure on the residue field.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Elliptic WithZero

variable {k B K : Type} [Field k] [Field B] [Field K] [Algebra k B] [Algebra k K]

/-- A copy of a trivially valued coefficient field. -/
def ConstantCopy (v : DV K) (i : B →ₐ[k] K) := ∀ b : B, b ≠ 0 → v (i b) = 1

/-- A copy of a coefficient field representing all residue classes. -/
def ResidueSection (v : DV K) (i : B →ₐ[k] K) : Prop :=
  ConstantCopy v i ∧ ∀ x, v x ≤ 1 → ∃ b, v.Cong x (i b)

variable {v : DV K} {i j : B →ₐ[k] K}

private theorem constantCopy_iff : ConstantCopy v i ↔
    let _ := i.toRingHom.toAlgebra
    v.IsTrivialOn B := by
  let _ := i.toRingHom.toAlgebra
  exact ⟨fun h => ⟨h⟩, fun h => h.eq_one⟩

/-- If `v` is trivial on the image of `i`, then `v (i b) ≤ 1` for every `b`. -/
theorem ConstantCopy.le (hi : ConstantCopy v i) (b : B) : v (i b) ≤ 1 := by
  let _ := i.toRingHom.toAlgebra
  let _ : v.IsTrivialOn B := constantCopy_iff.mp hi
  exact Valuation.IsTrivialOn.valuation_algebraMap_le_one v b

/-- Congruence within the coefficient field is equality. -/
private theorem ConstantCopy.eq (hi : ConstantCopy v i) {x y : B}
    (h : v.Cong (i x) (i y)) : x = y := by
  by_contra he
  rw [Valuation.cong_iff, ← map_sub, hi _ (sub_ne_zero.mpr he)] at h
  exact lt_irrefl _ h

/-- Comparing residue representatives in two coefficient fields gives an equivalence. -/
private theorem compare_sections (hi : ResidueSection v i) (hj : ResidueSection v j) :
    ∃ e : B ≃ₐ[k] B, ∀ b : B, v.Cong (j b) (i (e b)) := by
  choose f hf using fun b => hi.2 _ (hj.1.le b)
  let g : B →ₐ[k] B := {
    toFun := f
    map_zero' := by
      apply hi.1.eq
      rw [map_zero]
      simpa only [map_zero] using (hf 0).symm
    map_one' := by
      apply hi.1.eq
      rw [map_one]
      simpa only [map_one] using (hf 1).symm
    map_add' := fun a b => by
      apply hi.1.eq
      rw [map_add]
      apply (hf (a + b)).symm.trans
      rw [map_add]
      exact (hf a).add (hf b)
    map_mul' := fun a b => by
      apply hi.1.eq
      rw [map_mul]
      apply (hf (a * b)).symm.trans
      rw [map_mul]
      exact (hf a).mul (hf b) (hi.1.le _) (hi.1.le _)
    commutes' := fun c => by
      apply hi.1.eq
      rw [i.commutes]
      have h := (hf (algebraMap k B c)).symm
      rw [j.commutes] at h
      exact h }
  have hsurj : Function.Surjective g := by
    intro a
    obtain ⟨b, hb⟩ := hj.2 _ (hi.1.le a)
    exact ⟨b, hi.1.eq ((hf b).symm.trans hb.symm)⟩
  exact ⟨AlgEquiv.ofBijective g ⟨g.injective, hsurj⟩, hf⟩

private theorem not_fifth_square {w : B} (hw : ∀ r, r ^ 5 ≠ w) {b : B} (hb : b ≠ 0)
    (u : B) : u ^ 5 ≠ w ^ 2 * b ^ 5 := by
  intro h
  have he : (u / b) ^ 5 = w ^ 2 := by rw [div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero _ hb)]
  obtain ⟨r, _, hr⟩ := (pow_eq_pow_iff_of_coprime (by decide : Nat.Coprime 5 2)).mp he
  exact hw r hr.symm

private theorem fifth_order_unit {x : K} (h : v x ^ 5 = 1) : v x = 1 :=
  (pow_eq_one_iff_of_nonneg zero_le (by decide : 5 ≠ 0)).mp h

/-- Over algebraically closed `k`, suppose `i` is a residue section, `w,b ≠ 0`,
`v (j w) = v (j b) ^ 5` and `j w = i w ^ 2 * c ^ 2 * u ^ 5`, with `c` congruent to a nonzero base
scalar. Then `j (w / b ^ 5)` is a unit congruent to `i (w ^ 2 * r ^ 5)` for some nonzero `r`. -/
private theorem reduce_weight [IsAlgClosed k] (hi : ResidueSection v i) {w b : B}
    (hw : w ≠ 0) (hb : b ≠ 0) (hbv : v (j w) = v (j b) ^ 5)
    {c u : K} (he : j w = i w ^ 2 * c ^ 2 * u ^ 5)
    {a : k} (ha : a ≠ 0) (hc : v.Cong c (algebraMap k K a)) :
    v (j (w / b ^ 5)) = 1 ∧
    ∃ r : B, r ≠ 0 ∧ v.Cong (j (w / b ^ 5)) (i (w ^ 2 * r ^ 5)) := by
  have h₀ : v (algebraMap k K a) = 1 := by
    rw [← i.commutes]; exact hi.1 _ ((_root_.map_ne_zero _).mpr ha)
  have h₁ := hc.eq_of_eq_one h₀
  have h₂ := hi.1 w hw
  have hvb : v (j b) ≠ 0 := (Valuation.ne_zero_iff v).mpr ((_root_.map_ne_zero j).mpr hb)
  have hz : v (j (w / b ^ 5)) = 1 := by
    rw [map_div₀, map_pow, v.map_div, v.map_pow, hbv, div_self (pow_ne_zero _ hvb)]
  let q := u / j b
  have he' : j (w / b ^ 5) = i w ^ 2 * c ^ 2 * q ^ 5 := by
    rw [map_div₀, map_pow, he, show q = _ from rfl, div_pow, ← mul_div_assoc]
  have hq : v q = 1 := by
    apply fifth_order_unit
    simpa only [he', map_mul, map_pow, h₁, h₂, one_pow, one_mul] using hz
  obtain ⟨d, hd⟩ := hi.2 q hq.le
  have h₃ : v (i d) = 1 := hd.symm.eq_of_eq_one hq
  have hd' : d ≠ 0 := by intro h; simp [h] at h₃
  obtain ⟨a', ha'⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2) (by decide : 0 < 5)
  have ha₀ : a' ≠ 0 := fun h => pow_ne_zero 2 ha (ha'.symm.trans (by simp [h]))
  refine ⟨hz, algebraMap k B a' * d, mul_ne_zero ((_root_.map_ne_zero _).mpr ha₀) hd', ?_⟩
  have heq : i (w ^ 2 * (algebraMap k B a' * d) ^ 5) =
      i w ^ 2 * algebraMap k K a ^ 2 * i d ^ 5 := by
    rw [mul_pow, ← map_pow, ha', map_mul, map_mul, i.commutes, map_pow, map_pow, map_pow,
      ← mul_assoc]
  rw [he', heq]
  have hcon := (Valuation.Cong.refl (v := v) (i w ^ 2)).mul (hc.pow h₀.le 2)
    (by rw [map_pow, h₂, one_pow]) (by rw [map_pow, h₀, one_pow])
  exact hcon.mul (hd.pow h₃.le 5) (by rw [map_mul, map_pow, map_pow, h₂, h₀]; simp)
    (by rw [map_pow, h₃, one_pow])

/-- Over algebraically closed `k`, suppose `i` is a residue section and `j` is one too or has only
scalar unit residues. If `w` is not a fifth power, no `k`-automorphism squares its class and
`v (j w)` is a fifth power of a value on `j B`, then `j w = i w ^ 2 * c ^ 2 * u ^ 5` is impossible
for `c` congruent to a nonzero base scalar. -/
theorem no_residue_comparison [IsAlgClosed k] (hi : ResidueSection v i)
    (hj : ResidueSection v j ∨
      ∀ z, v (j z) = 1 → ∃ a : k, v.Cong (j z) (algebraMap k K a))
    {w : B} (hw : ∀ r, r ^ 5 ≠ w) (ho : ∀ (e : B ≃ₐ[k] B) (r : B), e w ≠ w ^ 2 * r ^ 5)
    {c u : K} (he : j w = i w ^ 2 * c ^ 2 * u ^ 5)
    {a : k} (ha : a ≠ 0) (hc : v.Cong c (algebraMap k K a))
    (hdiv : ∃ b : B, v (j w) = v (j b) ^ 5) : False := by
  have hw₀ : w ≠ 0 := fun h => hw 0 (by simp [h])
  rcases hj with hj | hj
  · obtain ⟨e, heq⟩ := compare_sections hi hj
    have hb : v (j w) = v (j 1) ^ 5 := by rw [hj.1 w hw₀, map_one, map_one, one_pow]
    obtain ⟨_, r, _, hr⟩ := reduce_weight hi hw₀ one_ne_zero hb he ha hc
    rw [one_pow, div_one] at hr
    exact ho e r (hi.1.eq ((heq w).symm.trans hr))
  · obtain ⟨b, hb⟩ := hdiv
    have hb₀ : b ≠ 0 := by
      intro h
      exact hw₀ (by simpa [h] using hb)
    obtain ⟨hz, r, hr₀, hr⟩ := reduce_weight hi hw₀ hb₀ hb he ha hc
    obtain ⟨d, hd⟩ := hj _ hz
    rw [← i.commutes] at hd
    have heq := hi.1.eq (hd.symm.trans hr)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq d (by decide : 0 < 5)
    exact not_fifth_square hw hr₀ (algebraMap k B s) (by rw [← map_pow, hs, heq])

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
