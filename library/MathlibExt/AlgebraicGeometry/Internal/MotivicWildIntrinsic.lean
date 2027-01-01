/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicWildLine
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Intrinsic subfields in the wild case

Over algebraically closed `k` of characteristic five, let `a ≠ 0` with elliptic `model a`. For the
twists `S(t) = t⁴+t` of exponent one or two, the normalised derivation on the split line kills
precisely the fifth powers among the elements of the coefficient field.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

namespace Wild

open Polynomial IntermediateField Elliptic

variable {k K B : Type} [Field k] [Field K] [Field B]

private theorem pure_line (B : Type) [Field B] : PureOver B (RatFunc B) := by
  let R := MvPolynomial Unit B
  let e := MvPolynomial.uniqueAlgEquiv B Unit
  let i := (IsScalarTower.toAlgHom B B[X] (RatFunc B)).comp e.toAlgHom
  refine ⟨Unit, i, ?_⟩
  intro alg
  have hi : Function.Injective (algebraMap R (RatFunc B)) :=
    (RatFunc.algebraMap_injective B).comp e.injective
  have := (faithfulSMul_iff_algebraMap_injective R (RatFunc B)).mpr hi
  apply IsFractionRing.of_field
  intro z
  refine ⟨e.symm z.num, e.symm z.denom, ?_⟩
  change z = algebraMap B[X] (RatFunc B) (e (e.symm z.num)) /
    algebraMap B[X] (RatFunc B) (e (e.symm z.denom))
  rw [e.apply_symm_apply, e.apply_symm_apply, RatFunc.num_div_denom]

variable [Algebra k K] [IsAlgClosed k] [CharP k 5] {a : k}

/-- Over algebraically closed `k` of characteristic five, let `a ≠ 0` with elliptic `model a`. For
`Surface i t u` satisfying `i (w a) = S t ^ m * u ^ 5`, `m = 1` or `2`, the image of any
`k`-embedding of `CubicField a` lies in the image of `i`. -/
theorem cubic_intrinsic (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    {i : CubicField a →ₐ[k] K} {t u : K} (hs : Surface i t u) {m : ℕ} (hm : m = 1 ∨ m = 2)
    (he : i (w a) = S t ^ m * u ^ 5) (j : CubicField a →ₐ[k] K) :
    ∀ x, j x ∈ i.fieldRange := by
  let B := CubicField a
  have hB : Infinite B := Infinite.of_injective (algebraMap k B) (algebraMap k B).injective
  obtain ⟨f, D, d, hf, _, _, hD, _, hk, _, hall⟩ := split_with_derivative ha hΔ hs hm he
  have hmem (x : K) (c : B) (hc : f x = RatFunc.C c) : x ∈ i.fieldRange := by
    have h := hall x
    rw [hc, hD] at h
    have h' : d c = 0 := (map_eq_zero_iff (RatFunc.C : B →+* RatFunc B)
      (RingHom.injective _)).mp h
    obtain ⟨r, hr⟩ := hk _ h'
    exact AlgHom.mem_fieldRange.mpr ⟨r, f.injective (by rw [hf, hr, hc])⟩
  have hb : CharP B 5 := charP_of_injective_ringHom (algebraMap k B).injective 5
  have hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  let l := (frobenius B 5).comp (algebraMap k B)
  have hc : f (algebraMap k K a) = RatFunc.C (l a) := by rw [← i.commutes, hf]; rfl
  have hxy := (image_model j).map f
  rw [hc, ← RatFunc.algebraMap_eq_C] at hxy
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := (pure_line B).model (elliptic_map_model l hΔ) hxy
  exact contains_model _ j (hmem _ x hx) (hmem _ y hy)

omit [IsAlgClosed k] [CharP k 5] in
/-- Embeddings with the same image differ by an automorphism of the source. -/
theorem compare_copies [Algebra k B] (i j : B →ₐ[k] K)
    (hi : ∀ x, i x ∈ j.fieldRange) (hj : ∀ x, j x ∈ i.fieldRange) :
    ∃ e : B ≃ₐ[k] B, ∀ x, j x = i (e x) := by
  have h : j.fieldRange = i.fieldRange :=
    le_antisymm (by rintro _ ⟨x, rfl⟩; exact hj x)
      (by rintro _ ⟨x, rfl⟩; exact hi x)
  exact ⟨(j.equivFieldRange.trans (IntermediateField.equivOfEq h)).trans
    i.equivFieldRange.symm, fun x =>
      congrArg Subtype.val (i.equivFieldRange.apply_symm_apply
        (IntermediateField.equivOfEq h (j.equivFieldRange x))).symm⟩

/-- Over algebraically closed `k` of characteristic five, take `a ≠ 0` with elliptic `model a`. If
`Presentation a (X ^ 4 + X) m R` for `m = 1` or `2` and `PureOver L K`, then `R ≤ L`. -/
theorem contained {m : ℕ} (ha : a ≠ 0) (hΔ : (model a).IsElliptic) (hm : m = 1 ∨ m = 2)
    {R L : IntermediateField k K} (hp : Presentation a (X ^ 4 + X) m R) (hl : PureOver L K) :
    R ≤ L := by
  have hK : CharP K 5 := charP_of_injective_ringHom (algebraMap k K).injective 5
  have hL : Infinite L := Infinite.of_injective (algebraMap k L) (algebraMap k L).injective
  obtain ⟨hr, i, t, u, hs, _, he⟩ := hp
  rw [map_add, map_pow, aeval_X] at he
  let j := R.val.comp i
  have hc := model_mem hΔ hl j
  have hw : ∀ y : K, y ^ 5 ≠ j (w a) := by
    intro y hy
    have hmem : y ∈ R := radical_mem hr (hy.symm ▸ (i (w a)).property)
    exact still_nonpower ha hΔ hs hm he (⟨y, hmem⟩ : R) (Subtype.ext hy)
  have hwt : j (w a) = S (t : K) ^ m * (u : K) ^ 5 := by
    change R.val (i (w a)) = _
    rw [he, map_mul, map_pow, map_pow, map_add, map_pow]; rfl
  have h₃ : (3 : k) ≠ 0 := by simpa using (CharP.cast_eq_zero_iff k 5 3).not.mpr (by decide)
  have hsp := (split_of_closed h₃).map (algebraMap k K)
  have ht : (t : K) ∈ L := by
    suffices ∃ b, (t : K) = algebraMap L K b by
      obtain ⟨b, hb⟩ := this
      rw [hb]; exact b.property
    apply hl.test (t : K) (RingHom.id K)
    intro f hf
    have h₀ : f (j (w a)) = RatFunc.C (j (w a)) := hf ⟨j (w a), hc _⟩
    apply rational_constant_both hsp hw (u := f (u : K)) hm
    rw [← h₀, hwt]
    simp only [S, map_mul, map_pow, map_add]
  have hu : (u : K) ∈ L := by
    apply radical_mem hl
    have he₀ : S (t : K) ^ m ≠ 0 := by
      intro h
      exact hw 0 (by rw [hwt, h, zero_mul, zero_pow (by decide : 5 ≠ 0)])
    have hq := L.div_mem (hc (w a)) (pow_mem (L.add_mem (pow_mem ht 4) ht) m)
    change j (w a) / S (t : K) ^ m ∈ L at hq
    rwa [hwt, mul_div_cancel_left₀ _ he₀] at hq
  have hall := hs.generate (L.comap R.val) hc ht hu
  intro z hz
  exact (show (⟨z, hz⟩ : R) ∈ L.comap R.val by rw [hall]; trivial)

end Wild

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
