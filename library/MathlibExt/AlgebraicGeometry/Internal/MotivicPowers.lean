/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicMultiple
public import Mathlib.FieldTheory.KummerPolynomial

/-!
# Constants of a derivation on an elliptic field in positive characteristic

Over algebraically closed constants of prime characteristic `p`, assume the tangent derivation is
nonzero on the first coordinate. We use generation over the subfield of `p`-th powers to show that
every element killed by this derivation is a `p`-th power.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic

open IntermediateField Polynomial WeierstrassCurve

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- The two generic affine coordinates generate the function field over the constants. -/
theorem generated (W : WeierstrassCurve k) {F : Type} [Field F]
    [Algebra F W.toAffine.FunctionField] (L : IntermediateField F W.toAffine.FunctionField)
    (hc : ∀ a : k, algebraMap k W.toAffine.FunctionField a ∈ L)
    (hx : Xf W ∈ L) (hy : Yf W ∈ L) : L = ⊤ := by
  have h : (L.toSubfield.toIntermediateField hc) = ⊤ := by
    apply top_unique
    rw [← Affine.FunctionField.adjoin_X_Y_eq_top W, adjoin_le_iff]
    exact Set.pair_subset_iff.mpr ⟨hx, hy⟩
  exact top_unique (fun z _ =>
    show z ∈ L.toSubfield.toIntermediateField hc from h.symm ▸ mem_top)

private theorem second_mem {F : Type} [Field F] [Algebra F K] (L : IntermediateField F K)
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hpow : ∀ z : K, z ^ p ∈ L)
    {b c y : K} (hb : b ∈ L) (hc : c ∈ L) (he : y ^ 2 + b * y = c)
    (hn : 2 * y + b ≠ 0) : y ∈ L := by
  by_cases h₂ : (2 : K) = 0
  · have hp₂ : p = 2 := by
      have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h₂)
      exact (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd
    have hb' : b ≠ 0 := by simpa [h₂] using hn
    have hy : y ^ 2 ∈ L := hp₂ ▸ hpow y
    have hh := L.sub_mem hc hy
    rw [← he, add_sub_cancel_left] at hh
    simpa only [mul_div_cancel_left₀ _ hb'] using L.div_mem hh hb
  · let z := 2 * y + b
    have hz : z ^ 2 ∈ L := by
      rw [show z ^ 2 = 4 * c + b ^ 2 by dsimp only [z]; rw [← he]; ring]
      have h4 : (4 : K) ∈ L := by simp
      exact L.add_mem (L.mul_mem h4 hc) (pow_mem hb _)
    have ho : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left fun he => h₂ (by
      have h := CharP.cast_eq_zero K p
      rw [he] at h; simpa using h)
    have hz' := L.div_mem (hpow z) (pow_mem hz (p / 2 : ℕ))
    have he' : z ^ p = (z ^ 2) ^ (p / 2) * z := by
      rw [← pow_mul, ← pow_succ, show 2 * (p / 2) + 1 = p by omega]
    have hz₀ : z ≠ 0 := hn
    rw [he', mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ hz₀))] at hz'
    have h2 : (2 : K) ∈ L := by simp
    have hm := L.div_mem (L.sub_mem hz' hb) h2
    simpa only [z, add_sub_cancel_right, mul_div_cancel_left₀ _ h₂] using hm

private theorem prime_degree {F : Type} [Field F] [Algebra F K] {p : ℕ} [hp : Fact p.Prime]
    [CharP K p] (x : K) (hgen : F⟮x⟯ = ⊤) (a : F) (hx : x ^ p = algebraMap F K a)
    (hne : ∀ y : F, algebraMap F K y ≠ x) : Module.finrank F K = p := by
  have ha : ∀ b : F, b ^ p ≠ a := by
    intro b h
    apply hne b
    apply frobenius_inj K p
    change (algebraMap F K b) ^ p = x ^ p
    rw [← map_pow, h, hx]
  have hm := monic_X_pow_sub_C a hp.out.ne_zero
  have he : aeval x (X ^ p - C a) = 0 := by rw [map_sub, map_pow, aeval_X, aeval_C, hx, sub_self]
  have hr := minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_prime hp.out ha) he hm
  have hi : IsIntegral F x := ⟨_, hm, he⟩
  have ht := IntermediateField.adjoin.finrank hi
  rw [← hr, natDegree_X_pow_sub_C, hgen, IntermediateField.finrank_top'] at ht
  exact ht

private def constantField {F : Type} [Field F] [Algebra F K] (D : Derivation k K K)
    (hc : ∀ a : F, D (algebraMap F K a) = 0) : IntermediateField F K where
  carrier := {x | D x = 0}
  add_mem' := by intro x y hx hy; exact (map_add D x y).trans (by rw [show D x = 0 from hx,
    show D y = 0 from hy, add_zero])
  mul_mem' := by
    intro x y hx hy
    change D (x * y) = 0
    rw [D.leibniz, show D x = 0 from hx, show D y = 0 from hy, smul_zero, smul_zero, add_zero]
  algebraMap_mem' := hc
  inv_mem' := by
    intro x hx
    change D x⁻¹ = 0
    rw [D.leibniz_inv, show D x = 0 from hx, smul_zero]

/-- Over algebraically closed constants of characteristic `p`, an element killed by a tangent
derivation nonzero on the first coordinate is a `p`-th power. -/
theorem tangent_kernel_pos (W : WeierstrassCurve k) [IsAlgClosed k]
    {D : Derivation k W.toAffine.FunctionField W.toAffine.FunctionField} (h : Tangent W D)
    (hd : D (Xf W) ≠ 0) (p : ℕ) [Fact p.Prime] [CharP k p]
    {t : W.toAffine.FunctionField} (ht : D t = 0) : ∃ u, u ^ p = t := by
  let K := W.toAffine.FunctionField
  let x := Xf W
  let y := Yf W
  let i := algebraMap k K
  have hp : p.Prime := Fact.out
  have hchar : CharP K p := charP_of_injective_ringHom i.injective p
  let B := (frobenius K p).fieldRange
  let L : IntermediateField B K := IntermediateField.adjoin B {x}
  have hpow (z : K) : z ^ p ∈ L := L.algebraMap_mem ⟨z ^ p, z, rfl⟩
  have hc (c : k) : i c ∈ L := by
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
    rw [← hd, map_pow]; exact hpow _
  have hx : x ∈ L := IntermediateField.mem_adjoin_simple_self B x
  have hy : y ∈ L := by
    have he : y ^ 2 + (i W.a₁ * x + i W.a₃) * y =
        x ^ 3 + i W.a₂ * x ^ 2 + i W.a₄ * x + i W.a₆ := by
      have hh := image_equation W AlgEquiv.refl
      rw [Affine.equation_iff', sub_eq_zero] at hh
      rw [add_mul, ← add_assoc]
      exact hh
    have hn : 2 * y + (i W.a₁ * x + i W.a₃) ≠ 0 := by
      rw [← add_assoc]; exact h.1 ▸ hd
    exact second_mem L hpow (L.add_mem (L.mul_mem (hc W.a₁) hx) (hc W.a₃))
      (L.add_mem (L.add_mem (L.add_mem (pow_mem hx 3) (L.mul_mem (hc W.a₂) (pow_mem hx 2)))
        (L.mul_mem (hc W.a₄) hx)) (hc W.a₆)) he hn
  have hgen : L = ⊤ := generated W L hc hx hy
  have hb (a : B) : D (algebraMap B K a) = 0 := by
    obtain ⟨u, hu⟩ := a.property
    change u ^ p = algebraMap B K a at hu
    rw [← hu, D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul]
  have hi : ∀ b : B, algebraMap B K b ≠ x := by
    intro b he
    apply hd
    change D x = 0
    rw [← he]; exact hb b
  have hr := prime_degree x hgen (⟨x ^ p, x, rfl⟩ : B) (p := p) rfl hi
  have hs := IntermediateField.isSimpleOrder_of_finrank_prime B K (hr.symm ▸ hp)
  let C := constantField D hb
  have hn : C ≠ ⊤ := fun he => hd (show x ∈ C from he.symm ▸ IntermediateField.mem_top)
  have ht' : t ∈ C := ht
  rw [(hs.eq_bot_or_eq_top C).resolve_right hn, IntermediateField.mem_bot] at ht'
  obtain ⟨b, hb'⟩ := ht'
  obtain ⟨r, hr⟩ := b.property
  exact ⟨r, hr.trans hb'⟩

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic
