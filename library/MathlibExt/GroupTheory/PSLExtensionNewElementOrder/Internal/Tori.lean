/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Basic
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Tori and shears in projective special linear groups

The norm-one torus of an extension field and the torus on a hyperplane and a line supply
projective orders. The shears normalized by the second torus normally generate the projective
special linear group in dimension at least three (`radical_generates`). For a field of size `q`
and dimension `n ≥ 3`, `mixed_missing` excludes a further factor of the characteristic for an
order `m` prime to it when `m * (q - 1) + 1 ≥ q ^ (n - 1)`.
-/

public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder

section Tori
open Subgroup Module

variable {n : ℕ} {F E : Type} [Field F] [Field E] [Algebra F E]

/-- For a cyclic group `A` embedded in the special linear group with image containing the centre,
some projective order times the centre size equals `Nat.card A`. -/
theorem torus_generator {A : Type} [Group A] [IsCyclic A]
    (φ : A →* SL(n, F)) (hinj : Function.Injective φ) (hz : Subgroup.center SL(n, F) ≤ φ.range) :
    ∃ a : A, orderOf (QuotientGroup.mk' (Subgroup.center SL(n, F)) (φ a)) *
      Nat.card (Subgroup.center SL(n, F)) = Nat.card A := by
  let π := QuotientGroup.mk' (Subgroup.center SL(n, F))
  let f := π.comp φ
  have hker : f.ker.map φ = Subgroup.center SL(n, F) := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (QuotientGroup.eq_one_iff _).mp ha
    · intro h
      obtain ⟨a, rfl⟩ := hz h
      exact ⟨a, (QuotientGroup.eq_one_iff _).mpr h, rfl⟩
  have hk : Nat.card f.ker = Nat.card (Subgroup.center SL(n, F)) := by
    exact (card_map_of_injective (K := f.ker) hinj).symm.trans
      (congrArg (fun K : Subgroup (SL(n, F)) => Nat.card K) hker)
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := A)
  have h : f.range = zpowers (f a) := by
    rw [← MonoidHom.map_zpowers, show zpowers a = ⊤ from top_unique (fun x _ => ha x),
      Subgroup.map_top]
  refine ⟨a, ?_⟩
  change orderOf (f a) * _ = _
  rw [mul_comm, ← Nat.card_zpowers, ← h, ← hk, Subgroup.card_ker_mul_card_range]

/-- Positive-degree extensions of a Galois field, by `FiniteField.finrank_extension`. -/
theorem field_extension (p k d : ℕ) [Fact p.Prime] (hd : 0 < d) :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra (GaloisField p k) E),
      finrank (GaloisField p k) E = d :=
  have : NeZero d := ⟨hd.ne'⟩
  ⟨FiniteField.Extension (GaloisField p k) p d, inferInstance, inferInstance, inferInstance,
    FiniteField.finrank_extension _ p d⟩

section Lift
variable {A V : Type} [Group A] [AddCommGroup V] [Module F V]
    (b : Basis (Fin n) F V) (L : A →* End F V) (hdet : ∀ a, LinearMap.det (L a) = 1)

/-- Write a representation with trivial determinant in a fixed basis. -/
@[expose] noncomputable def slRep : A →* SL(n, F) where
  toFun a := ⟨LinearMap.toMatrix b b (L a), by rw [LinearMap.det_toMatrix, hdet]⟩
  map_one' := Subtype.ext (by
    change LinearMap.toMatrix b b (L 1) = 1
    rw [map_one, LinearMap.toMatrix_one])
  map_mul' a c := Subtype.ext (by
    change LinearMap.toMatrix b b (L (a * c)) =
      LinearMap.toMatrix b b (L a) * LinearMap.toMatrix b b (L c)
    rw [map_mul, LinearMap.toMatrix_mul])

/-- A faithful determinant-one action stays faithful in coordinates for a finite basis. -/
theorem slRep_inj (hi : Function.Injective L) : Function.Injective (slRep b L hdet) := by
  intro a c h
  exact hi ((LinearMap.toMatrix b b).injective (congrArg Subtype.val h))

/-- In a finite basis, a determinant-one representation contains the centre if it realizes every
determinant-one scalar. -/
theorem slRep_center (hs : ∀ c : F, c ^ n = 1 → ∃ a, L a = c • (1 : End F V)) :
    Subgroup.center SL(n, F) ≤ (slRep b L hdet).range := by
  intro z hz
  obtain ⟨c, hc, hcz⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
  rw [Fintype.card_fin] at hc
  obtain ⟨a, ha⟩ := hs c hc
  refine ⟨a, Subtype.ext ?_⟩
  change LinearMap.toMatrix b b (L a) = z.val
  rw [ha, map_smul, LinearMap.toMatrix_one, Matrix.smul_one_eq_diagonal]
  exact hcz

end Lift

/-- For finite fields `E/F` of degree `n > 0`, a projective Singer cycle has order `m` satisfying
`m * #Z(SL(n,F)) * #Fˣ = #Eˣ`. -/
theorem singer [Finite E] (hn : 0 < n) (hd : finrank F E = n) :
    ∃ y : PSL(n, F), orderOf y * Nat.card (Subgroup.center SL(n, F)) *
      (Nat.card F - 1) = Nat.card E - 1 := by
  classical
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (hd ▸ hn)
  let N := Units.map (Algebra.norm F (S := E))
  let A := N.ker
  let L : A →* End F E := (Algebra.lmul F E).toMonoidHom.comp
    ((Units.coeHom E).comp A.subtype)
  have hdet (a : A) : LinearMap.det (L a) = 1 := by
    exact congrArg Units.val (show N a.val = 1 from a.2)
  have hi : Function.Injective L := fun _ _ h =>
    Subtype.ext (Units.ext (Algebra.lmul_injective h))
  let b := finBasisOfFinrankEq F E hd
  have hz : Subgroup.center SL(n, F) ≤ (slRep b L hdet).range := by
    apply slRep_center b L hdet
    intro c hc
    have hcn : c ≠ 0 := fun h => by rw [h, zero_pow hn.ne'] at hc; exact zero_ne_one hc
    let u := Units.mk0 (algebraMap F E c) ((map_ne_zero_iff _ (algebraMap F E).injective).mpr hcn)
    have hu : u ∈ A := by
      apply Units.ext
      change Algebra.norm F (algebraMap F E c) = 1
      rw [Algebra.norm_algebraMap, hd, hc]
    refine ⟨⟨u, hu⟩, ?_⟩
    ext x
    exact (Algebra.smul_def c x).symm
  obtain ⟨a, ha⟩ := torus_generator _ (slRep_inj b L hdet hi) hz
  refine ⟨QuotientGroup.mk' (Subgroup.center SL(n, F)) (slRep b L hdet a), ?_⟩
  have hN := Subgroup.card_ker_mul_card_of_surjective (FiniteField.unitsMap_norm_surjective F E)
  rw [Nat.card_units, Nat.card_units] at hN
  rw [ha]
  exact hN

/-- Over a finite field in positive dimension, the centre size is the gcd of the dimension and the
field unit group order. -/
theorem center_card [Finite F] (hn : 0 < n) :
    Nat.card (Subgroup.center SL(n, F)) = (Nat.card F - 1).gcd n := by
  rw [Nat.card_congr (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity
    (n := Fin n) (R := F)).toEquiv, Fintype.card_fin, max_eq_left hn]
  rw [← Nat.card_units, ← IsCyclic.card_powMonoidHom_ker]
  rfl

/-- For `n ≥ 2`, `q ≥ 2` and `d = gcd (q - 1) n`, the orders `(q ^ (n - 1) - 1) / d` and
`(q ^ n - 1) / (d * (q - 1))` share no prime factor. -/
theorem no_common_prime {q a b d r : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hr : r.Prime)
    (hd : d = (q - 1).gcd n) (ha : a * d = q ^ (n - 1) - 1)
    (hb : b * d * (q - 1) = q ^ n - 1) (hra : r ∣ a) : ¬ r ∣ b := by
  intro hrb
  let c := r * d
  have h₁ : c ∣ q ^ (n - 1) - 1 := ha ▸ Nat.mul_dvd_mul hra (dvd_refl d)
  have h₂ : c ∣ q ^ n - 1 := hb ▸ dvd_mul_of_dvd_left (Nat.mul_dvd_mul hrb (dvd_refl d)) _
  have hq' : c ∣ q - 1 := by
    have h := Nat.dvd_sub h₂ (dvd_mul_of_dvd_left h₁ q)
    have hv : q ^ n = q ^ (n - 1) * q := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hv, Nat.sub_mul, one_mul] at h
    have hi : q ≤ q ^ (n - 1) * q := Nat.le_mul_of_pos_left _ (by exact pow_pos (by omega) _)
    rwa [show q ^ (n - 1) * q - 1 - (q ^ (n - 1) * q - q) = q - 1 by omega] at h
  have hg : b * d = ∑ i ∈ Finset.range n, q ^ i := by
    rw [Nat.geomSum_eq (by omega : 1 < q), ← hb, Nat.mul_div_cancel _ (by omega : 0 < q - 1)]
  have hc : c ∣ ∑ i ∈ Finset.range n, q ^ i := hg ▸ Nat.mul_dvd_mul hrb (dvd_refl d)
  have hqn : (q : ZMod c) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (q - 1) c).mpr hq'
    rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, sub_eq_zero] at h
  have hcn : c ∣ n := by
    apply (ZMod.natCast_eq_zero_iff n c).mp
    have h := (ZMod.natCast_eq_zero_iff _ c).mpr hc
    simpa [hqn] using h
  have hp : 0 < d := hd ▸ Nat.gcd_pos_of_pos_right _ (by omega : 0 < n)
  have hle : c ≤ d := Nat.le_of_dvd hp (hd.symm ▸ Nat.dvd_gcd hq' hcn)
  exact (not_lt_of_ge hle) (by simpa [c] using Nat.mul_lt_mul_of_pos_right hr.one_lt hp)

section Transvections

variable {V : Type} [AddCommGroup V] [Module F V]

/-- Mathlib's `LinearMap.transvection` as an element of the endomorphism ring. -/
abbrev shear (f : V →ₗ[F] F) (v : V) : End F V := LinearMap.transvection f v

/-- `LinearMap.transvection.comp_of_left_eq` for endomorphism multiplication when `f w = 0`. -/
lemma shear_mul (f : V →ₗ[F] F) (v w : V) (hw : f w = 0) :
    shear f v * shear f w = shear f (v + w) := LinearMap.transvection.comp_of_left_eq hw

/-- `LinearMap.transvection.of_right_eq_zero` with the identity written as one. -/
lemma shear_zero (f : V →ₗ[F] F) : shear f 0 = 1 := LinearMap.transvection.of_right_eq_zero f

/-- `LinearEquiv.transvection.det_eq_one` for the underlying map when `f v = 0`. -/
lemma shear_det (f : V →ₗ[F] F) (v : V) (hv : f v = 0) : LinearMap.det (shear f v) = 1 :=
  (LinearEquiv.coe_det _).symm.trans (congrArg Units.val (LinearEquiv.transvection.det_eq_one hv))

/-- Express a determinant-one endomorphism as a special linear matrix. -/
@[expose] noncomputable def toSL (b : Basis (Fin n) F V) (T : End F V) (ht :
    LinearMap.det T = 1) : SL(n, F) :=
  ⟨LinearMap.toMatrix b b T, by rw [LinearMap.det_toMatrix, ht]⟩

private lemma toSL_mul (b : Basis (Fin n) F V) {T S R : End F V} {ht hs hr}
    (he : T * S = R) : toSL b T ht * toSL b S hs = toSL b R hr := by
  apply Subtype.ext
  exact (LinearMap.toMatrix_mul b T S).symm.trans (congrArg (LinearMap.toMatrix b b) he)

private lemma toSL_scalar (b : Basis (Fin n) F V) {T : End F V} {ht} (c : F)
    (he : T = c • (1 : End F V)) : toSL b T ht ∈ Subgroup.center SL(n, F) := by
  subst T
  have hcn : c ^ n = 1 := by
    have hb : finrank F V = n := by rw [finrank_eq_card_basis b, Fintype.card_fin]
    simpa [LinearMap.det_smul, hb] using ht
  apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
  refine ⟨c, by rwa [Fintype.card_fin], ?_⟩
  change _ = LinearMap.toMatrix b b (c • (1 : End F V))
  rw [map_smul, LinearMap.toMatrix_one, Matrix.smul_one_eq_diagonal]
  rfl

end Transvections

section Para

/-- Multiplication on an extension field with the inverse norm on a further line. -/
@[expose] noncomputable def block (F E : Type) [Field F] [Field E] [Algebra F E] :
    Eˣ →* End F (E × F) where
  toFun a := (Algebra.lmul F E a.val).prodMap
    ((Algebra.norm F a.val)⁻¹ • (1 : End F F))
  map_one' := by simp only [Units.val_one, map_one, inv_one, one_smul, LinearMap.prodMap_one]
  map_mul' a b := by
    simp only [Units.val_mul, map_mul, LinearMap.prodMap_mul, mul_inv, smul_mul_assoc,
      mul_smul_comm, one_mul, smul_smul]
    rw [mul_comm ((Algebra.norm F a.val)⁻¹)]

/-- The two coordinates of the norm-corrected action. -/
lemma block_apply (a : Eˣ) (x : E × F) :
    block F E a x = (a.val * x.1, (Algebra.norm F a.val)⁻¹ * x.2) := rfl

/-- The extension-field coordinate makes the block action faithful. -/
lemma block_inj : Function.Injective (block F E) := by
  intro a b h
  have he := congrArg (fun t : End F (E × F) => (t (1, 0)).1) h
  simpa [block_apply, Units.ext_iff] using he

/-- For a finite-dimensional extension the correction on the line gives determinant one. -/
lemma block_det [FiniteDimensional F E] (a : Eˣ) : LinearMap.det (block F E a) = 1 := by
  change LinearMap.det ((Algebra.lmul F E a.val).prodMap
    ((Algebra.norm F a.val)⁻¹ • (1 : End F F))) = 1
  rw [LinearMap.det_prodMap, LinearMap.det_smul, finrank_self, pow_one, map_one, mul_one,
    ← Algebra.norm_apply, mul_inv_cancel₀ (a.isUnit.map (Algebra.norm F)).ne_zero]

/-- For a finite-dimensional extension of degree `n - 1`, the block action realizes every scalar `c`
with `c ^ n = 1`. -/
lemma block_scalars [FiniteDimensional F E] (hd : finrank F E + 1 = n)
    (c : F) (hc : c ^ n = 1) : ∃ a, block F E a = c • (1 : End F (E × F)) := by
  rw [← hd, pow_succ] at hc
  have hcn : c ≠ 0 := by rintro rfl; simp at hc
  let u := Units.mk0 (algebraMap F E c) ((map_ne_zero_iff _ (algebraMap F E).injective).mpr hcn)
  refine ⟨u, ?_⟩
  have hu : (Algebra.norm F u.val)⁻¹ = c := by
    change (Algebra.norm F (algebraMap F E c))⁻¹ = c
    rw [Algebra.norm_algebraMap]
    exact inv_eq_of_mul_eq_one_right hc
  apply LinearMap.ext
  intro x
  rw [block_apply, hu]
  exact Prod.ext (Algebra.smul_def c x.1).symm rfl

variable (b : Basis (Fin n) F (E × F))

private noncomputable def radSL : Multiplicative E →* SL(n, F) where
  toFun u := toSL b (shear (LinearMap.snd F E F) (u.toAdd, 0)) (shear_det _ _ rfl)
  map_one' := by
    apply Subtype.ext
    change LinearMap.toMatrix b b (shear (LinearMap.snd F E F) (0 : E × F)) = 1
    rw [shear_zero, LinearMap.toMatrix_one]
  map_mul' u v := by
    symm
    apply toSL_mul
    rw [shear_mul _ _ _ rfl]
    simp

/-- The additive group of the extension field acting projectively by shears. -/
noncomputable def radical : Multiplicative E →* PSL(n, F) :=
  (QuotientGroup.mk' (Subgroup.center SL(n, F))).comp (radSL b)

variable [FiniteDimensional F E]

/-- The norm-corrected action in special linear coordinates. -/
@[expose] noncomputable def torusSL (b : Basis (Fin n) F (E × F)) :=
  slRep b (block F E) block_det

/-- The projective image of the norm-corrected action. -/
@[expose] noncomputable def torusPSL (b : Basis (Fin n) F (E × F)) :=
  (QuotientGroup.mk' (Subgroup.center SL(n, F))).comp (torusSL b)

private lemma torus_not_scalar (a : Eˣ) (ha : torusPSL b a ≠ 1) :
    1 - (Algebra.norm F a.val) • a.val ≠ 0 := by
  intro h
  apply ha
  apply (QuotientGroup.eq_one_iff _).mpr
  apply toSL_scalar b (T := block F E a) (ht := block_det a) (Algebra.norm F a.val)⁻¹
  have he : a.val = (Algebra.norm F a.val)⁻¹ • (1 : E) := by
    rw [sub_eq_zero.mp h, inv_smul_smul₀ (a.isUnit.map (Algebra.norm F)).ne_zero]
  apply LinearMap.ext
  intro x
  rw [block_apply]
  apply Prod.ext
  · change a.val * x.1 = (Algebra.norm F a.val)⁻¹ • x.1
    conv_lhs => rw [he, smul_mul_assoc, one_mul]
  · rfl

private lemma shear_torus (a : Eˣ) (u : E) :
    radical b (Multiplicative.ofAdd u) * torusPSL b a =
    radical b (Multiplicative.ofAdd ((1 - (Algebra.norm F a.val) • a.val) * u)) *
      torusPSL b a * radical b (Multiplicative.ofAdd u) := by
  let S (w : E) := shear (LinearMap.snd F E F) (w, 0)
  let c := (Algebra.norm F a.val)⁻¹
  let w := (1 - (Algebra.norm F a.val) • a.val) * u
  have hn : Algebra.norm F a.val ≠ 0 := (a.isUnit.map (Algebra.norm F)).ne_zero
  have he : c • w = c • u - a.val * u := by
    dsimp only [w, c]
    rw [sub_mul, one_mul, smul_mul_assoc, smul_sub, inv_smul_smul₀ hn]
  have hlin : S u * block F E a = S w * block F E a * S u := by
    apply LinearMap.ext
    rintro ⟨z, s⟩
    simp only [mul_apply_eq_comp, S, LinearMap.transvection.apply, block_apply,
      LinearMap.snd_apply,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero]
    apply Prod.ext
    · change a.val * z + (c * s) • u = a.val * (z + s • u) + (c * s) • w
      rw [mul_add, mul_smul_comm, mul_comm c s, mul_smul, mul_smul, he, smul_sub]
      abel
    · rfl
  let π := QuotientGroup.mk' (Subgroup.center SL(n, F))
  change π (radSL b (Multiplicative.ofAdd u)) * π (torusSL b a) =
      π (radSL b (Multiplicative.ofAdd w)) * π (torusSL b a) *
        π (radSL b (Multiplicative.ofAdd u))
  rw [← map_mul, ← map_mul, ← map_mul]
  apply congrArg π
  apply Subtype.ext
  simpa only [LinearMap.toMatrix_mul] using! congrArg (LinearMap.toMatrix b b) hlin

/-- For a finite extension field, conjugating a block element with nonidentity projective image by
the radical gives its entire radical coset. -/
lemma radical_perm [Finite E] (a : Eˣ) (ha : torusPSL b a ≠ 1) :
    ∃ e : Equiv.Perm (radical b).range, ∀ u : (radical b).range,
      (u : PSL(n, F)) * torusPSL b a * (u : PSL(n, F))⁻¹ = (e u : PSL(n, F)) * torusPSL b a := by
  let G := PSL(n, F)
  let U := (radical b).range
  let t := torusPSL b a
  let c := 1 - (Algebra.norm F a.val) • a.val
  have hc : c ≠ 0 := torus_not_scalar b a ha
  let g (u : G) := u * t * u⁻¹ * t⁻¹
  have hg (w : E) : g (radical b (Multiplicative.ofAdd w)) =
      radical b (Multiplicative.ofAdd (c * w)) := by
    unfold g t c
    rw [shear_torus, mul_inv_cancel_right, mul_inv_cancel_right]
  have hmem (u : U) : g u ∈ U := by
    obtain ⟨w, hw⟩ := u.2
    exact ⟨Multiplicative.ofAdd (c * w.toAdd), by rw [← hw]; exact (hg w.toAdd).symm⟩
  let f (u : U) : U := ⟨g u, hmem u⟩
  have hs : Function.Surjective f := by
    intro u
    obtain ⟨w, hw⟩ := u.2
    refine ⟨⟨radical b (Multiplicative.ofAdd (c⁻¹ * w.toAdd)), ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
    change g (radical b (Multiplicative.ofAdd (c⁻¹ * w.toAdd))) = u.val
    rw [hg, mul_inv_cancel_left₀ hc]
    exact hw
  have : Finite U := Finite.of_surjective (radical b).rangeRestrict
    (radical b).rangeRestrict_surjective
  refine ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs, hs⟩, ?_⟩
  intro u
  change u.val * t * u.val⁻¹ = g u * t
  simp [g]

end Para

section Generation
open Matrix.SpecialLinearGroup

private theorem diag_factor {i j : Fin n} (hij : i ≠ j) (c : F) (hc : c ≠ 0) :
    diag2n hij c hc = transvection hij (c - 1) * transvection hij.symm 1 *
      transvection hij (c⁻¹ - 1) * transvection hij.symm (-c) := by
  apply Subtype.ext
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  funext k
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.toLin'_mul, LinearMap.comp_apply,
    Matrix.toLin'_apply,
    diag2n_coe, Matrix.mulVec_diagonal, transvection_coe, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.single_mulVec_eq, Pi.add_apply]
  by_cases hki : k = i
  · subst k; simp [hij, hij.symm]; field_simp; ring
  by_cases hkj : k = j
  · subst k; simp [hij, hij.symm]; field_simp; ring
  simp [hki, hkj]

variable {V : Type} [AddCommGroup V] [Module F V]

private def HasShears (b : Basis (Fin n) F V) (N : Subgroup (SL(n, F))) (f : V →ₗ[F] F) : Prop :=
  ∀ (v : V) (hv : f v = 0), toSL b (shear f v) (shear_det f v hv) ∈ N

private theorem HasShears.comp {b : Basis (Fin n) F V} {N : Subgroup (SL(n, F))} [N.Normal]
    {f : V →ₗ[F] F} (h : HasShears b N f) (T : End F V) (ht : LinearMap.det T = 1) :
    HasShears b N (f.comp T) := by
  intro v hv
  have he : T * shear (f.comp T) v = shear f (T v) * T := by
    apply LinearMap.ext
    intro x
    rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.transvection.apply,
      LinearMap.transvection.apply, map_add, map_smul]
    rfl
  let A := toSL b T ht
  let B := toSL b (shear (f.comp T) v) (shear_det _ _ hv)
  let C := toSL b (shear f (T v)) (shear_det _ _ hv)
  have hab : A * B = C * A := by
    apply Subtype.ext
    simpa only [LinearMap.toMatrix_mul] using! congrArg (LinearMap.toMatrix b b) he
  have hmem : C ∈ N := h _ hv
  have hconj := Subgroup.Normal.conj_mem C hmem A⁻¹
  rw [inv_inv, mul_assoc, ← hab, inv_mul_cancel_left] at hconj
  exact hconj

variable (b : Basis (Fin n) F (E × F)) (N : Subgroup (SL(n, F))) [N.Normal]

private lemma all_shears (hN : ∀ w, radSL b w ∈ N) (f : E × F →ₗ[F] F) : HasShears b N f := by
  let e : E × F := (0, 1)
  let s := LinearMap.snd F E F
  have he : s e = 1 := rfl
  have first (g : E × F →ₗ[F] F) (hg : g e ≠ 0) : HasShears b N g := by
    have h : HasShears b N (g e • s) := by
      rintro ⟨w, u⟩ hv
      change g e * u = 0 at hv
      obtain rfl := (mul_eq_zero.mp hv).resolve_left hg
      have ht : shear (g e • s) (w, 0) = shear s (g e • w, 0) := by
        apply LinearMap.ext
        intro x
        rw [LinearMap.transvection.apply, LinearMap.transvection.apply, LinearMap.smul_apply,
          smul_eq_mul, mul_comm, mul_smul]
        simp
      have hsl : toSL b (shear (g e • s) (w, 0)) (shear_det _ _ hv) =
          radSL b (Multiplicative.ofAdd (g e • w)) :=
        Subtype.ext (congrArg (LinearMap.toMatrix b b) ht)
      rw [hsl]
      exact hN _
    let k := (g e)⁻¹ • g - s
    have hk : k e = 0 := by simp [k, he, hg]
    have heq : (g e • s).comp (shear k e) = g := by
      apply LinearMap.ext
      intro x
      simp [LinearMap.transvection.apply, k, he, hg]
    exact heq ▸ h.comp (shear k e) (shear_det k e hk)
  by_cases hf : f e = 0
  · by_cases hz : ∀ w : E, f (w, 0) = 0
    · have hf' : f = 0 := by
        apply LinearMap.ext
        rintro ⟨w, u⟩
        rw [show (w, u) = (w, 0) + u • e by simp [e], map_add, hz, map_smul, hf]
        simp
      subst f
      intro v hv
      have heq : shear (0 : E × F →ₗ[F] F) v = 1 := LinearMap.transvection.of_left_eq_zero v
      have heq' : toSL b (shear (0 : E × F →ₗ[F] F) v) (shear_det _ _ hv) = 1 := by
        apply Subtype.ext
        exact (congrArg (LinearMap.toMatrix b b) heq).trans (LinearMap.toMatrix_one b)
      rw [heq']; exact N.one_mem
    obtain ⟨w, hw⟩ := not_forall.mp hz
    let t : E × F := (w, 0)
    have ht : s t = 0 := rfl
    have hnt : s (-t) = 0 := by rw [map_neg, ht, neg_zero]
    have hg : (f.comp (shear s t)) e ≠ 0 := by
      rw [LinearMap.comp_apply, LinearMap.transvection.apply, he, one_smul, map_add, hf, zero_add]
      exact hw
    have h := (first _ hg).comp (shear s (-t)) (shear_det _ _ hnt)
    have hcomp : (f.comp (shear s t)).comp (shear s (-t)) = f := by
      rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, shear_mul _ _ _ hnt,
        add_neg_cancel, shear_zero]
      rfl
    rwa [hcomp] at h
  exact first f hf

/-- In dimension at least three the shear subgroup normally generates the quotient. -/
lemma radical_generates (hn : 3 ≤ n) :
    normalClosure ((radical b).range : Set (PSL(n, F))) = ⊤ := by
  let π := QuotientGroup.mk' (Subgroup.center SL(n, F))
  let K := normalClosure ((radical b).range : Set (PSL(n, F)))
  let M := K.comap π
  have hM (w : Multiplicative E) : radSL b w ∈ M :=
    Subgroup.subset_normalClosure (s := ((radical b).range : Set (PSL(n, F))))
      (show π (radSL b w) ∈ (radical b).range from ⟨w, rfl⟩)
  have htr (i j : Fin n) (hij : i ≠ j) (a : F) : transvection hij a ∈ M := by
    let f := b.coord j
    let v := a • b i
    have hv : f v = 0 := by simp [v, f, hij.symm]
    have hsl : toSL b (shear f v) (shear_det _ _ hv) = transvection hij a := by
      apply Subtype.ext
      change LinearMap.toMatrix b b (shear f v) = _
      rw [transvection_coe]
      ext k l
      simp only [LinearMap.toMatrix_apply, LinearMap.transvection.apply, v, f, map_add, map_smul,
        Basis.repr_self, Basis.coord_apply, Finsupp.add_apply, Finsupp.smul_apply,
        Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> simp <;> grind
    rw [← hsl]
    exact all_shears b M hM f v hv
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  refine top_unique ?_
  intro y _
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(n, F)) y
  change x ∈ M
  refine diagonal_transvection_induction' (fun g => g ∈ M) x ?_ htr (fun _ _ => M.mul_mem)
  intro i j hij c hc
  rw [diag_factor hij c hc]
  exact M.mul_mem (M.mul_mem (M.mul_mem (htr _ _ _ _) (htr _ _ _ _)) (htr _ _ _ _)) (htr _ _ _ _)

end Generation

end Tori

section Mixed
open Module

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

/-- A commuting map killing the kernel inherits the nilpotence bound. -/
lemma nilpotent_detection {N D : End F V} (hc : Commute N D)
    (hk : ∀ v, N v = 0 → D v = 0) {m : ℕ} (hm : N ^ m = 0) : D ^ m = 0 := by
  have h (j : ℕ) (v : V) (hv : (N ^ j) v = 0) : (D ^ j) v = 0 := by
    induction j generalizing v with
    | zero => simpa using hv
    | succ j ih =>
      rw [pow_succ, mul_apply_eq_comp] at hv
      rw [pow_succ', mul_apply_eq_comp]
      apply hk
      rw [← mul_apply_eq_comp, (hc.pow_right j).eq, mul_apply_eq_comp]
      exact ih (N v) hv
  ext v
  exact h m v (by rw [hm]; rfl)

private lemma scalar_orbit_bound [Finite F] [Finite V] [FiniteDimensional F V] [Nontrivial V]
    (T N : End F V) (p m : ℕ) [Fact p.Prime] [CharP F p]
    (hN : N ≠ 0) (hnil : N ^ p = 0) (hcomm : Commute N T)
    (hchar : ((m * Nat.card Fˣ : ℕ) : F) ≠ 0)
    (hpow : T ^ (m * Nat.card Fˣ) - 1 = N)
    (hsep : ∀ (i j : Fin m) (a b : Fˣ),
      (a.val • T ^ i.val : End F V) ^ p = (b.val • T ^ j.val : End F V) ^ p → i = j) :
    m * Nat.card Fˣ + 1 < Nat.card F ^ (finrank F V - 1) ∨ finrank F V < 3 := by
  let W := LinearMap.ker N
  have hw₁ : W ≠ ⊤ := mt LinearMap.ker_eq_top.mp hN
  have hw₀ : W ≠ ⊥ := by
    intro h
    have he := nilpotent_detection (D := 1) (Commute.one_right N)
      (fun v hv => show v = 0 from LinearMap.ker_eq_bot.mp h (hv.trans (map_zero N).symm)) hnil
    exact one_ne_zero (by simpa only [one_pow] using he : (1 : End F V) = 0)
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw₀
  have hw (v : V) (hv : v ∈ W) : T v ∈ W := by
    change N (T v) = 0
    rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, show N v = 0 from hv, map_zero]
  let S := T.restrict hw
  have hS : S ^ (m * Nat.card Fˣ) = 1 := by
    ext v
    rw [restrict_power T W hw]
    have hv : (T ^ (m * Nat.card Fˣ) - 1) v.val = 0 := by rw [hpow]; exact v.2
    exact sub_eq_zero.mp hv
  obtain ⟨B, ht, hB, _⟩ := semisimple_algebra S hchar hS
  let f (x : Fin m × Fˣ) : B := ⟨x.2.val • S ^ x.1.val, B.smul_mem (B.pow_mem ht _) _⟩
  have hi : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have he : a.val • S ^ i.val = b.val • S ^ j.val := congrArg Subtype.val h
    have comm (a : Fˣ) (i : ℕ) : Commute N (a.val • T ^ i) := by
      change N * _ = _ * N
      rw [mul_smul_comm, smul_mul_assoc, (hcomm.pow_right i).eq]
    have hk (v : V) (hv : N v = 0) : (a.val • T ^ i.val - b.val • T ^ j.val) v = 0 := by
      let w : W := ⟨v, hv⟩
      have he' := congrArg (fun t : End F W => (t w).val) he
      simp only [LinearMap.smul_apply, Submodule.coe_smul_of_tower, S, restrict_power T W hw] at he'
      exact sub_eq_zero.mpr he'
    have hz := nilpotent_detection ((comm a i.val).sub_right (comm b j.val)) hk hnil
    have hab : Commute (a.val • T ^ i.val) (b.val • T ^ j.val) := by
      change _ * _ = _ * _
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm,
        ← pow_add, ← pow_add, add_comm i.val]
    have : CharP (End F V) p := charP_of_injective_algebraMap' F p
    rw [sub_pow_char_of_commute p hab, sub_eq_zero] at hz
    obtain rfl := hsep i j a b hz
    have hm : m * Nat.card Fˣ ≠ 0 := fun h => hchar (by rw [h, Nat.cast_zero])
    have hne : S ^ i.val ≠ 0 := by
      intro h₀
      have h' := congrArg (fun t : End F W => t ^ (m * Nat.card Fˣ)) h₀
      change (S ^ i.val) ^ _ = (0 : End F W) ^ _ at h'
      rw [← pow_mul, mul_comm, pow_mul, hS, one_pow, zero_pow hm] at h'
      exact one_ne_zero h'
    have : a = b := Units.ext (smul_left_injective F hne he)
    subst b
    rfl
  have : Finite (End F W) := Finite.of_injective (fun t : End F W => (t : W → W))
    DFunLike.coe_injective
  have hv : ∃ v : W, v ≠ 0 ∧ v.val ∈ LinearMap.range N := by
    by_contra! h
    have hstep (x : V) (hx : N (N x) = 0) : N x = 0 := by
      let v : W := ⟨N x, hx⟩
      by_contra hx'
      exact h v (fun he => hx' (congrArg Subtype.val he)) ⟨x, rfl⟩
    have hzero (i : ℕ) (x : V) (h : (N ^ i) x = 0) : N x = 0 := by
      induction i generalizing x with
      | zero => change x = 0 at h; rw [h, map_zero]
      | succ i ih =>
        rw [pow_succ, mul_apply_eq_comp] at h
        exact hstep x (ih (N x) h)
    exact hN (LinearMap.ext (fun x => hzero p x (by rw [hnil]; rfl)))
  obtain ⟨v, hv, hvN⟩ := hv
  have hfv (x : Fin m × Fˣ) : (f x : End F W) v ≠ 0 := by
    have hs (i : ℕ) : (S ^ i) v ≠ 0 := by
      intro hz
      have hm : m * Nat.card Fˣ ≠ 0 := fun h => hchar (by rw [h, Nat.cast_zero])
      have hp : (S ^ i) ^ (m * Nat.card Fˣ) = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hS, one_pow]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [hj, pow_succ] at hp
      exact hv (by change (1 : End F W) v = 0; rw [← hp, mul_apply_eq_comp, hz, map_zero])
    exact smul_ne_zero x.2.ne_zero (hs x.1.val)
  let g : Option (Fin m × Fˣ) → B := (Option.elim · 0 f)
  have hg (x : Fin m × Fˣ) : f x ≠ 0 := fun h => hfv x (by rw [h]; rfl)
  have ig : Function.Injective g := by
    rintro (_ | x) (_ | y) h
    · rfl
    · exact False.elim (hg y h.symm)
    · exact False.elim (hg x h)
    · exact congrArg some (hi h)
  have he : Nat.card (Option (Fin m × Fˣ)) = m * Nat.card Fˣ + 1 := by
    let _ := Fintype.ofFinite Fˣ
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Nat.card_eq_fintype_card]
  have hsize : Nat.card W ≤ Nat.card F ^ (finrank F V - 1) := by
    rw [Module.natCard_eq_pow_finrank (K := F)]
    exact Nat.pow_le_pow_right Nat.card_pos (Nat.le_sub_one_of_lt (Submodule.finrank_lt hw₁))
  refine or_iff_not_imp_right.mpr ?_
  intro hn
  by_contra! hlarge
  rw [← he] at hlarge
  have hgb := Nat.card_le_card_of_injective g ig
  have hs := (Nat.bijective_iff_injective_and_card g).mpr ⟨ig, by omega⟩
  have heval (t : B) (ht : (t : End F W) v = 0) : t = 0 := by
    obtain ⟨(_ | x), rfl⟩ := hs.surjective t
    · rfl
    · exact False.elim (hfv x ht)
  have hmem (t : B) : ((t : End F W) v).val ∈ LinearMap.range N := by
    obtain ⟨(_ | x), rfl⟩ := hs.surjective t
    · exact (LinearMap.range N).zero_mem
    · change (x.2.val • (S ^ x.1.val) v : W).val ∈ LinearMap.range N
      rw [Submodule.coe_smul, restrict_power T W hw]
      apply Submodule.smul_mem
      obtain ⟨u, hu⟩ := hvN
      exact ⟨(T ^ x.1.val) u, by rw [← mul_apply_eq_comp, (hcomm.pow_right x.1.val).eq,
        mul_apply_eq_comp, hu]⟩
  let ev (t : B) : LinearMap.range N := ⟨_, hmem t⟩
  have iev : Function.Injective ev := by
    intro a b hab
    have he' := congrArg (fun w : LinearMap.range N => w.val) hab
    exact sub_eq_zero.mp (heval (a - b) (sub_eq_zero.mpr (Subtype.ext he')))
  have hle := Nat.card_le_card_of_injective ev iev
  have hdim : finrank F W = finrank F V - 1 := by
    have heq : Nat.card W = Nat.card F ^ (finrank F V - 1) := by omega
    rw [Module.natCard_eq_pow_finrank (K := F)] at heq
    exact Nat.pow_right_injective Finite.one_lt_card heq
  have hr : finrank F (LinearMap.range N) + finrank F W = finrank F V :=
    LinearMap.finrank_range_add_finrank_ker N
  rw [Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.range N)] at hle
  have hlt := Nat.pow_lt_pow_right (show 1 < Nat.card F from Finite.one_lt_card)
    (show finrank F (LinearMap.range N) < finrank F V - 1 by omega)
  omega

variable {n : ℕ} [Finite F]

omit [Finite F] in
/-- Proportional special linear maps have the same projective image. -/
lemma proj_eq_of_scalar {A B : SL(n, F)} {c d : F} (hc : c ≠ 0)
    (he : c • linSL n F A = d • linSL n F B) :
    QuotientGroup.mk' (Subgroup.center SL(n, F)) A = QuotientGroup.mk'
      (Subgroup.center SL(n, F)) B := by
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  let L := linSL n F
  have hL : Function.Injective L := fun _ _ h => Subtype.ext (Matrix.toLin'.injective h)
  have h : c • L (A * B⁻¹) = d • (1 : End F (Fin n → F)) := by
    rw [map_mul, ← smul_mul_assoc, show c • L A = d • L B from he, smul_mul_assoc,
      ← map_mul, mul_inv_cancel, map_one]
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply hL
  apply smul_right_injective _ hc
  change c • L (g * (A * B⁻¹)) = c • L (A * B⁻¹ * g)
  rw [map_mul L g, map_mul L (A * B⁻¹), ← mul_smul_comm, h, ← smul_mul_assoc, h,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

private theorem mixed_order_bound {p m : ℕ} [Fact p.Prime] [CharP F p] (hn : 3 ≤ n)
    (y : PSL(n, F)) (hy : orderOf y = p * m) (hm : ¬ p ∣ m) (hq : ¬ p ∣ Nat.card Fˣ) :
    m * Nat.card Fˣ + 1 < Nat.card F ^ (n - 1) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let π := QuotientGroup.mk' (Subgroup.center SL(n, F))
  let L := linSL n F
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(n, F)) y
  change orderOf (π A) = p * m at hy
  let t := m * Nat.card Fˣ
  let T := L A
  let N := T ^ t - 1
  have hm₀ : 0 < m := Nat.pos_of_mul_pos_left (hy ▸ orderOf_pos (π A))
  have hN : N ≠ 0 := by
    intro h
    have he : L (A ^ t) = L 1 := by rw [map_pow, map_one]; exact sub_eq_zero.mp h
    have hL : Function.Injective L := fun _ _ h => Subtype.ext (Matrix.toLin'.injective h)
    have hdiv := orderOf_dvd_of_pow_eq_one (x := π A) (n := t)
      (by rw [← map_pow, hL he, map_one])
    rw [hy, mul_comm p] at hdiv
    exact hq (Nat.dvd_of_mul_dvd_mul_left hm₀ hdiv)
  have hp : T ^ (t * p) = 1 := by
    have hZ : A ^ orderOf (π A) ∈ Subgroup.center SL(n, F) := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π (A ^ orderOf (π A)) = 1
      rw [map_pow, pow_orderOf_eq_one]
    have he : t * p = orderOf (π A) * Nat.card Fˣ := by rw [hy]; unfold t; ac_rfl
    rw [he, pow_mul, show T = L A from rfl, ← map_pow]
    change (Matrix.toLin' ((A ^ orderOf (π A)).val)) ^ _ = _
    rw [← Matrix.toLin'_pow, Matrix.SpecialLinearGroup.eq_scalar_center_equiv_rootsOfUnity
      ⟨_, hZ⟩, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one,
      map_one, Matrix.toLin'_one]
    rfl
  have : CharP (End F (Fin n → F)) p := charP_of_injective_algebraMap' F p
  have hnil : N ^ p = 0 := by
    unfold N
    rw [sub_pow_char_of_commute p (Commute.one_right _), ← pow_mul, hp, one_pow, sub_self]
  have ht : (t : F) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff F p]
    exact (Fact.out : p.Prime).not_dvd_mul hm hq
  have hc : Commute N T := ((Commute.refl T).pow_left t).sub_left (Commute.one_left T)
  have hsep (i j : Fin m) (a b : Fˣ)
      (he : (a.val • T ^ i.val : End F (Fin n → F)) ^ p = (b.val • T ^ j.val) ^ p) : i = j := by
    rw [smul_pow, smul_pow, ← pow_mul, ← pow_mul, show T = L A from rfl, ← map_pow, ← map_pow] at he
    have hπ := proj_eq_of_scalar (A := A ^ (i.val * p)) (B := A ^ (j.val * p))
      (pow_ne_zero p a.ne_zero) he
    change π _ = π _ at hπ
    rw [map_pow, map_pow] at hπ
    have hlt (i : Fin m) : i.val * p < orderOf (π A) := by
      rw [hy, mul_comm p]
      exact Nat.mul_lt_mul_of_pos_right i.isLt (Fact.out : p.Prime).pos
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos
      (pow_injOn_Iio_orderOf (hlt i) (hlt j) hπ))
  simpa only [Module.finrank_pi, Fintype.card_fin, not_lt.mpr hn, or_false] using
    scalar_orbit_bound T N p m hN hnil hc ht rfl hsep

/-- Over a finite field of order `q` and characteristic `p` in dimension `n ≥ 3`, an order `m` prime
to `p` with `m * (q - 1) + 1 ≥ q ^ (n - 1)` cannot gain a factor of `p`. -/
theorem mixed_missing {p : ℕ} [Fact p.Prime] [CharP F p] (hn : 3 ≤ n) (x : PSL(n, F))
    (hx : ¬ p ∣ orderOf x) (hq : ¬ p ∣ Nat.card Fˣ)
    (hbig : Nat.card F ^ (n - 1) ≤ orderOf x * Nat.card Fˣ + 1) : Missing p x := by
  intro y hy
  exact (mixed_order_bound hn (y ^ (orderOf y / (p * orderOf x)))
    (orderOf_pow_orderOf_div (orderOf_pos y).ne' hy) hx hq).not_ge hbig

end Mixed

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder
