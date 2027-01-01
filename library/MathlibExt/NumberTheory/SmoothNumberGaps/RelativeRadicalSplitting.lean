/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Splitting in a prime radical extension

A residue root gives distinct reductions of the radical by rotating it by roots
of unity. Their kernels exhaust the primes above the given prime by the
ramification sum. This avoids any assumption that the radical generates the
full ring of integers.
-/

open NumberField Polynomial AdjoinRoot

namespace MathlibExt.NumberTheory.SmoothNumberGaps

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {n d : ℕ}

/-- Over a number field containing a primitive `n`th root of unity, for prime
`n` and a natural number `d` which is not an `n`th power in the field, adjoining
an `n`th root of `d` gives a Galois extension of degree `n` with an automorphism
rotating this root by the chosen root of unity. -/
public theorem exists_radical_extension (hn : n.Prime) {z : K} (hz : IsPrimitiveRoot z n)
    (hd : ∀ b : K, b ^ n ≠ (d : K)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      IsGalois K L ∧ Module.finrank K L = n ∧
      ∃ (u : L) (σ : L ≃ₐ[K] L), u ^ n = (d : L) ∧ σ u = algebraMap K L z * u := by
  have h := irreducible_X_pow_sub_C_of_prime hn hd
  let := Fact.mk h
  let : NeZero n := ⟨hn.ne_zero⟩
  let E := AdjoinRoot (X ^ n - C (d : K))
  have ht : (primitiveRoots n K).Nonempty := ⟨z, (mem_primitiveRoots hn.pos).mpr hz⟩
  let := isSplittingField_AdjoinRoot_X_pow_sub_C ht h
  have := Polynomial.IsSplittingField.finiteDimensional E (X ^ n - C (d : K))
  let : NumberField E := NumberField.of_module_finite K E
  refine ⟨E, inferInstance, inferInstance, inferInstance,
    isGalois_of_isSplittingField_X_pow_sub_C ht h E,
    finrank_of_isSplittingField_X_pow_sub_C ht h E, root _,
    autAdjoinRootXPowSubCEquiv ht h hz.toRootsOfUnity, ?_, ?_⟩
  · rw [root_X_pow_sub_C_pow, map_natCast]
  · rw [autAdjoinRootXPowSubCEquiv_root, Algebra.smul_def]
    rfl

private theorem norm_of_many_primes (P : Ideal (𝓞 K)) [P.IsMaximal] (hp : P ≠ ⊥)
    (hf : Module.finrank K L = n) (f : Fin n ↪ P.primesOver (𝓞 L)) :
    Fintype.card (P.primesOver (𝓞 L)) = n ∧
      ∀ Q : P.primesOver (𝓞 L), Ideal.absNorm Q.val = Ideal.absNorm P := by
  have hs := P.sum_ramification_inertia_eq_finrank (𝓞 L)
  rw [← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L, hf] at hs
  have hpos (Q : P.primesOver (𝓞 L)) (_ : Q ∈ Finset.univ) :
      1 ≤ Q.val.ramificationIdx (𝓞 K) * Q.val.inertiaDeg (𝓞 K) :=
    Nat.mul_pos (Ideal.ramificationIdx_pos_of_isDedekindDomain' Q.val hp) (Q.val.inertiaDeg_pos _)
  have he : Fintype.card (P.primesOver (𝓞 L)) = n := by
    apply le_antisymm
    · simpa [hs] using Finset.sum_le_sum hpos
    · simpa using Fintype.card_le_of_injective f f.injective
  refine ⟨he, fun Q => ?_⟩
  have hone := (Finset.sum_eq_sum_iff_of_le hpos).mp (by simp [hs, he]) Q (Finset.mem_univ _)
  have : Infinite (𝓞 K) := Infinite.of_injective _ (Nat.cast_injective (R := 𝓞 K))
  have : Infinite (𝓞 L) := Infinite.of_injective _ (Nat.cast_injective (R := 𝓞 L))
  have hdeg : Q.val.inertiaDeg (𝓞 K) = 1 :=
    Nat.eq_one_of_dvd_one (hone.symm ▸ dvd_mul_left _ _)
  rw [← Ideal.absNorm_pow_inertiaDeg P Q.val, hdeg, pow_one]

-- Distinct values in the base residue field separate kernels using x - a.
private theorem kernel_injective {R S F : Type*} [CommRing R] [CommRing S] [Field F]
    {ι : Type*} (u : R →+* S) (f : ι → S →+* F) (g : R →+* F) (x : S)
    (h : ∀ i r, f i (u r) = g r) (hval : ∀ i, f i x ∈ Set.range g)
    (hinj : Function.Injective (fun i => f i x)) :
    Function.Injective (fun i => RingHom.ker (f i)) := by
  intro i j e
  obtain ⟨a, ha⟩ := hval i
  have hm : x - u a ∈ RingHom.ker (f i) := by rw [RingHom.mem_ker, map_sub, h, ha, sub_self]
  change RingHom.ker (f i) = RingHom.ker (f j) at e
  rw [e, RingHom.mem_ker, map_sub, h, sub_eq_zero, ha] at hm
  exact hinj hm.symm

omit [NumberField K] [NumberField L] in
private theorem rotate_pow {z : K} {u : L} {σ : L ≃ₐ[K] L}
    (h : σ u = algebraMap K L z * u) (i : ℕ) :
    (σ ^ i) u = algebraMap K L z ^ i * u := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, AlgEquiv.mul_apply, h, map_mul, AlgEquiv.commutes, ih,
      ← mul_assoc, ← pow_succ']

private theorem residue_orbit {R F : Type*} [CommRing R] [Field F]
    (g : R →+* F) [NeZero n] {z : R} (hz : IsPrimitiveRoot (g z) n)
    {x : F} {b : R} (hx : x ^ n = (g b) ^ n) (hx0 : x ≠ 0) :
    (∀ i : Fin n, g z ^ i.val * x ∈ Set.range g) ∧
    Function.Injective (fun i : Fin n => g z ^ i.val * x) := by
  have hb : g b ≠ 0 := by
    intro h
    exact (pow_ne_zero n hx0) (hx.trans (by rw [h, zero_pow (NeZero.ne n)]))
  have hr : (x / g b) ^ n = 1 := by rw [div_pow, hx, div_self (pow_ne_zero _ hb)]
  obtain ⟨j, _, he⟩ := hz.eq_pow_of_pow_eq_one hr
  constructor
  · intro i
    refine ⟨z ^ i.val * (z ^ j * b), ?_⟩
    rw [map_mul, map_pow, map_mul, map_pow, he, div_mul_cancel₀ _ hb]
  · intro i j h
    exact Fin.ext (hz.pow_inj i.isLt j.isLt (mul_right_cancel₀ hx0 h))

omit [NumberField K] in
private theorem many_primes [NeZero n] (P : Ideal (𝓞 K)) [P.IsMaximal] (hp : P ≠ ⊥)
    {z : 𝓞 K} (hz : IsPrimitiveRoot (Ideal.Quotient.mk P z) n)
    (hd : (d : 𝓞 K ⧸ P) ≠ 0) (hb : ∃ b : 𝓞 K ⧸ P, b ^ n = (d : 𝓞 K ⧸ P))
    {u : 𝓞 L} (hu : u ^ n = (d : 𝓞 L))
    (σ : Fin n → 𝓞 L ≃ₐ[𝓞 K] 𝓞 L)
    (hσ : ∀ i, σ i u = algebraMap (𝓞 K) (𝓞 L) z ^ i.val * u) :
    Nonempty (Fin n ↪ P.primesOver (𝓞 L)) := by
  obtain ⟨Q⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 L)))
  have : Q.val.IsMaximal := Q.property.1.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hp _)
  let := Ideal.Quotient.field Q.val
  let := Ideal.Quotient.field P
  let π := Ideal.Quotient.mk Q.val
  let a := algebraMap (𝓞 K) (𝓞 L)
  let g := π.comp a
  have hg (r) : g r = 0 ↔ r ∈ P := by
    rw [Ideal.mem_of_liesOver Q.val P]
    exact Ideal.Quotient.eq_zero_iff_mem
  let ι := Ideal.Quotient.lift P g (fun r => (hg r).mpr)
  have hz' : IsPrimitiveRoot (g z) n := hz.map_of_injective ι.injective
  have hd' : (d : 𝓞 L ⧸ Q.val) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero ι).mpr hd
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hu' : π u ^ n = (d : 𝓞 L ⧸ Q.val) := by rw [← map_pow, hu, map_natCast]
  have hc : (g c) ^ n = (d : 𝓞 L ⧸ Q.val) := by
    simpa only [map_pow, map_natCast] using! congrArg ι hb
  have hu0 : π u ≠ 0 := fun h => hd' (hu'.symm.trans (by rw [h, zero_pow (NeZero.ne n)]))
  obtain ⟨hval, hinj⟩ := residue_orbit g hz' (hu'.trans hc.symm) hu0
  let f (i : Fin n) := π.comp (σ i).toRingEquiv.toRingHom
  have hf (i r) : f i (a r) = g r := congrArg π ((σ i).commutes r)
  have he (i) : f i u = g z ^ i.val * π u := by
    change π (σ i u) = _
    rw [hσ, map_mul, map_pow]
    rfl
  have hover (i) : (RingHom.ker (f i)).LiesOver P := by
    constructor
    ext r
    change r ∈ P ↔ f i (a r) = 0
    rw [hf, hg]
  refine ⟨fun i => ⟨RingHom.ker (f i), RingHom.ker_isPrime _, hover i⟩, ?_⟩
  intro i j e
  apply kernel_injective a f g u hf _ _ (congrArg Subtype.val e)
  · simpa only [he] using hval
  · simpa only [he] using hinj

/-- Let `L/K` be a degree-`n` extension of number fields with `n > 0`, containing
an `n`th root `u` of a natural number `d`. Suppose a `K`-automorphism sends
`u` to `z * u` for a base integer `z`. At a nonzero maximal ideal `P` of
the base where `z` has order `n` and `d` is a nonzero `n`th power, there are
exactly `n` primes above `P`, all of absolute norm equal to that of `P`. -/
public theorem splits_of_residue_power [NeZero n] (hf : Module.finrank K L = n)
    {u : L} {z : 𝓞 K} (hu : u ^ n = (d : L)) {σ : L ≃ₐ[K] L}
    (hσ : σ u = algebraMap K L (z : K) * u)
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hp : P ≠ ⊥)
    (hz : IsPrimitiveRoot (Ideal.Quotient.mk P z) n) (hd : (d : 𝓞 K ⧸ P) ≠ 0)
    (hb : ∃ b : 𝓞 K ⧸ P, b ^ n = (d : 𝓞 K ⧸ P)) :
    Fintype.card (P.primesOver (𝓞 L)) = n ∧
      ∀ Q : P.primesOver (𝓞 L), Ideal.absNorm Q.val = Ideal.absNorm P := by
  let x : 𝓞 L := ⟨u, IsIntegral.of_pow (NeZero.pos n) (hu.symm ▸ isIntegral_natCast d)⟩
  have hx : x ^ n = (d : 𝓞 L) := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap,
      map_natCast]
    exact hu
  let τ (i : Fin n) := RingOfIntegers.mapAlgEquiv (σ ^ i.val)
  have hτ (i : Fin n) : τ i x = algebraMap (𝓞 K) (𝓞 L) z ^ i.val * x := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow]
    exact rotate_pow hσ i.val
  exact norm_of_many_primes P hp hf (many_primes P hp hz hd hb hx τ hτ).some

end MathlibExt.NumberTheory.SmoothNumberGaps
