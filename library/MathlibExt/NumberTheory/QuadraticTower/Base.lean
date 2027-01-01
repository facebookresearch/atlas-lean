/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Genus

/-!
# Quadratic base fields with prescribed splitting
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset Polynomial
open scoped Pointwise IntermediateField

variable {K : Type} [Field K] [NumberField K]

private theorem radical_integer {a : ℚˣ} {z : Kˣ} (hz : z ^ 2 = incl ℚ K a) {f : ℕ} (hf : (a :
    ℚ) = f) :
    ∃ y : 𝓞 K, (y : K) = z ∧ y ^ 2 = f := by
  have he : (z : K) ^ 2 = f := by
    rw [← _root_.Units.val_pow_eq_pow_val, hz]
    change algebraMap ℚ K a = _
    rw [hf, map_natCast]
  have hi : IsIntegral ℤ (z : K) := by
    refine ⟨X ^ 2 - C (f : ℤ), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [he]
  let y : 𝓞 K := ⟨z, hi⟩
  refine ⟨y, rfl, RingOfIntegers.ext ?_⟩
  change (z : K) ^ 2 = algebraMap (𝓞 K) K f
  rw [map_natCast, he]

private theorem minpoly_radical {a : ℚˣ} (ha : a ∉ squares ⊤) {z : Kˣ} (hz : z ^ 2 = incl ℚ K a)
    {f : ℕ} (hf : (a : ℚ) = f) {y : 𝓞 K} (hy : (y : K) = z) :
    minpoly ℤ y = X ^ 2 - C (f : ℤ) := by
  have hs : IsIntegral ℤ y := Algebra.IsIntegral.isIntegral _
  have h := minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hs
  have h₂ : minpoly ℚ (algebraMap (𝓞 K) K y) = X ^ 2 - C (a : ℚ) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic (irreducible_of_nsq ha) _
      (monic_X_pow_sub_C _ (by decide))
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, ← RingOfIntegers.coe_eq_algebraMap, hy]
    exact congrArg _root_.Units.val hz
  rw [h₂, hf] at h
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  rw [← h]
  simp

private theorem radical_different {a : ℚˣ} (ha : a ∉ squares ⊤) {z : Kˣ} (hz : z ^ 2 = incl ℚ K a)
    {f : ℕ} (hf : (a : ℚ) = f) (hd : finrank ℚ K = 2) :
    (2 : 𝓞 K) * f ∈ differentIdeal ℤ (𝓞 K) := by
  obtain ⟨y, hy, hy₂⟩ := radical_integer hz hf
  have he : (z : K) ^ 2 = algebraMap ℚ K a := congrArg _root_.Units.val hz
  have hg : Algebra.adjoin ℚ {algebraMap (𝓞 K) K y} = ⊤ := by
    rw [← RingOfIntegers.coe_eq_algebraMap, hy, ← IntermediateField.adjoin_eq_top_iff]
    apply IntermediateField.eq_of_le_of_finrank_le le_top
    rw [IntermediateField.finrank_top', deg_rad ha he, hd]
  have hm := aeval_derivative_mem_differentIdeal ℤ ℚ K y hg
  rw [minpoly_radical ha hz hf hy] at hm
  simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul,
    Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one, aeval_X, map_ofNat] at hm
  rw [← hy₂, sq, ← mul_assoc]
  exact Ideal.mul_mem_right _ _ hm

private theorem radical_discr {a : ℚˣ} (ha : a ∉ squares ⊤) {z : Kˣ} (hz : z ^ 2 = incl ℚ K a)
    {f : ℕ} (hf : (a : ℚ) = f) (hd : finrank ℚ K = 2) :
    |(discr K : ℝ)| ≤ (2 * (f : ℝ)) ^ 2 := by
  have hle : Ideal.span {(2 : 𝓞 K) * f} ≤ differentIdeal ℤ (𝓞 K) := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact radical_different ha hz hf hd
  have hdvd := map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hle)
  rw [absNorm_differentIdeal K (𝓞 K), Ideal.absNorm_span_singleton,
    show (2 : 𝓞 K) * f = algebraMap ℤ (𝓞 K) (2 * (f : ℤ)) by simp,
    Algebra.norm_algebraMap, RingOfIntegers.rank, hd] at hdvd
  have hf0 : f ≠ 0 := fun h => a.ne_zero (by rw [hf, h, Nat.cast_zero])
  have h := Nat.le_of_dvd (by simp [hf0]) hdvd
  have hr := Nat.cast_le (α := ℝ) |>.mpr h
  simpa using hr

variable {S T : Finset ℕ}

def Marked (S T : Finset ℕ) : Prop :=
  ∀ q ∈ T, q.Prime ∧ q % 4 = 1 ∧ q ≡ 1 [MOD ∏ p ∈ S, p]

open Classical in
private def marks (T : Finset ℕ) (ht : ∀ q ∈ T, q.Prime) : Finset (PrimeAt ℚ) :=
  insert (rationalPrime 2 Nat.prime_two)
      (T.attach.image fun i : T => rationalPrime i.val (ht _ i.prop))

private theorem card_marks (T : Finset ℕ) (ht : ∀ q ∈ T, q.Prime) : #(marks T ht) ≤ #T + 1 := by
  classical
  unfold marks
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right (card_image_le.trans_eq card_attach) 1

private theorem in_marks (ht : ∀ q ∈ T, q.Prime) {q : ℕ} (hq : q ∈ T) :
    rationalPrime q (ht _ hq) ∈ marks T ht := by
  classical
  exact mem_insert_of_mem (mem_image.mpr ⟨⟨q, hq⟩, mem_attach _ _, rfl⟩)

private theorem dyadic_in_marks (ht : ∀ q ∈ T, q.Prime) {v : PrimeAt ℚ} (hv : Dyadic v) :
    v ∈ marks T ht := by
  classical
  rw [(rat_dyadic v).mp hv]; exact mem_insert_self _ _

private theorem loc_marks (hs : ∀ p ∈ S, p.Prime ∧ p % 8 = 1) (ht : Marked S T)
    {v : PrimeAt ℚ} (hv : v ∈ marks T (fun q hq => (ht q hq).1)) {p : ℕ} (hp : p ∈ S) :
    rad p ∈ locSq v := by
  classical
  rcases mem_insert.mp hv with rfl | hv
  · exact rad_loc_dyadic (hs p hp).1 (hs p hp).2
  obtain ⟨⟨q, hq⟩, _, rfl⟩ := mem_image.mp hv
  exact rad_loc_odd (hs p hp).1 (ht q hq).1 (ht q hq).2.1 (hs p hp).2
    ((ht q hq).2.2.of_dvd (dvd_prod_of_mem (fun p => p) hp))

theorem base_field (hs : ∀ p ∈ S, p.Prime ∧ p % 8 = 1) (hne : S.Nonempty) (ht : Marked S T) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K) (_ : IsGalois ℚ K)
      (U : Finset (PrimeAt K)) (z : Kˣ),
      finrank ℚ K = 2 ∧ z ^ 2 = incl ℚ K (radProd S) ∧ DyadicSplit K ∧
      |(discr K : ℝ)| ≤ (2 * ((∏ p ∈ S, p : ℕ) : ℝ)) ^ 2 ∧
      #U ≤ 2 * (#T + 1) ∧ (∀ v : PrimeAt K, Dyadic v → v ∈ U) ∧
      (∀ v ∈ U, ∀ p ∈ S, rad p ∈ locSq (below ℚ v)) ∧
      (∀ q, ∀ hq : q ∈ T, let v := rationalPrime q (ht q hq).1
        Split K v ∧ ∀ w : PrimeAt K, below ℚ w = v → w ∈ U) := by
  have hs' : ∀ p ∈ S, p.Prime := fun p hp => (hs p hp).1
  have hn := radProd_nsq hs' hne
  obtain ⟨K, _, _, alg, hgal, σ, hσ, z, hz⟩ := adjoin_sq hn
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  have hpos : radProd S ∈ PosAll ℚ := (PosAll ℚ).prod_mem fun p hp => rad_pos (hs' p hp)
  have hreal := hσ.totallyReal hn hpos hz
  let V := marks T (fun q hq => (ht q hq).1)
  have hsp (v : PrimeAt ℚ) (hv : v ∈ V) : Split K v :=
    (hσ.split_of_loc hz hn ((locSq v).prod_mem fun p hp => loc_marks hs ht hv hp)).trans
      hσ.degree.symm
  have hd := dyadic_up rat_dyadicSplit (fun v hv => hsp v (dyadic_in_marks _ hv))
  refine ⟨K, inferInstance, inferInstance, hreal, inferInstance, above K V, z, hσ.degree, hz, hd,
    radical_discr hn hz (radProd_val hs') hσ.degree, ?_, ?_, ?_, ?_⟩
  · rw [card_above, sum_congr rfl hsp, sum_const, smul_eq_mul, hσ.degree, mul_comm]
    exact Nat.mul_le_mul_left _ (card_marks _ _)
  · exact fun w hw => mem_above.mpr (dyadic_in_marks _ (dyadic_over ℚ w hw))
  · exact fun w hw p hp => loc_marks hs ht (mem_above.mp hw) hp
  · intro q hq
    have hm : rationalPrime q (ht q hq).1 ∈ V := in_marks _ hq
    exact ⟨hsp _ hm, fun w hw => mem_above.mpr (hw.symm ▸ hm)⟩

end NumberField.QuadraticTower.Internal
