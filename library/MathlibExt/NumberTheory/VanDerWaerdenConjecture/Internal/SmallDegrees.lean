/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.TraceBound

/-!
# Van der Waerden's conjecture: small degrees and degree six

The remaining polynomials in degrees three through six come from fields of small discriminant;
their trace-zero Hunter generators, and the proof in degree six.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Function Polynomial Filter
open MathlibExt.NumberTheory.VanDerWaerdenConjectureWanted.vanDerWaerdenConjecture (E)

noncomputable section

attribute [local instance] algClosureK algClosedK normalK galoisK splitK

open scoped Pointwise ComplexConjugate
open MulAction

variable {a b n H : ℕ} {g : Fin a → K[X]} {p : ℤ[X]}
variable {t : ℕ}
variable {p' : ℤ[X]} {g' : Fin a → K[X]}

open NumberField
open scoped NumberField

attribute [local instance] nf galL

attribute [local instance] field_nf

section TraceBound

open Module

variable {F : Type} [Field F] [NumberField F]

open scoped nonZeroDivisors

open Real
section SmallDegrees
open Module
open scoped NNReal IntermediateField

/-- Residual polynomials with a degree-`n` root field meeting the discriminant lower bound; the
sieve bounds their count for `n ≥ 3`. -/
def heavy (n H : ℕ) := {p ∈ residual n H 0 0 0 0 (highPower n) |
  ∃ E : NF, finrank ℚ E.val = n ∧ p ∈ fromField E.val n H ∧
    (lightScale n H) ^ (n - 1) ≤ NNReal.sqrt ‖NumberField.discr E.val‖₊ * 2 ^ n}

private lemma weight_of_heavy (hn : 3 ≤ n) (hH : 1 ≤ H) (hp : p ∈ heavy n H) :
    (H : ℝ) ^ 2 * (pad H (highPower n)) ^ (n + 3) ≤ tax n *
      ∑ r ∈ sieveRange H (highPower n), (indexWeight r.primeFactors p : ℝ) := by
  obtain ⟨hres, E, hd, he, hh⟩ := hp
  have hh' : ((lightScale n H : ℝ) ^ (n - 1)) ^ 2 ≤
      ((NumberField.discr E.val).natAbs : ℝ) * (2 : ℝ) ^ (2 * n) := by
    have hsq := pow_le_pow_left₀ (show (0 : ℝ≥0) ≤ _ by exact bot_le) hh 2
    rw [mul_pow, NNReal.sq_sqrt, ← pow_mul (2 : ℝ≥0) n 2, Nat.mul_comm n 2] at hsq
    rw [← NNReal.coe_le_coe] at hsq
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    simpa [NNReal.coe_pow, coe_nnNorm, Int.norm_eq_abs, ← Int.cast_abs] using hsq
  have hs := goodDisc_prime n E.val
  have hmod := goodDisc_bound hn hH hres he
  have hb := Finset.single_le_sum (f := fun r : ℕ ↦ (indexWeight r.primeFactors p : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) (sieve_mem hs hmod)
  rw [modulus_factors hs] at hb
  refine (root_threshold (by omega : 3 ≤ n) hH).trans (hh'.trans ?_)
  unfold tax
  rw [mul_comm _ ((2 : ℝ) ^ _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_trans (by exact_mod_cast goodDisc_weight hn hd he)
    (mul_le_mul_of_nonneg_left hb (pow_nonneg (Nat.cast_nonneg _) n))

private lemma heavy_isBigO (hn : 3 ≤ n) :
    (fun H ↦ ((heavy n H).ncard : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨highConstant n, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with H hH
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  let m := highPower n
  have hsub : heavy n H ⊆ box n H := fun _ hp ↦ (residual_sub hp.1).1.1
  have hf := (box_finite n H).subset hsub
  let S := hf.toFinset
  let w := fun q : ℤ[X] ↦ ∑ r ∈ sieveRange H m, (indexWeight r.primeFactors q : ℝ)
  have hw (q : ℤ[X]) : 0 ≤ w q := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have ht : 0 ≤ tax n := by unfold tax; positivity
  have hu := pad_one hH m
  have hsmall : S ⊆ (box_finite n H).toFinset := fun _ h ↦ (Set.Finite.mem_toFinset _).mpr
    (hsub ((Set.Finite.mem_toFinset _).mp h))
  rw [show (heavy n H).ncard = S.card from Set.ncard_eq_toFinset_card _ hf]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (H : ℝ) ^ 2 * (pad H m) ^ (n + 3))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  calc
    _ ≤ ∑ q ∈ S, tax n * w q := Finset.sum_le_sum fun q h ↦
      weight_of_heavy hn hH ((Set.Finite.mem_toFinset _).mp h)
    _ ≤ tax n * ∑ q ∈ (box_finite n H).toFinset, w q := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsmall
        (fun q _ _ ↦ hw q)) ht
    _ ≤ _ := by
      have hm : 1 ≤ highPower n := by
        unfold highPower
        have hp : 0 < n := by omega
        exact Nat.one_le_of_lt (by positivity)
      exact mul_le_mul_of_nonneg_left (sieve_upper hn hm hH) ht
    _ = _ := by
      have hx : (H : ℝ) ^ n = (H : ℝ) ^ (n - 1) * H := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      unfold highConstant m
      rw [mul_pow (4 * (H : ℝ)), mul_pow (4 : ℝ), hx, pow_add (pad H _) n 3]
      ring

variable {F : Type} [Field F] [NumberField F]

private lemma centered (hn : 3 ≤ n) (hd : finrank ℚ F = n) {x : F} {B : ℝ}
    (hi : IsIntegral ℤ x) (hg : ℚ⟮x⟯ = ⊤) (hb : ∀ σ : F →+* ℂ, ‖σ x‖ ≤ B) :
    ∃ y : F, IsIntegral ℤ y ∧ ℚ⟮y⟯ = ⊤ ∧ (minpoly ℤ y).coeff (n - 1) = 0 ∧
      ∀ σ : F →+* ℂ, ‖σ y‖ ≤ 2 * n * B := by
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hi)
  let y := (n : F) * x - (a : F)
  have hy : IsIntegral ℤ y := ((isIntegral_natCast _).mul hi).sub (isIntegral_intCast _)
  have hg' : ℚ⟮y⟯ = ⊤ := by
    apply top_unique
    rw [← hg, IntermediateField.adjoin_simple_le_iff]
    have hm := IntermediateField.mem_adjoin_simple_self ℚ y
    have hnz : (n : F) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hx : (y + (a : F)) / (n : F) = x := by
      unfold y; rw [sub_add_cancel, mul_div_cancel_left₀ _ hnz]
    rw [← hx]
    exact div_mem (add_mem hm (intCast_mem _ _)) (natCast_mem _ _)
  have htr : Algebra.trace ℚ F y = 0 := by
    change (a : ℚ) = Algebra.trace ℚ F x at ha
    unfold y
    rw [map_sub, ← nsmul_eq_mul, map_nsmul, ← map_intCast (algebraMap ℚ F) a,
      Algebra.trace_algebraMap, hd, ← ha, sub_self]
  refine ⟨y, hy, hg', ?_, ?_⟩
  · let pb := PowerBasis.ofAdjoinEqTop (Algebra.IsSeparable.isIntegral ℚ y)
      (IntermediateField.adjoin_eq_top_iff.mp hg')
    have h : Algebra.trace ℚ F y = -(minpoly ℚ y).nextCoeff := pb.trace_gen_eq_nextCoeff_minpoly
    have hdeg := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ y).mp hg'
    rw [hd] at hdeg
    rw [htr, nextCoeff_of_natDegree_pos (by omega), hdeg,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hy, coeff_map, eq_intCast] at h
    exact_mod_cast (neg_eq_zero.mp h.symm)
  · intro σ
    have hsum : ‖(a : ℂ)‖ ≤ n * B := by
      have h := trace_eq_sum_embeddings ℂ (K := ℚ) (x := x)
      rw [← ha, ← IsScalarTower.algebraMap_apply, eq_intCast] at h
      rw [h]
      refine (norm_sum_le _ _).trans ?_
      exact (Finset.sum_le_sum (fun σ _ ↦ hb σ.toRingHom)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, AlgHom.card, hd])
    unfold y
    rw [map_sub, map_mul, map_natCast, map_intCast]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast]
    linarith [mul_le_mul_of_nonneg_left (hb σ) (Nat.cast_nonneg (α := ℝ) n)]

/-- The polynomials of `residual n H 0 0 0 0 (highPower n)` outside `heavy n H`. -/
def smallRemainder (n H : ℕ) := residual n H 0 0 0 0 (highPower n) \ heavy n H

/-- For `n ≥ 3`, `smallRemainder n H` is contained in `light n H (lightScale n H)`. -/
lemma smallRemainder_sub (hn : 3 ≤ n) : smallRemainder n H ⊆ light n H (lightScale n H) := by
  rintro p ⟨h, h'⟩
  have hp := residual_sub h
  obtain ⟨E, hd, he⟩ := rootField_exists hn hp.1
  refine Set.mem_iUnion₂.mpr ⟨E, ⟨hd, primitiveField_of_fromField hp.2.1 he hd, ?_⟩, he⟩
  exact lt_of_not_ge (fun hge ↦ h' ⟨h, E, hd, he, hge⟩)

/-- For `n ≥ 3`, if `smallRemainder n H` has `O(H ^ (n - 1))` elements, then `E n H` is `O(H ^ (n -
1))`. -/
theorem of_smallRemainder (n : ℕ) (hn : 3 ≤ n)
    (hrem : (fun H ↦ ((smallRemainder n H).ncard : ℝ)) =O[atTop]
      (fun H ↦ (H ^ (n - 1) : ℝ))) :
    (fun H ↦ (E n H : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  have hm : 1 ≤ highPower n := by
    unfold highPower
    have hp : 0 < n := by omega
    exact Nat.one_le_of_lt (by positivity)
  apply of_residual n hn 0 0 0 0 (highPower n) hm
  obtain ⟨A, hA⟩ := Asymptotics.isBigO_iff.mp (heavy_isBigO hn)
  obtain ⟨B, hB⟩ := Asymptotics.isBigO_iff.mp hrem
  refine Asymptotics.isBigO_iff.mpr ⟨A + B, ?_⟩
  filter_upwards [hA, hB] with H ha hb
  have hf : (heavy n H ∪ smallRemainder n H).Finite := by
    refine (box_finite n H).subset ?_
    rintro p (hp | hp) <;> exact (residual_sub hp.1).1.1
  have hs : residual n H 0 0 0 0 (highPower n) ⊆ heavy n H ∪ smallRemainder n H :=
    fun _ h ↦ or_iff_not_imp_left.mpr fun h' ↦ ⟨h, h'⟩
  have hu := (Set.ncard_le_ncard hs hf).trans (Set.ncard_union_le _ _)
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)] at ha hb ⊢
  rw [add_mul]
  refine (Nat.cast_le.mpr hu).trans ?_
  rw [Nat.cast_add]
  exact add_le_add ha hb

/-- If `n ≥ 3`, `B ≥ 1` and `E ∈ smallFields n B`, then `E` is generated by a complex root of a
monic polynomial `q ∈ profiles n (4 n B)` of degree `n` with no term of degree `n - 1`, and `q` is
the minimal polynomial of an algebraic integer of `E`. -/
lemma centred_profile (hn : 3 ≤ n) {B : ℝ≥0} (hb : 1 ≤ B) {E : NF}
    (hE : E ∈ smallFields n B) :
    ∃ q ∈ profiles n (4 * n * B), q.Monic ∧ q.natDegree = n ∧ q.coeff (n - 1) = 0 ∧
      ∃ z ∈ q.rootSet ℂ, E.val = ℚ⟮z⟯ ∧ ∃ x : 𝓞 E.val, q = minpoly ℤ x := by
  classical
  obtain ⟨hd, hp, hv⟩ := hE
  obtain ⟨x, hx, hgen, hx'⟩ := hunter hp hb (by rwa [hd])
  obtain ⟨y, hy, hygen, hzero, hy'⟩ := centered hn hd hx hgen hx'
  have hdeg : (minpoly ℤ y).natDegree = n := by
    have hd' := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ y).mp hygen
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hy,
      (minpoly.monic hy).natDegree_map] at hd'
    exact hd'.trans hd
  refine ⟨minpoly ℤ y, ⟨hdeg.le, ?_⟩, minpoly.monic hy, hdeg, hzero, (y : ℂ), ?_, ?_, ?_⟩
  · intro i
    have hc : ∀ z ∈ ((minpoly ℚ y).map (algebraMap ℚ ℂ)).roots, ‖z‖ ≤ 4 * n * (B : ℝ) := by
      intro z hz
      rw [← Multiset.mem_toFinset] at hz
      obtain ⟨φ, rfl⟩ := (Embeddings.range_eval_eq_rootSet_minpoly E.val ℂ y).symm.subset hz
      exact (hy' φ).trans_eq (by ring)
    have hh := coeff_le_of_roots_le i.val (minpoly.monic (Algebra.IsSeparable.isIntegral ℚ y))
      (IsAlgClosed.splits _) hc
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hy, (minpoly.monic hy).natDegree_map, hdeg,
      Polynomial.map_map, coeff_map, eq_intCast, Complex.norm_intCast] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_two_pow n i.val)
      (by positivity))
  · exact mem_rootSet.mpr ⟨minpoly.ne_zero hy,
      (aeval_algebraMap_eq_zero_iff ℂ y _).mpr (minpoly.aeval ℤ y)⟩
  · have he := congrArg (IntermediateField.lift (F := E.val)) hygen
    rw [IntermediateField.lift_adjoin, Set.image_singleton, IntermediateField.lift_top] at he
    exact he.symm
  · let u : 𝓞 E.val := ⟨y, hy⟩
    exact ⟨u, minpoly.algebraMap_eq (show Injective (algebraMap (𝓞 E.val) E.val) from
      fun _ _ h ↦ RingOfIntegers.ext h) u⟩

section Thin

private def many (q : ℤ[X]) (n M : ℕ) := ∃ s : Finset ℕ, M < modulus s ∧
  ∀ ℓ ∈ s, ℓ.Prime ∧ n < ℓ ∧ 2 ≤ idx q ℓ

private lemma idx_det {q : ℤ[X]} (hn : 3 ≤ n) (hq : q ∈ box n H) {ℓ : ℕ} [Fact ℓ.Prime]
    (hi : 2 ≤ idx q ℓ) : (ℓ : ℤ) ∣ W n q ∧ (q.coeff 0 : ZMod ℓ) ∈ critical (shift0 q) ℓ := by
  rw [idx_eq] at hi
  constructor
  · rw [← CharP.intCast_eq_zero_iff (ZMod ℓ), ← eq_intCast (algebraMap ℤ (ZMod ℓ)), W_map]
    exact det_obstruction hn ((hq.1.natDegree_map _).trans
      (natDegree_eq_of_degree_eq_some hq.2.1)).le (EuclideanDomain.gcd_dvd_left _ _)
      (EuclideanDomain.gcd_dvd_right _ _) hi
  · have h : reduce (shift0 q) ℓ + C (q.coeff 0 : ZMod ℓ) = reduce q ℓ := by simp [reduce, shift0]
    have h' : derivative (reduce (shift0 q) ℓ) = derivative (reduce q ℓ) := by
      simpa using congrArg derivative h
    exact ⟨_, h.symm ▸ (EuclideanDomain.gcd_dvd_left (reduce q ℓ) (derivative (reduce q ℓ))),
      by rw [h']; apply EuclideanDomain.gcd_dvd_right, hi⟩

private def thinSlice (q : ℤ[X]) (n H M : ℕ) :=
  {p ∈ box n H | shift0 p = q ∧ W n p ≠ 0 ∧ many p n M}

private lemma thinSlice_card (hn : 3 ≤ n) (q : ℤ[X]) (M : ℕ) (hM : 0 < M) :
    (thinSlice q n H M).ncard ≤ (2 * H / M + 1) * (n + 1) ^ (bigDiv n 1 1 q).card := by
  classical
  rcases (thinSlice q n H M).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · rw [he, Set.ncard_empty]; exact Nat.zero_le _
  have hq : q ∈ box n H := hp.2.1 ▸ shift0_box hn hp.1
  let S := bigDiv n 1 1 q
  have prime (ℓ : S) : ℓ.val.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ℓ.property).1
  let (ℓ : S) : Fact ℓ.val.Prime := ⟨prime ℓ⟩
  let V (ℓ : S) := Option ↥(critical q ℓ.val)
  have hf (ℓ : S) : Finite (V ℓ) := by unfold V; infer_instance
  have hc (ℓ : S) : Nat.card (V ℓ) ≤ n + 1 := by
    let := Fintype.ofFinite ↥(critical q ℓ.val)
    unfold V
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
    exact Nat.succ_le_succ (critical_values hn (Finset.mem_filter.mp ℓ.property).2.1 hq)
  let A := thinSlice q n H M
  let code₁ : A → Fin (2 * H / M + 1) := fun p ↦
    ⟨((p.val.coeff 0 + H) / (M : ℤ)).toNat, by
      have hu := (abs_le.mp (p.property.1.2.2 0 (by omega))).2
      apply Nat.lt_succ_of_le
      rw [Int.toNat_le, Int.natCast_ediv, Nat.cast_mul, Nat.cast_ofNat]
      exact Int.ediv_le_ediv (by omega) (by omega)⟩
  let code₂ : A → (∀ ℓ : S, V ℓ) := fun p ℓ ↦
    if h : (p.val.coeff 0 : ZMod ℓ.val) ∈ critical q ℓ.val then some ⟨_, h⟩ else none
  let code (p : A) := (code₁ p, code₂ p)
  have inj : Injective code := by
    intro x y he
    obtain ⟨s, hs, hs'⟩ := x.property.2.2.2
    have hemod : ∀ ℓ ∈ s, (x.val.coeff 0 : ZMod ℓ) = (y.val.coeff 0 : ZMod ℓ) := by
      intro ℓ hℓ
      obtain ⟨hpr, hnℓ, hidx⟩ := hs' ℓ hℓ
      have : Fact ℓ.Prime := ⟨hpr⟩
      obtain ⟨hd, hmem⟩ := idx_det hn x.property.1 hidx
      have hm : ℓ ∈ S := by
        unfold S
        rw [← x.property.2.1, bigDiv_shift]
        refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, ?_,
          Int.natAbs_ne_zero.mpr x.property.2.2.1⟩, hnℓ, by rw [pow_one]; exact hpr.pos⟩
        simpa using Int.natAbs_dvd_natAbs.mpr hd
      let r : S := ⟨ℓ, hm⟩
      rw [x.property.2.1] at hmem
      have he' := congrArg (fun z ↦ z.2 r) he
      change code₂ x r = code₂ y r at he'
      by_cases hy : (y.val.coeff 0 : ZMod ℓ) ∈ critical q ℓ
      · simp only [code₂, r, hmem, hy, dite_eq_left] at he'
        exact congrArg Subtype.val (Option.some.inj he')
      · simp [code₂, r, hmem, hy] at he'
    have hxy : x.val.coeff 0 = y.val.coeff 0 := by
      let a := x.val.coeff 0
      let b := y.val.coeff 0
      have hx : 0 ≤ a + H := by
        have := (abs_le.mp (x.property.1.2.2 0 (by omega))).1; unfold a; omega
      have hy : 0 ≤ b + H := by
        have := (abs_le.mp (y.property.1.2.2 0 (by omega))).1; unfold b; omega
      have hc' : ((a + H) / (M : ℤ)).toNat = ((b + H) / (M : ℤ)).toNat :=
        congrArg (fun z ↦ z.1.val) he
      have hdiv : (a + H) / (M : ℤ) = (b + H) / (M : ℤ) := by
        have := Int.ediv_nonneg hx (Nat.cast_nonneg (α := ℤ) M)
        have := Int.ediv_nonneg hy (Nat.cast_nonneg (α := ℤ) M)
        omega
      let c : ℤ := (M : ℤ) * ((b + H) / (M : ℤ)) - H
      have ha : 0 ≤ a - c ∧ a - c < (modulus s : ℤ) := by
        have h := Int.emod_add_mul_ediv (a + H) M
        rw [hdiv] at h
        have := Int.emod_nonneg (a + H) (by omega : (M : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos (a + H) (by omega : 0 < (M : ℤ))
        unfold c; omega
      have hb : 0 ≤ b - c ∧ b - c < (modulus s : ℤ) := by
        have h := Int.emod_add_mul_ediv (b + H) M
        have := Int.emod_nonneg (b + H) (by omega : (M : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos (b + H) (by omega : 0 < (M : ℤ))
        unfold c; omega
      have h := div_code_inj (H := 0) (s := s) (x := a - c) (y := b - c)
        (fun ℓ h ↦ (hs' ℓ h).1) (by intro ℓ h; simp only [Int.cast_sub, a, b, hemod ℓ h])
        (by rw [Nat.cast_zero, add_zero, add_zero, Int.ediv_eq_zero_of_lt ha.1 ha.2,
          Int.ediv_eq_zero_of_lt hb.1 hb.2])
      exact sub_left_inj.mp h
    apply Subtype.ext
    have ht := x.property.2.1.trans y.property.2.1.symm
    rw [shift0, shift0, hxy] at ht
    exact sub_left_inj.mp ht
  have h := Nat.card_le_card_of_injective code inj
  rw [Nat.card_prod, Nat.card_fin, Nat.card_pi, Nat.card_coe_set_eq] at h
  refine h.trans (Nat.mul_le_mul_left _ ((Finset.prod_le_prod (fun ℓ _ ↦ hc ℓ)).trans_eq ?_))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

private def axis (n t : ℕ) (e : Fin n → ℕ) (i : Fin n) : Finset ℤ :=
  if e i = 0 then {0} else Finset.Icc (-(t ^ (e i) : ℕ) : ℤ) (t ^ (e i) : ℕ)

private def skinny (n t : ℕ) (e : Fin n → ℕ) (i : Fin n) :=
  Fintype.piFinset fun j ↦ if j = i then {0} else axis n t e j

private lemma axis_card {t : ℕ} (ht : 3 ≤ t) (e : Fin n → ℕ) (j : Fin n) :
    (axis n t e j).card ≤ t ^ (e j + 1) := by
  unfold axis
  split
  · rw [Finset.card_singleton]; exact Nat.one_le_pow _ _ (by omega)
  · rw [Int.card_Icc, pow_succ]
    have hp := Nat.one_le_pow (e j) t (by omega)
    have h := Nat.mul_le_mul_left (t ^ e j) ht
    omega

private lemma skinny_card {t : ℕ} (ht : 3 ≤ t) (e : Fin n → ℕ) (i : Fin n) :
    (skinny n t e i).card * t ^ (e i) ≤ t ^ ((∑ j, e j) + n) := by
  rw [skinny, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [ite_eq_left, Finset.card_singleton, one_mul]
  rw [mul_comm]
  have he : t ^ ((∑ j, e j) + n) = ∏ j : Fin n, t ^ (e j + 1) := by
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]; simp
  rw [he, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) ?_
  refine Finset.prod_le_prod fun j hj ↦ ?_
  rw [ite_eq_right (Finset.mem_erase.mp hj).1]
  exact axis_card ht _ _

private def thinBox (n t : ℕ) (e : Fin n → ℕ) :=
  {q : ℤ[X] | q.Monic ∧ q.natDegree = n ∧ ∀ i : Fin n, q.coeff i ∈ axis n t e i}

private def thinNull (n t : ℕ) (e : Fin n → ℕ) := {q ∈ thinBox n t e | W n q = 0}

private lemma skinny_mem {e : Fin n → ℕ} {t : ℕ} {x : Fin n → ℤ}
    (hx : ∀ i, x i ∈ axis n t e i) (i : Fin n) : update x i 0 ∈ skinny n t e i := by
  apply Fintype.mem_piFinset.mpr
  intro j
  by_cases he : j = i <;> simp [he, hx]

private lemma thinNull_bound (hn : 3 ≤ n) {t : ℕ} (ht : 3 ≤ t) {e : Fin n → ℕ}
    {d : ℕ} (he : ∀ i, e i = 0 ∨ d ≤ e i) (h₁ : 0 < e ⟨1, by omega⟩) :
    (thinNull n t e).Finite ∧ (thinNull n t e).ncard * t ^ d ≤
      n * (t ^ ((∑ j, e j) + n) * (dim n * n)) := by
  classical
  let o : Fin n := ⟨1, by omega⟩
  let y := update (fun _ : Fin n ↦ (0 : ℤ)) o 1
  have hy : W n (model y) ≠ 0 := by
    unfold y
    rw [model_update, update_eq_self_iff.mpr rfl]
    simpa [o, model] using W_sample hn
  let U := fun i : Fin n ↦ ⋃ v ∈ skinny n t e i, pivotSet y i v
  let I := Finset.univ.filter (fun i ↦ d ≤ e i)
  have hf (i : Fin n) : (U i).Finite :=
    (skinny n t e i).finite_toSet.biUnion fun v _ ↦ (pivot_bound hn y i v).1
  have hsub : thinNull n t e ⊆ model '' (⋃ i ∈ I, U i) := by
    rintro q ⟨⟨hq, hdeg, hc⟩, hw⟩
    let x (i : Fin n) := q.coeff i.val
    have hmod : model x = q := model_eq hq hdeg
    obtain ⟨i, hi, hj⟩ := exists_pivot (show W n (model x) = 0 by rwa [hmod]) hy
    have hd : d ≤ e i := by
      rcases he i with h₀|h
      · have hne : i ≠ o := fun h ↦ h₁.ne' ((congrArg e h).symm.trans h₀)
        have hxi : x i = y i := by simpa [axis, h₀, x, y, hne] using hc i
        have hvec : mixedVector x y (i.val + 1) = mixedVector x y i.val := by
          funext j
          by_cases he : j = i
          · subst j; simp [mixedVector, hxi]
          · have hiff : j.val < i.val + 1 ↔ j.val < i.val := by omega
            simp [mixedVector, hiff]
        exact False.elim (hj (by rwa [hvec]))
      · exact h
    refine ⟨x, Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩,
      Set.mem_iUnion₂.mpr ⟨update x i 0, skinny_mem hc i, x i, ?_, by simp⟩⟩, hmod⟩
    simpa only [Set.mem_ofPred_eq, update_idem, update_eq_self] using And.intro hi hj
  have hfin := I.finite_toSet.biUnion (fun i _ ↦ hf i)
  refine ⟨(hfin.image _).subset hsub, ?_⟩
  have hle := (Set.ncard_le_ncard hsub (hfin.image _)).trans
    ((Set.ncard_image_le hfin).trans (I.set_ncard_biUnion_le U))
  refine (Nat.mul_le_mul_right _ hle).trans ?_
  rw [Finset.sum_mul]
  have hc : I.card ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
  refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
  rw [show I.card * (t ^ ((∑ j, e j) + n) * (dim n * n)) =
      ∑ _ ∈ I, t ^ ((∑ j, e j) + n) * (dim n * n) by simp]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hu : (U i).ncard ≤ (skinny n t e i).card * (dim n * n) := by
    refine ((skinny n t e i).set_ncard_biUnion_le (pivotSet y i)).trans ?_
    exact (Finset.sum_le_sum fun v _ ↦ (pivot_bound hn y i v).2).trans_eq (by simp)
  refine (Nat.mul_le_mul hu
    (Nat.pow_le_pow_right (by omega : 0 < t) (Finset.mem_filter.mp hi).2)).trans ?_
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (skinny_card ht e i)

private def thinMany (n t : ℕ) (e : Fin n → ℕ) (M : ℕ) :=
  {q ∈ thinBox n t e | W n q ≠ 0 ∧ many q n M}

private lemma thin_in_box {t : ℕ} (ht : 3 ≤ t) {e : Fin n → ℕ} {a : ℕ} (ha : ∀ i, e i ≤ a)
    (hp : p ∈ thinBox n t e) : p ∈ box n (t ^ a) := by
  obtain ⟨hm, hd, h⟩ := hp
  refine ⟨hm, by rw [degree_eq_natDegree hm.ne_zero, hd], fun i hi ↦ ?_⟩
  let j : Fin n := ⟨i, hi⟩
  have he := h j
  unfold axis at he
  split at he
  · rw [Finset.mem_singleton] at he
    change |p.coeff j.val| ≤ _
    rw [he, abs_zero]; positivity
  · refine (abs_le.mpr (Finset.mem_Icc.mp he)).trans ?_
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < t) (ha j)

private lemma bigDiv_few (hn : 3 ≤ n) {a t : ℕ} (hH : dim n ≤ t ^ a)
    (hf : (dim n).factorial ≤ t ^ a) (ha : 1 ≤ a) (hp : p ∈ box n (t ^ a))
    (hw : W n p ≠ 0) (hpen : penalty n (a * expo n) ≤ t) :
    (n + 1) ^ (bigDiv n 1 1 p).card ≤ t ^ 2 := by
  let S := bigDiv n 1 1 p
  have hsub : S ⊆ (W n p).natAbs.primeFactors := Finset.filter_subset _ _
  have hpr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ h ↦ Nat.prime_of_mem_primeFactors (hsub h)
  have hd : modulus S ∣ (W n p).natAbs :=
    (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have hle := (Nat.le_of_dvd (Int.natAbs_pos.mpr hw) hd).trans (W_height hn hH hf hp)
  have hv : n + 1 ≤ overhead n := by
    unfold overhead price
    exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_add_right _ _)
  have hne : a * expo n ≠ 0 := by unfold expo; positivity
  apply (Nat.pow_le_pow_iff_left hne).mp
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left hv S.card) _).trans
    ((overhead_pow n _ S hpr).trans ?_)
  rw [← pow_mul t a (expo n)] at hle
  rw [← pow_mul t 2 _, Nat.mul_comm 2, pow_mul t _ 2, sq]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hpen _) hle

private lemma thinMany_bound (hn : 3 ≤ n) {t a d : ℕ} (ht : 3 ≤ t) {e : Fin n → ℕ}
    (ha : ∀ i, e i ≤ a) (he : e ⟨0, by omega⟩ = a) (ha' : 1 ≤ a) (hd : d ≤ a)
    (hH : dim n ≤ t ^ a) (hf : (dim n).factorial ≤ t ^ a) (hpen : penalty n (a * expo n) ≤ t) :
    (thinMany n t e (t ^ d)).Finite ∧ (thinMany n t e (t ^ d)).ncard * t ^ d ≤
      t ^ ((∑ j, e j) + n) * (3 * t ^ 2) := by
  classical
  let o : Fin n := ⟨0, by omega⟩
  let S := skinny n t e o
  let A := fun v : Fin n → ℤ ↦ thinSlice (model v) n (t ^ a) (t ^ d)
  have hsub : thinMany n t e (t ^ d) ⊆ ⋃ v ∈ S, A v := by
    rintro p ⟨hp, hw, hm⟩
    let x := fun i : Fin n ↦ p.coeff i.val
    have hmod : model x = p := model_eq hp.1 hp.2.1
    refine Set.mem_iUnion₂.mpr ⟨update x o 0, skinny_mem hp.2.2 o, thin_in_box ht ha hp,
      ?_, hw, hm⟩
    have hx := model_update x o (x o)
    rw [update_eq_self, hmod, show o.val = 0 by rfl, pow_zero, mul_one] at hx
    rw [shift0]
    exact sub_eq_of_eq_add hx
  have hfin : (⋃ v ∈ S, A v).Finite := by
    refine (box_finite n (t ^ a)).subset fun p h ↦ ?_
    obtain ⟨_, _, h'⟩ := Set.mem_iUnion₂.mp h
    exact h'.1
  refine ⟨hfin.subset hsub, ?_⟩
  have hle := (Set.ncard_le_ncard hsub hfin).trans (S.set_ncard_biUnion_le A)
  refine (Nat.mul_le_mul_right _ hle).trans ?_
  have hs : S.card * t ^ a ≤ t ^ ((∑ j, e j) + n) := by rw [← he]; exact skinny_card ht e o
  refine le_trans ?_ (Nat.mul_le_mul_right _ hs)
  rw [mul_assoc, Finset.sum_mul, show S.card * (t ^ a * (3 * t ^ 2)) = ∑ _ ∈ S,
    t ^ a * (3 * t ^ 2) by simp]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rcases (A v).eq_empty_or_nonempty with h|⟨p, hp⟩
  · rw [h, Set.ncard_empty, zero_mul]; exact Nat.zero_le _
  have hb : (n + 1) ^ (bigDiv n 1 1 (model v)).card ≤ t ^ 2 := by
    rw [← hp.2.1, bigDiv_shift]
    exact bigDiv_few hn hH hf ha' hp.1 hp.2.2.1 hpen
  have hcnt := thinSlice_card (H := t ^ a) hn (model v) (t ^ d) (by positivity)
  have hq : (2 * t ^ a / t ^ d + 1) * t ^ d ≤ t ^ a * 3 := by
    rw [add_mul, one_mul]
    have hl := Nat.div_mul_le_self (2 * t ^ a) (t ^ d)
    have hh := Nat.pow_le_pow_right (by omega : 0 < t) hd
    omega
  refine (Nat.mul_le_mul_right _ (hcnt.trans (Nat.mul_le_mul_left _ hb))).trans ?_
  rw [mul_right_comm, ← mul_assoc (t ^ a)]
  exact Nat.mul_le_mul_right _ hq

private lemma force_many (hn : 3 ≤ n) {q : ℤ[X]} (hq : q.Monic) (hdq : q.natDegree = n)
    (hd : finrank ℚ F = n) (x : 𝓞 F) (hmin : q = minpoly ℤ x)
    (M : ℕ) (h : (n.factorial * badPart n) ^ n * (modulus (goodDisc n F) * M ^ n) <
      (NumberField.discr F).natAbs) : many q n M := by
  classical
  let H := (Finset.range n).sup (fun i ↦ (q.coeff i).natAbs)
  have hb : q ∈ box n H := by
    refine ⟨hq, by rw [degree_eq_natDegree hq.ne_zero, hdq], fun i hi ↦ ?_⟩
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr
      (Finset.le_sup (f := fun j ↦ (q.coeff j).natAbs) (Finset.mem_range.mpr hi))
  let s := goodDisc n F
  let S := s.filter (fun ℓ ↦ 2 ≤ idx q ℓ)
  have hs : S ⊆ s := Finset.filter_subset _ _
  have hpr := goodDisc_prime n F
  have hsub : discPrimes F \ s ⊆ (badPart n).primeFactors := by
    intro ℓ hℓ
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hℓ
    have hdvd : ℓ ∣ badPart n := by
      by_contra hne; exact h₂ (Finset.mem_filter.mpr ⟨h₁, hne⟩)
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h₁, hdvd,
      (Nat.mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.mpr
        (W_sample (by omega : 3 ≤ n)))).ne'⟩
  have hbp := badPart_pos (by omega : 3 ≤ n)
  have hmod : modulus (discPrimes F \ s) ≤ badPart n := Nat.le_of_dvd hbp
    ((Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd _))
  have hw : indexWeight (discPrimes F \ s) q ≤ badPart n ^ n := by
    refine le_trans ?_ (Nat.pow_le_pow_left hmod n)
    rw [modulus, DisjointUnitSums.label, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun ℓ hℓ ↦ ?_
    have h := Nat.prime_of_mem_primeFactors (hsub hℓ)
    exact Nat.pow_le_pow_right h.pos (idx_le hb h)
  refine ⟨S, ?_, fun ℓ hℓ ↦ ⟨hpr _ (hs hℓ), (goodDisc_eligible n F ℓ (hs hℓ)).2,
    (Finset.mem_filter.mp hℓ).2⟩⟩
  by_contra! hle
  have hw' : indexWeight s q ≤ modulus s * M ^ n := by
    unfold indexWeight
    rw [← Finset.prod_sdiff hs]
    refine Nat.mul_le_mul ?_ ?_
    · refine le_trans ?_ (Finset.prod_le_prod_of_subset_of_one_le (f := fun i ↦ i)
        (show s \ S ⊆ s from Finset.sdiff_subset) (fun i h _ ↦ (hpr i h).pos))
      refine Finset.prod_le_prod fun ℓ hℓ ↦ ?_
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hℓ
      have hidx : idx q ℓ ≤ 1 := by
        by_contra! h; exact h₂ (Finset.mem_filter.mpr ⟨h₁, h⟩)
      exact (Nat.pow_le_pow_right (hpr ℓ h₁).pos hidx).trans_eq (pow_one _)
    · refine le_trans ?_ (Nat.pow_le_pow_left hle n)
      rw [modulus, DisjointUnitSums.label, ← Finset.prod_pow]
      exact Finset.prod_le_prod fun ℓ hℓ ↦ Nat.pow_le_pow_right (hpr ℓ (hs hℓ)).pos
        (idx_le hb (hpr ℓ (hs hℓ)))
  apply h.not_ge
  refine (discr_index_bound hb hd x hmin).trans ?_
  have hs' : s ⊆ discPrimes F := Finset.filter_subset _ _
  rw [← Finset.prod_sdiff hs', mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hw hw')

end Thin

namespace Six

private def exps (i : Fin 6) := if i.val = 5 then 0 else 201 * (6 - i.val) + 1

private def pool (t : ℕ) := thinNull 6 t exps ∪ thinMany 6 t exps (t ^ 80)

private lemma pool_card {t : ℕ} (ht : 3 ≤ t) (ht' : 6 * (dim 6 * 6) ≤ t)
    (ht'' : (dim 6).factorial ≤ t) (hpen : penalty 6 (1207 * expo 6) ≤ t) :
    (pool t).Finite ∧ (pool t).ncard ≤ t ^ 3960 := by
  have hsum : (∑ i : Fin 6, exps i) + 6 = 4031 := by decide
  have he : ∀ i, exps i = 0 ∨ 80 ≤ exps i := by intro i; unfold exps; split <;> omega
  have he' : ∀ i, exps i ≤ 1207 := by intro i; unfold exps; split <;> omega
  have hle := Nat.le_self_pow (by decide : 1207 ≠ 0) t
  have hdim : dim 6 ≤ t := by unfold dim at *; omega
  obtain ⟨hf, h⟩ := thinNull_bound (by decide : 3 ≤ 6) ht he (by norm_num [exps])
  obtain ⟨hf', h'⟩ := thinMany_bound (by decide : 3 ≤ 6) ht he' (by norm_num [exps]) (by decide)
    (by decide : 80 ≤ 1207) (hdim.trans hle) (ht''.trans hle) hpen
  rw [hsum, mul_left_comm] at h
  rw [hsum] at h'
  refine ⟨hf.union hf', ?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < t ^ 80 by positivity)
  refine (Nat.mul_le_mul_right _ (Set.ncard_union_le _ _)).trans ?_
  rw [add_mul, ← pow_add]
  refine (Nat.add_le_add h h').trans ?_
  rw [← Nat.left_distrib, show 3960 + 80 = 4031 + 9 by decide, pow_add]
  refine Nat.mul_le_mul_left _ ?_
  have ht2 : t ≤ t ^ 2 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ 4 * t ^ 2 := by omega
    _ ≤ t ^ 2 * t ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)

private lemma profile_in {t : ℕ} (ht : 24 ^ 6 * 2 ^ 6 ≤ t) {B : ℝ≥0} (hb : (B : ℝ) ≤ (t : ℝ) ^ 201)
    {q : ℤ[X]} (hq : q ∈ profiles 6 (4 * 6 * B)) (hm : q.Monic) (hd : q.natDegree = 6)
    (hc : q.coeff (6 - 1) = 0) : q ∈ thinBox 6 t exps := by
  refine ⟨hm, hd, fun i ↦ ?_⟩
  by_cases hi : i.val = 5
  · simp [axis, exps, hi, hc]
  have he : exps i = 201 * (6 - i.val) + 1 := ite_eq_right hi
  have h' : exps i ≠ 0 := by omega
  rw [axis, ite_eq_right h', Finset.mem_Icc, ← abs_le, ← Int.cast_le (R := ℝ), Int.cast_abs,
    Int.cast_natCast, Nat.cast_pow, he]
  have hh : |(q.coeff i : ℝ)| ≤ (4 * 6 * (B : ℝ)) ^ (6 - i.val) * 2 ^ 6 := hq.2 i.castSucc
  refine hh.trans ?_
  calc
    _ ≤ ((24 : ℝ) * (t : ℝ) ^ 201) ^ (6 - i.val) * 2 ^ 6 := by norm_num; gcongr
    _ = ((t : ℝ) ^ 201) ^ (6 - i.val) * ((24 : ℝ) ^ (6 - i.val) * 2 ^ 6) := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [pow_succ (t : ℝ) (201 * (6 - i.val)), pow_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : 1 ≤ (24 : ℝ))
        (show 6 - i.val ≤ 6 by omega)) (by positivity : 0 ≤ (2 : ℝ) ^ 6)).trans ?_
      exact_mod_cast ht

private lemma force_lower {t : ℕ} (hc : (Nat.factorial 6 * badPart 6) ^ 6 ≤ t)
    (hconst : 2 ^ 12 ≤ t) (E : NF) (hm : modulus (goodDisc 6 E.val) ≤ t ^ 1002)
    (hd : ((t : ℝ≥0) ^ 180) ^ (6 - 1) ≤ NNReal.sqrt ‖NumberField.discr E.val‖₊ * 2 ^ 6) :
    (Nat.factorial 6 * badPart 6) ^ 6 * (modulus (goodDisc 6 E.val) * (t ^ 80) ^ 6) <
      (NumberField.discr E.val).natAbs := by
  have hsq := pow_le_pow_left₀ (show (0 : ℝ≥0) ≤ _ by exact bot_le) hd 2
  rw [mul_pow, NNReal.sq_sqrt, ← pow_mul (2 : ℝ≥0) 6 2] at hsq
  rw [← NNReal.coe_le_coe] at hsq
  have hd' : t ^ 1800 ≤ (NumberField.discr E.val).natAbs * 2 ^ 12 := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ← Int.cast_natCast (NumberField.discr E.val).natAbs, Int.natCast_natAbs]
    simpa only [NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_ofNat,
      coe_nnNorm, Int.norm_eq_abs, Int.cast_abs, Nat.cast_ofNat, ← pow_mul] using hsq
  apply lt_of_mul_lt_mul_right _ (by positivity : (0 : ℕ) ≤ 2 ^ 12)
  refine lt_of_lt_of_le ?_ hd'
  refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.mul_le_mul_right _ hm)) hconst) ?_
  rw [← pow_mul, ← pow_add, ← pow_succ', ← pow_succ]
  exact Nat.pow_lt_pow_right (by omega) (by decide)

private def relevant (H : ℕ) : Set NF :=
  {E ∈ smallFields 6 (lightScale 6 H) | (modulus (goodDisc 6 E.val) : ℝ) ≤ 2 * H * pad H
    (highPower 6)}

private def V (H : ℕ) : ℕ := ⌈pad H 1000⌉₊

private lemma V_ge (H : ℕ) : pad H 1000 ≤ (V H : ℝ) := Nat.le_ceil _

private lemma V_upper (hH : 1 ≤ H) : (V H : ℝ) ≤ 2 * pad H 1000 := by
  have hu := pad_one hH 1000
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ pad H 1000)
  unfold V
  linarith

private lemma V_eventual (c : ℕ) : ∀ᶠ H in atTop, c ≤ V H := by
  filter_upwards [eventually_ge_atTop (c ^ 1000)] with H hH
  apply (Nat.pow_le_pow_iff_left (by decide : 1000 ≠ 0)).mp
  refine hH.trans ?_
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, ← pad_pow H (by decide : 1 ≤ 1000)]
  exact pow_le_pow_left₀ (by unfold pad; positivity) (V_ge H) _

private lemma scale_le_V (hH : 1 ≤ H) : (lightScale 6 H : ℝ) ≤ (V H : ℝ) ^ 201 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by unfold pad; positivity) (V_ge H) 201)
  rw [lightScale, NNReal.coe_rpow, NNReal.coe_natCast, pad, ← Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH)
  norm_num

private lemma relevant_support (hH : 1 ≤ H) (ht : 3 ≤ V H) {E : NF} (he : E ∈ relevant H) :
    modulus (goodDisc 6 E.val) ≤ V H ^ 1002 := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h₁ := pad_one hH 1000
  have h₂ : pad H (highPower 6) ≤ pad H 1000 := by
    exact Real.rpow_le_rpow_of_exponent_le hH' (by norm_num [highPower])
  have hh : (H : ℝ) ≤ (V H : ℝ) ^ 1000 := by
    exact (pad_pow H (by decide : 1 ≤ 1000)).symm.trans_le
      (pow_le_pow_left₀ (by linarith) (V_ge H) _)
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]
  refine he.2.trans ?_
  calc
    _ ≤ (V H : ℝ) * (V H : ℝ) ^ 1000 * V H := mul_le_mul
      (mul_le_mul (by exact_mod_cast (show 2 ≤ V H by omega)) hh (by positivity) (by positivity))
      (h₂.trans (V_ge H)) (zero_le_one.trans (pad_one hH _)) (by positivity)
    _ = _ := by rw [← pow_succ', ← pow_succ]

private lemma relevant_cover (hH : 1 ≤ H) (ht : 3 ≤ V H) (ht' : 24 ^ 6 * 2 ^ 6 ≤ V H)
    (hc : (Nat.factorial 6 * badPart 6) ^ 6 ≤ V H) (hconst : 2 ^ 12 ≤ V H)
    {E : NF} (he : E ∈ relevant H) :
    E ∈ smallFields 6 ((V H : ℝ≥0) ^ 180) ∨
    ∃ q ∈ pool (V H), ∃ z ∈ q.rootSet ℂ, E.val = ℚ⟮z⟯ := by
  by_cases h : E ∈ smallFields 6 ((V H : ℝ≥0) ^ 180)
  · exact Or.inl h
  right
  have hd := he.1.1
  have hp := he.1.2.1
  have hB : 1 ≤ lightScale 6 H := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, lightScale, NNReal.coe_rpow, NNReal.coe_natCast]
    exact Real.one_le_rpow (by exact_mod_cast hH) (by norm_num)
  obtain ⟨q, hq, hm, hdeg, hzero, z, hz, hgen, x, hx⟩ := centred_profile (by decide : 3 ≤ 6) hB he.1
  have hthin := profile_in ht' (scale_le_V hH) hq hm hdeg hzero
  refine ⟨q, ?_, z, hz, hgen⟩
  by_cases hw : W 6 q = 0
  · exact Or.inl ⟨hthin, hw⟩
  refine Or.inr ⟨hthin, hw, force_many (by decide) hm hdeg hd x hx _ ?_⟩
  exact force_lower hc hconst _ (relevant_support hH ht he)
    (le_of_not_gt fun hlt ↦ h ⟨hd, hp, hlt⟩)

private def baseCost : ℝ := (3 * (2 : ℝ) ^ 6) ^ 7 * 2 ^ 21 * 6 + 6

private lemma relevant_count : ∀ᶠ H in atTop,
    (relevant H).Finite ∧ ((relevant H).ncard : ℝ) ≤ baseCost * (V H : ℝ) ^ 3960 := by
  classical
  filter_upwards [eventually_ge_atTop 1, V_eventual 3, V_eventual (6 * (dim 6 * 6)),
    V_eventual (dim 6).factorial, V_eventual (penalty 6 (1207 * expo 6)),
    V_eventual (24 ^ 6 * 2 ^ 6), V_eventual ((Nat.factorial 6 * badPart 6) ^ 6),
      V_eventual (2 ^ 12)]
    with H hH ht ht' ht'' hpen h24 hc hconst
  let t := V H
  let S := smallFields 6 ((t : ℝ≥0) ^ 180)
  have ht₁ : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t from le_trans (by decide) ht)
  have hb : 1 ≤ (t : ℝ≥0) ^ 180 := one_le_pow₀ (by exact_mod_cast ht₁)
  obtain ⟨hfs, hcard⟩ := fields_generated 6 hb
  obtain ⟨hfp, hp⟩ := pool_card ht ht' ht'' hpen
  let U := relevant H \ S
  have hdeg : ∀ q ∈ pool t, q.natDegree ≤ 6 := by
    rintro q (h|h) <;> exact h.1.2.1.le
  have hcov : ∀ E ∈ U, ∃ q ∈ pool t, ∃ z ∈ q.rootSet ℂ, E.val = ℚ⟮z⟯ := by
    intro E hE
    exact (relevant_cover hH ht h24 hc hconst hE.1).resolve_left hE.2
  obtain ⟨hfu, hsize⟩ := field_pool_count hfp hdeg hcov
  have hsub : relevant H ⊆ S ∪ U := fun _ h ↦ or_iff_not_imp_left.mpr fun h' ↦ ⟨h, h'⟩
  have hf := hfs.union hfu
  have hl := (Set.ncard_le_ncard hsub hf).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add hcard (hsize.trans (Nat.mul_le_mul_right _ hp))))
  refine ⟨hf.subset hsub, (Nat.cast_le.mpr hl).trans ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, baseCost, add_mul]
  refine add_le_add ?_ (le_of_eq (mul_comm _ _))
  have hh : 1 ≤ (2 : ℝ) * ((t : ℝ≥0) ^ 180 : ℝ≥0) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast hb)
  refine (mul_le_mul_of_nonneg_right (profiles_card 6 hh) (by norm_num : (0 : ℝ) ≤ 6)).trans ?_
  rw [NNReal.coe_pow, NNReal.coe_natCast, show weight 6 = 21 by decide, mul_pow (2 : ℝ) _ 21,
    ← pow_mul (t : ℝ) 180 21]
  have he : (t : ℝ) ^ (180 * 21) ≤ (t : ℝ) ^ 3960 := pow_le_pow_right₀ ht₁ (by decide)
  conv_rhs => rw [mul_right_comm _ (6 : ℝ), mul_assoc _ ((2 : ℝ) ^ 21)]
  gcongr

private lemma uniform_rank_bound (hH : 1 ≤ H) {E : NF} (hE : E ∈ relevant H) :
    ((fromField E.val 6 H).ncard : ℝ) ≤ (1001 : ℝ) ^ 6 *
      (30 * ((14 * (V H : ℝ)) ^ 6 * (7 * H))) := by
  have hv := (pad_one hH 1000).trans (V_ge H)
  have hb : 1 ≤ 7 * (V H : ℝ) := one_le_mul_of_one_le_of_one_le (by norm_num) hv
  have hbt : (6 + 1 : ℝ) * H ≤ (7 * (V H : ℝ)) ^ 1000 := by
    rw [mul_pow]
    exact mul_le_mul ((by norm_num : (6 + 1 : ℝ) ≤ 7).trans
      (le_self_pow₀ (by norm_num) (by decide : 1000 ≠ 0)))
      ((pad_pow H (by decide : 1 ≤ 1000)).symm.trans_le (pow_le_pow_left₀
        (zero_le_one.trans (pad_one hH 1000)) (V_ge H) _)) (by positivity) (by positivity)
  have h := fromField_card E.val hE.1.1 hH hb hbt
  rw [show ((1000 : ℕ) : ℝ) + 1 = 1001 by norm_num, show ((6 : ℕ) : ℝ) + 1 = 7 by norm_num,
    show (2 : ℝ) * (7 * V H) = 14 * V H by ring] at h
  exact h

private def totalCost := baseCost * 1001 ^ 6 * 30 * 14 ^ 6 * 7 * 2 ^ 4000

private lemma six_remainder : (fun H ↦ ((smallRemainder 6 H).ncard : ℝ)) =O[atTop]
    (fun H ↦ (H ^ (6 - 1) : ℝ)) := by
  classical
  refine Asymptotics.isBigO_iff.mpr ⟨totalCost, ?_⟩
  filter_upwards [relevant_count, eventually_ge_atTop 1] with H hh hH
  obtain ⟨hf, hc⟩ := hh
  let S := hf.toFinset
  have hs : smallRemainder 6 H ⊆ ⋃ E ∈ S, fromField E.val 6 H := by
    intro p hp
    obtain ⟨E, hE, he⟩ := Set.mem_iUnion₂.mp (smallRemainder_sub (by decide : 3 ≤ 6) hp)
    exact Set.mem_iUnion₂.mpr ⟨E, hf.mem_toFinset.mpr ⟨hE,
      goodDisc_bound (by decide : 3 ≤ 6) hH hp.1 he⟩, he⟩
  have hfin : (⋃ E ∈ S, fromField E.val 6 H).Finite := by
    refine (box_finite 6 H).subset fun p hp ↦ ?_
    obtain ⟨_, _, h⟩ := Set.mem_iUnion₂.mp hp
    exact h.1.1
  have hu :=
    (Set.ncard_le_ncard hs hfin).trans (S.set_ncard_biUnion_le (fun E ↦ fromField E.val 6 H))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  refine (Nat.cast_le.mpr hu).trans ?_
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum fun E hE ↦ uniform_rank_bound hH (hf.mem_toFinset.mp hE)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, show S.card = (relevant H).ncard from
    (Set.ncard_eq_toFinset_card _ hf).symm]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  have hv := (pad_one hH 1000).trans (V_ge H)
  have hb : (V H : ℝ) ^ (3960 + 6) ≤ 2 ^ 4000 * (H : ℝ) ^ 4 := by
    calc
      _ ≤ (V H : ℝ) ^ 4000 := pow_le_pow_right₀ hv (by decide)
      _ ≤ (2 * pad H 1000) ^ 4000 := pow_le_pow_left₀ (by positivity) (V_upper hH) _
      _ = _ := by
        rw [mul_pow, show 4000 = 1000 * 4 by decide, pow_mul (pad H 1000), pad_pow _ (by decide)]
  have hbc : 0 ≤ baseCost := by unfold baseCost; positivity
  calc
    _ = (baseCost * 1001 ^ 6 * 30 * 14 ^ 6 * 7 * H) * (V H : ℝ) ^ (3960 + 6) := by
      rw [pow_add]; ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ baseCost * 1001 ^ 6 * 30 * 14 ^ 6 * 7 * H)
    _ = _ := by unfold totalCost; rw [show 6 - 1 = 5 by decide]; ring

/-- `E 6 H` is `O(H ^ (6 - 1))`. -/
theorem six : (fun H ↦ (E 6 H : ℝ)) =O[atTop] (fun H ↦ (H ^ (6 - 1) : ℝ)) :=
  of_smallRemainder 6 (by decide) six_remainder

end Six

end SmallDegrees

end TraceBound

end

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
