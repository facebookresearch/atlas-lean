/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UnitDistance.ClassNumber

/-!
# Adjoining a square root of minus one to a totally real field
-/

@[expose] public section

open NumberField Module Finset
open scoped Pointwise ComplexConjugate

namespace UnitDistanceConstruction.Internal

section AdjoinI

open Polynomial

variable (L : Type) [Field L] [NumberField L] [IsTotallyReal L]

omit [NumberField L] in
/- Every complex embedding of a totally real field takes real values. -/
private theorem conj_embedding_of_isTotallyReal (ψ : L →+* ℂ) (x : L) : conj (ψ x) = ψ x := by
  have hψ : NumberField.ComplexEmbedding.IsReal ψ :=
    NumberField.InfinitePlace.isReal_mk_iff.mp (IsTotallyReal.isReal _)
  exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp hψ) x

private theorem sq_ne_neg_one_of_isTotallyReal (x : L) : x ^ 2 ≠ -1 := by
  intro hx
  obtain ⟨ψ⟩ : Nonempty (L →+* ℂ) := by
    rw [← Fintype.card_pos_iff, NumberField.Embeddings.card]; exact Module.finrank_pos
  have h1 := congrArg ψ hx
  rw [map_pow, map_neg, map_one] at h1
  have h2 := conj_embedding_of_isTotallyReal L ψ x
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : ℂ) = ψ x := ⟨(ψ x).re, Complex.conj_eq_iff_re.mp h2⟩
  rw [← hr] at h1
  have h3 : r ^ 2 = -1 := by exact_mod_cast h1
  nlinarith [sq_nonneg r]

private theorem irreducible_X_sq_add_one : Irreducible (X ^ 2 + 1 : L[X]) := by
  have hmonic : (X ^ 2 + 1 : L[X]).Monic := monic_X_pow_add_C 1 two_ne_zero
  have hdeg : (X ^ 2 + 1 : L[X]).natDegree = 2 := natDegree_X_pow_add_C
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  rw [mem_roots hmonic.ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
  exact sq_ne_neg_one_of_isTotallyReal L x (by linear_combination hx)

private instance fact_irreducible_X_sq_add_one : Fact (Irreducible (X ^ 2 + 1 : L[X])) :=
  ⟨irreducible_X_sq_add_one L⟩

/- The field `L(i)`. -/
private abbrev AdjI : Type := AdjoinRoot (X ^ 2 + 1 : L[X])

/- A square root of `-1` in `L(i)`. -/
private noncomputable abbrev imagUnit : AdjI L := AdjoinRoot.root (X ^ 2 + 1 : L[X])

private theorem imagUnit_sq : imagUnit L ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + 1 : L[X])
  simp only [eval₂_add, eval₂_X_pow, eval₂_one] at h
  linear_combination h

/- The power basis `1, i` of `L(i)` over `L`. -/
private noncomputable def adjIPowerBasis : PowerBasis L (AdjI L) :=
  AdjoinRoot.powerBasis (irreducible_X_sq_add_one L).ne_zero

private instance instModuleFiniteAdjI : Module.Finite L (AdjI L) := (adjIPowerBasis L).finite

private instance instNumberFieldAdjI : NumberField (AdjI L) := NumberField.of_module_finite L
    (AdjI L)

private theorem finrank_adjI : finrank L (AdjI L) = 2 := by
  rw [(adjIPowerBasis L).finrank, adjIPowerBasis, AdjoinRoot.powerBasis_dim]
  exact natDegree_X_pow_add_C

private instance instQuadraticAdjI : Algebra.IsQuadraticExtension L (AdjI L) := ⟨finrank_adjI L⟩

private theorem finrank_rat_adjI : finrank ℚ (AdjI L) = 2 * finrank ℚ L := by
  rw [← Module.finrank_mul_finrank ℚ L (AdjI L), finrank_adjI, mul_comm]

private theorem embedding_imagUnit_sq (φ : AdjI L →+* ℂ) : φ (imagUnit L) ^ 2 = -1 := by
  rw [← map_pow, imagUnit_sq, map_neg, map_one]

private theorem conj_embedding_imagUnit (φ : AdjI L →+* ℂ) :
    conj (φ (imagUnit L)) = -φ (imagUnit L) := by
  have h := embedding_imagUnit_sq L φ
  have h2 : (φ (imagUnit L) - Complex.I) * (φ (imagUnit L) + Complex.I) = 0 := by
    linear_combination h - Complex.I_sq
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rw [sub_eq_zero.mp h3, Complex.conj_I]
  · rw [eq_neg_of_add_eq_zero_left h3, map_neg, Complex.conj_I, neg_neg]

private instance instTotallyComplexAdjI : IsTotallyComplex (AdjI L) := by
  refine ⟨fun v => NumberField.InfinitePlace.not_isReal_iff_isComplex.mp fun hv => ?_⟩
  have hreal : NumberField.ComplexEmbedding.IsReal v.embedding :=
    NumberField.InfinitePlace.isReal_iff.mp hv
  have h1 := RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp hreal) (imagUnit L)
  have h2 : (NumberField.ComplexEmbedding.conjugate v.embedding) (imagUnit L) =
      conj (v.embedding (imagUnit L)) := rfl
  rw [h2, conj_embedding_imagUnit] at h1
  have h3 : v.embedding (imagUnit L) = 0 := by linear_combination -h1 / 2
  have h4 := embedding_imagUnit_sq L v.embedding
  rw [h3] at h4
  norm_num at h4

private instance instCMFieldAdjI : IsCMField (AdjI L) := IsCMField.ofCMExtension L (AdjI L)

/- `i` as an algebraic integer of `L(i)`. -/
private noncomputable def imagUnitInt : 𝓞 (AdjI L) :=
  ⟨imagUnit L, ⟨X ^ 2 + 1, monic_X_pow_add_C 1 two_ne_zero, by
    simp only [eval₂_add, eval₂_X_pow, eval₂_one, imagUnit_sq, neg_add_cancel]⟩⟩

private theorem coe_imagUnitInt : ((imagUnitInt L : 𝓞 (AdjI L)) : AdjI L) = imagUnit L := rfl

private theorem imagUnitInt_sq : imagUnitInt L ^ 2 = -1 := by
  apply RingOfIntegers.ext
  simp only [map_pow, map_neg, map_one]
  rw [← RingOfIntegers.coe_eq_algebraMap, coe_imagUnitInt, imagUnit_sq]

private theorem isUnit_imagUnitInt : IsUnit (imagUnitInt L) :=
  IsUnit.of_mul_eq_one (a := imagUnitInt L) (-imagUnitInt L)
    (by linear_combination -imagUnitInt_sq L)

private theorem minpoly_imagUnitInt : minpoly (𝓞 L) (imagUnitInt L) = X ^ 2 + 1 := by
  have hs : IsIntegral (𝓞 L) (imagUnitInt L) := Algebra.IsIntegral.isIntegral _
  have h := minpoly.isIntegrallyClosed_eq_field_fractions L (AdjI L) hs
  have hmon : (X ^ 2 + 1 : L[X]).Monic := monic_X_pow_add_C 1 two_ne_zero
  have h2 : minpoly L (algebraMap (𝓞 (AdjI L)) (AdjI L) (imagUnitInt L)) = X ^ 2 + 1 := by
    rw [← RingOfIntegers.coe_eq_algebraMap, coe_imagUnitInt, imagUnit,
      AdjoinRoot.minpoly_root (irreducible_X_sq_add_one L).ne_zero,
      hmon.leadingCoeff, inv_one, C_1, mul_one]
  rw [h2] at h
  apply Polynomial.map_injective (algebraMap (𝓞 L) L) (IsFractionRing.injective (𝓞 L) L)
  rw [← h]
  simp

/- Discriminant of `L(i)`. `|d_{L(i)}| ≤ 4 ^ [L : ℚ] |d_L| ^ 2`. -/
private theorem abs_discr_adjI_le :
    |(discr (AdjI L) : ℝ)| ≤ 4 ^ finrank ℚ L * |(discr L : ℝ)| ^ 2 := by
  have h := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow L (𝓞 L)
    (AdjI L) (𝓞 (AdjI L))
  rw [finrank_adjI] at h
  have hgen : Algebra.adjoin L {algebraMap (𝓞 (AdjI L)) (AdjI L) (imagUnitInt L)} = ⊤ := by
    rw [← RingOfIntegers.coe_eq_algebraMap, coe_imagUnitInt, imagUnit]
    exact AdjoinRoot.adjoinRoot_eq_top
  have hmem := aeval_derivative_mem_differentIdeal (𝓞 L) L (AdjI L) (imagUnitInt L) hgen
  rw [minpoly_imagUnitInt] at hmem
  simp only [derivative_add, derivative_X_pow, derivative_one, add_zero, map_mul, aeval_C,
    Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one, aeval_X] at hmem
  have hle : Ideal.span {(2 : 𝓞 (AdjI L))} ≤ differentIdeal (𝓞 L) (𝓞 (AdjI L)) := by
    rw [Ideal.span_singleton_le_iff_mem]
    have hu := isUnit_imagUnitInt L
    obtain ⟨u, hu'⟩ := hu
    have : (2 : 𝓞 (AdjI L)) = (algebraMap (𝓞 L) (𝓞 (AdjI L)) 2 * imagUnitInt L) *
        (↑u⁻¹ : 𝓞 (AdjI L)) := by
      rw [map_ofNat, mul_assoc, ← hu', Units.mul_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ hmem
  have hdvd := map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hle)
  have h2 : Ideal.absNorm (Ideal.span {(2 : 𝓞 (AdjI L))}) = 4 ^ finrank ℚ L := by
    have := absNorm_span_natCast (K := AdjI L) 2
    rw [finrank_rat_adjI, show ((2 : ℕ) : 𝓞 (AdjI L)) = 2 from Nat.cast_ofNat] at this
    rw [this, pow_mul]
    norm_num
  rw [h2] at hdvd
  have h3 := Nat.le_of_dvd (by positivity) hdvd
  have h4 : ((discr (AdjI L)).natAbs : ℝ) ≤ 4 ^ finrank ℚ L * ((discr L).natAbs : ℝ) ^ 2 := by
    rw [h]
    push_cast
    gcongr
    exact_mod_cast h3
  simpa [Nat.cast_natAbs, Int.cast_abs] using h4

private theorem exists_embedding_adjI : Nonempty (AdjI L →+* ℂ) := by
  rw [← Fintype.card_pos_iff, NumberField.Embeddings.card]
  exact Module.finrank_pos

private theorem complexConj_algebraMap_adjI (x : L) :
    IsCMField.complexConj (AdjI L) (algebraMap L (AdjI L) x) = algebraMap L (AdjI L) x := by
  obtain ⟨φ⟩ := exists_embedding_adjI L
  apply φ.injective
  rw [IsCMField.complexEmbedding_complexConj]
  exact conj_embedding_of_isTotallyReal L (φ.comp (algebraMap L (AdjI L))) x

private theorem complexConj_imagUnit : IsCMField.complexConj (AdjI L)
    (imagUnit L) = -imagUnit L := by
  obtain ⟨φ⟩ := exists_embedding_adjI L
  apply φ.injective
  rw [IsCMField.complexEmbedding_complexConj, conj_embedding_imagUnit, map_neg]

private theorem conjRingHom_algebraMap_adjI (x : 𝓞 L) :
    conjRingHom (algebraMap (𝓞 L) (𝓞 (AdjI L)) x) = algebraMap (𝓞 L) (𝓞 (AdjI L)) x := by
  apply RingOfIntegers.ext
  have h : ((algebraMap (𝓞 L) (𝓞 (AdjI L)) x : 𝓞 (AdjI L)) : AdjI L) =
      algebraMap L (AdjI L) (x : L) := by
    rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply (𝓞 L) L (AdjI L), ← RingOfIntegers.coe_eq_algebraMap]
  rw [coe_conjRingHom, h, complexConj_algebraMap_adjI]

private theorem conjRingHom_imagUnitInt : conjRingHom (imagUnitInt L) = -imagUnitInt L := by
  apply RingOfIntegers.ext
  rw [coe_conjRingHom, coe_imagUnitInt, complexConj_imagUnit, RingOfIntegers.coe_eq_algebraMap,
    map_neg, ← RingOfIntegers.coe_eq_algebraMap, coe_imagUnitInt]

private theorem conjIdeal_map_algebraMap_adjI (I : Ideal (𝓞 L)) :
    conjIdeal (I.map (algebraMap (𝓞 L) (𝓞 (AdjI L)))) = I.map (algebraMap (𝓞 L) (𝓞 (AdjI L))) := by
  unfold conjIdeal
  rw [Ideal.map_map]
  congr 1
  exact RingHom.ext fun x => conjRingHom_algebraMap_adjI L x

omit [IsTotallyReal L] in
private theorem absNorm_eq_of_splits (q : ℕ) (hq : q.Prime) {n : ℕ}
    (P : Fin n → Ideal (𝓞 L)) (hP : ∀ j, (P j).IsPrime) (hP0 : ∀ j, P j ≠ ⊥)
    (hn : n = finrank ℚ L) (hprod : ∏ j, P j = Ideal.span {(q : 𝓞 L)}) (j : Fin n) :
    Ideal.absNorm (P j) = q := by
  have hnorm : ∏ k, Ideal.absNorm (P k) = q ^ n := by
    rw [← map_prod, hprod, absNorm_span_natCast, hn]
  have hf : ∀ k, ∃ f, 1 ≤ f ∧ Ideal.absNorm (P k) = q ^ f := by
    intro k
    have hdvd : Ideal.absNorm (P k) ∣ q ^ n := by
      rw [← hnorm]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    obtain ⟨f, -, hfk⟩ := (Nat.dvd_prime_pow hq).mp hdvd
    refine ⟨f, ?_, hfk⟩
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · have h2 := two_le_absNorm_of_isPrime (hP k) (hP0 k)
      rw [hfk, h0, pow_zero] at h2
      omega
    · exact h0
  choose f hf1 hfk using hf
  have hsum : ∑ k, f k = ∑ _k : Fin n, 1 := by
    have h1 : q ^ (∑ k, f k) = q ^ n := by
      rw [← hnorm, Finset.prod_congr rfl (fun k _ => hfk k), Finset.prod_pow_eq_pow_sum]
    have h2 := Nat.pow_right_injective hq.two_le h1
    rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hall := (Finset.sum_eq_sum_iff_of_le (fun k _ => hf1 k)).mp hsum.symm j (Finset.mem_univ j)
  rw [hfk j, ← hall, pow_one]

/- Splitting of `q ≡ 1 mod 4` in `L(i)`. If a prime `q ≡ 1 (mod 4)` splits completely in the
totally real field `L`, then in `L(i)` it is the product of `[L : ℚ]` conjugate pairs of pairwise
distinct prime ideals. -/
private theorem exists_conj_pairs_adjI (q : ℕ) (hq : q.Prime) (hq4 : q % 4 = 1)
    (P : Fin (finrank ℚ L) → Ideal (𝓞 L)) (hP : ∀ j, (P j).IsPrime) (hinj : Function.Injective P)
    (hprod : ∏ j, P j = Ideal.span {(q : 𝓞 L)}) :
    ∃ Q : Fin (finrank ℚ L) → Ideal (𝓞 (AdjI L)), (∀ j, (Q j).IsPrime) ∧ Function.Injective Q ∧
      (∀ j k, Q j ≠ conjIdeal (Q k)) ∧
      ∏ j, Q j * conjIdeal (Q j) = Ideal.span {(q : 𝓞 (AdjI L))} := by
  classical
  have hfact : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := q) (by omega)
  set ι := algebraMap (𝓞 L) (𝓞 (AdjI L)) with hι
  set ω := imagUnitInt L with hω
  set π : 𝓞 (AdjI L) := (a : 𝓞 (AdjI L)) + (b : 𝓞 (AdjI L)) * ω with hπ
  set π' : 𝓞 (AdjI L) := (a : 𝓞 (AdjI L)) - (b : 𝓞 (AdjI L)) * ω with hπ'
  have hω2 : ω ^ 2 = -1 := imagUnitInt_sq L
  have hππ : π * π' = (q : 𝓞 (AdjI L)) := by
    rw [hπ, hπ', ← hab]
    push_cast
    linear_combination (-(b : 𝓞 (AdjI L)) ^ 2) * hω2
  have hconjπ : conjRingHom π = π' := by
    rw [hπ, hπ', map_add, map_mul, map_natCast, map_natCast, conjRingHom_imagUnitInt]
    ring
  -- coprimality of `2a` and `q`
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hb2 : b ^ 2 = q := by simpa using hab
    have hb : b ∣ q := ⟨b, by rw [← hb2]; ring⟩
    rcases hq.eq_one_or_self_of_dvd b hb with h | h
    · rw [h] at hb2
      rw [← hb2] at hq
      norm_num at hq
    · rw [h] at hb2
      nlinarith [hq.two_le]
  have haq : a < q := by
    have h1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    by_contra h
    push Not at h
    nlinarith [hq.two_le]
  have hcop : IsCoprime ((2 * a : ℕ) : ℤ) (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro hdvd
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
    · have := Nat.le_of_dvd two_pos h
      omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) h
      omega
  obtain ⟨u, v, huv⟩ := hcop.map (Int.castRingHom (𝓞 (AdjI L)))
  simp only [eq_intCast, Int.cast_natCast] at huv
  have hspan : Ideal.span {(q : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hq.ne_zero
  have hP0 : ∀ j, P j ≠ ⊥ := by
    intro j h
    apply hspan
    rw [← hprod, ← Ideal.zero_eq_bot]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h, Ideal.zero_eq_bot])
  have hqP : ∀ j, (q : 𝓞 L) ∈ P j := by
    intro j
    have hle : Ideal.span {(q : 𝓞 L)} ≤ P j := by
      rw [← hprod]
      exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    exact hle (Ideal.mem_span_singleton_self _)
  set I : Fin (finrank ℚ L) → Ideal (𝓞 (AdjI L)) := fun j => (P j).map ι with hI
  set Q : Fin (finrank ℚ L) → Ideal (𝓞 (AdjI L)) := fun j => I j ⊔ Ideal.span {π} with hQ
  set Q' : Fin (finrank ℚ L) → Ideal (𝓞 (AdjI L)) := fun j => I j ⊔ Ideal.span {π'} with hQ'
  have hqI : ∀ j, (q : 𝓞 (AdjI L)) ∈ I j := by
    intro j
    have := Ideal.mem_map_of_mem ι (hqP j)
    rwa [map_natCast] at this
  have hconjQ : ∀ j, conjIdeal (Q j) = Q' j := by
    intro j
    simp only [hQ, hQ', hI]
    unfold conjIdeal
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, hconjπ]
    congr 1
    exact conjIdeal_map_algebraMap_adjI L (P j)
  have hone : ∀ j, I j ⊔ Ideal.span {π} ⊔ Ideal.span {π'} = ⊤ := by
    intro j
    rw [Ideal.eq_top_iff_one, ← huv]
    have h2a : ((2 * a : ℕ) : 𝓞 (AdjI L)) = π + π' := by
      rw [hπ, hπ']
      push_cast
      ring
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_)
    · rw [h2a]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_sup_right
        (Ideal.mem_span_singleton_self _))) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    · exact Ideal.mem_sup_left (Ideal.mem_sup_left (hqI j))
  have hQQ' : ∀ j, Q j * Q' j = I j := by
    intro j
    simp only [hQ, hQ']
    apply le_antisymm
    · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton,
        hππ]
      refine sup_le (sup_le Ideal.mul_le_right Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
      exact (Ideal.span_singleton_le_iff_mem _).mpr (hqI j)
    · calc I j = I j * ⊤ := (Ideal.mul_top _).symm
        _ = I j * (I j ⊔ Ideal.span {π} ⊔ Ideal.span {π'}) := by rw [hone]
        _ = I j * I j ⊔ I j * Ideal.span {π} ⊔ I j * Ideal.span {π'} := by
          rw [Ideal.mul_sup, Ideal.mul_sup]
        _ ≤ (I j ⊔ Ideal.span {π}) * (I j ⊔ Ideal.span {π'}) := by
          refine sup_le (sup_le ?_ ?_) ?_
          · exact Ideal.mul_mono le_sup_left le_sup_left
          · rw [mul_comm]
            exact Ideal.mul_mono le_sup_right le_sup_left
          · exact Ideal.mul_mono le_sup_left le_sup_right
  have hrank : finrank (𝓞 L) (𝓞 (AdjI L)) = 2 := by
    rw [← IsFractionRing.finrank_eq (𝓞 L) L (𝓞 (AdjI L)) (AdjI L), finrank_adjI]
  have hIn : ∀ j, Ideal.absNorm (I j) = q ^ 2 := by
    intro j
    simp only [hI]
    rw [Ideal.absNorm_algebraMap, absNorm_eq_of_splits L q hq P hP hP0 rfl hprod j, hrank]
  have hQn : ∀ j, Ideal.absNorm (Q j) = q := by
    intro j
    have h1 : Ideal.absNorm (Q j) * Ideal.absNorm (Q' j) = q ^ 2 := by
      rw [← map_mul, hQQ', hIn]
    rw [← hconjQ, absNorm_conjIdeal, ← sq] at h1
    exact Nat.pow_left_injective two_ne_zero h1
  have hQp : ∀ j, (Q j).IsPrime := fun j =>
    Ideal.isPrime_of_irreducible_absNorm (by rw [hQn]; exact Nat.prime_iff.mp hq |>.irreducible)
  have hmax : ∀ j, (P j).IsMaximal := fun j => by
    have := hP j
    exact Ideal.isMaximal_of_isPrime_of_ne_bot (P j) (hP0 j)
  have hIsup : ∀ j k, j ≠ k → I j ⊔ I k = ⊤ := by
    intro j k hjk
    simp only [hI]
    rw [← Ideal.map_sup, (hmax j).coprime_of_ne (hmax k) (hinj.ne hjk), Ideal.map_top]
  have hIQ : ∀ j, I j ≤ Q j := fun j => le_sup_left
  have hIQ' : ∀ j, I j ≤ Q' j := fun j => le_sup_left
  refine ⟨Q, hQp, ?_, ?_, ?_⟩
  · intro j k hjk
    by_contra hne
    apply (hQp j).ne_top
    rw [eq_top_iff, ← hIsup j k hne]
    exact sup_le (hIQ j) (hjk ▸ hIQ k)
  · intro j k hjk
    rw [hconjQ] at hjk
    apply (hQp j).ne_top
    rw [eq_top_iff]
    by_cases hjk' : j = k
    · subst hjk'
      rw [← hone j]
      refine sup_le (sup_le (hIQ j) le_sup_right) ?_
      rw [hjk]
      exact le_sup_right
    · rw [← hIsup j k hjk']
      exact sup_le (hIQ j) (hjk ▸ hIQ' k)
  · simp_rw [hconjQ, hQQ']
    simp only [hI]
    have h := map_prod (Ideal.mapHom ι) (fun j => P j) Finset.univ
    simp only [Ideal.mapHom_apply] at h
    rw [← h, hprod, Ideal.map_span, Set.image_singleton, map_natCast]

end AdjoinI

/- Totally real fields of unbounded degree with `|d_L| ≤ R ^ [L : ℚ]` in which every prime of a
fixed finite set `T` of primes `≡ 1 (mod 4)` splits completely, with `(8 e² R / π) ^ 2 < 2 ^ #T`. -/
def TotallyRealTower : Prop :=
  ∃ (T : Finset ℕ) (R : ℝ), (∀ q ∈ T, q.Prime ∧ q % 4 = 1) ∧ 0 < R ∧
    (4 * Real.exp 2 * (2 * R) / Real.pi) ^ 2 < 2 ^ #T ∧
    ∀ N : ℕ, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L),
      N ≤ finrank ℚ L ∧ |(discr L : ℝ)| ≤ R ^ finrank ℚ L ∧
      ∀ q ∈ T, ∃ P : Fin (finrank ℚ L) → Ideal (𝓞 L), (∀ j, (P j).IsPrime) ∧
        Function.Injective P ∧ ∏ j, P j = Ideal.span {(q : 𝓞 L)}

theorem rdSplitCMFamily_of_totallyRealTower (h : TotallyRealTower) : RdSplitCMFamily := by
  obtain ⟨T, R, hT, hR, hRT, hL⟩ := h
  refine ⟨T, 2 * R, fun q hq => (hT q hq).1, by positivity, hRT, fun N => ?_⟩
  obtain ⟨L, _, _, _, hN, hd, hP⟩ := hL N
  refine ⟨AdjI L, inferInstance, inferInstance, inferInstance, finrank ℚ L, ?_, ?_, ?_, ?_⟩
  · rw [finrank_rat_adjI]
    omega
  · rw [finrank_rat_adjI]
  · calc |(discr (AdjI L) : ℝ)| ≤ 4 ^ finrank ℚ L * |(discr L : ℝ)| ^ 2 := abs_discr_adjI_le L
      _ ≤ 4 ^ finrank ℚ L * (R ^ finrank ℚ L) ^ 2 := by gcongr
      _ = (2 * R) ^ finrank ℚ (AdjI L) := by
        rw [finrank_rat_adjI, mul_pow, pow_mul (2 : ℝ) 2, show (2 : ℝ) ^ 2 = 4 by norm_num]
        ring
  · intro q hq
    obtain ⟨P, hPp, hPinj, hPprod⟩ := hP q hq
    exact exists_conj_pairs_adjI L q (hT q hq).1 (hT q hq).2 P hPp hPinj hPprod

end UnitDistanceConstruction.Internal
