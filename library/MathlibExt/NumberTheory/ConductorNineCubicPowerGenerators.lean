/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.Tactic

/-!
# Power generators in the cubic field of conductor nine

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 6, Exercise 6-1.
-/

namespace NumberField
open Polynomial Module Algebra _root_.Ideal
open scoped NumberField
private noncomputable abbrev cub (R : Type*) [CommRing R] : R[X] :=
  X ^ 3 - 3 * X + 1

private noncomputable abbrev shift (R : Type*) [CommRing R] : R[X] :=
  X ^ 3 - 3 * X ^ 2 + 3

private lemma eisen : (shift ℤ).IsEisensteinAt (Ideal.span {(3 : ℤ)}) := by
  have mon : (shift ℤ).Monic := by unfold shift; monicity!
  have deg : (shift ℤ).natDegree = 3 := by unfold shift; compute_degree!
  refine ⟨by rw [mon.leadingCoeff, Ideal.mem_span_singleton]; decide, ?_, ?_⟩
  · intro n hn; rw [deg] at hn
    interval_cases n <;>
      norm_num [shift, Ideal.mem_span_singleton, coeff_sub, coeff_add, coeff_X_pow,
        show (3 : ℤ[X]) = C 3 by norm_num, coeff_C_mul]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [shift, coeff_sub, coeff_add, coeff_X_pow, show (3 : ℤ[X]) = C 3 by norm_num,
      coeff_C_mul]

private lemma quadBase {K : Type*} [Field K] [NumberField K] (a : K)
    (ha : a ^ 3 - 3 * a + 1 = 0) (gen : Algebra.adjoin ℚ { a } = ⊤) :
    ∃ (z : 𝓞 K) (B : Basis (Fin 3) ℤ (𝓞 K)), (z : K) = a ∧ ∀ i, B i = z ^ i.val := by
  classical
  let u := a + 1
  have ev : u ^ 3 - 3 * u ^ 2 + 3 = 0 := by dsimp [u]; linear_combination ha
  have nd : (shift ℤ).natDegree = 3 := by unfold shift; compute_degree!
  have ir :=
    eisen.irreducible
      ((Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr (by norm_num))
      (show (shift ℤ).Monic by unfold shift; monicity!).isPrimitive (by omega)
  have int : IsIntegral ℤ u :=
    ⟨shift ℤ, by unfold shift; monicity!, by
      change aeval u (shift ℤ) = 0
      simpa [shift, map_ofNat] using ev⟩
  have iQ : IsIntegral ℚ u := int.tower_top
  have gu : Algebra.adjoin ℚ { u } = ⊤ := by
    rw [← top_le_iff, ← gen]
    apply Algebra.adjoin_le; apply Set.singleton_subset_iff.mpr
    have h :=
      (Algebra.adjoin ℚ { u }).sub_mem (Algebra.subset_adjoin rfl)
        (Algebra.adjoin ℚ { u }).one_mem
    simpa [u] using h
  let pb := PowerBasis.ofAdjoinEqTop iQ gu
  have ug : pb.gen = u := PowerBasis.ofAdjoinEqTop_gen ..
  have mpQ : minpoly ℚ u = shift ℚ := by
    have mon : (shift ℤ).Monic := by unfold shift; monicity!
    apply (minpoly.eq_of_irreducible_of_monic _ _ _).symm
    · simpa [shift] using
        (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp ir
    · simpa [shift, map_ofNat] using ev
    · unfold shift; monicity!
  have mpZ : minpoly ℤ u = shift ℤ := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int, mpQ]; simp [shift]
  have dim : pb.dim = 3 := by
    rw [← pb.natDegree_minpoly, ug, mpQ]; unfold shift
    compute_degree!
  let B := pb.basis.reindex (finCongr dim)
  have bv (i : Fin 3) : B i = u ^ i.val := by simp [B, ug]
  have mat : leftMulMatrix B u = !![0, 0, -3; 1, 0, 0; 0, 1, 3] := by
    have c (j : Fin 3) : u * B j = ![B 1, B 2, (-3 : ℚ) • B 0 + (3 : ℚ) • B 2] j := by
      fin_cases j <;> simp [bv, Algebra.smul_def]
      · ring
      · linear_combination ev
    ext i j; rw [leftMulMatrix_eq_repr_mul, c]
    fin_cases i <;> fin_cases j <;> norm_num [map_smul, Basis.repr_self_apply]
  have d : Algebra.discr ℚ pb.basis = 81 := by
    rw [Algebra.discr_powerBasis_eq_norm, ug, mpQ, pb.finrank, dim]
    norm_num [shift, derivative_sub, derivative_add, derivative_mul, derivative_X_pow,
      map_ofNat]
    rw [Algebra.norm_eq_matrix_det B]
    simp only [map_sub, map_mul, map_pow, map_ofNat, mat]; decide +kernel
  have all (x : K) (ix : IsIntegral ℤ x) : x ∈ Algebra.adjoin ℤ { u } := by
    have h := Algebra.discr_mul_isIntegral_mem_adjoin (B := pb) ℚ (ug ▸ int) ix
    rw [d, ug] at h
    rw [← ug]
    apply
      mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B := pb) (p := (3 : ℤ))
        (n := 4) (by norm_num) (ug ▸ int) ix _ (by rw [ug, mpZ]; exact eisen)
    rw [ug]; convert h using 1; norm_num [Algebra.smul_def, zsmul_eq_mul]
  have ia := int.sub isIntegral_one
  let z : 𝓞 K := ⟨a, show IsIntegral ℤ a by simpa [u] using ia⟩
  have top : Algebra.adjoin ℤ { z } = ⊤ := by
    apply top_unique; intro x _; have h := all x x.property
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h; obtain ⟨f, hf⟩ := h
    let S := Algebra.adjoin ℤ { z }
    have sz : z + 1 ∈ S := S.add_mem (Algebra.subset_adjoin rfl) S.one_mem
    have mem : aeval (z + 1) f ∈ S :=
      (Algebra.adjoin_le (Set.singleton_subset_iff.mpr sz))
        ((Algebra.adjoin_singleton_eq_range_aeval ℤ (z + 1)).symm ▸
          (show aeval (z + 1) f ∈ (aeval (z + 1)).range from ⟨_, rfl⟩))
    convert mem using 1; apply RingOfIntegers.ext
    change (x : K) = (algebraMap (𝓞 K) K) (aeval (z + 1) f)
    rw [← aeval_algebraMap_apply, map_add, map_one]; exact hf.symm
  let C := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℤ z) top
  have cz : C.gen = z := PowerBasis.ofAdjoinEqTop'_gen ..
  have cd : C.dim = 3 := by rw [← C.finrank, RingOfIntegers.rank, pb.finrank, dim]
  exact ⟨z, C.basis.reindex (finCongr cd), rfl, fun i => by simp [cz]⟩

private abbrev idxF {R : Type*} [CommRing R] (b c : R) :=
  b ^ 3 - 3 * b * c ^ 2 + c ^ 3

private noncomputable abbrev eval3 {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (t : S) (v : Fin 3 → R) :=
  algebraMap R S (v 0) + algebraMap R S (v 1) * t + algebraMap R S (v 2) * t ^ 2

private lemma coords {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (B : Basis (Fin 3) R S) (t : S) (ht : ∀ i, B i = t ^ i.val) (v : Fin 3 → R) :
    B.equivFun.symm v = eval3 t v := by
  rw [Basis.equivFun_symm_apply]
  simp [Fin.sum_univ_three, ht, Algebra.smul_def, eval3]

private lemma matDet {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (B : Basis (Fin 3) R S) (t : S) (ht : ∀ i, B i = t ^ i.val)
    (rel : t ^ 3 - 3 * t + 1 = 0) (v : Fin 3 → R) :
    B.det (fun i : Fin 3 => (eval3 t v) ^ i.val) = idxF (v 1) (v 2) := by
  let a := v 0; let b := v 1; let c := v 2; let x := eval3 t v
  let w : Fin 3 → R :=
    ![a ^ 2 - 2 * b * c, 2 * a * b + 6 * b * c - c ^ 2, b ^ 2 + 2 * a * c + 3 * c ^ 2]
  have sq : eval3 t w = x ^ 2 := by
    change
      algebraMap R S (a ^ 2 - 2 * b * c) +
            algebraMap R S (2 * a * b + 6 * b * c - c ^ 2) * t +
          algebraMap R S (b ^ 2 + 2 * a * c + 3 * c ^ 2) * t ^ 2 =
        (algebraMap R S a + algebraMap R S b * t + algebraMap R S c * t ^ 2) ^ 2
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    linear_combination
      -(2 * (algebraMap R S b) * (algebraMap R S c) + (algebraMap R S c) ^ 2 * t) * rel
  have eq (j : Fin 3) : x ^ j.val = ![B 0, B.equivFun.symm v, B.equivFun.symm w] j := by
    fin_cases j <;> simp [ht, coords B t ht, sq, x]
  have vec (j : Fin 3) : B.equivFun (x ^ j.val) = ![B.equivFun (B 0), v, w] j := by
    rw [eq]; fin_cases j
    · rfl
    · exact B.equivFun.apply_symm_apply _
    · exact B.equivFun.apply_symm_apply _
  have M :
    B.toMatrix (fun i : Fin 3 => x ^ i.val) =
      !![1, a, a ^ 2 - 2 * b * c;
        0, b, 2 * a * b + 6 * b * c - c ^ 2;
        0, c, b ^ 2 + 2 * a * c + 3 * c ^ 2] := by
    ext i j; change B.equivFun (x ^ j.val) i = _; rw [vec]
    fin_cases j <;> fin_cases i <;> simp [w, a, b, c]
  rw [Basis.det_apply, M, Matrix.det_fin_three]; simp [idxF, a, b, c]; ring

private lemma span3 {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S] [Algebra R S]
    (B : Basis (Fin 3) R S) (x : S) :
    (Algebra.adjoin R { x }).toSubmodule =
      Submodule.span R (Set.range (fun i : Fin 3 => x ^ i.val)) := by
  let f := (Algebra.leftMulMatrix B x).charpoly
  have mon := Matrix.charpoly_monic (Algebra.leftMulMatrix B x)
  have root := Algebra.aeval_charpoly_leftMulMatrix B x
  have deg : f.natDegree = 3 := by simp [f, Matrix.charpoly_natDegree_eq_dim]
  apply le_antisymm
  · intro y hy; change y ∈ Algebra.adjoin R { x } at hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy; obtain ⟨P, rfl⟩ := hy
    have b := P.natDegree_modByMonic_lt mon (show f ≠ 1 by intro e; simp [e] at deg)
    rw [deg] at b
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i => (P %ₘ f).coeff i.val, ?_⟩; change _ = aeval x P
    rw [← Polynomial.aeval_modByMonic_eq_self_of_root (q := f) root,
      Polynomial.aeval_eq_sum_range' b x, ← Fin.sum_univ_eq_sum_range]
  · apply Submodule.span_le.mpr; rintro y ⟨i, rfl⟩
    exact (Algebra.adjoin R { x }).pow_mem (Algebra.subset_adjoin rfl) _

private lemma isGen {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S] [Algebra R S]
    (B : Basis (Fin 3) R S) (x : S) :
    Algebra.adjoin R { x } = ⊤ ↔ IsUnit (B.det (fun i : Fin 3 => x ^ i.val)) := by
  let v := fun i : Fin 3 => x ^ i.val; let f := Fintype.linearCombination R v
  have mat (w : Fin 3 → R) : B.equivFun (f w) = (B.toMatrix v).mulVec w := by
    ext i
    simp [f, Fintype.linearCombination_apply, map_sum, Basis.equivFun_apply,
      Matrix.mulVec, dotProduct, Basis.toMatrix_apply, mul_comm]
  rw [← Subalgebra.toSubmodule_injective.eq_iff, span3 B, ←
    Fintype.range_linearCombination, show (⊤ : Subalgebra R S).toSubmodule = ⊤ from rfl,
    LinearMap.range_eq_top, Basis.det_apply, ← Matrix.isUnit_iff_isUnit_det, ←
    Matrix.mulVec_surjective_iff_isUnit]
  change Function.Surjective f ↔ _
  rw [show (B.toMatrix v).mulVec = B.equivFun ∘ f from funext (fun w => (mat w).symm)]
  constructor
  · intro sur; exact B.equivFun.surjective.comp sur
  · intro sur y; obtain ⟨w, hw⟩ := sur (B.equivFun y); exact ⟨w, B.equivFun.injective hw⟩

private lemma indexCount {K : Type*} [Field K] [NumberField K] (B : Basis (Fin 3) ℤ (𝓞 K))
    (t : 𝓞 K) (ht : ∀ i, B i = t ^ i.val) (rel : t ^ 3 - 3 * t + 1 = 0) (v : Fin 3 → ℤ)
    (hn : idxF (v 1) (v 2) ≠ 0) :
    Nat.card ((𝓞 K) ⧸ (Algebra.adjoin ℤ {eval3 t v}).toSubmodule) =
      (idxF (v 1) (v 2)).natAbs := by
  let x := eval3 t v; let w := fun i : Fin 3 => x ^ i.val
  let N := Submodule.span ℤ (Set.range w)
  have ds := matDet B t ht rel v
  have nz : (B.toMatrix w).det ≠ 0 :=
    (show (B.toMatrix w).det = idxF (v 1) (v 2) from ds) ▸ hn
  have li : LinearIndependent ℤ w := by
    apply LinearIndependent.of_comp B.equivFun.toLinearMap
    exact Matrix.linearIndependent_cols_of_det_ne_zero nz
  let C := Basis.span li
  have eq : ∀ i, (C i : 𝓞 K) = w i := fun i =>
    congrArg Subtype.val (Basis.span_apply li i)
  rw [span3 B]; have ii := Submodule.natAbs_det_basis_change B N C
  change _ = Nat.card ((𝓞 K) ⧸ N) at ii
  rw [← ii, show (Subtype.val ∘ C) = w from funext eq, ds]

private lemma modBasis {K : Type*} [Field K] [NumberField K] (B : Basis (Fin 3) ℤ (𝓞 K))
    (t : 𝓞 K) (ht : ∀ i, B i = t ^ i.val) (N : ℕ) [NeZero N] :
    let I := Ideal.span {(N : 𝓞 K)}
    let Q := 𝓞 K ⧸ I
    let r := Ideal.Quotient.mk I t
    ∃ _residueScalars : Algebra (ZMod N) Q,
      ∃ C : Basis (Fin 3) (ZMod N) Q, ∀ i, C i = r ^ i.val := by
  classical
  intro I Q r; let π := Ideal.Quotient.mk I; let J := Ideal.span {(N : ℤ)}
  let base := (Int.quotientSpanNatEquivZMod N).symm
  let h := Int.castRingHom Q
  have nzero : (N : Q) = 0 :=
    (map_natCast π N).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
  let qmap :=
    Ideal.Quotient.lift J h
      (by
        intro a ha; obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha; rw [hb, map_mul]
        change (↑(N : ℤ) : Q) * (b : Q) = 0; rw [Int.cast_natCast, nzero, zero_mul])
  let c := (qmap.comp base.toRingHom).toAlgebra
  let g (i : Fin 3) := r ^ i.val; let f := Fintype.linearCombination (ZMod N) g
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; let v := B.equivFun y
    refine ⟨fun i => (v i : ZMod N), ?_⟩; have eq := congrArg π ((B.sum_repr y).symm)
    change _ = π y; rw [eq, map_sum]; change (∑ i, ((v i : ℤ) : ZMod N) • g i) = _
    apply Fintype.sum_congr; intro i; rw [ht, map_zsmul, map_pow]
    simp only [Algebra.smul_def, g, map_intCast]; rfl
  have rank : finrank ℤ (𝓞 K) = 3 := by simpa using finrank_eq_card_basis B
  let _conductorNineInfiniteIntegers : Infinite (𝓞 K) :=
    Infinite.of_injective (Nat.cast : ℕ → 𝓞 K) Nat.cast_injective
  have card : Nat.card Q = N ^ 3 := by
    rw [← Ideal.absNorm_eq_natCard (I : Ideal (𝓞 K)), Ideal.absNorm_span_natCast, rank]
  let eq :=
    LinearEquiv.ofBijective f
      ((Nat.bijective_iff_surjective_and_card f).mpr
        ⟨sur, by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, card]⟩)
  let D := (Pi.basisFun (ZMod N) (Fin 3)).map eq
  exact
    ⟨c, D, fun i => by
      rw [show D i = eq ((Pi.basisFun (ZMod N) (Fin 3)) i) from Basis.map_apply ..,
        Pi.basisFun_apply]
      change f (Pi.single i 1) = _
      simp [f, Fintype.linearCombination_apply, g, Finset.sum_ite_eq', Pi.single_apply]⟩

private abbrev Gen (n : ℕ) :=
  { v : Fin 3 → ZMod n // IsUnit (idxF (v 1) (v 2)) }

private lemma canonicalCount {K : Type*} [Field K] [NumberField K]
    (B : Basis (Fin 3) ℤ (𝓞 K)) (t : 𝓞 K) (ht : ∀ i, B i = t ^ i.val)
    (rel : t ^ 3 - 3 * t + 1 = 0) (N : ℕ) [NeZero N] :
    let I := Ideal.span {(N : 𝓞 K)}
    let Q := 𝓞 K ⧸ I
    Nat.card { x : Q // Algebra.adjoin ℤ { x } = ⊤ } = Nat.card (Gen N) := by
  classical
  intro I Q; obtain ⟨c, C, hC⟩ := modBasis B t ht N
  let _conductorNineResidueAlgebra := c; let r := Ideal.Quotient.mk I t
  have rte : r ^ 3 - 3 * r + 1 = 0 := by
    simpa [r, map_ofNat] using congrArg (Ideal.Quotient.mk I) rel
  by_cases one : N = 1
  · subst N
    have z : Subsingleton Q := by
      change Subsingleton ((𝓞 K) ⧸ Ideal.span {((1 : ℕ) : 𝓞 K)})
      simp only [Nat.cast_one, Ideal.span_singleton_one]; infer_instance
    have all (x : Q) : Algebra.adjoin ℤ { x } = ⊤ := by
      ext y
      simp [Subsingleton.elim y 0]
    have e := Equiv.subtypeUnivEquiv all
    have f :=
      Equiv.subtypeUnivEquiv
        (fun v : Fin 3 → ZMod 1 =>
          show IsUnit (idxF (v 1) (v 2)) from isUnit_of_subsingleton _)
    rw [Nat.card_congr e, Nat.card_congr f]; simp [Nat.card_unique]
  · let _conductorNineResidueNontrivial : Nontrivial (ZMod N) :=
      ZMod.nontrivial_iff.mpr one
    have cmp (x : Q) : Algebra.adjoin ℤ { x } = ⊤ ↔ Algebra.adjoin (ZMod N) { x } = ⊤ := by
      have range (y : Q) :
        y ∈ Algebra.adjoin ℤ { x } ↔ y ∈ Algebra.adjoin (ZMod N) { x } := by
        constructor
        · intro h
          apply
            Algebra.adjoin_induction (p := fun a _ => a ∈ Algebra.adjoin (ZMod N) { x }) _
              _ _ _ h
          · intro a ha; exact Algebra.subset_adjoin ha
          · intro a; exact (Algebra.adjoin (ZMod N) _).intCast_mem a
          · intro _ _ _ _ a b; exact add_mem a b
          · intro _ _ _ _ a b; exact mul_mem a b
        · intro h
          apply
            Algebra.adjoin_induction (p := fun a _ => a ∈ Algebra.adjoin ℤ { x }) _ _ _ _
              h
          · intro a ha; exact Algebra.subset_adjoin ha
          · intro a; obtain ⟨v, rfl⟩ := ZMod.intCast_surjective a; rw [map_intCast]
            exact (Algebra.adjoin ℤ _).intCast_mem v
          · intro _ _ _ _ a b; exact add_mem a b
          · intro _ _ _ _ a b; exact mul_mem a b
      rw [_root_.eq_top_iff, _root_.eq_top_iff]
      exact ⟨fun h a ha => (range a).mp (h ha), fun h a ha => (range a).mpr (h ha)⟩
    apply Nat.card_congr; apply Equiv.symm
    apply Equiv.subtypeEquiv C.equivFun.symm.toEquiv; intro v
    change IsUnit (idxF (v 1) (v 2)) ↔ Algebra.adjoin ℤ {C.equivFun.symm v} = ⊤
    rw [cmp, coords C r hC, isGen C, matDet C r hC rte]

private lemma reduceCoprime (a b : ℕ) (co : a.Coprime b) :
    Nat.card (Gen (a * b)) = Nat.card (Gen a) * Nat.card (Gen b) := by
  let E := ZMod.chineseRemainder co
  let e : (Fin 3 → ZMod (a * b)) ≃ (Fin 3 → ZMod a) × (Fin 3 → ZMod b) :=
    (Equiv.piCongrRight fun _ => E.toEquiv).trans (Equiv.arrowProdEquivProdArrow ..)
  have h (v : Fin 3 → ZMod (a * b)) :
    IsUnit (idxF (v 1) (v 2)) ↔
      IsUnit (idxF ((e v).1 1) ((e v).1 2)) ∧ IsUnit (idxF ((e v).2 1) ((e v).2 2)) := by
    rw [← isUnit_map_iff E _]
    simp only [idxF, map_sub, map_pow, map_mul, map_add, map_ofNat, Prod.isUnit_iff]; rfl
  let pred (t : (Fin 3 → ZMod a) × (Fin 3 → ZMod b)) :=
    IsUnit (idxF (t.1 1) (t.1 2)) ∧ IsUnit (idxF (t.2 1) (t.2 2))
  let eq : Gen (a * b) ≃ Gen a × Gen b :=
    (Equiv.subtypeEquiv e (q := pred) (p := fun v => IsUnit (idxF (v 1) (v 2))) h).trans
      (show { t // pred t } ≃ Gen a × Gen b from
        ⟨fun t => (⟨t.val.1, t.property.1⟩, ⟨t.val.2, t.property.2⟩), fun t =>
          ⟨(t.1.val, t.2.val), t.1.property, t.2.property⟩, fun _ => rfl, fun _ => rfl⟩)
  exact (Nat.card_congr eq).trans (Nat.card_prod _ _)

private lemma productCount (N : ℕ) (np : 0 < N) :
    Nat.card (Gen N) = ∏ p ∈ N.primeFactors, Nat.card (Gen (p ^ N.factorization p)) := by
  have aux (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime) :
    Nat.card (Gen (∏ p ∈ S, p ^ N.factorization p)) =
      ∏ p ∈ S, Nat.card (Gen (p ^ N.factorization p)) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      rw [Nat.card_congr
          (Equiv.subtypeUnivEquiv
            (fun v : Fin 3 → ZMod 1 =>
              show IsUnit (idxF (v 1) (v 2)) from isUnit_of_subsingleton _))]
      simp
    | insert p S hn
      ih =>
      have pr q (h : q ∈ S) := prime q (Finset.mem_insert_of_mem h)
      have pp := prime p (Finset.mem_insert_self ..)
      simp only [Finset.prod_insert hn]
      rw [reduceCoprime _ _
          (Nat.Coprime.prod_right
            (fun q h =>
              (((Nat.coprime_primes pp (pr q h)).mpr
                        (ne_of_mem_of_not_mem h hn).symm).pow_left
                    _).pow_right
                _)),
        ih pr]
  simpa only [← Nat.prod_primeFactors_pow_factorization np.ne'] using
    aux N.primeFactors (fun _ => Nat.prime_of_mem_primeFactors)

private lemma liftCount (p k : ℕ) [Fact p.Prime] :
    Nat.card (Gen (p ^ (k + 1))) = p ^ (3 * k) * Nat.card (Gen p) := by
  classical
  let q := p ^ (k + 1)
  let r := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
  have surv := ZMod.castHom_surjective (dvd_pow_self p (Nat.succ_ne_zero k))
  have ker : Nat.card r.toAddMonoidHom.ker = p ^ k := by
    have h := AddSubgroup.card_ker_mul_card_of_surjective (f := r.toAddMonoidHom) surv
    rw [Nat.card_zmod, Nat.card_zmod] at h
    exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos (h.trans (pow_succ p k))
  have unit (x : ZMod q) : IsUnit x ↔ IsUnit (r x) := by
    have e : x = (x.val : ZMod q) := (ZMod.natCast_zmod_val x).symm
    conv_lhs => rw [e, ZMod.isUnit_iff_coprime]
    conv_rhs => rw [e, map_natCast, ZMod.isUnit_iff_coprime]
    exact Nat.coprime_pow_right_iff (Nat.succ_pos k) _ _
  let f (v : Fin 3 → ZMod q) (i : Fin 3) := r (v i)
  have mem (v : Fin 3 → ZMod q) :
    IsUnit (idxF (v 1) (v 2)) ↔ IsUnit (idxF (f v 1) (f v 2)) := by
    rw [unit]
    simp only [idxF, map_add, map_sub, map_mul, map_pow, map_ofNat, f]
  let g (v : Gen q) : Gen p := ⟨f v.val, (mem v.val).mp v.property⟩
  let fibers (b : Gen p) :
    { v : Gen q // g v = b } ≃ ((i : Fin 3) → { x : ZMod q // r x = b.val i }) :=
    { toFun := fun v i => ⟨v.val.val i, congrFun (congrArg Subtype.val v.property) i⟩
      invFun := fun t =>
        ⟨⟨fun i => (t i).val,
            (mem _).mpr
              (by
                have e : f (fun i => (t i).val) = b.val :=
                  funext (fun i => (t i).property)
                rw [e]; exact b.property)⟩,
          Subtype.ext (funext fun i => (t i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have card (b : Gen p) : Nat.card { v : Gen q // g v = b } = p ^ (3 * k) := by
    rw [Nat.card_congr (fibers b), Nat.card_pi]
    simp_rw [show ∀ i : Fin 3, Nat.card { x : ZMod q // r x = b.val i } = p ^ k from
        fun i =>
        (Nat.card_congr
              (AddMonoidHom.fiberEquivKerOfSurjective (f := r.toAddMonoidHom) surv
                (b.val i))).trans
          ker]
    simp [← pow_mul, mul_comm]
  rw [show Nat.card (Gen (p ^ (k + 1))) = Nat.card (Σ b : Gen p, { v : Gen q // g v = b })
      from Nat.card_congr (Equiv.sigmaFiberEquiv g).symm,
    Nat.card_sigma]
  simp only [card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
    Nat.card_eq_fintype_card]
  exact Nat.mul_comm ..

private lemma primeCount (p : ℕ) [Fact p.Prime] :
    Nat.card (Gen p) =
      p * ((p - 1) * (p + 1 - Nat.card { x : ZMod p // x ^ 3 - 3 * x + 1 = 0 })) := by
  classical
  let F := ZMod p; let T := { x : F // x ^ 3 - 3 * x + 1 ≠ 0 }
  let U := { x : F // x ≠ 0 }; let P := { b : F × F // idxF b.1 b.2 ≠ 0 }
  have vec : Gen p ≃ F × P :=
    { toFun := fun v => (v.val 0, ⟨(v.val 1, v.val 2), v.property.ne_zero⟩),
      invFun := fun a =>
        ⟨![a.1, a.2.val.1, a.2.val.2], isUnit_iff_ne_zero.mpr a.2.property⟩,
      left_inv := by intro v; apply Subtype.ext; funext i; fin_cases i <;> rfl,
      right_inv := fun _ => rfl }
  have rule {b c : F} (cn : c ≠ 0) : idxF b c ≠ 0 ↔ (b / c) ^ 3 - 3 * (b / c) + 1 ≠ 0 := by
    have eq : idxF b c = ((b / c) ^ 3 - 3 * (b / c) + 1) * c ^ 3 := by
      dsimp [idxF]
      field_simp
    rw [eq, mul_ne_zero_iff]; simp [cn]
  let f : U ⊕ (U × T) → P :=
    Sum.elim
      (fun b =>
        ⟨(b.val, 0), by
          change idxF b.val 0 ≠ 0
          simpa [idxF] using pow_ne_zero 3 b.property⟩)
      (fun t =>
        ⟨(t.2.val * t.1.val, t.1.val),
          (rule t.1.property).mpr
            (by rw [mul_div_cancel_right₀ _ t.1.property]; exact t.2.property)⟩)
  have bij : Function.Bijective f := by
    constructor
    · rintro (a | ⟨c, t⟩) (b | ⟨d, u⟩) eq
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun v : P => v.val.1) eq))
      · exact (d.property (congrArg (fun v : P => v.val.2) eq).symm).elim
      · exact (c.property (congrArg (fun v : P => v.val.2) eq)).elim
      · have e : c = d := Subtype.ext (congrArg (fun v : P => v.val.2) eq); subst d
        apply congrArg Sum.inr; apply congrArg (Prod.mk c); apply Subtype.ext
        exact mul_right_cancel₀ c.property (congrArg (fun v : P => v.val.1) eq)
    · rintro ⟨⟨b, c⟩, h⟩; by_cases e : c = 0
      · subst c; refine ⟨Sum.inl ⟨b, ?_⟩, rfl⟩; intro z; subst b
        exact h (by norm_num [idxF])
      · exact
          ⟨Sum.inr (⟨c, e⟩, ⟨b / c, (rule e).mp h⟩),
            Subtype.ext (Prod.ext (div_mul_cancel₀ _ e) rfl)⟩
  let d := Nat.card { x : F // x ^ 3 - 3 * x + 1 = 0 }
  have u : Nat.card U = p - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = (0 : F))]; simp [F]
  have t : Nat.card T = p - d := by
    rw [Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun x : F => x ^ 3 - 3 * x + 1 = 0), ZMod.card, ←
      Nat.card_eq_fintype_card]
  have le : d ≤ p := by
    exact
      (Nat.card_le_card_of_injective _
            (Subtype.val_injective (p := fun x : F => x ^ 3 - 3 * x + 1 = 0))).trans_eq
        (Nat.card_zmod p)
  rw [Nat.card_congr vec, Nat.card_prod, Nat.card_zmod, ←
    Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sum, Nat.card_prod, u, t]
  change _ = p * ((p - 1) * (p + 1 - d)); rw [show p + 1 - d = p - d + 1 by omega]; ring

private lemma cubeAtThree : ∀ x : ZMod 3, x ^ 3 - 3 * x + 1 = 0 ↔ x = 2 := by
  decide +kernel

private lemma modularRoots (p : ℕ) [Fact p.Prime] :
    Nat.card { x : ZMod p // x ^ 3 - 3 * x + 1 = 0 } =
      if p = 3 then 1 else if p % 9 = 1 ∨ p % 9 = 8 then 3 else 0 := by
  classical
  by_cases three : p = 3
  · subst p
    rw [ite_eq_left rfl,
      Nat.card_congr
        (Equiv.subtypeEquiv (Equiv.refl _) (q := fun x : ZMod 3 => x = 2) cubeAtThree)]
    simp
  rw [ite_eq_right three]; let F := ZMod p; let L := AlgebraicClosure F
  let i := algebraMap F L; have pn := (Fact.out : p.Prime)
  have n3 : (3 : F) ≠ 0 := fun h =>
    three
      ((Nat.prime_dvd_prime_iff_eq pn Nat.prime_three).mp
        ((ZMod.natCast_eq_zero_iff 3 p).mp h))
  let _conductorNineInvertible : NeZero (9 : L) :=
    ⟨by
      have n : (3 : L) ≠ 0 := by simpa only [map_ofNat, map_zero] using i.injective.ne n3
      rw [show (9 : L) = 3 * 3 by ring]; exact mul_ne_zero n n⟩
  have degΦ : (cyclotomic 9 L).natDegree ≠ 0 := by rw [natDegree_cyclotomic]; decide
  obtain ⟨z, root⟩ :=
    IsAlgClosed.exists_root (cyclotomic 9 L) (degree_ne_of_natDegree_ne degΦ)
  have hz : IsPrimitiveRoot z 9 := isRoot_cyclotomic_iff.mp root
  have nz := hz.ne_zero (by decide : 9 ≠ 0); let k : Fin 3 → ℕ := ![1, 2, 4]
  let x (j : Fin 3) := z ^ (k j) + (z ^ (k j))⁻¹
  have prim (j : Fin 3) : IsPrimitiveRoot (z ^ (k j)) 9 :=
    hz.pow_of_coprime _ (by fin_cases j <;> decide)
  have rel (j : Fin 3) : (x j) ^ 3 - 3 * x j + 1 = 0 := by
    let u := z ^ (k j); have h := prim j
    have e : (u ^ 3 - 1) * (u ^ 6 + u ^ 3 + 1) = 0 := by linear_combination h.pow_eq_one
    have v :=
      (mul_eq_zero.mp e).resolve_left
        (fun eq =>
          h.pow_ne_one_of_pos_of_lt (by decide : 3 ≠ 0) (by decide) (sub_eq_zero.mp eq))
    change (u + u⁻¹) ^ 3 - 3 * (u + u⁻¹) + 1 = 0; have u0 : u ≠ 0 := pow_ne_zero _ nz
    field_simp; linear_combination v
  have tr {a b : L} (an : a ≠ 0) (bn : b ≠ 0) : a + a⁻¹ = b + b⁻¹ ↔ a = b ∨ a * b = 1 := by
    constructor
    · intro h; field_simp at h
      apply
        (mul_eq_zero.mp (by linear_combination h : (a - b) * (a * b - 1) = 0)).imp
          sub_eq_zero.mp sub_eq_zero.mp
    · rintro (rfl | h)
      · rfl
      · field_simp; linear_combination (a - b) * h
  have inj : Function.Injective x := by
    intro j l he; rcases (tr (pow_ne_zero _ nz) (pow_ne_zero _ nz)).mp he with h | h
    · exact
        (show Function.Injective k by decide +kernel)
          (hz.pow_inj (by fin_cases j <;> decide) (by fin_cases l <;> decide) h)
    · rw [← pow_add, hz.pow_eq_one_iff_dvd] at h
      have bad : ∀ j l : Fin 3, ¬9 ∣ k j + k l := by decide +kernel
      exact (bad _ _ h).elim
  let f := cub L; have dg : f.natDegree = 3 := by dsimp [f, cub]; compute_degree!
  let roots := { y : L // f.IsRoot y }
  let em (j : Fin 3) : roots := ⟨x j, by simpa [f, cub, IsRoot] using rel j⟩
  have sub : Set.Finite {y : L | f.IsRoot y} :=
    (f.finite_setOfPred_isRoot (by intro e; rw [e, natDegree_zero] at dg; contradiction))
  let _conductorNineFiniteRoots : Finite roots := sub.to_subtype
  have cnt : Nat.card roots ≤ 3 := by
    rw [← dg]; convert f.ncard_rootSet_le L using 1
    rw [← Nat.card_coe_set_eq]; apply Nat.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl L); intro y
    rw [mem_rootSet_of_ne (by intro e; rw [e, natDegree_zero] at dg; contradiction)]
    simp [IsRoot]
  have onto : Function.Surjective em :=
    ((Nat.bijective_iff_injective_and_card em).mpr
        ⟨fun j l e => inj (congrArg Subtype.val e), by
          apply
            le_antisymm
              (Nat.card_le_card_of_injective _
                (fun j l e => inj (congrArg Subtype.val (e : em j = em l))))
              (by simpa using cnt)⟩).surjective
  have test (j : Fin 3) : x j ^ p = x j ↔ p % 9 = 1 ∨ p % 9 = 8 := by
    let u := z ^ (k j); have h := prim j; have un := pow_ne_zero (k j) nz
    change frobenius L p (u + u⁻¹) = u + u⁻¹ ↔ _; rw [map_add, map_inv₀]
    change u ^ p + (u ^ p)⁻¹ = u + u⁻¹ ↔ _; rw [tr (pow_ne_zero _ un) un]
    have modEq : u ^ (p % 9) = u ^ p := h.eq_orderOf ▸ pow_mod_orderOf u p
    rw [← modEq, ← pow_succ, h.pow_eq_one_iff_dvd]
    have one : u ^ (p % 9) = u ↔ p % 9 = 1 :=
      ⟨fun e => h.pow_inj (Nat.mod_lt _ (by decide)) (by decide) (by simpa using e),
        fun e => by rw [e, pow_one]⟩
    rw [one]; omega
  let T := { a : F // a ^ 3 - 3 * a + 1 = 0 }
  have mapRoot (a : T) : f.IsRoot (i a.val) := by
    simpa [IsRoot, f, cub, map_ofNat] using congrArg i a.property
  by_cases yes : p % 9 = 1 ∨ p % 9 = 8
  · rw [ite_eq_left yes]
    have lift (j : Fin 3) : ∃ v : F, i v = x j := by
      apply
        (Polynomial.splits_X_pow_char_sub_X F p).mem_range_of_isRoot
          (X_pow_sub_X_ne_zero pn.one_lt)
      simpa [IsRoot, sub_eq_zero] using (test j).mpr yes
    choose v hv using lift
    let g (j : Fin 3) : T :=
      ⟨v j,
        i.injective
          (by
            rw [map_add, map_sub, map_pow, map_mul, map_ofNat, map_one, map_zero, hv]
            exact rel _)⟩
    have sur : Function.Surjective g := by
      intro a
      obtain ⟨j, hj⟩ := onto ⟨i a.val, mapRoot a⟩
      exact ⟨j, Subtype.ext (i.injective ((hv j).trans (congrArg Subtype.val hj)))⟩
    exact
      (Nat.card_congr
            (Equiv.ofBijective g
                ⟨fun j l h =>
                  inj
                    ((hv j).symm.trans
                      ((congrArg (fun a : T => i a.val) h).trans (hv l))),
                  sur⟩).symm).trans
        (Nat.card_fin _)
  · rw [ite_eq_right yes]
    let _conductorNineNoRoots : IsEmpty T :=
      ⟨fun a => by
        obtain ⟨j, hj⟩ := onto ⟨i a.val, mapRoot a⟩; apply yes
        apply (test j).mp
        rw [show x j = i a.val from congrArg Subtype.val hj, ← map_pow, ZMod.pow_card]⟩
    exact Nat.card_of_isEmpty

private lemma notDegenerate (b c : ℤ) : idxF b c = 0 ↔ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have aux (n : ℕ) :
      ∀ (b c : ℤ), b.natAbs + c.natAbs = n → idxF b c = 0 → b = 0 ∧ c = 0 := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro b c size zero; by_cases both : b = 0 ∧ c = 0
        · exact both
        rename_i notBoth
        have mod2 : ∀ x y : ZMod 2, idxF x y = 0 → x = 0 ∧ y = 0 := by decide +kernel
        have z :=
          mod2 b c
            (by
              simpa only [idxF, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero,
                Int.coe_castRingHom] using congrArg (Int.castRingHom (ZMod 2)) zero)
        obtain ⟨r, er⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z.1
        obtain ⟨s, es⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z.2
        norm_num at er es; subst b c
        have red : idxF r s = 0 := by
          rw [show idxF (2 * r) (2 * s) = 8 * idxF r s by
          dsimp [idxF]; ring] at zero
          omega
        have small : r.natAbs + s.natAbs < n := by
          have pos : 0 < r.natAbs + s.natAbs := by
            by_contra h; have r0 : r.natAbs = 0 := by omega
            have s0 : s.natAbs = 0 := by omega
            exact
              both
                ⟨by rw [Int.natAbs_eq_zero.mp r0, mul_zero], by
                  rw [Int.natAbs_eq_zero.mp s0, mul_zero]⟩
          change (2 * r).natAbs + (2 * s).natAbs = n at size
          rw [Int.natAbs_mul, Int.natAbs_mul] at size
          change 2 * r.natAbs + 2 * s.natAbs = n at size; omega
        obtain ⟨rr, ss⟩ := ih _ small r s rfl red; simp [rr, ss]
    exact aux _ b c rfl h
  · rintro ⟨rfl, rfl⟩; simp [idxF]

/-- **Power generators of the cubic integer ring of conductor nine.**
Let $\alpha$ be a root of $x^3-3x+1$, so that $\mathbb Z[\alpha]$ is the ring of integers. For
$\theta=a+b\alpha+c\alpha^2$ with $(b,c)\ne(0,0)$, the index $[\mathbb Z[\alpha]:\mathbb Z[\theta]]$
is $|b^3-3bc^2+c^3|$, independent of $a$. The form vanishes only when $b=c=0$. Modulo every positive
integer $m$, the $\theta$ modulo $m$ that generate the ring modulo $m$ are counted exactly. At a
prime power the count depends on the number of root slopes, namely one at three, three at primes
congruent to one or minus one modulo nine, and zero at the other primes.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Exercise 6-1, p. 104, solution p. 156. The exercise asks for the full power order.
The index form and the enumeration at every modulus are derived here. -/
public theorem conductor_nine_cubic_index_form_and_modular_generators {K : Type*}
    [Field K] [NumberField K] (a : K) (root : a ^ 3 - 3 * a + 1 = 0)
    (gen : Algebra.adjoin ℚ { a } = ⊤) :
    ∃ (t : 𝓞 K) (B : Basis (Fin 3) ℤ (𝓞 K)),
      (t : K) = a ∧
        (∀ i, B i = t ^ i.val) ∧
          (∀ v : Fin 3 → ℤ,
              let x := B.equivFun.symm v
              let D := (v 1) ^ 3 - 3 * (v 1) * (v 2) ^ 2 + (v 2) ^ 3
              B.det (fun i : Fin 3 => x ^ i.val) = D ∧
                (D = 0 ↔ v 1 = 0 ∧ v 2 = 0) ∧
                  (D ≠ 0 →
                    Nat.card ((𝓞 K) ⧸ (Algebra.adjoin ℤ { x }).toSubmodule) = D.natAbs)) ∧
            ∀ N : ℕ,
              0 < N →
                let Q := 𝓞 K ⧸ Ideal.span {(N : 𝓞 K)}
                Nat.card { x : Q // Algebra.adjoin ℤ { x } = ⊤ } =
                  ∏ p ∈ N.primeFactors,
                    p ^ (3 * (N.factorization p - 1)) *
                      (p *
                        ((p - 1) *
                          (p + 1 -
                            (if p = 3 then 1
                            else if p % 9 = 1 ∨ p % 9 = 8 then 3 else 0)))) := by
  classical
  obtain ⟨t, B, r, ht⟩ := quadBase a root gen
  have rel : t ^ 3 - 3 * t + 1 = 0 := by
    apply RingOfIntegers.ext
    change (t : K) ^ 3 - 3 * (t : K) + 1 = 0; rw [r, root]
  refine ⟨t, B, r, ht, ?_, ?_⟩
  · intro v x D; dsimp only [x, D]; rw [coords B t ht]
    exact ⟨matDet B t ht rel v, notDegenerate _ _, indexCount B t ht rel v⟩
  · intro N np Q; let _conductorNinePositiveModulus : NeZero N := ⟨np.ne'⟩
    rw [canonicalCount B t ht rel N, productCount N np]; apply Finset.prod_congr rfl
    intro p hp
    let _conductorNineLocalPrime : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have kp : N.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    obtain ⟨k, eq⟩ := Nat.exists_eq_succ_of_ne_zero kp
    rw [eq, liftCount, primeCount, modularRoots]; simp


end NumberField
