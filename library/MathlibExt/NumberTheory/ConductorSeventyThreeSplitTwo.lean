/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Frobenius
import Mathlib.Tactic

/-!
# The octic Gaussian period at conductor 73

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Exercise 3.15.
-/
open NumberField Polynomial IntermediateField Module IsCyclotomicExtension
open scoped IntermediateField Pointwise
namespace IsCyclotomicExtension.Rat
private abbrev U :=
  (ZMod 73)ˣ

private def twoU : U :=
  ZMod.unitOfCoprime 2 (by decide)

private def hh (j : Fin 9) : ZMod 73 :=
  (2 : ZMod 73) ^ j.val

private noncomputable abbrev per {K : Type*} [Field K] (z : K) :=
  ∑ j : Fin 9, z ^ (hh j).val

private def elt (q : Fin 8) : ℤ :=
  ![1, 5, -17, -46, -136, 320, 512, 4096] q

private noncomputable abbrev oct (R : Type*) [CommRing R] : R[X] :=
  X ^ 8 + X ^ 7 + 5 * X ^ 6 - 17 * X ^ 5 - 46 * X ^ 4 - 136 * X ^ 3 + 320 * X ^ 2 +
      512 * X +
    4096

private noncomputable abbrev shiftP (R : Type*) [CommRing R] : R[X] :=
  X ^ 8 + 73 * X ^ 7 + 2336 * X ^ 6 + 42778 * X ^ 5 + 490049 * X ^ 4 + 3593717 * X ^ 3 +
        16462814 * X ^ 2 +
      43036712 * X +
    49116736

private lemma shiftedIrr : Irreducible (shiftP ℚ) := by
  let g := shiftP ℤ; have hm : g.Monic := by dsimp [g, shiftP]; monicity!
  have deg : g.natDegree = 8 := by dsimp [g, shiftP]; compute_degree!
  have pr : (Ideal.span {(73 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr (by norm_num)
  have ir : Irreducible g := by
    apply Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(73 : ℤ)}) pr
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; norm_num
    · intro n hn; have lt := Polynomial.coe_lt_degree.mp hn; rw [deg] at lt
      rw [Ideal.mem_span_singleton]
      interval_cases n <;> norm_num [g, shiftP, coeff_ofNat_mul, coeff_X]
    · rw [degree_eq_natDegree hm.ne_zero, deg]; decide
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [g, shiftP, coeff_ofNat_mul, coeff_X]
    · exact hm.isPrimitive
  simpa [g, shiftP] using
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp ir

private noncomputable def V {K : Type*} [Field K] (z : K) (c : ZMod 73 → ℤ) :=
  ∑ i : ZMod 73, (c i : K) * z ^ i.val

private def stepV (c : ZMod 73 → ℤ) (a : ℤ) (i : ZMod 73) :=
  (∑ j : Fin 9, c (i - hh j)) + (if i = 0 then a else 0)

private lemma stepEval {K : Type*} [Field K] {z : K} (h : IsPrimitiveRoot z 73)
    (c : ZMod 73 → ℤ) (a : ℤ) : V z (stepV c a) = V z c * per z + a := by
  classical
  have eq (i t : ZMod 73) : z ^ (i + t).val = z ^ i.val * z ^ t.val := by
    rw [ZMod.val_add, ← pow_add]
    simpa only [← h.eq_orderOf] using pow_mod_orderOf z (i.val + t.val)
  have shifted (t : ZMod 73) :
    ∑ i : ZMod 73, (c (i - t) : K) * z ^ i.val = V z c * z ^ t.val := by
    rw [V, Finset.sum_mul]; apply Fintype.sum_equiv (Equiv.subRight t); intro i
    change _ = (c (i - t) : K) * z ^ (i - t).val * z ^ t.val
    rw [mul_assoc, ← eq, sub_add_cancel]
  simp only [V, stepV, Int.cast_add, Int.cast_sum, Int.cast_ite, Int.cast_zero, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ZMod.val_zero, pow_zero, mul_one]
  rw [Finset.sum_comm]; simp_rw [shifted]; rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl

private def delta (i : ZMod 73) : ℤ :=
  if i = 0 then 1 else 0

private def orbitIndex (i : ZMod 73) : Fin 9 :=
  (![0, 1, 1, 2, 1, 3, 2, 3, 1, 4, 3, 5, 2, 6, 3, 5, 1, 7, 4, 2, 3, 5, 5, 2, 2, 8, 6, 8,
        3, 6, 5, 6, 1, 7, 7, 8, 4, 1, 2, 3, 3, 4, 5, 6, 5, 7, 2, 5, 2, 8, 8, 6, 6, 7, 8,
        1, 3, 4, 6, 7, 5, 8, 6, 7, 1, 4, 7, 8, 7, 4, 8, 4, 4] :
      Fin 73 → Fin 9)
    i

private def table : Fin 9 → Fin 9 → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![5, 2, 2, 2, 2, 0, 0, 2, 0], ![1, 15, 12, 14, 14, 12, 6, 8, 12],
    ![80, 94, 114, 112, 112, 100, 106, 94, 92],
    ![872, 904, 920, 952, 896, 968, 920, 904, 920],
    ![8384, 8256, 8384, 8256, 8256, 8384, 8384, 8256, 8256],
    ![74816, 74816, 74816, 74816, 74304, 74816, 74816, 74816, 74816],
    ![672832, 672832, 672832, 672832, 672832, 672832, 672832, 672832, 672832]]

private def row (k : Fin 9) (i : ZMod 73) :=
  table k (orbitIndex i)

private lemma polyRoot {K : Type*} [Field K] [CharZero K] {z : K}
    (h : IsPrimitiveRoot z 73) : aeval (per z) (oct ℚ) = 0 := by
  have init : row 0 = delta :=
    _root_.funext (by decide +kernel : ∀ t : ZMod 73, row 0 t = delta t)
  have last : row 8 = fun _ => 672832 :=
    _root_.funext (by decide +kernel : ∀ i : ZMod 73, row 8 i = 672832)
  have step (k : Fin 8) : V z (row k.succ) = V z (row k.castSucc) * per z + (elt k : K) := by
    have eq :=
      (by decide +kernel :
          ∀ (k : Fin 8) (i : ZMod 73), row k.succ i = stepV (row k.castSucc) (elt k) i)
        k
    rw [_root_.funext eq, stepEval h]
  have zero : V z (row 0) = 1 := by rw [init]; simp [V, delta, ite_mul]
  have endVal : V z (row 8) = 0 := by
    rw [last, V, ← Finset.mul_sum]
    have e : (∑ t : ZMod 73, z ^ t.val) = 0 := by
      change (∑ t : Fin 73, z ^ t.val) = 0
      rw [Fin.sum_univ_eq_sum_range]; exact h.geom_sum_eq_zero (by decide)
    rw [e, mul_zero]
  have e0 : V z (row 1) = V z (row 0) * per z + (1 : K) := by
    simpa only [show ((0 : Fin 8).succ : Fin 9) = 1 from rfl,
      show ((0 : Fin 8).castSucc : Fin 9) = 0 from rfl, show elt (0 : Fin 8) = 1 from rfl,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one] using step 0
  have e1 : V z (row 2) = V z (row 1) * per z + (5 : K) := by
    simpa only [show ((1 : Fin 8).succ : Fin 9) = 2 from rfl,
      show ((1 : Fin 8).castSucc : Fin 9) = 1 from rfl, show elt (1 : Fin 8) = 5 from rfl,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one] using step 1
  have e2 : V z (row 3) = V z (row 2) * per z + (-17 : K) := by
    simpa only [show ((2 : Fin 8).succ : Fin 9) = 3 from rfl,
      show ((2 : Fin 8).castSucc : Fin 9) = 2 from rfl,
      show elt (2 : Fin 8) = -17 from rfl, Int.cast_ofNat, Int.cast_neg,
      Int.cast_one] using step 2
  have e3 : V z (row 4) = V z (row 3) * per z + (-46 : K) := by
    simpa only [show ((3 : Fin 8).succ : Fin 9) = 4 from rfl,
      show ((3 : Fin 8).castSucc : Fin 9) = 3 from rfl,
      show elt (3 : Fin 8) = -46 from rfl, Int.cast_ofNat, Int.cast_neg,
      Int.cast_one] using step 3
  have e4 : V z (row 5) = V z (row 4) * per z + (-136 : K) := by
    simpa only [show ((4 : Fin 8).succ : Fin 9) = 5 from rfl,
      show ((4 : Fin 8).castSucc : Fin 9) = 4 from rfl,
      show elt (4 : Fin 8) = -136 from rfl, Int.cast_ofNat, Int.cast_neg,
      Int.cast_one] using step 4
  have e5 : V z (row 6) = V z (row 5) * per z + (320 : K) := by
    simpa only [show ((5 : Fin 8).succ : Fin 9) = 6 from rfl,
      show ((5 : Fin 8).castSucc : Fin 9) = 5 from rfl,
      show elt (5 : Fin 8) = 320 from rfl, Int.cast_ofNat, Int.cast_neg,
      Int.cast_one] using step 5
  have e6 : V z (row 7) = V z (row 6) * per z + (512 : K) := by
    simpa only [show ((6 : Fin 8).succ : Fin 9) = 7 from rfl,
      show ((6 : Fin 8).castSucc : Fin 9) = 6 from rfl,
      show elt (6 : Fin 8) = 512 from rfl, Int.cast_ofNat, Int.cast_neg,
      Int.cast_one] using step 6
  have e7 : V z (row 8) = V z (row 7) * per z + (4096 : K) := by
    simpa only [show ((7 : Fin 8).succ : Fin 9) = 8 from rfl,
      show ((7 : Fin 8).castSucc : Fin 9) = 7 from rfl,
      show elt (7 : Fin 8) = 4096 from rfl, Int.cast_ofNat, Int.cast_neg,
      Int.cast_one] using step 7
  simp only [oct, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X]
  linear_combination (norm := ring)
    endVal - e7 - per z * e6 - (per z) ^ 2 * e5 - (per z) ^ 3 * e4 - (per z) ^ 4 * e3 -
            (per z) ^ 5 * e2 -
          (per z) ^ 6 * e1 -
        (per z) ^ 7 * e0 -
      (per z) ^ 8 * zero

private lemma fieldDeg {K : Type*} [Field K] [CharZero K] {z : K}
    (hz : IsPrimitiveRoot z 73) :
    Module.finrank ℚ ℚ⟮per z⟯ = 8 ∧ minpoly ℚ (per z) = oct ℚ := by
  let b := per z; let c := b - 9; have val := polyRoot hz
  change aeval b (oct ℚ) = 0 at val
  have cm : (shiftP ℚ).Monic := by dsimp [shiftP]; monicity!
  have cd : (shiftP ℚ).natDegree = 8 := by dsimp [shiftP]; compute_degree!
  have ce : aeval c (shiftP ℚ) = 0 := by
    dsimp [c, shiftP]
    simp only [map_add, map_pow, map_mul, map_ofNat, aeval_X]
    simp only [oct, map_add, map_sub, map_pow, map_mul, map_ofNat, aeval_X] at val
    linear_combination val
  have mini := minpoly.eq_of_irreducible_of_monic shiftedIrr ce cm
  have ci : IsIntegral ℚ c := ⟨_, cm, ce⟩
  have bi : IsIntegral ℚ b := ⟨oct ℚ, by dsimp [oct]; monicity!, val⟩
  have eq : ℚ⟮b⟯ = ℚ⟮c⟯ := by
    apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
    · rw [show b = c + 9 by
      dsimp [c]; ring]
      exact add_mem (mem_adjoin_simple_self ℚ c) (_root_.natCast_mem ℚ⟮c⟯ 9)
    · exact sub_mem (mem_adjoin_simple_self ℚ b) (_root_.natCast_mem ℚ⟮b⟯ 9)
  have rank : Module.finrank ℚ ℚ⟮b⟯ = 8 := by rw [eq, adjoin.finrank ci, ← mini, cd]
  refine ⟨rank, ?_⟩
  exact
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic bi) (by dsimp [oct]; monicity!)
        (minpoly.dvd ℚ b val)
        (by rw [← adjoin.finrank bi, rank]; dsimp [oct]; compute_degree!)).symm

private noncomputable abbrev K :=
  CyclotomicField 73 ℚ

private local instance periodSeventyThreeCyclotomic :
    IsCyclotomicExtension { 73 } ℚ (CyclotomicField 73 ℚ) :=
  CyclotomicField.isCyclotomicExtension 73 ℚ

private noncomputable abbrev ζ : K :=
  zeta 73 ℚ K

private noncomputable abbrev gal : Gal(K/ℚ) ≃* U :=
  autEquivPow K (cyclotomic.irreducible_rat (by decide : 0 < 73))

private noncomputable abbrev σ₂ :=
  gal.symm twoU

private noncomputable abbrev H :=
  Subgroup.zpowers σ₂

private noncomputable abbrev E :=
  fixedField H

private lemma ordTwo : orderOf twoU = 9 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel); intro ℓ hp hd
  have l : ℓ = 3 := by
    have hv := Nat.le_of_dvd (by decide : 0 < 9) hd
    interval_cases ℓ <;> norm_num at *
  subst ℓ; decide +kernel

private lemma action (a : U) : gal.symm a ζ = ζ ^ (a : ZMod 73).val :=
  autEquivPow_symm_apply_zeta K (cyclotomic.irreducible_rat (by decide : 0 < 73)) a

private lemma aligned : ℚ⟮per ζ⟯ = E := by
  let g := IsCyclotomicExtension.isGalois { 73 } ℚ K
  have stable : σ₂ (per ζ) = per ζ := by
    let next : Fin 9 ≃ Fin 9 := Equiv.addRight 1
    have ex : ∀ i : Fin 9, (2 * (hh i).val) % 73 = (hh (next i)).val := by decide +kernel
    have ord := (zeta_spec 73 ℚ K).eq_orderOf; unfold per; rw [map_sum]
    simp_rw [map_pow, action, ← pow_mul]; change (∑ j : Fin 9, ζ ^ (2 * (hh j).val)) = _
    rw [← Equiv.sum_comp next (fun i => ζ ^ (hh i).val)]; apply Finset.sum_congr rfl
    intro i _; rw [← ex]
    simpa only [← ord] using (pow_mod_orderOf ζ (2 * (hh i).val)).symm
  have sigmaIn : σ₂ ∈ (ℚ⟮per ζ⟯).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]; let T := ℚ⟮per ζ⟯
    have eq : σ₂.toAlgHom.comp T.val = T.val := by
      apply IntermediateField.adjoin_algHom_ext ℚ; intro v hv
      obtain rfl := Set.mem_singleton_iff.mp hv; exact stable
    intro v hv; exact DFunLike.congr_fun eq (⟨v, hv⟩ : T)
  have incl : ℚ⟮per ζ⟯ ≤ E := by
    rw [← IsGalois.fixedField_fixingSubgroup ℚ⟮per ζ⟯]
    exact IntermediateField.fixedField_le (Subgroup.zpowers_le.mpr sigmaIn)
  have b := finrank_fixedField_eq_card H
  rw [Nat.card_zpowers, gal.symm.orderOf_eq, ordTwo] at b
  have deg := Module.finrank_mul_finrank ℚ E K
  rw [show Module.finrank ℚ K = 72 by
      rw [IsCyclotomicExtension.Rat.finrank 73]
      decide] at deg
  apply eq_of_le_of_finrank_le incl; rw [(fieldDeg (zeta_spec 73 ℚ K)).1]
  change Module.finrank ℚ E ≤ 8; change Module.finrank E K = 9 at b; rw [b] at deg; omega

private abbrev primeInt (p : ℕ) :=
  Ideal.span {(p : ℤ)}

private lemma frobOrder {T : Type*} [Field T] [NumberField T] [IsGalois ℚ T] (p : ℕ)
    [Fact p.Prime] (P : Ideal (𝓞 T)) [P.IsMaximal] [P.LiesOver (primeInt p)]
    (σ : Gal(T/ℚ)) (frob : IsArithFrobAt ℤ σ P) (unr : P.ramificationIdx ℤ = 1) :
    orderOf σ = P.inertiaDeg ℤ := by
  classical
  let G := Gal(T/ℚ); let q := primeInt p; have qm := Int.ideal_span_isMaximal_of_prime p
  let := Ideal.Quotient.field q; let := Ideal.Quotient.field P
  let := Fintype.ofEquiv (ZMod p) (Int.quotientSpanNatEquivZMod p).symm.toEquiv
  have nz : P ≠ ⊥ := by
    intro e
    have m : (p : 𝓞 T) ∈ P := by
      have a := (P.over_def q) ▸ (show (p : ℤ) ∈ q from Ideal.mem_span_singleton_self _)
      simpa [Ideal.under_def] using a
    rw [e, Ideal.mem_bot] at m; exact (Nat.cast_ne_zero.mpr (NeZero.ne p)) m
  let := Fintype.ofFinite (𝓞 T ⧸ P); let := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 T) ℚ T
  let g : MulAction.stabilizer G P := ⟨σ, frob.mem_stabilizer⟩
  let D := Ideal.Quotient.stabilizerHom P q G
  let b := FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ q) (𝓞 T ⧸ P)
  have eq : D g = b := by
    ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.stabilizerHom_apply]; have h := frob a; rw [← P.over_def q] at h
    exact (Ideal.Quotient.eq.mpr h).trans (by simp [b, Nat.card_eq_fintype_card])
  have card := Ideal.card_stabilizer_eq (G := G) q P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx q P G,
    Ideal.inertiaDegIn_eq_inertiaDeg q P G, unr, one_mul] at card
  have le1 : orderOf σ ∣ P.inertiaDeg ℤ := by
    rw [← card,
      show orderOf σ = orderOf g from
        (orderOf_injective _ (Subgroup.subtype_injective _) g)]
    apply orderOf_dvd_natCard
  have le2 := orderOf_map_dvd D g
  rw [eq, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, ←
    Ideal.inertiaDeg_eq_of_isMaximal q P, ←
    show orderOf σ = orderOf g from
      (orderOf_injective _ (Subgroup.subtype_injective _) g)] at le2
  exact Nat.dvd_antisymm le1 le2

private lemma eqP {Ω : Type*} [Field Ω] {N : ℕ} (hn : 0 < N) {z : Ω}
    (hz : IsPrimitiveRoot z N) (a b : ℕ) : z ^ a = z ^ b ↔ (a : ZMod N) = (b : ZMod N) := by
  let u := (hz.isUnit hn.ne').unit
  have p : IsPrimitiveRoot u N := IsPrimitiveRoot.coe_units_iff.mp hz
  rw [ZMod.natCast_eq_natCast_iff, p.eq_orderOf]; change (u : Ω) ^ a = (u : Ω) ^ b ↔ _
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
    pow_eq_pow_iff_modEq]

private lemma subfieldResidue (T : IntermediateField ℚ K) (p : ℕ) [Fact p.Prime]
    (P : Ideal (𝓞 T)) [P.IsMaximal] [P.LiesOver (primeInt p)] (cp : p.Coprime 73) :
    P.ramificationIdx ℤ = 1 ∧
      ∀ k : ℕ,
        P.inertiaDeg ℤ ∣ k ↔
          (gal.symm (ZMod.unitOfCoprime p cp)) ^ k ∈ T.fixingSubgroup := by
  classical
  let ab := IsCyclotomicExtension.isAbelianGalois { 73 } ℚ K
  have ae := IsAbelianGalois.tower_bot ℚ T K; let G := Gal(K/ℚ)
  let inv := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 K) ℚ K; let q := primeInt p
  have qm := Int.ideal_span_isMaximal_of_prime p; have pp := (Fact.out : p.Prime)
  let unit := ZMod.unitOfCoprime p cp
  obtain ⟨Q, mQ, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) P
  have tq : Q.LiesOver q := Ideal.LiesOver.trans Q P _
  have nz : Q ≠ ⊥ := by
    intro e; have h := Ideal.map_le_of_le_comap (Q.over_def q).le
    rw [e] at h; simp [q, primeInt, Ideal.map_span, NeZero.ne p] at h
  have r :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd (m := 73) p K Q
      (pp.coprime_iff_not_dvd.mp cp)
  rw [Ideal.ramificationIdx_tower (R := ℤ) P Q] at r
  have ur :=
    Nat.eq_one_of_dvd_one
      (r ▸ (dvd_mul_right (P.ramificationIdx ℤ) (Q.ramificationIdx (𝓞 T))))
  have ca : Nat.card (ℤ ⧸ q) = p :=
    (Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv).trans (Nat.card_zmod _)
  obtain ⟨σ, fσ⟩ := IsArithFrobAt.exists_of_isInvariant (R := ℤ) (G := G) (Q := Q)
  let τ := AlgEquiv.restrictNormalHom T σ
  have ξ := (zeta_spec 73 ℚ K).toInteger
  have nn : (73 : 𝓞 K) ∉ Q := by
    intro m
    have h : (73 : ℤ) ∈ q :=
      (Q.over_def q).symm ▸
        (show (73 : ℤ) ∈ Q.under ℤ by simpa [Ideal.under_def] using m)
    apply pp.coprime_iff_not_dvd.mp cp; exact_mod_cast Ideal.mem_span_singleton.mp h
  have act :=
    fσ.apply_of_pow_eq_one (zeta_spec 73 ℚ K).toInteger_isPrimitiveRoot.pow_eq_one nn
  rw [← Q.over_def q, ca] at act; have a : σ ζ = ζ ^ p := congrArg Subtype.val act
  have gu : gal σ = unit := by
    apply Units.ext
    rw [← ZMod.natCast_zmod_val (gal σ : ZMod 73)]; change _ = (p : ZMod 73)
    apply (eqP (by decide : 0 < 73) (zeta_spec 73 ℚ K) _ _).mp
    rw [← autEquivPow_spec K (cyclotomic.irreducible_rat (by decide)), a]
  have ft : IsArithFrobAt ℤ τ P := by
    intro x; have h := fσ (algebraMap (𝓞 T) (𝓞 K) x); rw [← Q.over_def q, ca] at h
    rw [← P.over_def q, ca]; rw [Q.over_def P]
    change algebraMap (𝓞 T) (𝓞 K) (τ • x - x ^ p) ∈ Q; rw [map_sub, map_pow]
    have natEq : algebraMap (𝓞 T) (𝓞 K) (τ • x) = σ • algebraMap (𝓞 T) (𝓞 K) x := by
      apply Subtype.ext; exact AlgEquiv.restrictNormal_commutes σ T (x : T)
    rwa [natEq]
  refine ⟨ur, fun k => ?_⟩; rw [← frobOrder p P τ ft ur, orderOf_dvd_iff_pow_eq_one]
  change
    (AlgEquiv.restrictNormalHom T σ) ^ k = 1 ↔ (gal.symm unit) ^ k ∈ T.fixingSubgroup
  rw [← map_pow, ← MonoidHom.mem_ker, T.restrictNormalHom_ker, ← gu, gal.symm_apply_apply]

private lemma residue (p : ℕ) [Fact p.Prime] (cp : p.Coprime 73) (P : Ideal (𝓞 E))
    [P.IsMaximal] [P.LiesOver (primeInt p)] :
    P.ramificationIdx ℤ = 1 ∧
      ∀ k : ℕ,
        P.inertiaDeg ℤ ∣ k ↔ (ZMod.unitOfCoprime p cp) ^ k ∈ Subgroup.zpowers twoU := by
  have g := isAbelianGalois { 73 } ℚ K; obtain ⟨ur, h⟩ := subfieldResidue E p P cp
  refine ⟨ur, fun k => ?_⟩; rw [h]; change _ ∈ (fixedField H).fixingSubgroup ↔ _
  rw [fixingSubgroup_fixedField]; constructor
  · rintro ⟨n, hn⟩
    exact
      ⟨n, by simpa only [map_zpow, map_pow, gal.apply_symm_apply] using congrArg gal hn⟩
  · rintro ⟨n, hn⟩
    exact
      ⟨n,
        gal.injective (by simpa only [map_zpow, map_pow, gal.apply_symm_apply] using hn)⟩

private lemma maxSplit :
    ∀ T : IntermediateField ℚ K,
      (∀ (P : Ideal (𝓞 T)) [P.IsMaximal] [P.LiesOver (primeInt 2)], P.inertiaDeg ℤ = 1) →
        T ≤ E := by
  classical
  intro T h; have qm := Int.ideal_span_isMaximal_of_prime 2
  obtain ⟨P, mP, lp⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 T) (primeInt 2)
  have eq := ((subfieldResidue T 2 P (by decide)).2 1).mp ((h P) ▸ dvd_rfl)
  rw [pow_one] at eq
  apply (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr
  exact Subgroup.zpowers_le.mpr eq

private lemma octRank : Module.finrank ℚ E = 8 := by
  rw [← aligned]
  exact (fieldDeg (zeta_spec 73 ℚ K)).1

private lemma numTwo : ((primeInt 2).primesOver (𝓞 E)).ncard = 8 := by
  classical
  let ab := isAbelianGalois { 73 } ℚ K; let ae := IsAbelianGalois.tower_bot ℚ E K
  let q := primeInt 2; have qm := Int.ideal_span_isMaximal_of_prime 2
  obtain ⟨P, mP, lp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) q
  let g := IsGaloisGroup.of_isFractionRing Gal(E/ℚ) ℤ (𝓞 E) ℚ E
  have deg : Module.finrank ℚ E = 8 := octRank
  have eq :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn q (𝓞 E) Gal(E/ℚ)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx q P Gal(E/ℚ),
    Ideal.inertiaDegIn_eq_inertiaDeg q P Gal(E/ℚ), IsGalois.card_aut_eq_finrank, deg,
    (residue 2 (by decide) P).1] at eq
  have one :=
    ((residue 2 (by decide) P).2 1).mpr (by rw [pow_one]; exact Subgroup.mem_zpowers _)
  have fd := Nat.eq_one_of_dvd_one one; simpa [fd] using eq

private lemma commonIndex (a : 𝓞 E) :
    2 ∣ (Algebra.adjoin ℤ ({ a } : Set (𝓞 E))).toSubmodule.toAddSubgroup.index := by
  classical
  let A := Algebra.adjoin ℤ ({ a } : Set (𝓞 E))
  have indexMul (b : 𝓞 E) : (A.toSubmodule.toAddSubgroup.index : 𝓞 E) * b ∈ A := by
    rw [← nsmul_eq_mul]; exact A.toSubmodule.toAddSubgroup.nsmul_index_mem b
  have idx : NumberField.RingOfIntegers.exponent a ∣ A.toSubmodule.toAddSubgroup.index := by
    rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton,
      NumberField.RingOfIntegers.exponent, Int.ideal_span_absNorm_eq_self]
    change _ ∈ Ideal.comap _ _; rw [Ideal.mem_comap, map_natCast, mem_conductor_iff]
    exact indexMul
  suffices 2 ∣ NumberField.RingOfIntegers.exponent a from this.trans idx; by_contra h
  let φ := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod h
  let f (P : (primeInt 2).primesOver (𝓞 E)) := (φ P).val.coeff 0
  have form (P : (primeInt 2).primesOver (𝓞 E)) : (φ P).val = X + C (f P) := by
    obtain ⟨p, hp, lp⟩ := P
    have mP : p.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal p (primeInt 2)
    have := lp; apply (NumberField.RingOfIntegers.monic_monicFactorsMod _).eq_X_add_C
    rw [← NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply h]
    apply Nat.eq_one_of_dvd_one; apply ((residue 2 (by decide) p).2 1).mpr; rw [pow_one]
    exact Subgroup.mem_zpowers _
  have inj : Function.Injective f := fun P Q eq =>
    φ.injective
      (Subtype.ext
        ((form P).trans ((congrArg (fun i : ZMod 2 => X + C i) eq).trans (form Q).symm)))
  have bd := Nat.card_le_card_of_injective f inj
  change ((primeInt 2).primesOver (𝓞 E)).ncard ≤ _ at bd
  rw [numTwo, Nat.card_zmod] at bd; omega

/-- **The largest subfield of the 73rd cyclotomic field in which two splits completely.** In the
field of seventy-third roots of unity, let $K$ be the fixed field of $\zeta\mapsto\zeta^2$, cyclic
of degree $8$; it is the largest subfield in which $2$ splits completely, and it is generated by
$\eta=\sum_{j=0}^{8}\zeta^{2^j}$. The residue degree of a prime $p\ne73$ is the order of its class
in the unit group modulo $73$ modulo the subgroup generated by two. All eight primes above two have
residue degree one, although the minimal polynomial of $\eta$ has repeated factors modulo $2$; two
divides the index of every integral power order of full rank.

Source: the correspondence with prescribed split primes is posed as an exercise in J. S.
Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), V, Exercise
3.15, pp. 160–161, with Milne’s solution to Exercise A-3 on pp. 270–271. The field of
conductor 73, its period polynomial and the index assertion are derived here.
-/
public theorem conductor_seventy_three_ray_field_with_two_split_completely :
    let L := CyclotomicField 73 ℚ
    haveI : IsCyclotomicExtension {73} ℚ L := CyclotomicField.isCyclotomicExtension 73 ℚ
    let z := zeta 73 ℚ L
    let η := ∑ j : Fin 9, z ^ (((2 : ZMod 73) ^ j.val).val)
    let s :=
      (IsCyclotomicExtension.autEquivPow L
            (cyclotomic.irreducible_rat (by decide : 0 < 73))).symm
        (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 73))
    let F := IntermediateField.fixedField (Subgroup.zpowers s)
    ℚ⟮η⟯ = F ∧
      Module.finrank ℚ F = 8 ∧
        IsCyclic Gal(F/ℚ) ∧
          minpoly ℚ η =
              X ^ 8 + X ^ 7 + 5 * X ^ 6 - 17 * X ^ 5 - 46 * X ^ 4 - 136 * X ^ 3 +
                    320 * X ^ 2 +
                  512 * X +
                4096 ∧
            (∀ T : IntermediateField ℚ L,
                (∀ (P : Ideal (𝓞 T)) [P.IsMaximal] [P.LiesOver (Ideal.span {(2 : ℤ)})],
                    P.inertiaDeg ℤ = 1) →
                  T ≤ F) ∧
              (∀ (p : ℕ) [Fact p.Prime] (hp : p.Coprime 73) (P : Ideal (𝓞 F))
                  [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})],
                  P.ramificationIdx ℤ = 1 ∧
                    ∀ k : ℕ,
                      P.inertiaDeg ℤ ∣ k ↔
                        (ZMod.unitOfCoprime p hp) ^ k ∈
                          Subgroup.zpowers
                            (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 73))) ∧
                ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 F)).ncard = 8 ∧
                  (∀ a : 𝓞 F,
                      2 ∣
                        (Algebra.adjoin ℤ
                            ({ a } : Set (𝓞 F))).toSubmodule.toAddSubgroup.index) ∧
                    (X ^ 8 + X ^ 7 + 5 * X ^ 6 - 17 * X ^ 5 - 46 * X ^ 4 - 136 * X ^ 3 +
                              320 * X ^ 2 +
                            512 * X +
                          4096 :
                        (ZMod 2)[X]) =
                      X ^ 5 * (X + 1) ^ 3 := by
  intro L z η s F; have g := isAbelianGalois { 73 } ℚ K
  have ge := IsAbelianGalois.tower_bot ℚ E K
  have pc : Fact (Nat.Prime 73) := ⟨by decide⟩
  let cyc : IsCyclic Gal(K/ℚ) :=
    isCyclic_of_surjective gal.symm.toMonoidHom gal.symm.surjective
  have cyclicE : IsCyclic Gal(E/ℚ) :=
    isCyclic_of_surjective (AlgEquiv.restrictNormalHom E)
      (AlgEquiv.restrictNormalHom_surjective K)
  refine
    ⟨aligned, octRank, cyclicE, (fieldDeg (zeta_spec 73 ℚ K)).2, maxSplit, residue,
      numTwo, commonIndex, ?_⟩
  have two : (2 : (ZMod 2)[X]) = 0 := by exact CharP.cast_eq_zero _ 2
  linear_combination
    (2048 * X ^ 0 + 256 * X + 160 * X ^ 2 - 68 * X ^ 3 - 23 * X ^ 4 - 9 * X ^ 5 + X ^ 6 -
        X ^ 7) *
      two


end IsCyclotomicExtension.Rat
