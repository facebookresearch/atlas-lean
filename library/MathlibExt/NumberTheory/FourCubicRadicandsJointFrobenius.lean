/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Frobenius
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Ideal.Int
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-!
# Simultaneous Frobenius patterns of four cubic radicals
-/

namespace NumberField
open Polynomial Module IntermediateField
open scoped IntermediateField
private noncomputable abbrev binom (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  X ^ 3 - C (n : R)

private instance fourCubicPrime31 : Fact (Nat.Prime 31) :=
  ⟨by decide⟩

private lemma twoIrr : Irreducible (binom ℚ 2) := by
  have mon : (binom ℤ 2).Monic := monic_X_pow_sub_C _ (by decide)
  have deg : (binom ℤ 2).natDegree = 3 := natDegree_X_pow_sub_C _
  have h : (binom ℤ 2).IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
    refine ⟨by rw [mon.leadingCoeff, Ideal.mem_span_singleton]; decide, ?_, ?_⟩
    · intro n hn; rw [deg] at hn
      interval_cases n <;>
        norm_num [binom, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [binom, coeff_sub, coeff_X_pow]
  have ir :=
    h.irreducible
      ((Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr (by norm_num))
      mon.isPrimitive (by omega)
  simpa only [binom, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, map_natCast, Polynomial.map_natCast] using
    (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp ir

private lemma localWitness : (∃ x : ℚ_[31], x ^ 3 = 2) ∧ ∀ y : ℚ_[31], y ^ 3 ≠ 5 := by
  let R := ℤ_[31]; let π : R →+* ZMod 31 := PadicInt.toZMod
  have unit (x : R) : π x ≠ 0 ↔ IsUnit x := by
    change ¬x ∈ RingHom.ker π ↔ _
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]; exact not_not
  let f := binom R 2
  have vf : π (f.eval 4) = 0 := by
    simp only [f, binom, eval_sub, eval_pow, eval_X, eval_natCast, map_sub, map_pow,
      map_natCast, map_ofNat]
    decide +kernel
  have vd : π (f.derivative.eval 4) ≠ 0 := by
    norm_num [f, binom, derivative_sub, derivative_X_pow, map_ofNat]; decide +kernel
  have hn := PadicInt.isUnit_iff.mp ((unit _).mp vd)
  have he : ‖f.eval 4‖ < 1 := PadicInt.not_isUnit_iff.mp (fun h => (unit _).mpr h vf)
  have test : ‖aeval (4 : R) f‖ < ‖aeval (4 : R) f.derivative‖ ^ 2 := by
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, hn, one_pow] using he
  obtain ⟨x, hx, -, -, -⟩ := hensels_lemma test
  refine ⟨⟨x, ?_⟩, ?_⟩
  · have e : x ^ 3 = 2 := by simpa [f, binom, sub_eq_zero, map_ofNat] using hx
    exact congrArg (fun y : ℤ_[31] => (y : ℚ_[31])) e
  · intro y h
    have hy : ‖y‖ ≤ 1 := by
      have n := congrArg norm h; rw [norm_pow] at n
      have m : ‖(5 : ℚ_[31])‖ ≤ 1 := PadicInt.norm_le_one (5 : ℤ_[31]); by_contra! gt
      nlinarith [pow_lt_pow_left₀ gt (by norm_num) (by decide : 3 ≠ 0)]
    let u : R := ⟨y, hy⟩; have e : u ^ 3 = 5 := Subtype.ext h; have b := congrArg π e
    rw [map_pow, map_ofNat] at b; exact (by decide +kernel : ∀ z : ZMod 31, z ^ 3 ≠ 5) _ b

private lemma radicalTower {T : Type*} [Field T] [CharZero T] (a b : T) (ha : a ^ 3 = 2)
    (hb : b ^ 3 = 5) :
    let A := ℚ⟮a⟯
    let B := A⟮b⟯
    finrank ℚ A = 3 ∧ finrank A B = 3 ∧ finrank ℚ B = 9 := by
  intro A B; obtain ⟨⟨r, hr⟩, no⟩ := localWitness
  have ev : aeval a (binom ℚ 2) = 0 := by simp [binom, ha]
  have mon : (binom ℚ 2).Monic := monic_X_pow_sub_C _ (by decide)
  have ia : IsIntegral ℚ a := ⟨_, mon, ev⟩
  have eq := minpoly.eq_of_irreducible_of_monic twoIrr ev mon
  have ad : finrank ℚ A = 3 := (adjoin.finrank ia).trans (eq ▸ natDegree_X_pow_sub_C _)
  let j : A →ₐ[ℚ] ℚ_[31] :=
    (AdjoinRoot.liftAlgHom (minpoly ℚ a) (Algebra.ofId ℚ ℚ_[31]) r
          (by rw [← eq]; simp [binom, hr])).comp
      (adjoinRootEquivAdjoin ℚ ia).symm.toAlgHom
  have n5 : ∀ u : A, u ^ 3 ≠ 5 := fun u h => no (j u) (by rw [← map_pow, h, map_ofNat])
  have ir : Irreducible (binom A 5) :=
    irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 3) n5
  have vb : aeval b (binom A 5) = 0 := by simp [binom, hb, map_ofNat]
  have mb : (binom A 5).Monic := monic_X_pow_sub_C _ (by decide)
  have ib : IsIntegral A b := ⟨_, mb, vb⟩
  have bd : finrank A B = 3 :=
    (adjoin.finrank ib).trans
      ((minpoly.eq_of_irreducible_of_monic ir vb mb).symm ▸ natDegree_X_pow_sub_C _)
  let _fourCubicFirstFree : Module.Free ℚ A :=
    Module.Free.of_basis (adjoin.powerBasis ia).basis
  let _fourCubicSecondFree : Module.Free A B :=
    Module.Free.of_basis (adjoin.powerBasis ib).basis
  have ranks := Module.finrank_mul_finrank ℚ A B
  rw [ad, bd] at ranks; exact ⟨ad, bd, ranks.symm⟩

private abbrev k :=
  ZMod 3

private abbrev Params :=
  k × k × kˣ

private noncomputable abbrev pol :=
  binom ℚ 2 * binom ℚ 5

private noncomputable abbrev E :=
  pol.SplittingField

private noncomputable abbrev G :=
  Gal(E/ℚ)

private noncomputable abbrev phase {F : Type*} [Field F] (z : F) (i : k) :=
  z ^ i.val

private lemma phaseInj {F : Type*} [Field F] {z : F} (prim : IsPrimitiveRoot z 3) :
    Function.Injective (phase z) := by
  intro i j h; apply ZMod.val_injective
  exact prim.pow_inj i.val_lt j.val_lt h

private lemma phaseAdd {F : Type*} [Field F] {z : F} (prim : IsPrimitiveRoot z 3)
    (i j : k) : phase z (i + j) = phase z i * phase z j := by
  change z ^ (i + j).val = z ^ i.val * z ^ j.val; rw [ZMod.val_add, ← pow_add]
  simpa only [← prim.eq_orderOf] using pow_mod_orderOf z (i.val + j.val)

private lemma phaseMul {F : Type*} [Field F] {z : F} (prim : IsPrimitiveRoot z 3)
    (i j : k) : phase z (i * j) = (phase z i) ^ j.val := by
  change z ^ (i * j).val = (z ^ i.val) ^ j.val; rw [ZMod.val_mul, ← pow_mul]
  simpa only [← prim.eq_orderOf] using pow_mod_orderOf z (i.val * j.val)

private lemma phaseRoot {F : Type*} [Field F] {z a x : F} (prim : IsPrimitiveRoot z 3)
    (an : a ≠ 0) (eq : x ^ 3 = a ^ 3) : ∃! i : k, phase z i * a = x := by
  have h : (x / a) ^ 3 = 1 := by rw [div_pow, eq, div_self (pow_ne_zero _ an)]
  obtain ⟨i, lt, hi⟩ := prim.eq_pow_of_pow_eq_one h
  have val : phase z (i : k) * a = x := by
    change z ^ (i : k).val * a = x
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt lt, hi, div_mul_cancel₀ _ an]
  exact ⟨i, val, fun j h => phaseInj prim (mul_right_cancel₀ an (h.trans val.symm))⟩

private lemma baseRoots : ∃ a b z : E, a ^ 3 = 2 ∧ b ^ 3 = 5 ∧ IsPrimitiveRoot z 3 := by
  classical
  let f := binom ℚ 2; let g := binom ℚ 5; let φ := algebraMap ℚ E
  have sp : ((f * g).map φ).Splits := SplittingField.splits pol
  have fn : (f.map φ) ≠ 0 :=
    Polynomial.map_ne_zero (monic_X_pow_sub_C _ (by decide : 3 ≠ 0)).ne_zero
  have gn : (g.map φ) ≠ 0 :=
    Polynomial.map_ne_zero (monic_X_pow_sub_C _ (by decide : 3 ≠ 0)).ne_zero
  rw [Polynomial.map_mul, Polynomial.splits_mul fn gn] at sp
  have card := card_rootSet_eq_natDegree twoIrr.separable sp.1
  rw [show (binom ℚ 2).natDegree = 3 from natDegree_X_pow_sub_C _] at card
  obtain ⟨x, y, diff⟩ :=
    Fintype.one_lt_card_iff.mp (show 1 < Fintype.card ((binom ℚ 2).rootSet E) by omega)
  have root (v : f.rootSet E) : v.val ^ 3 = 2 := by
    simpa [f, binom, map_ofNat, sub_eq_zero] using (mem_rootSet.mp v.property).2
  obtain ⟨b, hb⟩ :=
    sp.2.exists_eval_eq_zero
      (degree_ne_of_natDegree_ne
        (by
          rw [Polynomial.natDegree_map,
            show g.natDegree = 3 from natDegree_X_pow_sub_C _]
          decide))
  have b5 : b ^ 3 = 5 := by simpa [g, binom, map_ofNat, φ, sub_eq_zero] using hb
  have xn : x.val ≠ 0 := by intro t; have e := root x; rw [t] at e; norm_num at e
  let z := y.val / x.val
  have z3 : z ^ 3 = 1 := by
    rw [show z ^ 3 = y.val ^ 3 / x.val ^ 3 from div_pow .., root, root]; norm_num
  have nz : z ≠ 1 := fun h => diff (Subtype.ext ((div_eq_one_iff_eq xn).mp h).symm)
  have ord : orderOf z = 3 := orderOf_eq_prime z3 nz
  exact ⟨x.val, b, z, root x, b5, ord ▸ IsPrimitiveRoot.orderOf z⟩

private lemma minTwo {F : Type*} [Field F] [CharZero F] {z : F}
    (prim : IsPrimitiveRoot z 3) : finrank ℚ ℚ⟮z⟯ = 2 := by
  let f : ℚ[X] := X ^ 2 + X + 1; have n : f.natDegree = 2 := by unfold f; compute_degree!
  have m : f.Monic := by unfold f; monicity!
  have ir : Irreducible f := by
    rw [m.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    apply Multiset.eq_zero_of_forall_notMem; intro t rt
    have e := (mem_roots m.ne_zero).mp rt; change f.eval t = 0 at e; simp [f] at e
    nlinarith [sq_nonneg (2 * t + 1)]
  have z3 := prim.pow_eq_one; have ne : z ≠ 1 := prim.ne_one (by decide)
  have root : aeval z f = 0 := by
    simp only [f, map_one, map_add, aeval_X, map_pow]
    apply
      (mul_eq_zero.mp
            (show (z - 1) * (z ^ 2 + z + 1) = 0 by linear_combination z3)).resolve_left
        (sub_ne_zero.mpr ne)
  rw [adjoin.finrank (show IsIntegral ℚ z from ⟨f, m, root⟩), ←
    minpoly.eq_of_irreducible_of_monic ir root m, n]

private lemma affineGroup (a b z : E) (a3 : a ^ 3 = 2) (b3 : b ^ 3 = 5)
    (prim : IsPrimitiveRoot z 3) :
    finrank ℚ E = 18 ∧
      ∃ lab : G ≃ Params,
        (∀ σ : G,
            σ a = phase z (lab σ).1 * a ∧
              σ b = phase z (lab σ).2.1 * b ∧ σ z = phase z (lab σ).2.2.val) ∧
          ∀ σ τ : G,
            lab (σ * τ) =
              ((lab σ).1 + (lab σ).2.2.val * (lab τ).1,
                (lab σ).2.1 + (lab σ).2.2.val * (lab τ).2.1, (lab σ).2.2 * (lab τ).2.2) := by
  classical
  have an : a ≠ 0 := by rintro h; rw [h] at a3; norm_num at a3
  have bn : b ≠ 0 := by rintro h; rw [h] at b3; norm_num at b3
  have acts (x : E) (n : ℕ) (xn : x ≠ 0) (hx : x ^ 3 = n) (σ : G) :
    ∃! i : k, phase z i * x = σ x :=
    phaseRoot prim xn (by rw [← map_pow, hx, map_natCast])
  let u (σ : G) : k := ((acts a 2 an a3 σ).exists).choose
  let v (σ : G) : k := ((acts b 5 bn b3 σ).exists).choose; let s := prim.autToPow ℚ
  let label (σ : G) : Params := (u σ, v σ, s σ)
  have uval (σ : G) : σ a = phase z (u σ) * a :=
    ((acts a 2 an a3 σ).exists.choose_spec).symm
  have vval (σ : G) : σ b = phase z (v σ) * b :=
    ((acts b 5 bn b3 σ).exists.choose_spec).symm
  have sval (σ : G) : σ z = phase z (s σ).val := (prim.autToPow_spec ℚ σ).symm
  have actPhase (σ : G) (i : k) : σ (phase z i) = phase z ((s σ).val * i) := by
    rw [phaseMul prim]; change σ (z ^ i.val) = (phase z (s σ).val) ^ i.val
    rw [map_pow, sval]
  have inj : Function.Injective label := by
    intro σ τ eq; have h1 : u σ = u τ := congrArg Prod.fst eq
    have h2 : v σ = v τ := congrArg (fun c : Params => c.2.1) eq
    have h3 : s σ = s τ := congrArg (fun c : Params => c.2.2) eq
    apply Polynomial.Gal.ext; intro x hx; change (σ : E ≃ₐ[ℚ] E) x = (τ : E ≃ₐ[ℚ] E) x
    have r : x ^ 3 = 2 ∨ x ^ 3 = 5 := by
      simpa [pol, binom, map_ofNat, mul_eq_zero, sub_eq_zero] using
        (Polynomial.mem_rootSet.mp hx).2
    rcases r with ar | br
    · obtain ⟨i, hi, _⟩ := phaseRoot prim an (ar.trans a3.symm)
      rw [← hi, map_mul, map_mul, actPhase, actPhase, h3, uval σ, uval τ, h1]
    · obtain ⟨i, hi, _⟩ := phaseRoot prim bn (br.trans b3.symm)
      rw [← hi, map_mul, map_mul, actPhase, actPhase, h3, vval σ, vval τ, h2]
  have count : Nat.card Params = 18 := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_units, Nat.card_zmod]
  have _jointFrobGalois : IsGalois ℚ E := ⟨⟩; have gc := IsGalois.card_aut_eq_finrank ℚ E
  have le := Nat.card_le_card_of_injective label inj; rw [count, gc] at le
  let A := ℚ⟮a⟯; let B := A⟮b⟯; have nine := (radicalTower a b a3 b3).2.2
  have div9 := Module.finrank_dvd_finrank_right ℚ B E; change finrank ℚ B = 9 at nine
  rw [nine] at div9
  have div2 := Module.finrank_dvd_finrank_right ℚ ℚ⟮z⟯ E; rw [minTwo prim] at div2
  have pos := Module.finrank_pos (R := ℚ) (M := E)
  have dim : finrank ℚ E = 18 := by omega
  have bi : Function.Bijective label :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inj, by
        simpa only [← Nat.card_eq_fintype_card] using (gc.trans dim).trans count.symm⟩
  have comp (σ τ : G) (x : E) (xn : x ≠ 0) (t : G → k)
    (ht : ∀ g : G, g x = phase z (t g) * x) : t (σ * τ) = t σ + (s σ).val * t τ := by
    apply phaseInj prim; apply mul_right_cancel₀ xn
    rw [← ht, AlgEquiv.mul_apply, ht τ, map_mul, actPhase, ht σ, phaseAdd prim]; ring
  exact
    ⟨dim, Equiv.ofBijective label bi, fun σ => ⟨uval σ, vval σ, sval σ⟩, fun σ τ =>
      Prod.ext (comp σ τ a an u uval) (Prod.ext (comp σ τ b bn v vval) (map_mul s σ τ))⟩

private def rad : Fin 4 → ℕ :=
  ![2, 5, 10, 50]

private def linear (c : Params) : Fin 4 → k :=
  ![c.1, c.2.1, c.1 + c.2.1, c.1 + 2 * c.2.1]

private def lineAct (c : Params) (i : Fin 4) (j : k) : k :=
  linear c i + c.2.2.val * j

private def fixed (c : Params) (i : Fin 4) : ℕ :=
  (Finset.univ.filter (fun j : k => lineAct c i j = j)).card

private lemma counts :
    (Finset.univ.filter (fun c : Params => ∀ i, fixed c i = 3)).card = 1 ∧
      (∀ l : Fin 4,
          (Finset.univ.filter
                (fun c : Params =>
                  ∀ i : Fin 4, fixed c i = if i = l then 3 else 0)).card =
            2) ∧
        (Finset.univ.filter (fun c : Params => ∀ i, fixed c i = 1)).card = 9 ∧
          ∀ c : Params,
            (c.2.2 = 1 →
                ((∀ i, fixed c i = 3) ∨
                  ∃! l : Fin 4, ∀ i, fixed c i = if i = l then 3 else 0)) ∧
              (c.2.2 ≠ 1 → ∀ i, fixed c i = 1) :=
  by unfold ExistsUnique; decide +kernel

private noncomputable abbrev radical {F : Type*} [Field F] (a b : F) : Fin 4 → F :=
  ![a, b, a * b, a * b ^ 2]

private lemma radCube {F : Type*} [Field F] (a b : F) (ha : a ^ 3 = 2) (hb : b ^ 3 = 5)
    (i : Fin 4) : (radical a b i) ^ 3 = (rad i : F) := by
  fin_cases i
  · exact ha
  · exact hb
  · change (a * b) ^ 3 = 10; rw [mul_pow, ha, hb]; norm_num
  · change (a * b ^ 2) ^ 3 = 50; rw [mul_pow, ← pow_mul, pow_mul' b 2 3, ha, hb]; norm_num

private lemma radAct (a b z : E) (prim : IsPrimitiveRoot z 3) (σ : G) (c : Params)
    (ha : σ a = phase z c.1 * a) (hb : σ b = phase z c.2.1 * b)
    (hz : σ z = phase z c.2.2.val) (i : Fin 4) (j : k) :
    σ (phase z j * radical a b i) = phase z (lineAct c i j) * radical a b i := by
  have rt : σ (radical a b i) = phase z (linear c i) * radical a b i := by
    fin_cases i
    · exact ha
    · exact hb
    · change σ (a * b) = phase z (c.1 + c.2.1) * (a * b)
      rw [map_mul, ha, hb, phaseAdd prim]; ring
    · change σ (a * b ^ 2) = phase z (c.1 + 2 * c.2.1) * (a * b ^ 2)
      rw [two_mul, phaseAdd prim, phaseAdd prim, map_mul, map_pow, ha, hb]; ring
  rw [map_mul, rt,
    show σ (phase z j) = phase z (c.2.2.val * j) by
      rw [phaseMul prim]
      change σ (z ^ j.val) = _; rw [map_pow, hz],
    lineAct, phaseAdd prim]
  ring

private lemma frobFix {p : ℕ} [Fact p.Prime] {T : Type*} [Field T] [Algebra (ZMod p) T]
    (x : T) : x ^ p = x ↔ ∃ u : ZMod p, algebraMap (ZMod p) T u = x := by
  classical
  let g : T[X] := X ^ p - X; have pp := (Fact.out : Nat.Prime p)
  have deg : g.natDegree = p := natDegree_X_pow_sub_X pp.one_lt
  have nz : g ≠ 0 := by intro e; rw [e, natDegree_zero] at deg; exact pp.ne_zero deg.symm
  let u (a : ZMod p) : ↥g.roots.toFinset :=
    ⟨algebraMap _ _ a,
      Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (by simp [IsRoot.def, g, ← map_pow]))⟩
  have inj : Function.Injective u := fun _ _ e =>
    (algebraMap (ZMod p) T).injective (congrArg Subtype.val e)
  have ca := Fintype.card_le_of_injective u inj
  have up := g.roots.toFinset_card_le.trans (card_roots' g); rw [deg] at up
  rw [Fintype.card_coe, ZMod.card] at ca
  have onto :=
    ((Fintype.bijective_iff_injective_and_card u).mpr
        ⟨inj, by rw [ZMod.card, Fintype.card_coe]; omega⟩).2
  constructor
  · intro hx
    let t : ↥g.roots.toFinset :=
      ⟨x, Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (by simp [g, IsRoot.def, hx]))⟩
    obtain ⟨a, h⟩ := onto t; exact ⟨a, congrArg Subtype.val h⟩
  · rintro ⟨a, rfl⟩; rw [← map_pow, ZMod.pow_card]

private lemma rootCount {p : ℕ} [Fact p.Prime] {T : Type*} [Field T] [Algebra (ZMod p) T]
    (x z : T) (prim : IsPrimitiveRoot z 3) (n : ℕ) (xn : x ≠ 0) (xc : x ^ 3 = n)
    (f : k → k) (pow : ∀ j : k, (phase z j * x) ^ p = phase z (f j) * x) :
    ((binom (ZMod p) n).roots.toFinset.card) =
      (Finset.univ.filter (fun j : k => f j = j)).card := by
  classical
  let g := binom (ZMod p) n; let P := g.roots.toFinset
  let J := Finset.univ.filter (fun j : k => f j = j); let φ := algebraMap (ZMod p) T
  have nz : g ≠ 0 := (monic_X_pow_sub_C _ (by decide : 3 ≠ 0)).ne_zero
  have mem (y : ZMod p) : y ∈ P ↔ y ^ 3 = (n : ZMod p) := by
    change y ∈ g.roots.toFinset ↔ _; rw [Multiset.mem_toFinset, Polynomial.mem_roots nz]
    simp [IsRoot.def, g, binom, sub_eq_zero]
  have inj : Function.Injective (fun j : k => phase z j * x) := fun _ _ h =>
    phaseInj prim (mul_right_cancel₀ xn h)
  have eqv (y : P) : ∃ j : J, phase z j.val * x = φ y.val := by
    obtain ⟨j, h, -⟩ :=
      phaseRoot prim xn (x := φ y.val)
        (by rw [← map_pow, (mem _).mp y.property, map_natCast, xc])
    have eq : f j = j :=
      inj
        (by
          change phase z (f j) * x = phase z j * x
          rw [← pow, h, ← map_pow, ZMod.pow_card])
    exact ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩⟩, h⟩
  choose idx hi using eqv
  have bi : Function.Bijective idx := by
    constructor
    · intro y t h; exact Subtype.ext (φ.injective ((hi y).symm.trans (h ▸ hi t)))
    · intro j; have h := pow j.val; rw [(Finset.mem_filter.mp j.property).2] at h
      obtain ⟨y, hy⟩ := (frobFix _).mp h
      have py : y ∈ P :=
        (mem _).mpr
          (φ.injective
            (by
              rw [map_pow, hy, mul_pow,
                show (phase z j.val) ^ 3 = 1 by
                  change (z ^ j.val.val) ^ 3 = 1
                  rw [← pow_mul, pow_mul', prim.pow_eq_one, one_pow],
                one_mul, xc, map_natCast]))
      let y' : P := ⟨y, py⟩; exact ⟨y', Subtype.ext (inj ((hi y').trans hy))⟩
  exact
    (Fintype.card_coe P).symm.trans
      ((Fintype.card_congr (Equiv.ofBijective idx bi)).trans (Fintype.card_coe J))

private noncomputable abbrev qid (p : ℕ) : Ideal ℤ :=
  Ideal.span {(p : ℤ)}

private instance jointCubicNumberField : NumberField E :=
  NumberField.of_module_finite ℚ E

private lemma arithmetic (a b z : E) (a3 : a ^ 3 = 2) (b3 : b ^ 3 = 5)
    (prim : IsPrimitiveRoot z 3) (σ : G) (c : Params) (av : σ a = phase z c.1 * a)
    (bv : σ b = phase z c.2.1 * b) (zv : σ z = phase z c.2.2.val) (p : ℕ) [Fact p.Prime]
    (good : ¬p ∣ 30) (Q : Ideal (𝓞 E)) [Q.IsMaximal] [Q.LiesOver (qid p)]
    (frob : IsArithFrobAt ℤ σ Q) :
    c.2.2.val = (p : k) ∧
      ∀ i : Fin 4, (binom (ZMod p) (rad i)).roots.toFinset.card = fixed c i := by
  classical
  let T := 𝓞 E ⧸ Q; let _jointCubicResidualField : Field T := Ideal.Quotient.field Q
  let π := Ideal.Quotient.mk Q
  let q := qid p; let _jointCubicPrimeMaximal := Int.ideal_span_isMaximal_of_prime p
  let _jointCubicBaseResidualField := Ideal.Quotient.field q
  let e : ZMod p ≃+* ℤ ⧸ q := (Int.quotientSpanNatEquivZMod p).symm
  let emb : ZMod p →+* T := (algebraMap (ℤ ⧸ q) T).comp e.toRingHom
  let _jointCubicPrimeAlgebra : Algebra (ZMod p) T := emb.toAlgebra
  have act (u : 𝓞 E) : π (σ • u) = (π u) ^ p := by
    have h := frob u
    rw [← Q.over_def q] at h
    have card : Nat.card (ℤ ⧸ q) = p :=
      (Nat.card_congr e.symm.toEquiv).trans (Nat.card_zmod p)
    exact (Ideal.Quotient.eq.mpr h).trans (by rw [card, map_pow])
  have ii (v : E) (n : ℕ) (h : v ^ 3 = n) : IsIntegral ℤ v :=
    ⟨binom ℤ n, monic_X_pow_sub_C _ (by decide), by simp [binom, h]⟩
  let A : 𝓞 E := ⟨a, ii _ 2 a3⟩; let B : 𝓞 E := ⟨b, ii _ 5 b3⟩
  let Z : 𝓞 E := ⟨z, ii _ 1 (by simpa using prim.pow_eq_one)⟩
  have za : Z ^ 3 = 1 := Subtype.ext prim.pow_eq_one
  have no3 : (3 : T) ≠ 0 := fun h =>
    good
      (dvd_trans
        ((ZMod.natCast_eq_zero_iff 3 p).mp
          (emb.injective (by rw [map_natCast, map_zero]; exact h)))
        (by decide))
  have iz : IsPrimitiveRoot (π Z) 3 := by
    have eq : Z ^ 2 + Z + 1 = 0 :=
      Subtype.ext
        (by
          apply
            (mul_eq_zero.mp
                  (show (z - 1) * (z ^ 2 + z + 1) = 0 by
                    linear_combination prim.pow_eq_one)).resolve_left
              (sub_ne_zero.mpr (prim.ne_one (by decide))))
    have ne : π Z ≠ 1 := by
      intro h; have t := congrArg π eq
      rw [map_add, map_add, map_pow, map_one, map_zero, h] at t; apply no3
      linear_combination t
    have ord : orderOf (π Z) = 3 := orderOf_eq_prime (by rw [← map_pow, za, map_one]) ne
    exact ord ▸ IsPrimitiveRoot.orderOf _
  have nat (m : ℕ) : phase (π Z) (m : k) = (π Z) ^ m := by
    change (π Z) ^ (m : k).val = _
    rw [ZMod.val_natCast]; simpa only [← iz.eq_orderOf] using pow_mod_orderOf (π Z) m
  have ze : σ • Z = Z ^ c.2.2.val.val := Subtype.ext zv; have sign := act Z
  rw [ze, map_pow] at sign; refine ⟨phaseInj iz (sign.trans (nat p).symm), ?_⟩; intro i
  let u : 𝓞 E := ⟨radical a b i, ii _ _ (radCube a b a3 b3 i)⟩
  have uc : u ^ 3 = (rad i : 𝓞 E) := Subtype.ext (radCube a b a3 b3 i)
  have vc : (π u) ^ 3 = (rad i : T) := by rw [← map_pow, uc, map_natCast]
  have rd : rad i ∣ 30 ^ 2 := by fin_cases i <;> decide
  have no : ¬p ∣ rad i := fun h => good ((Fact.out : p.Prime).dvd_of_dvd_pow (h.trans rd))
  have nz : π u ≠ 0 := fun h =>
    no
      ((ZMod.natCast_eq_zero_iff ..).mp
        (emb.injective
          (by rw [map_natCast, map_zero, ← vc, h, zero_pow (by decide : 3 ≠ 0)])))
  apply rootCount (π u) (π Z) iz (rad i) nz vc (lineAct c i); intro j
  let v := Z ^ j.val * u
  have eq : σ • v = Z ^ (lineAct c i j).val * u :=
    Subtype.ext (radAct a b z prim σ c av bv zv i j)
  have h := act v; rw [eq, map_mul, map_pow] at h; change ((π Z) ^ j.val * π u) ^ p = _
  rw [← map_pow, ← map_mul]; exact h.symm

private lemma shape {p n : ℕ} [Fact p.Prime] (pn : ¬p ∣ n) (pt : ¬p ∣ 3) :
    let f := binom (ZMod p) n
    let c := f.roots.toFinset.card
    (c = 0 ↔ Irreducible f) ∧
      (c = 3 ↔ f.Splits) ∧
        (c = 1 →
          ∃ a : ZMod p,
            ∃ h : (ZMod p)[X],
              h.Monic ∧ h.natDegree = 2 ∧ Irreducible h ∧ f = (X - C a) * h) := by
  classical
  intro f c
  have sep : f.Separable :=
    separable_X_pow_sub_C' p 3 _ pt (fun h => pn ((ZMod.natCast_eq_zero_iff ..).mp h))
  have mon : f.Monic := monic_X_pow_sub_C _ (by decide)
  have deg : f.natDegree = 3 := natDegree_X_pow_sub_C _
  have eq : c = f.roots.card := Multiset.toFinset_card_of_nodup (nodup_roots sep)
  rw [eq]; refine ⟨?_, ?_, ?_⟩
  · rw [mon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.card_eq_zero]
  · rw [Polynomial.splits_iff_card_roots, deg]
  · intro one; obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp one
    have root : a ∈ f.roots := ha ▸ Multiset.mem_singleton_self _
    obtain ⟨h, hf⟩ := dvd_iff_isRoot.mpr ((mem_roots mon.ne_zero).mp root)
    have hn : h ≠ 0 := fun z => mon.ne_zero (by rw [hf, z, mul_zero])
    have lc := congrArg Polynomial.leadingCoeff hf
    rw [mon.leadingCoeff, leadingCoeff_mul, (monic_X_sub_C a).leadingCoeff,
      one_mul] at lc
    have hm : h.Monic := lc.symm
    have d := congrArg Polynomial.natDegree hf
    rw [deg, natDegree_mul (monic_X_sub_C a).ne_zero hn, natDegree_X_sub_C] at d
    have hd : h.natDegree = 2 := by omega
    refine
      ⟨a, h, hm, hd,
        (hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
          ?_,
        hf⟩
    rw [hf, roots_mul (mul_ne_zero (monic_X_sub_C a).ne_zero hn), roots_X_sub_C] at one
    simpa using one

private lemma someFrob (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 E)) [Q.IsMaximal]
    [Q.LiesOver (qid p)] : ∃ σ : G, IsArithFrobAt ℤ σ Q := by
  let _jointFrobGalois : IsGalois ℚ E := ⟨⟩
  let _jointFrobIntegralAction := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 E) ℚ E
  have nz : Q ≠ ⊥ := by
    intro h
    have m : (p : 𝓞 E) ∈ Q := by
      have x : (p : ℤ) ∈ Q.under ℤ :=
        (Q.over_def (qid p)) ▸ Ideal.mem_span_singleton_self _
      simpa [Ideal.under_def] using x
    rw [h, Ideal.mem_bot] at m
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) m
  let _jointFrobQuotFinite := Ideal.finiteQuotientOfFreeOfNeBot Q nz
  exact IsArithFrobAt.exists_of_isInvariant (R := ℤ) (G := G) (Q := Q)

/-- **Four cubic radicals detected by one Frobenius table.**
Take the cubics whose roots are cube roots of 2, 5, 10 and 50. Their common splitting field
over the rationals has degree 18. Its automorphisms have two translation coordinates modulo
three and one common multiplier, either one or minus one. The translations on the four sets
of roots are the first coordinate, the second, their sum, and the first plus twice the second.

Let p be a prime other than 2, 3 or 5. At every prime of the splitting field above p an
arithmetic Frobenius exists; its multiplier is p modulo three. When p is one modulo three,
either all four cubics split or exactly one splits and the others are irreducible. When p is
two modulo three, each cubic has one linear and one irreducible quadratic factor. Among the
18 automorphisms the all-split case occurs once, each choice of the only split cubic occurs
twice, and the four linear–quadratic factorizations occur together nine times. These are
finite group counts, not an assumption or assertion about analytic prime densities.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, Chapter VI, Example 3.7, p. 193, and Chapter V, Theorem 3.23, p. 164. The example
considers one cubic; the simultaneous table and its finite multiplicities are derived here.
-/
public theorem four_cubic_radicands_joint_frobenius :
    let F := ℚ
    let f : F[X] := (X ^ 3 - C 2) * (X ^ 3 - C 5)
    let L := f.SplittingField
    let k := ZMod 3
    let S := k × k × kˣ
    let N : Fin 4 → ℕ := ![2, 5, 10, 50]
    let t (s : S) : Fin 4 → k := ![s.1, s.2.1, s.1 + s.2.1, s.1 + 2 * s.2.1]
    let fixed (s : S) (i : Fin 4) :=
      (Finset.univ.filter (fun j : k => t s i + s.2.2.val * j = j)).card
    let _fourRadicalsNumberField : NumberField L := NumberField.of_module_finite ℚ L
    ∃ (a b z : L) (e : Gal(L/ℚ) ≃ S),
      a ^ 3 = 2 ∧
        b ^ 3 = 5 ∧
          IsPrimitiveRoot z 3 ∧
            finrank ℚ L = 18 ∧
              (∀ σ : Gal(L/ℚ),
                  σ a = z ^ (e σ).1.val * a ∧
                    σ b = z ^ (e σ).2.1.val * b ∧ σ z = z ^ (e σ).2.2.val.val) ∧
                (∀ σ τ : Gal(L/ℚ),
                    e (σ * τ) =
                      ((e σ).1 + (e σ).2.2.val * (e τ).1,
                        (e σ).2.1 + (e σ).2.2.val * (e τ).2.1, (e σ).2.2 * (e τ).2.2)) ∧
                  (Finset.univ.filter (fun s : S => ∀ i, fixed s i = 3)).card = 1 ∧
                    (∀ l : Fin 4,
                        (Finset.univ.filter
                              (fun s : S =>
                                ∀ i : Fin 4, fixed s i = if i = l then 3 else 0)).card =
                          2) ∧
                      (Finset.univ.filter (fun s : S => ∀ i, fixed s i = 1)).card = 9 ∧
                        ∀ (p : ℕ) [Fact p.Prime],
                          ¬p ∣ 30 →
                            ∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal]
                              [Q.LiesOver (Ideal.span {(p : ℤ)})],
                              (∃ σ : Gal(L/ℚ), IsArithFrobAt ℤ σ Q) ∧
                                ∀ σ : Gal(L/ℚ),
                                  IsArithFrobAt ℤ σ Q →
                                    let g (i : Fin 4) : Polynomial (ZMod p) :=
                                      (X : Polynomial (ZMod p)) ^ 3 -
                                        Polynomial.C (R := ZMod p) (N i : ZMod p)
                                    (e σ).2.2.val = (p : k) ∧
                                      (∀ i, (g i).roots.toFinset.card = fixed (e σ) i) ∧
                                        ((p : k) = 1 →
                                            ((∀ i, (g i).Splits) ∨
                                              ∃! l : Fin 4,
                                                (g l).Splits ∧
                                                  ∀ i : Fin 4,
                                                    i ≠ l → Irreducible (g i))) ∧
                                          ((p : k) = 2 →
                                            ∀ i,
                                              ∃ r : ZMod p,
                                                ∃ h : (ZMod p)[X],
                                                  h.Monic ∧
                                                    h.natDegree = 2 ∧
                                                      Irreducible h ∧
                                                        g i =
                                                          ((X : Polynomial (ZMod p)) -
                                                              C (R := ZMod p) r) *
                                                            h) := by
  classical
  intro F f L k₀ S N t fixed₀ _fourRadicalsNumberField
  obtain ⟨a, b, z, a3, b3, prim⟩ := baseRoots
  obtain ⟨d, e, axes, law⟩ := affineGroup a b z a3 b3 prim
  obtain ⟨all, each, neg, table⟩ := counts
  refine ⟨a, b, z, e, a3, b3, prim, d, axes, law, all, each, neg, ?_⟩
  intro p hp good Q hQ lies; refine ⟨someFrob p Q, ?_⟩; intro σ fr g
  obtain ⟨sig, val⟩ :=
    arithmetic a b z a3 b3 prim σ (e σ) (axes σ).1 (axes σ).2.1 (axes σ).2.2 p good Q fr
  have iff (i : Fin 4) :=
    shape (p := p) (n := rad i)
      (fun h =>
        good
          (hp.out.dvd_of_dvd_pow
            (h.trans (show rad i ∣ 30 ^ 2 by fin_cases i <;> decide))))
      (fun h => good (h.trans (by decide : 3 ∣ 30)))
  refine ⟨sig, val, ?_, ?_⟩
  · intro po; have s : (e σ).2.2 = 1 := Units.ext (sig.trans po)
    rcases (table (e σ)).1 s with every | unique
    · exact Or.inl (fun i => (iff i).2.1.mp ((val i).trans (every i)))
    · right; obtain ⟨l, yes, -⟩ := unique
      have sc : (g l).Splits := (iff l).2.1.mp ((val l).trans (by simpa using yes l))
      refine
        ⟨l, ⟨sc, fun i neq => (iff i).1.mp ((val i).trans (by simpa [neq] using yes i))⟩,
          ?_⟩
      intro j hj; by_contra neq; have eq : fixed (e σ) j = 0 := by simpa [neq] using yes j
      have tr : fixed (e σ) j = 3 := (val j).symm.trans ((iff j).2.1.mpr hj.1); omega
  · intro po i
    have ne : (e σ).2.2 ≠ 1 := fun h =>
      (by decide : (2 : k) ≠ 1) (po.symm.trans (sig.symm.trans (congrArg Units.val h)))
    exact (iff i).2.2 ((val i).trans ((table (e σ)).2 ne i))


end NumberField
