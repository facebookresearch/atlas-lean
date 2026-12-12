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
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Tactic

/-!
# The intermediate fields of two independent fifth radicals
-/

namespace NumberField
open Polynomial Module IntermediateField
open scoped IntermediateField
private noncomputable abbrev binom (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  X ^ 5 - C (n : R)

private instance jointFifthPrime41 : Fact (Nat.Prime 41) :=
  ⟨by decide⟩

private lemma threeIrr : Irreducible (binom ℚ 3) := by
  have mon : (binom ℤ 3).Monic := monic_X_pow_sub_C _ (by decide)
  have deg : (binom ℤ 3).natDegree = 5 := natDegree_X_pow_sub_C _
  have h : (binom ℤ 3).IsEisensteinAt (Ideal.span {(3 : ℤ)}) := by
    refine ⟨by rw [mon.leadingCoeff, Ideal.mem_span_singleton]; decide, ?_, ?_⟩
    · intro n hn; rw [deg] at hn
      interval_cases n <;>
        norm_num [binom, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [binom, coeff_sub, coeff_X_pow]
  have ir :=
    h.irreducible
      ((Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr (by norm_num))
      mon.isPrimitive (by omega)
  simpa only [binom, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, map_natCast, Polynomial.map_natCast] using
    (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp ir

private lemma localWitness : (∃ x : ℚ_[41], x ^ 5 = 3) ∧ ∀ y : ℚ_[41], y ^ 5 ≠ 7 := by
  let R := ℤ_[41]; let π : R →+* ZMod 41 := PadicInt.toZMod
  have unit (x : R) : π x ≠ 0 ↔ IsUnit x := by
    change ¬x ∈ RingHom.ker π ↔ _
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]; exact not_not
  let f := binom R 3
  have vf : π (f.eval 11) = 0 := by
    simp only [f, binom, eval_sub, eval_pow, eval_X, eval_natCast, map_sub, map_pow,
      map_natCast, map_ofNat]
    decide +kernel
  have vd : π (f.derivative.eval 11) ≠ 0 := by
    norm_num [f, binom, derivative_sub, derivative_X_pow, map_ofNat]; decide +kernel
  have hn := PadicInt.isUnit_iff.mp ((unit _).mp vd)
  have he : ‖f.eval 11‖ < 1 := PadicInt.not_isUnit_iff.mp (fun h => (unit _).mpr h vf)
  have test : ‖aeval (11 : R) f‖ < ‖aeval (11 : R) f.derivative‖ ^ 2 := by
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, hn, one_pow] using he
  obtain ⟨x, hx, -, -, -⟩ := hensels_lemma test
  refine ⟨⟨x, ?_⟩, ?_⟩
  · have e : x ^ 5 = 3 := by simpa [f, binom, sub_eq_zero, map_ofNat] using hx
    exact congrArg (fun y : ℤ_[41] => (y : ℚ_[41])) e
  · intro y h
    have hy : ‖y‖ ≤ 1 := by
      have n := congrArg norm h; rw [norm_pow] at n
      have m : ‖(7 : ℚ_[41])‖ ≤ 1 := PadicInt.norm_le_one (7 : ℤ_[41]); by_contra! gt
      nlinarith [pow_lt_pow_left₀ gt (by norm_num) (by decide : 5 ≠ 0)]
    let u : R := ⟨y, hy⟩; have e : u ^ 5 = 7 := Subtype.ext h; have b := congrArg π e
    rw [map_pow, map_ofNat] at b; exact (by decide +kernel : ∀ z : ZMod 41, z ^ 5 ≠ 7) _ b

private lemma radicalTower {T : Type*} [Field T] [CharZero T] (a b : T) (ha : a ^ 5 = 3)
    (hb : b ^ 5 = 7) :
    let A := ℚ⟮a⟯
    let B := A⟮b⟯
    finrank ℚ A = 5 ∧ finrank A B = 5 ∧ finrank ℚ B = 25 := by
  intro A B; obtain ⟨⟨r, hr⟩, no⟩ := localWitness
  have ev : aeval a (binom ℚ 3) = 0 := by simp [binom, ha]
  have mon : (binom ℚ 3).Monic := monic_X_pow_sub_C _ (by decide)
  have ia : IsIntegral ℚ a := ⟨_, mon, ev⟩
  have eq := minpoly.eq_of_irreducible_of_monic threeIrr ev mon
  have ad : finrank ℚ A = 5 := (adjoin.finrank ia).trans (eq ▸ natDegree_X_pow_sub_C _)
  let j : A →ₐ[ℚ] ℚ_[41] :=
    (AdjoinRoot.liftAlgHom (minpoly ℚ a) (Algebra.ofId ℚ ℚ_[41]) r
          (by rw [← eq]; simp [binom, hr])).comp
      (adjoinRootEquivAdjoin ℚ ia).symm.toAlgHom
  have n5 : ∀ u : A, u ^ 5 ≠ 7 := fun u h => no (j u) (by rw [← map_pow, h, map_ofNat])
  have ir : Irreducible (binom A 7) :=
    irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 5) n5
  have vb : aeval b (binom A 7) = 0 := by simp [binom, hb, map_ofNat]
  have mb : (binom A 7).Monic := monic_X_pow_sub_C _ (by decide)
  have ib : IsIntegral A b := ⟨_, mb, vb⟩
  have bd : finrank A B = 5 :=
    (adjoin.finrank ib).trans
      ((minpoly.eq_of_irreducible_of_monic ir vb mb).symm ▸ natDegree_X_pow_sub_C _)
  let _jointFifthFirstFree : Module.Free ℚ A :=
    Module.Free.of_basis (adjoin.powerBasis ia).basis
  let _jointFifthSecondFree : Module.Free A B :=
    Module.Free.of_basis (adjoin.powerBasis ib).basis
  have ranks := Module.finrank_mul_finrank ℚ A B
  rw [ad, bd] at ranks; exact ⟨ad, bd, ranks.symm⟩

private instance jointFifthFivePrime : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private abbrev k :=
  ZMod 5

private abbrev Params :=
  k × k × kˣ

private noncomputable abbrev pol :=
  binom ℚ 3 * binom ℚ 7

private noncomputable abbrev E :=
  pol.SplittingField

private noncomputable abbrev G :=
  Gal(E/ℚ)

private noncomputable abbrev phase {F : Type*} [Field F] (z : F) (i : k) :=
  z ^ i.val

private lemma phaseInj {F : Type*} [Field F] {z : F} (prim : IsPrimitiveRoot z 5) :
    Function.Injective (phase z) := by
  intro i j h; apply ZMod.val_injective
  exact prim.pow_inj i.val_lt j.val_lt h

private lemma phaseAdd {F : Type*} [Field F] {z : F} (prim : IsPrimitiveRoot z 5)
    (i j : k) : phase z (i + j) = phase z i * phase z j := by
  change z ^ (i + j).val = z ^ i.val * z ^ j.val; rw [ZMod.val_add, ← pow_add]
  simpa only [← prim.eq_orderOf] using pow_mod_orderOf z (i.val + j.val)

private lemma phaseMul {F : Type*} [Field F] {z : F} (prim : IsPrimitiveRoot z 5)
    (i j : k) : phase z (i * j) = (phase z i) ^ j.val := by
  change z ^ (i * j).val = (z ^ i.val) ^ j.val; rw [ZMod.val_mul, ← pow_mul]
  simpa only [← prim.eq_orderOf] using pow_mod_orderOf z (i.val * j.val)

private lemma phaseRoot {F : Type*} [Field F] {z a x : F} (prim : IsPrimitiveRoot z 5)
    (an : a ≠ 0) (eq : x ^ 5 = a ^ 5) : ∃! i : k, phase z i * a = x := by
  have h : (x / a) ^ 5 = 1 := by rw [div_pow, eq, div_self (pow_ne_zero _ an)]
  obtain ⟨i, lt, hi⟩ := prim.eq_pow_of_pow_eq_one h
  have val : phase z (i : k) * a = x := by
    change z ^ (i : k).val * a = x
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt lt, hi, div_mul_cancel₀ _ an]
  exact ⟨i, val, fun j h => phaseInj prim (mul_right_cancel₀ an (h.trans val.symm))⟩

private lemma baseRoots : ∃ a b z : E, a ^ 5 = 3 ∧ b ^ 5 = 7 ∧ IsPrimitiveRoot z 5 := by
  classical
  let f := binom ℚ 3; let g := binom ℚ 7; let φ := algebraMap ℚ E
  have sp : ((f * g).map φ).Splits := SplittingField.splits pol
  have fn : (f.map φ) ≠ 0 :=
    Polynomial.map_ne_zero (monic_X_pow_sub_C _ (by decide : 5 ≠ 0)).ne_zero
  have gn : (g.map φ) ≠ 0 :=
    Polynomial.map_ne_zero (monic_X_pow_sub_C _ (by decide : 5 ≠ 0)).ne_zero
  rw [Polynomial.map_mul, Polynomial.splits_mul fn gn] at sp
  have card := card_rootSet_eq_natDegree threeIrr.separable sp.1
  rw [show (binom ℚ 3).natDegree = 5 from natDegree_X_pow_sub_C _] at card
  obtain ⟨x, y, diff⟩ :=
    Fintype.one_lt_card_iff.mp (show 1 < Fintype.card ((binom ℚ 3).rootSet E) by omega)
  have root (v : f.rootSet E) : v.val ^ 5 = 3 := by
    simpa [f, binom, map_ofNat, sub_eq_zero] using (mem_rootSet.mp v.property).2
  obtain ⟨b, hb⟩ :=
    sp.2.exists_eval_eq_zero
      (degree_ne_of_natDegree_ne
        (by
          rw [Polynomial.natDegree_map,
            show g.natDegree = 5 from natDegree_X_pow_sub_C _]
          decide))
  have b5 : b ^ 5 = 7 := by simpa [g, binom, map_ofNat, φ, sub_eq_zero] using hb
  have xn : x.val ≠ 0 := by intro t; have e := root x; rw [t] at e; norm_num at e
  let z := y.val / x.val
  have z3 : z ^ 5 = 1 := by
    rw [show z ^ 5 = y.val ^ 5 / x.val ^ 5 from div_pow .., root, root]; norm_num
  have nz : z ≠ 1 := fun h => diff (Subtype.ext ((div_eq_one_iff_eq xn).mp h).symm)
  have ord : orderOf z = 5 := orderOf_eq_prime z3 nz
  exact ⟨x.val, b, z, root x, b5, ord ▸ IsPrimitiveRoot.orderOf z⟩

private lemma cycloRank {F : Type*} [Field F] [CharZero F] {z : F}
    (prim : IsPrimitiveRoot z 5) : finrank ℚ ℚ⟮z⟯ = 4 := by
  have ir := cyclotomic.irreducible_rat (by decide : 0 < 5)
  have integ : IsIntegral ℚ z := (prim.isIntegral (by decide : 0 < 5)).tower_top
  rw [adjoin.finrank integ, ← prim.minpoly_eq_cyclotomic_of_irreducible ir,
    natDegree_cyclotomic]
  decide

private lemma affineGroup (a b z : E) (a5 : a ^ 5 = 3) (b7 : b ^ 5 = 7)
    (prim : IsPrimitiveRoot z 5) :
    finrank ℚ E = 100 ∧
      ∃ lab : G ≃ Params,
        (∀ σ : G,
            σ a = phase z (lab σ).1 * a ∧
              σ b = phase z (lab σ).2.1 * b ∧ σ z = phase z (lab σ).2.2.val) ∧
          ∀ σ τ : G,
            lab (σ * τ) =
              ((lab σ).1 + (lab σ).2.2.val * (lab τ).1,
                (lab σ).2.1 + (lab σ).2.2.val * (lab τ).2.1, (lab σ).2.2 * (lab τ).2.2) := by
  classical
  have an : a ≠ 0 := by rintro h; rw [h] at a5; norm_num at a5
  have bn : b ≠ 0 := by rintro h; rw [h] at b7; norm_num at b7
  have acts (x : E) (n : ℕ) (xn : x ≠ 0) (hx : x ^ 5 = n) (σ : G) :
    ∃! i : k, phase z i * x = σ x :=
    phaseRoot prim xn (by rw [← map_pow, hx, map_natCast])
  let u (σ : G) : k := ((acts a 3 an a5 σ).exists).choose
  let v (σ : G) : k := ((acts b 7 bn b7 σ).exists).choose; let s := prim.autToPow ℚ
  let label (σ : G) : Params := (u σ, v σ, s σ)
  have uval (σ : G) : σ a = phase z (u σ) * a :=
    ((acts a 3 an a5 σ).exists.choose_spec).symm
  have vval (σ : G) : σ b = phase z (v σ) * b :=
    ((acts b 7 bn b7 σ).exists.choose_spec).symm
  have sval (σ : G) : σ z = phase z (s σ).val := (prim.autToPow_spec ℚ σ).symm
  have actPhase (σ : G) (i : k) : σ (phase z i) = phase z ((s σ).val * i) := by
    rw [phaseMul prim]; change σ (z ^ i.val) = (phase z (s σ).val) ^ i.val
    rw [map_pow, sval]
  have inj : Function.Injective label := by
    intro σ τ eq; have h1 : u σ = u τ := congrArg Prod.fst eq
    have h2 : v σ = v τ := congrArg (fun c : Params => c.2.1) eq
    have h3 : s σ = s τ := congrArg (fun c : Params => c.2.2) eq
    apply Polynomial.Gal.ext; intro x hx; change (σ : E ≃ₐ[ℚ] E) x = (τ : E ≃ₐ[ℚ] E) x
    have r : x ^ 5 = 3 ∨ x ^ 5 = 7 := by
      simpa [pol, binom, map_ofNat, mul_eq_zero, sub_eq_zero] using
        (Polynomial.mem_rootSet.mp hx).2
    rcases r with ar | br
    · obtain ⟨i, hi, _⟩ := phaseRoot prim an (ar.trans a5.symm)
      rw [← hi, map_mul, map_mul, actPhase, actPhase, h3, uval σ, uval τ, h1]
    · obtain ⟨i, hi, _⟩ := phaseRoot prim bn (br.trans b7.symm)
      rw [← hi, map_mul, map_mul, actPhase, actPhase, h3, vval σ, vval τ, h2]
  have count : Nat.card Params = 100 := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_units, Nat.card_zmod]
  have _jointFifthCensusGalois : IsGalois ℚ E := ⟨⟩
  have gc := IsGalois.card_aut_eq_finrank ℚ E
  have le := Nat.card_le_card_of_injective label inj; rw [count, gc] at le
  let A := ℚ⟮a⟯; let B := A⟮b⟯; have twfive := (radicalTower a b a5 b7).2.2
  have div9 := Module.finrank_dvd_finrank_right ℚ B E; change finrank ℚ B = 25 at twfive
  rw [twfive] at div9
  have div2 := Module.finrank_dvd_finrank_right ℚ ℚ⟮z⟯ E; rw [cycloRank prim] at div2
  have pos := Module.finrank_pos (R := ℚ) (M := E)
  have dim : finrank ℚ E = 100 := by omega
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

private abbrev V :=
  k × k

private def scale (r : k) (v : V) : V :=
  (r * v.1, r * v.2)

private def line (m : Fin 8) (v : V) : V :=
  if m.val = 0 then v
  else
    if m.val = 1 then 0
    else if m.val = 2 then (v.1, 0) else (0, v.2 - ((m.val - 3 : ℕ) : k) * v.1)

private lemma addLine (m : Fin 8) (v w : V) : line m (v + w) = line m v + line m w := by
  unfold line; split_ifs <;> ext <;> simp [mul_add]; ring

private lemma subLine (m : Fin 8) (v w : V) : line m (v - w) = line m v - line m w := by
  unfold line; split_ifs <;> ext <;> simp [mul_sub]; ring

private lemma scaleLine (m : Fin 8) (r : k) (v : V) :
    line m (scale r v) = scale r (line m v) := by
  unfold line
  split_ifs <;> ext <;> simp [scale]; ring

private lemma idemLine (m : Fin 8) (v : V) : line m (line m v) = line m v := by
  unfold line; split_ifs <;> simp

private lemma zeroLine (m : Fin 8) : line m 0 = 0 := by simp [line]

private lemma scaleClosed (W : AddSubgroup V) {v : V} (hv : v ∈ W) (r : k) :
    scale r v ∈ W := by
  rcases v with ⟨x, y⟩
  simpa only [scale, Prod.smul_mk, nsmul_eq_mul, ZMod.natCast_zmod_val] using
    W.nsmul_mem hv r.val

private lemma identifyLine (W : AddSubgroup V) :
    ∃ m : Fin 8, ∀ v : V, v ∈ W ↔ line m v = 0 := by
  classical
  have vertical {y : k} (hy : (0, y) ∈ W) (nz : y ≠ 0) : ∀ t : k, ((0, t) : V) ∈ W := by
    intro t; simpa [scale, nz, div_mul_cancel₀] using scaleClosed W hy (t / y)
  by_cases hx : ∃ v : V, v ∈ W ∧ v.1 ≠ 0
  · obtain ⟨⟨a, b⟩, hv, ne⟩ := hx; change a ≠ 0 at ne; let r := b / a
    have gen : ((1, r) : V) ∈ W := by
      simpa [scale, r, ne, div_eq_inv_mul] using scaleClosed W hv a⁻¹
    have pt (x : k) : ((x, x * r) : V) ∈ W := by simpa [scale] using scaleClosed W gen x
    by_cases hy : ∃ v : V, v ∈ W ∧ v.2 ≠ v.1 * r
    · obtain ⟨⟨x, y⟩, mem, bad⟩ := hy
      have vv : ((0, y - x * r) : V) ∈ W := by simpa using W.sub_mem mem (pt x)
      have all := vertical vv (sub_ne_zero.mpr bad)
      refine ⟨1, ?_⟩; rintro ⟨s, t⟩
      simp only [line, Fin.val_one, one_ne_zero, ite_false, ite_true]
      refine iff_true_intro ?_; convert W.add_mem (pt s) (all (t - s * r)) using 1
      ext <;> simp
    · let m : Fin 8 := ⟨r.val + 3, by have h := r.val_lt; omega⟩
      have ma : m.val ≠ 0 ∧ m.val ≠ 1 ∧ m.val ≠ 2 := by dsimp [m]; omega
      refine ⟨m, ?_⟩; rintro ⟨x, y⟩; simp only [line, ma.1, ma.2.1, ma.2.2, ite_false]
      change _ ↔ ((0, y - (((r.val + 3 - 3 : ℕ) : k)) * x) : V) = (0, 0)
      rw [Prod.mk.injEq]
      simp only [Nat.add_sub_cancel, ZMod.natCast_zmod_val, true_and, sub_eq_zero,
        mul_comm r x]
      exact ⟨fun h => by by_contra bad; exact hy ⟨(x, y), h, bad⟩, fun h => h ▸ pt x⟩
  · have only (v : V) (h : v ∈ W) : v.1 = 0 := by by_contra n; exact hx ⟨v, h, n⟩
    by_cases hy : ∃ y : k, ((0, y) : V) ∈ W ∧ y ≠ 0
    · obtain ⟨y, mem, ne⟩ := hy; refine ⟨2, ?_⟩; rintro ⟨x, t⟩
      change _ ↔ ((x, 0) : V) = (0, 0); simp only [Prod.mk.injEq, and_true]
      exact ⟨fun h => only _ h, fun h => h ▸ vertical mem ne t⟩
    · refine ⟨0, ?_⟩; rintro ⟨x, y⟩; change _ ↔ (x, y) = 0; constructor
      · intro h; have z : x = 0 := only _ h; subst x
        have s : y = 0 := by by_contra n; exact hy ⟨y, h, n⟩
        rw [s]; rfl
      · intro h; exact h ▸ W.zero_mem

private structure Aff where
  v : V
  r : kˣ
  deriving DecidableEq, Fintype

private lemma affext {a b : Aff} (v : a.v = b.v) (r : a.r = b.r) : a = b := by
  cases a
  cases b; congr

private def unitA : Aff :=
  ⟨0, 1⟩

private def times (a b : Aff) : Aff :=
  ⟨a.v + scale a.r b.v, a.r * b.r⟩

private def invert (a : Aff) : Aff :=
  ⟨scale (-(↑(a.r⁻¹) : k)) a.v, a.r⁻¹⟩

private instance jointFifthAffineGroup : Group Aff
    where
  one := unitA
  mul := times
  inv := invert
  one_mul a := by change times unitA a = a; apply affext <;> simp [times, unitA, scale]
  mul_one a := by change times a unitA = a; apply affext <;> simp [times, unitA, scale]
  mul_assoc a b
    c := by
    change times (times a b) c = times a (times b c); apply affext
    · apply Prod.ext <;> simp [times, scale, mul_add, mul_assoc, add_assoc]
    · exact mul_assoc ..
  inv_mul_cancel
    a := by
    change times (invert a) a = unitA; apply affext
    · apply Prod.ext <;>
        simp only [times, invert, scale, unitA, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
          Prod.snd_zero, neg_mul, neg_add_cancel]
    · exact inv_mul_cancel _

private def transV (x : V) : Aff :=
  ⟨x, 1⟩

private def scalarMap : Aff →* kˣ where
  toFun := Aff.r
  map_one' := rfl
  map_mul' := fun _ _ => rfl

private def kernelVec (H : Subgroup Aff) : AddSubgroup V
    where
  carrier := {x | transV x ∈ H}
  zero_mem' := H.one_mem
  add_mem' := by
    intro x y hx hy; have m : transV x * transV y ∈ H := H.mul_mem hx hy
    rwa [show transV x * transV y = transV (x + y) by
        change times _ _ = _
        apply affext <;> simp [times, transV, scale]] at
      m
  neg_mem' := by
    intro x hx; have m : (transV x)⁻¹ ∈ H := H.inv_mem hx
    rwa [show (transV x)⁻¹ = transV (-x) by
        change invert _ = _
        apply affext <;> simp [invert, transV, scale]; rfl] at
      m

private abbrev phaseSet (s : Fin 3) (r : kˣ) : Prop :=
  (if s = 0 then decide (r = 1) else if s = 1 then decide (r ^ 2 = 1) else true) = true

private lemma scalarTest :
    ∀ T : Finset kˣ,
      1 ∈ T →
        (∀ r ∈ T, ∀ z ∈ T, r * z ∈ T) → ∃ s : Fin 3, ∀ r : kˣ, r ∈ T ↔ phaseSet s r :=
  by decide +kernel

private lemma identifyScalar (R : Subgroup kˣ) :
    ∃ s : Fin 3, ∀ r : kˣ, r ∈ R ↔ phaseSet s r := by
  classical
  let S := Finset.univ.filter (fun r : kˣ => r ∈ R)
  have mem (r : kˣ) : r ∈ S ↔ r ∈ R := by simp [S]
  simpa only [mem] using
    scalarTest S ((mem _).mpr R.one_mem)
      (fun x hx y hy => (mem _).mpr (R.mul_mem ((mem _).mp hx) ((mem _).mp hy)))

private abbrev Raw :=
  Fin 8 × Fin 3 × V

private abbrev valid (c : Raw) : Prop :=
  line c.1 c.2.2 = c.2.2 ∧ (c.2.1 = 0 → c.2.2 = 0)

private abbrev Code :=
  { c : Raw // valid c }

private abbrev holds (c : Raw) (g : Aff) : Prop :=
  phaseSet c.2.1 g.r ∧ line c.1 g.v = scale (1 - (g.r : k)) c.2.2

private lemma scaleZero (r : k) : scale r 0 = 0 := by simp [scale]

private lemma zeroScale (v : V) : scale 0 v = 0 := by simp [scale]

private lemma scomp (a b : k) (v : V) : scale a (scale b v) = scale (a * b) v := by
  ext <;> simp [scale, mul_assoc]

private lemma splus (a b : k) (v : V) : scale a v + scale b v = scale (a + b) v := by
  ext <;> simp [scale, add_mul]

private lemma phaseOne : ∀ s : Fin 3, phaseSet s 1 := by decide

private lemma phaseMulOK :
    ∀ (s : Fin 3) (a b : kˣ), phaseSet s a → phaseSet s b → phaseSet s (a * b) := by
  decide +kernel

private lemma phaseInv : ∀ (s : Fin 3) (a : kˣ), phaseSet s a → phaseSet s a⁻¹ := by
  decide +kernel

private def catalog (c : Raw) : Subgroup Aff
    where
  carrier := {g | holds c g}
  one_mem' :=
    ⟨phaseOne _, by
      change line c.1 0 = scale (1 - 1) _
      rw [sub_self, zeroLine, zeroScale]⟩
  mul_mem' := by
    intro a b ha hb; change holds c a at ha; change holds c b at hb
    refine ⟨phaseMulOK _ _ _ ha.1 hb.1, ?_⟩
    change line _ (a.v + scale a.r b.v) = scale (1 - ↑(a.r * b.r)) _
    rw [addLine, scaleLine, ha.2, hb.2, scomp, splus, Units.val_mul]; congr 1; ring
  inv_mem' := by
    intro a ha; change holds c a at ha; refine ⟨phaseInv _ _ ha.1, ?_⟩
    change line _ (scale (-(↑(a.r⁻¹) : k)) a.v) = scale (1 - ↑(a.r⁻¹)) _
    rw [scaleLine, ha.2, scomp]; congr 1; rw [neg_mul, mul_sub, mul_one, Units.inv_mul]
    ring

private lemma sameFiber {H : Subgroup Aff} {g h : Aff} (eq : g.r = h.r) (hh : h ∈ H) :
    g ∈ H ↔ g.v - h.v ∈ kernelVec H := by
  have id : transV (g.v - h.v) * h = g := by
    apply affext
    · change g.v - h.v + scale 1 h.v = g.v
      rw [show scale 1 h.v = h.v by ext <;> simp [scale]]; abel
    · change 1 * h.r = g.r; simpa using eq.symm
  change _ ↔ transV (g.v - h.v) ∈ H; constructor
  · intro hg; have e := H.mul_mem hg (H.inv_mem hh); rwa [← id, mul_inv_cancel_right] at e
  · intro h'; exact id ▸ H.mul_mem h' hh

private lemma centerCondition (H : Subgroup Aff) (m : Fin 8)
    (ker : ∀ v, v ∈ kernelVec H ↔ line m v = 0) (a : Aff) (ha : a ∈ H)
    (ne : (a.r : k) ≠ 1) (g : Aff) (hg : g ∈ H) :
    line m g.v = scale (1 - (g.r : k)) (scale (1 - (a.r : k))⁻¹ (line m a.v)) := by
  have w :=
    (sameFiber (g := g * a) (h := a * g) (mul_comm g.r a.r) (H.mul_mem ha hg)).mp
      (H.mul_mem hg ha)
  have z := (ker _).mp w
  change line m ((g.v + scale g.r a.v) - (a.v + scale a.r g.v)) = 0 at z
  rw [subLine, addLine, addLine, scaleLine, scaleLine] at z
  have nz : 1 - (a.r : k) ≠ 0 := sub_ne_zero.mpr ne.symm
  apply Prod.ext <;> dsimp [scale] <;> field_simp
  · have eq := congrArg Prod.fst z
    change
      (line m g.v).1 + g.r.val * (line m a.v).1 -
          ((line m a.v).1 + a.r.val * (line m g.v).1) =
        0 at eq
    linear_combination eq
  · have eq := congrArg Prod.snd z
    change
      (line m g.v).2 + g.r.val * (line m a.v).2 -
          ((line m a.v).2 + a.r.val * (line m g.v).2) =
        0 at eq
    linear_combination eq

private lemma represents (H : Subgroup Aff) : ∃ c : Code, catalog c.val = H := by
  obtain ⟨m, ker⟩ := identifyLine (kernelVec H)
  obtain ⟨s, phase⟩ := identifyScalar (H.map scalarMap)
  have rq (g : Aff) (hg : g ∈ H) : phaseSet s g.r := (phase _).mp ⟨g, hg, rfl⟩
  have finish (v : V) (fix : line m v = v) (canon : s = 0 → v = 0)
    (key : ∀ g ∈ H, line m g.v = scale (1 - g.r.val) v) : ∃ c : Code, catalog c.val = H := by
    refine ⟨⟨(m, s, v), fix, canon⟩, ?_⟩; ext g
    change (phaseSet s g.r ∧ line m g.v = scale (1 - g.r.val) v) ↔ g ∈ H; constructor
    · rintro ⟨hr, e⟩; obtain ⟨h, hh, eq⟩ := (phase _).mpr hr; change h.r = g.r at eq
      apply (sameFiber eq.symm hh).mpr; apply (ker _).mpr
      rw [subLine, e, key _ hh, eq, sub_self]
    · intro hg; exact ⟨rq g hg, key g hg⟩
  by_cases base : s = 0
  · refine finish 0 (zeroLine m) (fun _ => rfl) ?_; intro g hg
    have r : g.r = 1 := by simpa [base, phaseSet] using rq g hg
    rw [scaleZero]; apply (ker _).mp; change transV g.v ∈ H
    rwa [show transV g.v = g from affext rfl r.symm]
  · have h : phaseSet s (-1) :=
      (by decide +kernel : ∀ i : Fin 3, i ≠ 0 → phaseSet i (-1)) s base
    obtain ⟨a, ha, eq⟩ := (phase _).mpr h; change a.r = -1 at eq
    have ne : (a.r : k) ≠ 1 := by rw [eq]; decide
    exact
      finish _ (by rw [scaleLine, idemLine]) (fun contra => (base contra).elim)
        (centerCondition H m ker a ha ne)

private lemma linesSeparate :
    ∀ i j : Fin 8, (∀ v : V, line i v = 0 ↔ line j v = 0) → i = j := by decide +kernel

private lemma phasesSeparate :
    ∀ i j : Fin 3, (∀ r : kˣ, phaseSet i r ↔ phaseSet j r) → i = j := by decide +kernel

private lemma observable (c : Code) (r : kˣ) :
    phaseSet c.val.2.1 r ↔ ∃ g ∈ catalog c.val, g.r = r := by
  constructor
  · intro h
    exact
      ⟨⟨scale (1 - r.val) c.val.2.2, r⟩,
        ⟨h, by change line _ (scale _ _) = _; rw [scaleLine, c.prop.1]⟩, rfl⟩
  · rintro ⟨g, h, rfl⟩; exact h.1

private lemma extractLine (c : Raw) (v : V) : transV v ∈ catalog c ↔ line c.1 v = 0 := by
  change (phaseSet _ 1 ∧ line _ v = scale (1 - 1) _) ↔ _
  rw [sub_self, zeroScale, and_iff_right (phaseOne _)]

private lemma extract (a b : Code) (eq : catalog a.val = catalog b.val) :
    a.val.1 = b.val.1 ∧ a.val.2.1 = b.val.2.1 := by
  exact
    ⟨linesSeparate _ _ (fun v => by rw [← extractLine a.val, ← extractLine b.val, eq]),
      phasesSeparate _ _ (fun r => by rw [observable a, observable b, eq])⟩

private noncomputable def codeEquiv : Code ≃ Subgroup Aff :=
  Equiv.ofBijective (fun c => catalog c.val)
    ⟨by
      intro a b he; change catalog a.val = catalog b.val at he
      obtain ⟨u, s⟩ := extract _ _ he; apply Subtype.ext; apply Prod.ext u
      apply Prod.ext s
      by_cases id : a.val.2.1 = 0
      · rw [a.prop.2 id, b.prop.2 (s ▸ id)]
      · have h : phaseSet a.val.2.1 (-1) :=
          (by decide +kernel : ∀ i : Fin 3, i ≠ 0 → phaseSet i (-1)) _ id
        obtain ⟨g, hg, eq⟩ := (observable a _).mp h
        have gh : g ∈ catalog b.val := he ▸ hg
        have v := hg.2; rw [u, gh.2, eq] at v
        have nz : (1 - ((-1 : kˣ) : k)) ≠ 0 := by decide
        exact
          Prod.ext (mul_left_cancel₀ nz (congrArg Prod.fst v).symm)
            (mul_left_cancel₀ nz (congrArg Prod.snd v).symm),
      represents⟩

private abbrev kind (c : Code) : Fin 8 × Fin 3 :=
  (c.val.1, c.val.2.1)

private def ordK (m : Fin 8) : ℕ :=
  if m = 0 then 1 else if m = 1 then 25 else 5

private def ordS (s : Fin 3) : ℕ :=
  if s = 0 then 1 else if s = 1 then 2 else 4

private def idx (c : Code) : ℕ :=
  100 / (ordK c.val.1 * ordS c.val.2.1)

private lemma computeIndex (c : Code) : (catalog c.val).index = idx c := by
  let m := c.val.1; let s := c.val.2.1; let z := c.val.2.2
  let e : ↥(catalog c.val) ≃ { v : V // line m v = 0 } × { r : kˣ // phaseSet s r } :=
    { toFun := fun g =>
        (⟨g.val.v - scale (1 - g.val.r.val) z, by
            rw [subLine, scaleLine, c.prop.1, g.prop.2, sub_self]⟩,
          ⟨g.val.r, g.prop.1⟩)
      invFun := fun ⟨v, r⟩ =>
        ⟨⟨v.val + scale (1 - r.val.val) z, r.val⟩, r.prop, by
          change line m (v.val + scale (1 - r.val.val) z) = _
          rw [addLine, v.prop, zero_add, scaleLine, c.prop.1]⟩
      left_inv := fun g => Subtype.ext (affext (sub_add_cancel ..) rfl)
      right_inv := by
        rintro ⟨v, r⟩
        exact Prod.ext (Subtype.ext (add_sub_cancel_right ..)) rfl }
  have kernelCount :
    ∀ i : Fin 8, (Finset.univ.filter (fun v : V => line i v = 0)).card = ordK i := by
    decide +kernel
  have phaseCount :
    ∀ i : Fin 3, (Finset.univ.filter (fun r : kˣ => phaseSet i r)).card = ordS i := by
    decide +kernel
  have card := (Nat.card_congr e).trans (Nat.card_prod ..)
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, kernelCount,
    phaseCount] at card
  have size := (catalog c.val).index_mul_card
  rw [show Nat.card Aff = 100 from by
      rw [Nat.card_eq_fintype_card]
      decide +kernel] at size
  change Nat.card ↥(catalog c.val) = ordK m * ordS s at card; rw [card] at size
  change _ = 100 / (ordK m * ordS s)
  rw [← size, Nat.mul_div_cancel _ (by unfold ordK ordS; split_ifs <;> decide)]

private def degreeList : Fin 9 → ℕ :=
  ![1, 2, 4, 5, 10, 20, 25, 50, 100]

private def freq : Fin 9 → ℕ :=
  ![1, 1, 1, 30, 30, 6, 25, 25, 1]

private lemma tab :
    ∀ i : Fin 9,
      (Finset.univ.filter (fun c : Code => idx c = degreeList i)).card = freq i :=
  by decide +kernel

private lemma support : ∀ c : Code, ∃ i, idx c = degreeList i := by decide +kernel

private abbrev outside (c : Code) : Prop :=
  c.val.1 ≠ 1 ∧ ¬(c.val.1 = 0 ∧ c.val.2.1 = 0)

private lemma conjCompare (a b : Code) :
    (∃ h : Aff, ∀ g : Aff, g ∈ catalog a.val ↔ h * g * h⁻¹ ∈ catalog b.val) ↔
      kind a = kind b := by
  have form (h g : Aff) : (h * g * h⁻¹).v = scale h.r g.v + scale (1 - g.r.val) h.v := by
    change (h.v + scale h.r g.v) + scale ↑(h.r * g.r) (scale (-(↑(h.r⁻¹) : k)) h.v) = _
    apply Prod.ext <;> dsimp [scale] <;> push_cast <;> field_simp <;> ring
  have sc (h g : Aff) : (h * g * h⁻¹).r = g.r := by change h.r * g.r * h.r⁻¹ = g.r; simp
  constructor
  · rintro ⟨h, rel⟩; apply Prod.ext
    · apply linesSeparate; intro v; have hv := rel (transV v); rw [extractLine] at hv
      have eq : h * transV v * h⁻¹ = transV (scale h.r v) :=
        affext (by rw [form]; simp [transV, zeroScale]) (sc ..)
      rw [eq, extractLine, scaleLine] at hv
      exact
        hv.trans
          ⟨fun z =>
            Prod.ext (by simpa [scale, h.r.ne_zero] using congrArg Prod.fst z)
              (by simpa [scale, h.r.ne_zero] using congrArg Prod.snd z),
            fun z => by rw [z, scaleZero]⟩
    · apply phasesSeparate; intro r; rw [observable, observable]; constructor
      · rintro ⟨g, hg, e⟩; exact ⟨_, (rel g).mp hg, (sc ..).trans e⟩
      · rintro ⟨g, hg, e⟩
        refine
          ⟨h⁻¹ * g * (h⁻¹)⁻¹, (rel _).mpr (by simpa [mul_assoc] using hg),
            (sc ..).trans e⟩
  · intro eq; have m : a.val.1 = b.val.1 := congrArg (fun t : Fin 8 × Fin 3 => t.1) eq
    have s : a.val.2.1 = b.val.2.1 := congrArg (fun t : Fin 8 × Fin 3 => t.2) eq
    let h := transV (b.val.2.2 - a.val.2.2); refine ⟨h, ?_⟩; intro g
    change holds a.val g ↔ holds b.val (h * g * h⁻¹); dsimp only [holds]
    rw [m, s, form, sc, addLine, scaleLine, scaleLine]
    change _ ↔ _ ∧ scale 1 (line _ _) + scale _ (line _ (b.val.2.2 - a.val.2.2)) = _
    rw [subLine, b.prop.1, ← m, a.prop.1]
    have one (v : V) : scale 1 v = v := by ext <;> simp [scale]
    rw [one]; apply and_congr_right; intro _; constructor
    · intro z; rw [z]; ext <;> dsimp [scale] <;> ring
    · intro z; apply Prod.ext
      · have p := congrArg Prod.fst z; dsimp [scale] at p ⊢; linear_combination p
      · have p := congrArg Prod.snd z; dsimp [scale] at p ⊢; linear_combination p

private lemma translationTest (c : Code) :
    (∀ v, transV v ∈ catalog c.val) ↔ c.val.1 = 1 := by
  simp only [extractLine]
  exact (by decide +kernel : ∀ m : Fin 8, (∀ v : V, line m v = 0) ↔ m = 1) _

private lemma trivialTest (c : Code) : catalog c.val = ⊥ ↔ c.val.1 = 0 ∧ c.val.2.1 = 0 := by
  let base : Code := ⟨(0, 0, 0), by decide⟩
  have trivial : catalog base.val = ⊥ := by
    ext x; change holds _ x ↔ x = 1
    simp only [base, holds, phaseSet, ite_true, decide_eq_true_eq, line, Fin.val_zero,
      scaleZero]
    exact ⟨fun h => affext h.2 h.1, fun h => h ▸ ⟨rfl, rfl⟩⟩
  constructor
  · intro e; exact extract c base (e.trans trivial.symm)
  · rintro ⟨m, s⟩; have z := c.prop.2 s
    rw [show c = base from Subtype.ext (Prod.ext m (Prod.ext s z)), trivial]

private instance jointFifthGalois : IsGalois ℚ E :=
  ⟨⟩

private noncomputable def fieldCode (e : G ≃* Aff) : IntermediateField ℚ E ≃ Code :=
  ((IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := E)).toEquiv.trans
        e.mapSubgroup.toEquiv).trans
    codeEquiv.symm

private lemma codeField (e : G ≃* Aff) (L : IntermediateField ℚ E) :
    catalog (fieldCode e L).val = L.fixingSubgroup.map e.toMonoidHom :=
  codeEquiv.apply_symm_apply _

private lemma inField (e : G ≃* Aff) (L : IntermediateField ℚ E) (g : G) :
    e g ∈ catalog (fieldCode e L).val ↔ g ∈ L.fixingSubgroup := by
  rw [codeField]
  exact ⟨fun ⟨y, hy, eq⟩ => e.injective eq ▸ hy, fun h => ⟨g, h, rfl⟩⟩

private lemma fixedSimple (a : E) (g : G) : g ∈ (ℚ⟮a⟯).fixingSubgroup ↔ g a = a := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h => h _ (mem_adjoin_simple_self ℚ a), ?_⟩; intro h; let one : G := 1
  let S : IntermediateField ℚ E :=
    { g.toAlgHom.equalizer one.toAlgHom,
      g.toRingEquiv.toRingHom.eqLocusField one.toRingEquiv.toRingHom with }
  have inc : ℚ⟮a⟯ ≤ S := adjoin_simple_le_iff.mpr (show a ∈ S from h)
  exact fun _ hx => inc hx

private lemma intersection (e : G ≃* Aff) (a b z : E)
    (za : ∀ g : G, g a = phase z (e g).v.1 * a)
    (zb : ∀ g : G, g b = phase z (e g).v.2 * b) (zz : ∀ g : G, g z = phase z (e g).r.val)
    (prim : IsPrimitiveRoot z 5) : (ℚ⟮a⟯ ⊔ ℚ⟮z⟯) ⊓ (ℚ⟮b⟯ ⊔ ℚ⟮z⟯) = ℚ⟮z⟯ := by
  let _censusGaloisIntersection : IsGalois ℚ E := ⟨⟩
  apply le_antisymm _ (le_inf le_sup_right le_sup_right); intro t ht
  rw [← IsGalois.fixedField_fixingSubgroup ℚ⟮z⟯, mem_fixedField_iff]; intro g hg
  have zg : g z = z := (fixedSimple z g).mp hg
  have rg : (e g).r = 1 :=
    Units.ext (phaseInj prim (by rw [← zz, zg]; change z = z ^ 1; rw [pow_one]))
  let x := e.symm (transV ((e g).v.1, 0)); let y := e.symm (transV (0, (e g).v.2))
  have xx : e x = transV ((e g).v.1, 0) := e.apply_symm_apply _
  have yy : e y = transV (0, (e g).v.2) := e.apply_symm_apply _
  have eq : x * y = g := by
    apply e.injective; rw [map_mul, xx, yy]; apply affext
    · change (_, _) + scale 1 (0, _) = _; ext <;> simp [scale]
    · exact rg.symm
  have xr : x ∈ (ℚ⟮b⟯ ⊔ ℚ⟮z⟯).fixingSubgroup := by
    rw [fixingSubgroup_sup]; constructor
    · apply (fixedSimple b x).mpr; rw [zb, xx]; simp [transV, phase]
    · apply (fixedSimple z x).mpr; rw [zz, xx]; change z ^ 1 = z; rw [pow_one]
  have yr : y ∈ (ℚ⟮a⟯ ⊔ ℚ⟮z⟯).fixingSubgroup := by
    rw [fixingSubgroup_sup]; constructor
    · apply (fixedSimple a y).mpr; rw [za, yy]; simp [transV, phase]
    · apply (fixedSimple z y).mpr; rw [zz, yy]; change z ^ 1 = z; rw [pow_one]
  rw [← eq, AlgEquiv.mul_apply,
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp yr t ht.1]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp xr t ht.2

private lemma moveField (L M : IntermediateField ℚ E) (h : G) :
    L.map h.toAlgHom = M ↔
      ∀ g : G, g ∈ L.fixingSubgroup ↔ h * g * h⁻¹ ∈ M.fixingSubgroup := by
  have cmp (g : G) :
    g ∈ L.fixingSubgroup ↔ h * g * h⁻¹ ∈ (L.map h.toAlgHom).fixingSubgroup := by
    simp only [IntermediateField.mem_fixingSubgroup_iff]; constructor
    · rintro fix _ ⟨x, hx, rfl⟩; change h (g (h.symm (h x))) = h x
      rw [h.symm_apply_apply, fix _ hx]
    · intro fix x hx; have e := fix (h x) ⟨x, hx, rfl⟩
      change h (g (h.symm (h x))) = h x at e; rw [h.symm_apply_apply] at e
      exact h.injective e
  refine ⟨fun eq => eq ▸ cmp, ?_⟩; intro f
  have e : (L.map h.toAlgHom).fixingSubgroup = M.fixingSubgroup := by
    ext g
    specialize f (h⁻¹ * g * h); have c := cmp (h⁻¹ * g * h)
    simpa [mul_assoc] using c.symm.trans f
  simpa only [IsGalois.fixedField_fixingSubgroup] using
    congrArg IntermediateField.fixedField e

private lemma labelConj (e : G ≃* Aff) (L M : IntermediateField ℚ E) :
    (∃ h : G, L.map h.toAlgHom = M) ↔ kind (fieldCode e L) = kind (fieldCode e M) := by
  rw [← conjCompare]; constructor
  · rintro ⟨h, eq⟩; refine ⟨e h, ?_⟩; intro x; obtain ⟨g, rfl⟩ := e.surjective x
    rw [← map_mul, ← map_inv, ← map_mul, inField, inField]
    exact (moveField L M h).mp eq g
  · rintro ⟨u, rel⟩; obtain ⟨h, rfl⟩ := e.surjective u
    refine ⟨h, (moveField L M h).mpr ?_⟩; intro g; have r := rel (e g)
    rwa [← map_mul, ← map_inv, ← map_mul, inField, inField] at r

private lemma sepOutside (e : G ≃* Aff) (z : E) (prim : IsPrimitiveRoot z 5)
    (zz : ∀ g : G, g z = phase z (e g).r.val) (L : IntermediateField ℚ E) :
    (L ≠ ⊤ ∧ ¬L ≤ ℚ⟮z⟯) ↔ outside (fieldCode e L) := by
  let c := fieldCode e L
  have tt : L = ⊤ ↔ catalog c.val = ⊥ := by
    rw [codeField]; constructor
    · rintro rfl; rw [fixingSubgroup_top, Subgroup.map_bot]
    · intro h
      have eq : L.fixingSubgroup = ⊥ := e.mapSubgroup.injective (by simpa using h)
      simpa [IsGalois.fixedField_fixingSubgroup] using
        congrArg IntermediateField.fixedField eq
  have tr : L ≤ ℚ⟮z⟯ ↔ ∀ v, transV v ∈ catalog c.val := by
    rw [← IsGalois.fixedField_fixingSubgroup L,
      IsGalois.fixedField_le_iff_fixingSubgroup_le]
    constructor
    · intro inc v; let g := e.symm (transV v)
      have v1 : e g = transV v := e.apply_symm_apply _; rw [← v1, inField]; apply inc
      apply (fixedSimple z g).mpr; rw [zz, v1]; change z ^ 1 = z; rw [pow_one]
    · intro all g hg; have fix := (fixedSimple z g).mp hg
      have unit : (e g).r = 1 :=
        Units.ext (phaseInj prim (by rw [← zz, fix]; change z = z ^ 1; rw [pow_one]))
      apply (inField e L g).mp; rw [show e g = transV (e g).v from affext rfl unit]
      exact all _
  change (¬L = ⊤) ∧ ¬L ≤ ℚ⟮z⟯ ↔ outside c; rw [tt, tr, trivialTest, translationTest]
  exact and_comm

private abbrev Cls :=
  { s : Fin 8 × Fin 3 // s.1 ≠ 1 ∧ ¬(s.1 = 0 ∧ s.2 = 0) }

private lemma classCount (e : G ≃* Aff) (z : E) (prim : IsPrimitiveRoot z 5)
    (zz : ∀ g : G, g z = phase z (e g).r.val) :
    let S := { L : IntermediateField ℚ E // L ≠ ⊤ ∧ ¬L ≤ ℚ⟮z⟯ }
    Nat.card S = 116 ∧
      ∃ name : S → Fin 20,
        Function.Surjective name ∧
          ∀ L M : S, name L = name M ↔ ∃ h : G, L.val.map h.toAlgHom = M.val := by
  intro S
  let eq : S ≃ { c : Code // outside c } :=
    Equiv.subtypeEquiv (fieldCode e) (sepOutside e z prim zz)
  have count : Nat.card { c : Code // outside c } = 116 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  let ord := Fintype.equivFinOfCardEq (show Fintype.card Cls = 20 by decide +kernel)
  let toClass (c : { c : Code // outside c }) : Cls := ⟨kind c.val, c.prop⟩
  refine ⟨(Nat.card_congr eq).trans count, toClass |> fun f => ord ∘ f ∘ eq, ?_, ?_⟩
  · apply ord.surjective.comp (_root_.Function.Surjective.comp _ eq.surjective)
    rintro ⟨⟨m, s⟩, ok⟩; exact ⟨⟨⟨(m, s, 0), zeroLine m, fun _ => rfl⟩, ok⟩, rfl⟩
  · intro L M; change ord _ = ord _ ↔ _; rw [ord.injective.eq_iff, Subtype.ext_iff]
    exact (labelConj e L.val M.val).symm

private lemma degreeCensus (e : G ≃* Aff) :
    (∀ i : Fin 9,
        Nat.card { L : IntermediateField ℚ E // finrank ℚ L = degreeList i } = freq i) ∧
      (∀ L : IntermediateField ℚ E, ∃ i, finrank ℚ L = degreeList i) := by
  have deg (L : IntermediateField ℚ E) : finrank ℚ L = idx (fieldCode e L) := by
    rw [← computeIndex, codeField]
    exact
      L.finrank_eq_fixingSubgroup_index.trans
        (Subgroup.index_map_equiv L.fixingSubgroup e).symm
  constructor
  · intro i
    let f :
      { L : IntermediateField ℚ E // finrank ℚ L = degreeList i } ≃
        { c : Code // idx c = degreeList i } :=
      Equiv.subtypeEquiv (fieldCode e) (fun L => by rw [deg])
    rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_subtype]; exact tab i
  · intro L; rw [deg]; exact support _

private lemma smallest (a z : E) (an : a ≠ 0) (prim : IsPrimitiveRoot z 5)
    (M : IntermediateField ℚ E) : ℚ⟮a⟯ ⊔ ℚ⟮z⟯ ≤ M ↔ ∀ x : E, x ^ 5 = a ^ 5 → x ∈ M := by
  rw [sup_le_iff, adjoin_simple_le_iff, adjoin_simple_le_iff]; constructor
  · rintro ⟨ha, hz⟩ x hx; obtain ⟨j, eq, _⟩ := phaseRoot prim an hx
    exact eq ▸ M.mul_mem (M.toSubalgebra.pow_mem hz j.val) ha
  · intro all; have ha := all a rfl
    have za := all (z * a) (by rw [mul_pow, prim.pow_eq_one, one_mul])
    exact ⟨ha, by simpa [an] using M.div_mem za ha⟩

/-- **The subfield census for the joint fifth radicals of three and seven.**
Let $E$ be the splitting field of $(X^5-3)(X^5-7)$ over the rationals. Its Galois group
consists of translations of the plane over the five-element field and simultaneous
nonzero scalar dilations. Its order is one hundred. The individual splitting fields
intersect in the field of fifth roots of unity. There is one intermediate field of each
of degrees one, two, four and one hundred; thirty each of degrees five and ten; six
of degree twenty; and twenty-five each of degrees twenty-five and fifty. No other
degree occurs.

Exactly 116 strict intermediate fields are not contained in the intersection.
They form twenty conjugacy classes, where fields are conjugate when an automorphism
of the joint splitting field carries one onto the other. Distinct affine centers can
give conjugate but unequal embedded fields. The fifth-power independence is proved,
not assumed: three has a fifth root in the field of 41-adic numbers, whereas seven
does not. No unramifiedness or Kummer-independence hypothesis is required.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf),
version 5.10, Appendix B, examination problem 4, p. 129, and the discussion on
pp. 140–141. The separate counts of fields and conjugacy classes are deductions. -/
public theorem joint_fifth_radicals_subfield_degree_census :
    let f : ℚ[X] := (X ^ 5 - C 3) * (X ^ 5 - C 7)
    let K := f.SplittingField
    let V := ZMod 5
    let P := V × V × Vˣ
    let d : Fin 9 → ℕ := ![1, 2, 4, 5, 10, 20, 25, 50, 100]
    let count : Fin 9 → ℕ := ![1, 1, 1, 30, 30, 6, 25, 25, 1]
    finrank ℚ K = 100 ∧
      (∀ i : Fin 9,
          Nat.card { L : IntermediateField ℚ K // finrank ℚ L = d i } = count i) ∧
        (∀ L : IntermediateField ℚ K, ∃ i, finrank ℚ L = d i) ∧
          ∃ a b z : K,
            a ^ 5 = 3 ∧
              b ^ 5 = 7 ∧
                IsPrimitiveRoot z 5 ∧
                  (∃ lab : (K ≃ₐ[ℚ] K) ≃ P,
                      (∀ g : (K ≃ₐ[ℚ] K),
                          g a = z ^ (lab g).1.val * a ∧
                            g b = z ^ (lab g).2.1.val * b ∧
                              g z = z ^ (lab g).2.2.val.val) ∧
                        ∀ g h,
                          lab (g * h) =
                            ((lab g).1 + (lab g).2.2.val * (lab h).1,
                              (lab g).2.1 + (lab g).2.2.val * (lab h).2.1,
                              (lab g).2.2 * (lab h).2.2)) ∧
                    (∀ M : IntermediateField ℚ K,
                        (ℚ⟮a⟯ ⊔ ℚ⟮z⟯ ≤ M ↔ ∀ x : K, x ^ 5 = 3 → x ∈ M) ∧
                          (ℚ⟮b⟯ ⊔ ℚ⟮z⟯ ≤ M ↔ ∀ x : K, x ^ 5 = 7 → x ∈ M)) ∧
                      (ℚ⟮a⟯ ⊔ ℚ⟮z⟯) ⊓ (ℚ⟮b⟯ ⊔ ℚ⟮z⟯) = ℚ⟮z⟯ ∧
                        let S := { L : IntermediateField ℚ K // L ≠ ⊤ ∧ ¬L ≤ ℚ⟮z⟯ }
                        Nat.card S = 116 ∧
                          ∃ name : S → Fin 20,
                            Function.Surjective name ∧
                              ∀ L M : S,
                                name L = name M ↔
                                  ∃ g : K ≃ₐ[ℚ] K, L.val.map g.toAlgHom = M.val := by
  intro f K V P d count; obtain ⟨a, b, z, ha, hb, hz⟩ := baseRoots
  obtain ⟨dim, lab, action, comp⟩ := affineGroup a b z ha hb hz
  let pack : Params ≃ Aff :=
    { toFun := fun u => ⟨(u.1, u.2.1), u.2.2⟩, invFun := fun g => (g.v.1, g.v.2, g.r),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e : G ≃* Aff :=
    { lab.trans pack with
      map_mul' := fun x y => by change pack (lab (x * y)) = _; rw [comp]; rfl }
  have a0 : a ≠ 0 := by intro e; rw [e] at ha; norm_num at ha
  have b0 : b ≠ 0 := by intro e; rw [e] at hb; norm_num at hb
  obtain ⟨c, s⟩ := degreeCensus e
  refine
    ⟨dim, c, s, a, b, z, ha, hb, hz, ⟨lab, action, comp⟩, fun M =>
      ⟨ha ▸ smallest a z a0 hz M, hb ▸ smallest b z b0 hz M⟩, ?_, ?_⟩
  · exact
      intersection e a b z (fun g => (action g).1) (fun g => (action g).2.1)
        (fun g => (action g).2.2) hz
  · exact classCount e z hz (fun g => (action g).2.2)


end NumberField
