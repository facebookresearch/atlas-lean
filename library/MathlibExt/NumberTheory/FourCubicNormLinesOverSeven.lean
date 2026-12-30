/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.Tactic

/-!
# The four cubic norm lines over the seven-adic field
-/

namespace TameCubic
open Polynomial Module
private instance normLinesSevenPrime : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private abbrev R :=
  ℤ_[7]

private abbrev K :=
  ℚ_[7]

private abbrev k :=
  ZMod 7

private abbrev V :=
  ZMod 3 × ZMod 3

private def code : k → ZMod 3 := fun t =>
  (![0, 0, 2, 1, 1, 2, 0] : Fin 7 → ZMod 3) (Fin.ofNat 7 t.val)

private def logChar : kˣ →* Multiplicative (ZMod 3) :=
  { toFun := fun x => Multiplicative.ofAdd (code x.val), map_one' := by decide,
    map_mul' := by decide +kernel }

private noncomputable abbrev unitLog : Rˣ →* Multiplicative (ZMod 3) :=
  logChar.comp (Units.map PadicInt.toZMod.toMonoidHom)

private lemma residue (u : Rˣ) : (∃ y : Rˣ, y ^ 3 = u) ↔ (unitLog u).toAdd = 0 := by
  let π : R →+* k := PadicInt.toZMod
  have char (t : R) : IsUnit t ↔ π t ≠ 0 := by
    change _ ↔ t ∉ RingHom.ker PadicInt.toZMod
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]; exact not_not.symm
  have v : π u.val ≠ 0 := (char _).mp u.isUnit
  have test : ∀ w : k, w ≠ 0 → ((∃ a : k, a ^ 3 = w) ↔ code w = 0) := by decide
  change _ ↔ code (π u.val) = 0; rw [← test _ v]; constructor
  · rintro ⟨y, rfl⟩; exact ⟨π y.val, (map_pow ..).symm⟩
  rintro ⟨a, ha⟩; let b : R := a.val; have rb : π b = a := by simp [π, b]
  let f : R[X] := X ^ 3 - C u.val
  have ef (y : R) : aeval y f = y ^ 3 - u.val := by simp [f]
  have ds : π (aeval b f.derivative) = (3 : k) * a ^ 2 := by
    simp [f, derivative_sub, map_ofNat, rb, show (2 : k) + 1 = 3 by decide]
  have dv : ‖aeval b f.derivative‖ = 1 :=
    PadicInt.isUnit_iff.mp
      ((char _).mpr
        (by
          rw [ds]; apply mul_ne_zero (by decide); apply pow_ne_zero; intro z
          rw [z, zero_pow (by decide : 3 ≠ 0)] at ha; exact v ha.symm))
  have val : π (aeval b f) = 0 := by rw [ef, map_sub, map_pow, rb, ha, sub_self]
  have small := PadicInt.not_isUnit_iff.mp (fun h => (char _).mp h val)
  obtain ⟨y, ey, _⟩ :=
    hensels_lemma (show ‖aeval b f‖ < ‖aeval b f.derivative‖ ^ 2 by rwa [dv, one_pow])
  rw [ef, sub_eq_zero] at ey
  have uy : IsUnit y := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp (ey ▸ u.isUnit)
  exact ⟨uy.unit, Units.ext (by change (uy.unit : R) ^ 3 = u.val; rw [uy.unit_spec, ey])⟩

private noncomputable def liftU : Rˣ →* Kˣ :=
  Units.map (algebraMap R K).toMonoidHom

private noncomputable def seven : Kˣ :=
  Units.mk0 7 (by norm_num)

private lemma unit3 : IsUnit (3 : R) := by
  have test : IsUnit (3 : R) ↔ PadicInt.toZMod (3 : R) ≠ 0 := by
    change _ ↔ (3 : R) ∉ RingHom.ker PadicInt.toZMod
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]; exact not_not.symm
  exact test.mpr (by rw [map_ofNat]; decide)

private noncomputable abbrev three : Rˣ :=
  unit3.unit

private lemma threeValue : ((liftU three : Kˣ) : K) = 3 := by
  change ((three.val : R) : K) = 3; rw [unit3.unit_spec]; exact PadicInt.coe_natCast 3

private lemma log3 : (unitLog three).toAdd = 1 := by
  change code (PadicInt.toZMod three.val) = 1; rw [unit3.unit_spec, map_ofNat]; decide

private noncomputable abbrev valU (x : Kˣ) : ℤ :=
  Padic.valuation (x : K)

private lemma val_lift (u : Rˣ) : valU (liftU u) = 0 := by
  have e := PadicInt.isUnit_iff.mp u.isUnit; change ‖(u.val : K)‖ = 1 at e
  rw [Padic.norm_eq_zpow_neg_valuation (PadicInt.coe_ne_zero.mpr u.ne_zero), ←
    zpow_zero (7 : ℝ)] at e
  have h :=
    zpow_right_injective₀ (by norm_num : (0 : ℝ) < 7) (by norm_num : (7 : ℝ) ≠ 1) e
  change (u.val : K).valuation = 0; omega

private lemma inject : Function.Injective liftU := fun _ _ h =>
  Units.ext (Subtype.ext (congrArg Units.val h))

private noncomputable def pack : Multiplicative ℤ × Rˣ →* Kˣ :=
  { toFun := fun x => seven ^ x.1.toAdd * liftU x.2,
    map_one' := by change seven ^ (0 : ℤ) * liftU 1 = 1; simp,
    map_mul' := by
      rintro ⟨i, u⟩ ⟨j, v⟩
      change seven ^ (i.toAdd + j.toAdd) * liftU (u * v) = _; rw [zpow_add, map_mul]
      ac_rfl }

private noncomputable def vhom : Kˣ →* Multiplicative ℤ :=
  { toFun := fun x => Multiplicative.ofAdd (valU x),
    map_one' := by change Padic.valuation (1 : K) = 0; simp,
    map_mul' := fun x y => Padic.valuation_mul x.ne_zero y.ne_zero }

private lemma vp (r : ℤ) (u : Rˣ) : vhom (seven ^ r * liftU u) = Multiplicative.ofAdd r := by
  rw [map_mul, map_zpow, show vhom seven = Multiplicative.ofAdd 1 from Padic.valuation_p,
    show vhom (liftU u) = 1 from val_lift u]
  apply Multiplicative.toAdd.injective; change r * (1 : ℤ) + 0 = r; ring

private noncomputable def decomp : (Multiplicative ℤ × Rˣ) ≃* Kˣ := by
  apply MulEquiv.ofBijective pack; constructor
  · rintro ⟨i, u⟩ ⟨j, w⟩ e
    change seven ^ i.toAdd * liftU u = seven ^ j.toAdd * liftU w at e
    have val := congrArg vhom e; rw [vp, vp] at val; obtain rfl : i = j := val
    exact Prod.ext rfl (inject (mul_left_cancel e))
  · intro x; let r := valU x
    have hn : ‖(7 : K) ^ (-r) * (x : K)‖ = 1 := by
      have pp : ‖(7 : K) ^ (-r)‖ = (7 : ℝ) ^ (-(-r)) := Padic.norm_p_zpow (p := 7) (-r)
      rw [norm_mul, pp, Padic.norm_eq_zpow_neg_valuation x.ne_zero, neg_neg]
      change (7 : ℝ) ^ r * 7 ^ (-r) = 1
      rw [← zpow_add₀ (by norm_num : (7 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
    refine ⟨(Multiplicative.ofAdd r, PadicInt.mkUnits hn), Units.ext ?_⟩
    change ((seven ^ r * liftU (PadicInt.mkUnits hn) : Kˣ) : K) = _
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val]
    change (7 : K) ^ r * ((PadicInt.mkUnits hn : R) : K) = _
    rw [PadicInt.mkUnits_eq, ← mul_assoc, ← zpow_add₀ (by norm_num : (7 : K) ≠ 0),
      add_neg_cancel, zpow_zero, one_mul]

private noncomputable def coords (x : Kˣ) : V :=
  let t := decomp.symm x
  ((t.1.toAdd : ZMod 3), (unitLog t.2).toAdd)

private lemma coordsPack (r : ℤ) (u : Rˣ) :
    coords (seven ^ r * liftU u) = ((r : ZMod 3), (unitLog u).toAdd) := by
  change
    (((decomp.symm (decomp (Multiplicative.ofAdd r, u))).1.toAdd : ZMod 3),
        (unitLog (decomp.symm (decomp (Multiplicative.ofAdd r, u))).2).toAdd) =
      _
  rw [decomp.symm_apply_apply]; rfl

private lemma cubes (r : ℤ) (u : Rˣ) :
    (∃ z : Kˣ, z ^ 3 = seven ^ r * liftU u) ↔ (r : ZMod 3) = 0 ∧ (unitLog u).toAdd = 0 := by
  change (∃ z : Kˣ, z ^ 3 = decomp (Multiplicative.ofAdd r, u)) ↔ _; constructor
  · rintro ⟨z, eq⟩; obtain ⟨⟨t, w⟩, rfl⟩ := decomp.surjective z
    rw [← map_pow, decomp.injective.eq_iff] at eq
    have v := congrArg (fun x : Multiplicative ℤ × Rˣ => x.1.toAdd) eq
    change 3 * t.toAdd = r at v
    exact
      ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ⟨_, v.symm⟩,
        (residue u).mp ⟨w, congrArg Prod.snd eq⟩⟩
  · rintro ⟨hr, hu⟩; obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hr
    obtain ⟨w, hw⟩ := (residue u).mpr hu; refine ⟨decomp (Multiplicative.ofAdd k, w), ?_⟩
    rw [← map_pow]; apply congrArg decomp
    exact Prod.ext (show (3 * k : ℤ) = r from hk.symm) hw

private lemma surj : Function.Surjective coords := by
  rintro ⟨r, s⟩; refine ⟨seven ^ (r.val : ℤ) * liftU (three ^ s.val), ?_⟩
  rw [coordsPack, map_pow]; apply Prod.ext
  · simp
  · change s.val • (unitLog three).toAdd = s
    rw [log3, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

private noncomputable abbrev norms (L : Type*) [Field L] [Algebra K L] : Subgroup Kˣ :=
  (Units.map (Algebra.norm K (S := L))).range

private lemma scalarCube (L : Type*) [Field L] [Algebra K L] (rk : finrank K L = 3)
    (x : Kˣ) : x ^ 3 ∈ norms L := by
  refine ⟨Units.map (algebraMap K L).toMonoidHom x, Units.ext ?_⟩
  change Algebra.norm K (algebraMap K L x.val) = x.val ^ 3
  rw [Algebra.norm_algebraMap, rk]

private lemma normPoly {L : Type*} [Field L] [Algebra K L] (pb : PowerBasis K L)
    (dim : pb.dim = 3) (c : K) (mp : minpoly K pb.gen = X ^ 3 - C c) :
    Algebra.norm K pb.gen = c := by
  rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb, dim, mp]
  norm_num [coeff_X_pow]

private noncomputable def normInt (a b c h : R) : R :=
  a ^ 3 + h * b ^ 3 + h ^ 2 * c ^ 3 - 3 * h * a * b * c

private lemma ramLine (j : Fin 3) (L : Type*) [Field L] [Algebra K L]
    (rk : finrank K L = 3) (rootNorm : seven * liftU (three ^ j.val) ∈ norms L)
    (integral :
      ∀ w : Rˣ, liftU w ∈ norms L → ∃ a b c : R, w.val = normInt a b c (7 * 3 ^ j.val))
    (r : ℤ) (u : Rˣ) :
    seven ^ r * liftU u ∈ norms L ↔ (unitLog u).toAdd = (j.val : ZMod 3) * (r : ZMod 3) := by
  let g := seven * liftU (three ^ j.val); let w := u / (three ^ j.val) ^ r
  have fac : seven ^ r * liftU u = g ^ r * liftU w := by
    change _ = (seven * liftU (three ^ j.val)) ^ r * liftU (u / (three ^ j.val) ^ r)
    rw [mul_zpow, _root_.map_div, map_zpow]
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have line :
    (unitLog w).toAdd = 0 ↔ (unitLog u).toAdd = (j.val : ZMod 3) * (r : ZMod 3) := by
    change (unitLog (u / (three ^ j.val) ^ r)).toAdd = 0 ↔ _
    rw [_root_.map_div unitLog, map_zpow unitLog, map_pow unitLog]
    change (unitLog u).toAdd - r • (j.val • (unitLog three).toAdd) = 0 ↔ _
    rw [log3, zsmul_eq_mul, nsmul_eq_mul, mul_one, sub_eq_zero, mul_comm (r : ZMod 3)]
  rw [fac, Subgroup.mul_mem_cancel_left _ ((norms L).zpow_mem rootNorm r), ← line]
  constructor
  · intro m; obtain ⟨a, b, c, h⟩ := integral w m; change code (PadicInt.toZMod w.val) = 0
    rw [h]
    simp only [normInt, map_sub, map_add, map_pow, map_mul, map_ofNat,
      show (7 : k) = 0 by decide, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero,
      mul_zero, sub_zero]
    exact (by decide : ∀ a : k, code (a ^ 3) = 0) _
  · intro h; obtain ⟨z, hz⟩ := (residue w).mpr h; rw [← hz, map_pow]
    exact scalarCube L rk _

private def line (j : Fin 4) (v : V) : Prop :=
  if j = 0 then v.1 = 0 else v.2 = ((j.val - 1 : ℕ) : ZMod 3) * v.1

private lemma planes :
    (∀ j : Fin 4, Nat.card { v : V // line j v } = 3) ∧
      (∀ i j : Fin 4, i ≠ j → ∃ v : V, line i v ∧ ¬line j v) ∧
        ∀ v : V, (∀ j : Fin 4, line j v) ↔ v = 0 :=
  by simp only [line, Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel

private lemma dimension {Ω : Type} [Field Ω] [Algebra K Ω] [FiniteDimensional K Ω]
    (A B : IntermediateField K Ω) [IsGalois K A] [IsGalois K B] (ha : finrank K A = 3)
    (hb : finrank K B = 3) (ne : A ≠ B) :
    finrank K ↥(A ⊔ B) = 9 ∧
      Nonempty
        (((A ⊔ B : IntermediateField K Ω) ≃ₐ[K] (A ⊔ B : IntermediateField K Ω)) ≃*
          ((A ≃ₐ[K] A) × (B ≃ₐ[K] B))) := by
  let D := A ⊓ B
  have dv := IntermediateField.finrank_dvd_of_le_right (show D ≤ A from inf_le_left)
  rw [ha] at dv
  have bot : D = ⊥ := by
    rcases (Nat.dvd_prime Nat.prime_three).mp dv with h | h
    · exact IntermediateField.finrank_eq_one_iff.mp h
    · exact
        False.elim
          (ne
            ((IntermediateField.eq_of_le_of_finrank_le (show D ≤ A from inf_le_left)
                  (by omega)).symm.trans
              (IntermediateField.eq_of_le_of_finrank_le (show D ≤ B from inf_le_right)
                (by omega))))
  have ld := IntermediateField.LinearDisjoint.of_inf_eq_bot bot
  have dg := ld.finrank_sup; rw [ha, hb] at dg
  let f := IntermediateField.restrictNormalHomSupProd A B
  have bi :=
    Function.Injective.bijective_of_nat_card_le
      (IntermediateField.restrictNormalHomSupProd_injective A B)
      (by
        rw [Nat.card_prod, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
          IsGalois.card_aut_eq_finrank, ha, hb, dg])
  exact ⟨dg, ⟨MulEquiv.ofBijective f bi⟩⟩

private lemma irreduc (r : ℤ) (u : Rˣ)
    (nz : ¬((r : ZMod 3) = 0 ∧ (unitLog u).toAdd = 0)) :
    Irreducible (X ^ 3 - C ((seven ^ r * liftU u : Kˣ) : K)) := by
  apply irreducible_X_pow_sub_C_of_prime Nat.prime_three; intro x hx; apply nz
  apply (cubes _ _).mp
  have ne : x ≠ 0 := by
    intro h; rw [h, zero_pow (by decide : 3 ≠ 0)] at hx
    exact (seven ^ r * liftU u).ne_zero hx.symm
  exact ⟨Units.mk0 x ne, Units.ext hx⟩

/-- **The four cubic norm lines over the seven-adic field.** Seven is a uniformizer, and three
generates the residue units. To a nonzero element attach $r$, its valuation modulo three, and $s$,
the discrete logarithm to base three of its residue unit, modulo three. All nine pairs $(r,s)$
occur, and $(0,0)$ consists exactly of the cubes. In particular every principal unit is a cube. The
unramified cubic obtained by adjoining a cube root of three has norm line $r=0$. The cubics obtained
by adjoining a cube root of $7\cdot3^j$, for $j=0,1,2$, have lines $s=jr$. Each line has three
points, the four are distinct, and their common intersection is zero. Arithmetic Frobenius acts on
the residual cube root of three by multiplication by two.

Use Kummer theory with the cube roots of unity in the base, and the unramified
norm criterion that units are norms and norm valuations are multiples of three.
For the ramified cubics use the integral power basis of the Eisenstein radical:
a preimage of a norm unit is a unit, whose norm is given by the determinant of
multiplication in that basis. The determinant reduces to a cube; conversely
Hensel lifting and scalar norms suffice. The radical itself has norm the defining
radicand. Distinct cyclic cubic fields have compositum of degree nine with the
product Galois group; by the Kummer description, the two independent radical
classes generate the compositum of all four.

Source: Kiran S. Kedlaya, [*Notes on class field theory*](https://kskedlaya.org/cft/sec_abstractcft3.html#lem-abstract-recip-case2),
§5.3, Lemmas 5.3.1, 5.3.2 and 5.3.6; §1.2 on Kummer theory. The four seven-adic
extensions and the residue computation specialize those results. -/
public theorem four_cubic_norm_lines_over_seven :
    let _cubicSevenPublic : Fact (Nat.Prime 7) := ⟨by decide⟩
    let K := ℚ_[7]
    let R := ℤ_[7]
    let V := ZMod 3 × ZMod 3
    let l (t : ZMod 7) : ZMod 3 :=
      (![0, 0, 2, 1, 1, 2, 0] : Fin 7 → ZMod 3) (Fin.ofNat 7 t.val)
    let seven : Kˣ := Units.mk0 7 (by norm_num)
    let liftU := Units.map (algebraMap R K).toMonoidHom
    let line (j : Fin 4) (v : V) :=
      if j = 0 then v.1 = 0 else v.2 = ((j.val - 1 : ℕ) : ZMod 3) * v.1
    ∃ t : Rˣ,
      t.val = 3 ∧
        ∃ coords : Kˣ → V,
          Function.Surjective coords ∧
            (∀ r : ℤ,
                ∀ u : Rˣ,
                  coords (seven ^ r * liftU u) =
                    ((r : ZMod 3), l (PadicInt.toZMod u.val))) ∧
              (∀ x : Kˣ, (∃ z : Kˣ, z ^ 3 = x) ↔ coords x = 0) ∧
                (∀ j : Fin 4, Nat.card { v : V // line j v } = 3) ∧
                  (∀ i j : Fin 4, i ≠ j → ∃ v : V, line i v ∧ ¬line j v) ∧
                    (∀ v : V, (∀ j, line j v) ↔ v = 0) ∧
                      Irreducible (X ^ 3 - C (3 : K)) ∧
                        (∀ j : Fin 3, Irreducible (X ^ 3 - C (7 * 3 ^ j.val : K))) ∧
                          (∀ (k : Type) [Field k] [CharP k 7] (a : k),
                              a ^ 3 = 3 → a ^ 7 = 2 * a) ∧
                            (∀ (L : Type) [Field L] [Algebra K L],
                                let N := (Units.map (Algebra.norm K (S := L))).range
                                (∀ x : Kˣ, x ∈ N ↔ (3 : ℤ) ∣ (x : K).valuation) →
                                  ∀ r : ℤ,
                                    ∀ u : Rˣ,
                                      seven ^ r * liftU u ∈ N ↔ (r : ZMod 3) = 0) ∧
                              (∀ (j : Fin 3) (L : Type) [Field L] [Algebra K L]
                                  (pb : PowerBasis K L),
                                  pb.dim = 3 →
                                    minpoly K pb.gen = X ^ 3 - C (7 * 3 ^ j.val : K) →
                                      let N :=
                                        (Units.map (Algebra.norm K (S := L))).range
                                      (∀ w : Rˣ,
                                          liftU w ∈ N →
                                            ∃ a b c : R,
                                              let h : R := 7 * 3 ^ j.val
                                              w.val =
                                                a ^ 3 + h * b ^ 3 + h ^ 2 * c ^ 3 -
                                                  3 * h * a * b * c) →
                                        ∀ r : ℤ,
                                          ∀ u : Rˣ,
                                            seven ^ r * liftU u ∈ N ↔
                                              l (PadicInt.toZMod u.val) =
                                                (j.val : ZMod 3) * (r : ZMod 3)) ∧
                                ∀ (Ω : Type) [Field Ω] [Algebra K Ω]
                                  [FiniteDimensional K Ω] (A B : IntermediateField K Ω)
                                  [IsGalois K A] [IsGalois K B],
                                  finrank K A = 3 →
                                    finrank K B = 3 →
                                      A ≠ B →
                                        finrank K ↥(A ⊔ B) = 9 ∧
                                          Nonempty
                                            (((A ⊔ B : IntermediateField K Ω) ≃ₐ[K]
                                                (A ⊔ B : IntermediateField K Ω)) ≃*
                                              ((A ≃ₐ[K] A) × (B ≃ₐ[K] B))) := by
  intro _ K R V l p f L
  refine
    ⟨three, unit3.unit_spec, coords, surj, coordsPack, ?_, planes.1, planes.2.1,
      planes.2.2, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ A B _ _ => dimension A B⟩
  · intro x; obtain ⟨⟨r, u⟩, rfl⟩ := decomp.surjective x
    change
      (∃ z : ℚ_[7]ˣ, z ^ 3 = seven ^ r.toAdd * liftU u) ↔
        coords (seven ^ r.toAdd * liftU u) = 0
    rw [coordsPack]; change _ ↔ (_, _) = (0, 0); rw [Prod.mk.injEq]; exact cubes ..
  · have h := irreduc 0 three (by rw [log3]; decide)
    simpa only [zpow_zero, one_mul, threeValue, zpow_one, map_pow, Units.val_mul,
      Units.val_pow_eq_pow_val, seven, Units.val_mk0] using h
  · intro j
    have h :=
      irreduc 1 (three ^ j.val) (by intro e; exact (by decide : (1 : ZMod 3) ≠ 0) e.1)
    simpa only [zpow_zero, one_mul, threeValue, zpow_one, map_pow, Units.val_mul,
      Units.val_pow_eq_pow_val, seven, Units.val_mk0] using h
  · intro k _ _ z h; rw [show z ^ 7 = z * (z ^ 3) ^ 2 by
    ring, h]
    linear_combination z * CharP.cast_eq_zero k 7
  · intro F _ _ N norm r u; rw [norm]; have e := vp r u
    change (p ^ r * f u : Kˣ).val.valuation = r at e; rw [e]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).symm
  · intro j E _ _ pb d h N test; have hn := normPoly pb d _ h
    let g := seven * liftU (three ^ j.val)
    have v : (g : ℚ_[7]) = 7 * 3 ^ j.val := by
      simp only [g, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, threeValue, seven,
        Units.val_mk0]
    let _normLineFinite : FiniteDimensional K E := pb.finite
    have nz : pb.gen ≠ 0 := by
      intro z; rw [z, Algebra.norm_zero] at hn
      exact g.ne_zero (v.trans hn.symm)
    exact
      ramLine j E (pb.finrank.trans d) ⟨Units.mk0 pb.gen nz, Units.ext (hn.trans v.symm)⟩
        test


end TameCubic
