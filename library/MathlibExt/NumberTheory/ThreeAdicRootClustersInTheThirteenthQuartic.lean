/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-! # Periods and local roots of a quartic of conductor thirteen -/

namespace MetaMathlibExt
namespace ThirteenthQuartic
open Polynomial Finset Module NumberField IntermediateField IsCyclotomicExtension
private instance primeThree : Fact (Nat.Prime 3) :=
  ⟨by decide⟩

private noncomputable abbrev q {R : Type*} [CommRing R] : R[X] :=
  X ^ 4 + 13 * X + 39

private lemma lift (a b c d e : ℤ) (A : (3 : ℤ) ∣ a) (B : IsCoprime b (3 : ℤ)) :
    ∃ y : ℤ_[3], (a : ℤ_[3]) + b * y + c * y ^ 2 + d * y ^ 3 + e * y ^ 4 = 0 := by
  let P : ℤ[X] := C a + C b * X + C c * X ^ 2 + C d * X ^ 3 + C e * X ^ 4
  have v : aeval (0 : ℤ_[3]) P = (a : ℤ_[3]) := by simp [P]
  have w : aeval (0 : ℤ_[3]) P.derivative = (b : ℤ_[3]) := by
    simp [P, derivative_add, derivative_mul]
  have h : ‖aeval (0 : ℤ_[3]) P‖ < ‖aeval (0 : ℤ_[3]) P.derivative‖ ^ 2 := by
    rw [v, w, PadicInt.norm_intCast_eq_one_iff.mpr B, one_pow];
    exact PadicInt.norm_intCast_lt_one_iff.mpr A
  obtain ⟨y, H, _⟩ := hensels_lemma h; exact ⟨y, by simpa [P] using H⟩

private abbrev marks : Fin 4 → ℕ :=
  ![5, 11, 14, 24]

private lemma lifts (i : Fin 4) :
    ∃ b : ℤ_[3], (marks i + 27 * b) ^ 4 + 13 * (marks i + 27 * b) + 39 = 0 := by
  fin_cases i
  · obtain ⟨y, H⟩ :=
      lift 16623 30427 20886 6372 729 (by decide +kernel)
        (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel));
    refine ⟨2 + y, ?_⟩; norm_num [marks] at H ⊢; linear_combination 729 * H
  · obtain ⟨y, H⟩ :=
      lift 8583 24389 25992 12312 2187 (by decide +kernel)
        (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel));
    refine ⟨1 + y, ?_⟩; norm_num [marks] at H ⊢; linear_combination 243 * H
  · obtain ⟨y, H⟩ :=
      lift 29331 46583 27744 7344 729 (by decide +kernel)
        (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel));
    refine ⟨2 + y, ?_⟩; norm_num [marks] at H ⊢; linear_combination 729 * H
  · obtain ⟨y, H⟩ :=
      lift 1370967 1898221 985608 227448 19683 (by decide +kernel)
        (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel));
    refine ⟨2 + y, ?_⟩; norm_num [marks] at H ⊢; linear_combination 27 * H

private lemma allRoots :
    ∃ r : Fin 4 → ℤ_[3],
      Function.Injective r ∧
        (∀ x : ℤ_[3], x ^ 4 + 13 * x + 39 = 0 ↔ ∃ i, r i = x) ∧
          (∀ i, PadicInt.toZModPow 3 (r i) = (marks i : ZMod (3 ^ 3))) ∧
            (∀ i,
                (Finset.univ.filter
                      (fun j ↦
                        PadicInt.toZModPow 1 (r i) = PadicInt.toZModPow 1 (r j))).card =
                  (![3, 3, 3, 1] : Fin 4 → ℕ) i) ∧
              (∀ i,
                (Finset.univ.filter
                      (fun j ↦
                        PadicInt.toZModPow 2 (r i) = PadicInt.toZModPow 2 (r j))).card =
                  (![2, 1, 2, 1] : Fin 4 → ℕ) i) := by
  classical
  choose b hb using lifts
  let r (i : Fin 4) : ℤ_[3] := marks i + 27 * b i
  have modr (k : ℕ) (H : (27 : ZMod (3 ^ k)) = 0) (i : Fin 4) :
    PadicInt.toZModPow k (r i) = (marks i : ZMod (3 ^ k)) := by
    simp only [r, map_add, map_mul, map_natCast, map_ofNat, H, zero_mul, add_zero]
  have H3 := modr 3 (by decide +kernel); have H2 := modr 2 (by decide +kernel);
  have H1 := modr 1 (by decide +kernel)
  have inj : Function.Injective r := by
    intro i j h;
    apply (show Function.Injective (fun i : Fin 4 ↦ (marks i : ZMod 27)) by decide +kernel);
    exact (H3 i).symm.trans ((congrArg (PadicInt.toZModPow 3) h).trans (H3 j))
  refine ⟨r, inj, ?_, H3, ?_, ?_⟩
  · intro x; constructor
    · intro hx; by_contra! N; let S := Finset.univ.image r
      have nx : x ∉ S := by simpa [S] using N
      have card : S.card = 4 := by rw [Finset.card_image_of_injective _ inj]; rfl
      have M : (q : ℤ_[3][X]).Monic := by dsimp [q]; monicity!
      have deg : (q : ℤ_[3][X]).natDegree = 4 := by dsimp [q]; compute_degree!
      have low :=
        Polynomial.card_le_degree_of_subset_roots (p := (q : ℤ_[3][X])) (Z := insert x S)
          (by
            intro y hy; change y ∈ insert x S at hy; rw [mem_roots M.ne_zero, IsRoot.def];
            rcases Finset.mem_insert.mp hy with rfl | V
            · simpa [q] using hx
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp V; simpa [q, r] using hb i)
      rw [Finset.card_insert_of_notMem nx, card, deg] at low; omega
    · rintro ⟨i, rfl⟩; exact hb i
  · intro i; simp_rw [H1];
    exact
      (by decide +kernel :
          ∀ i : Fin 4,
            (Finset.univ.filter
                  (fun j ↦ (marks i : ZMod (3 ^ 1)) = (marks j : ZMod (3 ^ 1)))).card =
              (![3, 3, 3, 1] : Fin 4 → ℕ) i)
        i
  · intro i; simp_rw [H2];
    exact
      (by decide +kernel :
          ∀ i : Fin 4,
            (Finset.univ.filter
                  (fun j ↦ (marks i : ZMod (3 ^ 2)) = (marks j : ZMod (3 ^ 2)))).card =
              (![2, 1, 2, 1] : Fin 4 → ℕ) i)
        i

private abbrev L :=
  CyclotomicField 13 ℚ

private instance c13 : IsCyclotomicExtension { 13 } ℚ L := by
  let _ : NeZero ((13 : ℕ) : ℚ) := ⟨by norm_num⟩;
  exact CyclotomicField.isCyclotomicExtension 13 ℚ

private abbrev O :=
  𝓞 L

private noncomputable abbrev η :=
  zeta 13 ℚ L

private lemma prim : IsPrimitiveRoot η 13 :=
  zeta_spec 13 ℚ L

private noncomputable abbrev z : O :=
  prim.toInteger

private lemma Z : IsPrimitiveRoot z 13 :=
  prim.of_map_of_injective (f := (algebraMap O L)) Subtype.val_injective

private lemma rel :
    1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 8 + z ^ 9 + z ^ 10 + z ^ 11 +
        z ^ 12 =
      0 :=
  by have h := Z.geom_sum_eq_zero (by decide); simpa [Finset.sum_range_succ] using h

private abbrev W :=
  Fin 12 → ℤ

private abbrev V :=
  Fin 4 → ℤ

private noncomputable abbrev std :=
  prim.integralPowerBasis.basis.reindex
    (finCongr (prim.integralPowerBasis_dim.trans (by decide +kernel : Nat.totient 13 = 12)))

private lemma stdP (i : Fin 12) : std i = z ^ i.val := by
  rw [std, Basis.reindex_apply, PowerBasis.basis_eq_pow, prim.integralPowerBasis_gen]; rfl

private noncomputable abbrev pack (v : W) : O :=
  z * std.equivFun.symm v

private lemma packE (v : W) :
    pack v =
      (v 0 : O) * z ^ 1 + (v 1 : O) * z ^ 2 + (v 2 : O) * z ^ 3 + (v 3 : O) * z ^ 4 +
                      (v 4 : O) * z ^ 5 +
                    (v 5 : O) * z ^ 6 +
                  (v 6 : O) * z ^ 7 +
                (v 7 : O) * z ^ 8 +
              (v 8 : O) * z ^ 9 +
            (v 9 : O) * z ^ 10 +
          (v 10 : O) * z ^ 11 +
        (v 11 : O) * z ^ 12 :=
  by
  simp only [pack, Basis.equivFun_symm_apply, stdP, Fin.sum_univ_succ, zsmul_eq_mul]; simp;
  ring

private lemma pack_inj : Function.Injective pack := fun _ _ h ↦
  std.equivFun.symm.injective (mul_left_cancel₀ (Z.ne_zero (by decide)) h)

private lemma pack_surj : Function.Surjective pack := by
  intro x;
  refine ⟨std.equivFun (z ^ 12 * x), ?_⟩; change z * std.equivFun.symm (std.equivFun _) = x;
  rw [LinearEquiv.symm_apply_apply, ← mul_assoc, ← pow_succ', Z.pow_eq_one, one_mul]

private noncomputable abbrev τ (a : ℕ) (A : a.Coprime 13) : L ≃ₐ[ℚ] L :=
  (autEquivPow L (cyclotomic.irreducible_rat (by decide : 0 < 13))).symm
    (ZMod.unitOfCoprime a A)

private noncomputable abbrev σ (a : ℕ) (A : a.Coprime 13) : O →+* O :=
  RingOfIntegers.mapRingHom (τ a A).toRingHom

private lemma sz (a : ℕ) (A : a.Coprime 13) (B : a < 13) : σ a A z = z ^ a := by
  apply Subtype.ext; change τ a A η = η ^ a; rw [τ, autEquivPow_symm_apply_zeta]; congr 1;
  exact (ZMod.val_natCast 13 a).trans (Nat.mod_eq_of_lt B)

private noncomputable abbrev K :=
  IntermediateField.fixedField (Subgroup.zpowers (τ 3 (by decide)))

private lemma fk (x : L) : x ∈ K ↔ τ 3 (by decide) x = x := by
  rw [IntermediateField.mem_fixedField_iff]; constructor
  · exact fun h ↦ h _ (Subgroup.mem_zpowers _)
  · intro h; let S := MulAction.stabilizer (L ≃ₐ[ℚ] L) x; have hs : τ 3 (by decide) ∈ S := h;
    exact fun g hg ↦ (Subgroup.zpowers_le.mpr hs hg : g ∈ S)

private noncomputable abbrev e : Fin 4 → O :=
  ![z ^ 1 + z ^ 3 + z ^ 9, z ^ 2 + z ^ 5 + z ^ 6, z ^ 4 + z ^ 10 + z ^ 12,
    z ^ 7 + z ^ 8 + z ^ 11]

private noncomputable abbrev ev (v : V) : O :=
  (v 0 : O) * (e 0) + (v 1 : O) * (e 1) + (v 2 : O) * (e 2) + (v 3 : O) * (e 3)

private abbrev cls : Fin 12 → Fin 4 :=
  ![0, 1, 0, 2, 1, 1, 3, 3, 0, 2, 3, 2]

private lemma ev_pack (v : V) : ev v = pack (v ∘ cls) := by
  rw [packE];
  dsimp [ev, cls, e, Function.comp]; ring

private lemma ev_inj : Function.Injective ev := by
  intro a b H; rw [ev_pack, ev_pack] at H;
  have E := pack_inj H; funext i;
  fin_cases i <;>
    first
    | exact congrFun E 0
    | exact congrFun E 1
    | exact congrFun E 3
    | exact congrFun E 6

private abbrev perm (v : W) : W :=
  ![v 8, v 4, v 0, v 9, v 5, v 1, v 10, v 6, v 2, v 11, v 7, v 3]

private lemma permutes (v : W) : σ 3 (by decide) (pack v) = pack (perm v) := by
  rw [packE, packE];
  simp only [map_add, map_mul, map_intCast, map_pow, sz 3 (by decide) (by decide), ← pow_mul];
  norm_num [perm];
  simp only [show z ^ 15 = z ^ 2 from pow_eq_pow_mod _ Z.pow_eq_one,
    show z ^ 18 = z ^ 5 from pow_eq_pow_mod _ Z.pow_eq_one,
    show z ^ 21 = z ^ 8 from pow_eq_pow_mod _ Z.pow_eq_one,
    show z ^ 24 = z ^ 11 from pow_eq_pow_mod _ Z.pow_eq_one,
    show z ^ 27 = z ^ 1 from pow_eq_pow_mod _ Z.pow_eq_one,
    show z ^ 30 = z ^ 4 from pow_eq_pow_mod _ Z.pow_eq_one,
    show z ^ 33 = z ^ 7 from pow_eq_pow_mod _ Z.pow_eq_one,
    show z ^ 36 = z ^ 10 from pow_eq_pow_mod _ Z.pow_eq_one];
  ring

private lemma fieldBasis (x : O) : (x : L) ∈ K ↔ ∃ a : V, ev a = x := by
  rw [fk]; change (σ 3 (by decide) x : L) = (x : L) ↔ _;
  rw [show ((σ 3 (by decide) x : L) = (x : L)) ↔ σ 3 (by decide) x = x from
      ⟨Subtype.ext, congrArg (fun y : O ↦ (y : L))⟩]
  obtain ⟨v, rfl⟩ := pack_surj x; rw [permutes, pack_inj.eq_iff]; constructor
  · intro h; refine ⟨![v 0, v 1, v 3, v 6], ?_⟩; rw [ev_pack]; apply congrArg pack; funext i
    have h0 : v 8 = v 0 := congrFun h 0
    have h1 : v 4 = v 1 := congrFun h 1
    have h2 : v 0 = v 2 := congrFun h 2
    have h3 : v 9 = v 3 := congrFun h 3
    have h4 : v 5 = v 4 := congrFun h 4
    have h5 : v 1 = v 5 := congrFun h 5
    have h6 : v 10 = v 6 := congrFun h 6
    have h7 : v 6 = v 7 := congrFun h 7
    have h8 : v 2 = v 8 := congrFun h 8
    have h9 : v 11 = v 9 := congrFun h 9
    have h10 : v 7 = v 10 := congrFun h 10
    have h11 : v 3 = v 11 := congrFun h 11
    fin_cases i <;> simp [cls] <;> omega
  · rintro ⟨a, H⟩; rw [ev_pack] at H; rw [← pack_inj H]; funext i; fin_cases i <;> rfl

private noncomputable abbrev T : Subalgebra ℤ O :=
  (σ 3 (by decide)).toIntAlgHom.equalizer (AlgHom.id ℤ O)

private lemma T_mem (x : O) : x ∈ T ↔ ∃ a : V, ev a = x := by
  rw [← fieldBasis, fk];
  exact ⟨fun h ↦ congrArg (fun a : O ↦ (a : L)) h, fun h ↦ Subtype.ext h⟩

private noncomputable def lin : V →ₗ[ℤ] O :=
  { toFun := ev, map_add' := by intro a b; simp [ev]; ring,
    map_smul' := by intro n a; simp [ev, zsmul_eq_mul]; ring }

private lemma eu (i : Fin 4) : e i ∈ T :=
  (T_mem _).mpr ⟨Pi.single i 1, by fin_cases i <;> simp [ev]⟩

private lemma oneE : ev (fun _ ↦ -1) = 1 := by
  dsimp [ev, e]; push_cast;
  linear_combination -rel

private abbrev tb : Fin 4 → Fin 4 → V :=
  ![![![0, 1, 2, 0], ![1, 1, 0, 1], ![-3, -2, -3, -2], ![1, 0, 1, 1]],
    ![![1, 1, 0, 1], ![0, 0, 1, 2], ![1, 1, 1, 0], ![-2, -3, -2, -3]],
    ![![-3, -2, -3, -2], ![1, 1, 1, 0], ![2, 0, 0, 1], ![0, 1, 1, 1]],
    ![![1, 0, 1, 1], ![-2, -3, -2, -3], ![0, 1, 1, 1], ![1, 2, 0, 0]]]

private lemma table_mul (i j : Fin 4) : e i * e j = ev (tb i j) := by
  fin_cases i <;> fin_cases j
  · norm_num [e, ev, tb]; linear_combination (-z ^ 5 + z ^ 6) * rel
  · norm_num [e, ev, tb]; linear_combination (-z + z ^ 3) * rel
  · norm_num [e, ev, tb];
    linear_combination (3 * z - z ^ 2 + z ^ 3 - z ^ 6 + z ^ 7 - z ^ 8 + z ^ 9) * rel
  · norm_num [e, ev, tb];
    linear_combination (-z + z ^ 2 - z ^ 3 + z ^ 5 - z ^ 7 + z ^ 8) * rel
  · norm_num [e, ev, tb]; linear_combination (-z + z ^ 3) * rel
  · norm_num [e, ev, tb]; linear_combination (0) * rel
  · norm_num [e, ev, tb]; linear_combination (-z + z ^ 6) * rel
  · norm_num [e, ev, tb]; linear_combination (2 * z + z ^ 2 - z ^ 3 + z ^ 5) * rel
  · norm_num [e, ev, tb];
    linear_combination (3 * z - z ^ 2 + z ^ 3 - z ^ 6 + z ^ 7 - z ^ 8 + z ^ 9) * rel
  · norm_num [e, ev, tb]; linear_combination (-z + z ^ 6) * rel
  · norm_num [e, ev, tb];
    linear_combination
      (-2 * z + 2 * z ^ 2 - 2 * z ^ 3 + 2 * z ^ 4 - z ^ 7 + z ^ 8 - 2 * z ^ 9 + 2 * z ^ 10 -
            z ^ 11 +
          z ^ 12) *
        rel
  · norm_num [e, ev, tb];
    linear_combination (-z ^ 2 + z ^ 3 - z ^ 4 + z ^ 9 - z ^ 10 + z ^ 11) * rel
  · norm_num [e, ev, tb];
    linear_combination (-z + z ^ 2 - z ^ 3 + z ^ 5 - z ^ 7 + z ^ 8) * rel
  · norm_num [e, ev, tb]; linear_combination (2 * z + z ^ 2 - z ^ 3 + z ^ 5) * rel
  · norm_num [e, ev, tb];
    linear_combination (-z ^ 2 + z ^ 3 - z ^ 4 + z ^ 9 - z ^ 10 + z ^ 11) * rel
  · norm_num [e, ev, tb];
    linear_combination
      (-z - z ^ 2 + z ^ 3 + z ^ 4 - 2 * z ^ 5 + 2 * z ^ 7 - z ^ 9 + z ^ 10) * rel

private abbrev vm (a b : V) : V :=
  ![(a 0 * b 1) - 3 * (a 0 * b 2) + (a 0 * b 3) + (a 1 * b 0) + (a 1 * b 2) -
                  2 * (a 1 * b 3) -
                3 * (a 2 * b 0) +
              (a 2 * b 1) +
            2 * (a 2 * b 2) +
          (a 3 * b 0) -
        2 * (a 3 * b 1) +
      (a 3 * b 3),
    (a 0 * b 0) + (a 0 * b 1) - 2 * (a 0 * b 2) + (a 1 * b 0) + (a 1 * b 2) -
                  3 * (a 1 * b 3) -
                2 * (a 2 * b 0) +
              (a 2 * b 1) +
            (a 2 * b 3) -
          3 * (a 3 * b 1) +
        (a 3 * b 2) +
      2 * (a 3 * b 3),
    2 * (a 0 * b 0) - 3 * (a 0 * b 2) + (a 0 * b 3) + (a 1 * b 1) + (a 1 * b 2) -
                  2 * (a 1 * b 3) -
                3 * (a 2 * b 0) +
              (a 2 * b 1) +
            (a 2 * b 3) +
          (a 3 * b 0) -
        2 * (a 3 * b 1) +
      (a 3 * b 2),
    (a 0 * b 1) - 2 * (a 0 * b 2) + (a 0 * b 3) + (a 1 * b 0) + 2 * (a 1 * b 1) -
                  3 * (a 1 * b 3) -
                2 * (a 2 * b 0) +
              (a 2 * b 2) +
            (a 2 * b 3) +
          (a 3 * b 0) -
        3 * (a 3 * b 1) +
      (a 3 * b 2)]

private lemma ev_mul (a b : V) : ev a * ev b = ev (vm a b) := by
  calc
    _ =
        (a 0 : O) * (b 0 : O) * (e 0 * e 0) + (a 0 : O) * (b 1 : O) * (e 0 * e 1) +
                                    (a 0 : O) * (b 2 : O) * (e 0 * e 2) +
                                  (a 0 : O) * (b 3 : O) * (e 0 * e 3) +
                                (a 1 : O) * (b 0 : O) * (e 1 * e 0) +
                              (a 1 : O) * (b 1 : O) * (e 1 * e 1) +
                            (a 1 : O) * (b 2 : O) * (e 1 * e 2) +
                          (a 1 : O) * (b 3 : O) * (e 1 * e 3) +
                        (a 2 : O) * (b 0 : O) * (e 2 * e 0) +
                      (a 2 : O) * (b 1 : O) * (e 2 * e 1) +
                    (a 2 : O) * (b 2 : O) * (e 2 * e 2) +
                  (a 2 : O) * (b 3 : O) * (e 2 * e 3) +
                (a 3 : O) * (b 0 : O) * (e 3 * e 0) +
              (a 3 : O) * (b 1 : O) * (e 3 * e 1) +
            (a 3 : O) * (b 2 : O) * (e 3 * e 2) +
          (a 3 : O) * (b 3 : O) * (e 3 * e 3) :=
      by dsimp only [ev]; ring
    _ = _ := by simp only [table_mul]; norm_num [ev, vm, tb]; ring

private lemma rankK : Module.finrank ℚ K = 4 := by
  let _ : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional { 13 } ℚ L
  have H := IntermediateField.finrank_fixedField_eq_card (Subgroup.zpowers (τ 3 (by decide)))
  change Module.finrank K L = _ at H; rw [Nat.card_zpowers, τ, MulEquiv.orderOf_eq] at H
  have d : orderOf (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 13)) = 3 :=
    (orderOf_eq_iff (by decide)).mpr
      ⟨by decide +kernel, fun m hm hm0 ↦
        (by decide +kernel :
            ∀ i : Fin 3,
              (0 : ℕ) < i.val →
                (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 13)) ^ i.val ≠ 1)
          ⟨m, hm⟩ hm0⟩
  have Q := Module.finrank_mul_finrank ℚ (↥K) L;
  rw [H, d, IsCyclotomicExtension.finrank L (cyclotomic.irreducible_rat (by decide : 0 < 13)),
    show Nat.totient 13 = 12 by decide +kernel] at Q;
  omega

private noncomputable def iso : V ≃ₗ[ℤ] T :=
  let f := LinearMap.codRestrict T.toSubmodule lin (fun v ↦ (T_mem _).mpr ⟨v, rfl⟩)
  LinearEquiv.ofBijective f
    ⟨fun _ _ h ↦ ev_inj (congrArg Subtype.val h), fun x ↦ by
      obtain ⟨a, e⟩ := (T_mem _).mp x.property; exact ⟨a, Subtype.ext e⟩⟩

private lemma iso_coe (a : V) : ((iso a : T) : O) = ev a :=
  rfl

private lemma iso_one : iso (fun _ ↦ -1) = 1 :=
  Subtype.ext oneE

private lemma iso_mul (a b : V) : iso (vm a b) = iso a * iso b :=
  Subtype.ext (ev_mul a b).symm

private abbrev slot : Fin 4 → Fin 4 → ZMod 3 :=
  ![![0, 2, 2, 1], ![1, 0, 2, 2], ![2, 1, 0, 2], ![2, 2, 1, 0]]

private abbrev dot (i : Fin 4) (v : Fin 4 → ZMod 3) :=
  slot i 0 * v 0 + slot i 1 * v 1 + slot i 2 * v 2 + slot i 3 * v 3

private abbrev red (a : V) : Fin 4 → ZMod 3 := fun j ↦ (a j : ZMod 3)

private lemma dot_mul (i : Fin 4) (v w : V) :
    dot i (red (vm v w)) = dot i (red v) * dot i (red w) := by
  let prod' (a b : Fin 4 → ZMod 3) : Fin 4 → ZMod 3 :=
    ![(a 0 * b 1) - 3 * (a 0 * b 2) + (a 0 * b 3) + (a 1 * b 0) + (a 1 * b 2) -
                    2 * (a 1 * b 3) -
                  3 * (a 2 * b 0) +
                (a 2 * b 1) +
              2 * (a 2 * b 2) +
            (a 3 * b 0) -
          2 * (a 3 * b 1) +
        (a 3 * b 3),
      (a 0 * b 0) + (a 0 * b 1) - 2 * (a 0 * b 2) + (a 1 * b 0) + (a 1 * b 2) -
                    3 * (a 1 * b 3) -
                  2 * (a 2 * b 0) +
                (a 2 * b 1) +
              (a 2 * b 3) -
            3 * (a 3 * b 1) +
          (a 3 * b 2) +
        2 * (a 3 * b 3),
      2 * (a 0 * b 0) - 3 * (a 0 * b 2) + (a 0 * b 3) + (a 1 * b 1) + (a 1 * b 2) -
                    2 * (a 1 * b 3) -
                  3 * (a 2 * b 0) +
                (a 2 * b 1) +
              (a 2 * b 3) +
            (a 3 * b 0) -
          2 * (a 3 * b 1) +
        (a 3 * b 2),
      (a 0 * b 1) - 2 * (a 0 * b 2) + (a 0 * b 3) + (a 1 * b 0) + 2 * (a 1 * b 1) -
                    3 * (a 1 * b 3) -
                  2 * (a 2 * b 0) +
                (a 2 * b 2) +
              (a 2 * b 3) +
            (a 3 * b 0) -
          3 * (a 3 * b 1) +
        (a 3 * b 2)]
  have h : red (vm v w) = prod' (red v) (red w) := by
    funext j;
    fin_cases j <;> simp [red, prod', vm]
  rw [h];
  have chk : ∀ i : Fin 4, ∀ a b : Fin 4 → ZMod 3, dot i (prod' a b) = dot i a * dot i b := by
    intro j a b; have zero3 : (3 : ZMod 3) = 0 := by decide
    fin_cases j
    · change
        (0 : ZMod 3) * (prod' a b 0) + (2 : ZMod 3) * (prod' a b 1) +
              (2 : ZMod 3) * (prod' a b 2) +
            (1 : ZMod 3) * (prod' a b 3) =
          ((0 : ZMod 3) * (a 0) + (2 : ZMod 3) * (a 1) + (2 : ZMod 3) * (a 2) +
              (1 : ZMod 3) * (a 3)) *
            ((0 : ZMod 3) * (b 0) + (2 : ZMod 3) * (b 1) + (2 : ZMod 3) * (b 2) +
              (1 : ZMod 3) * (b 3));
      simp only [prod', Matrix.cons_val];
      linear_combination
        ((2 : ZMod 3) * a 0 * b 0 + (1 : ZMod 3) * a 0 * b 1 + (-4 : ZMod 3) * a 0 * b 2 +
                              (1 : ZMod 3) * a 0 * b 3 +
                            (1 : ZMod 3) * a 1 * b 0 +
                          (-5 : ZMod 3) * a 1 * b 3 +
                        (-4 : ZMod 3) * a 2 * b 0 +
                      (-1 : ZMod 3) * a 2 * b 2 +
                    (1 : ZMod 3) * a 2 * b 3 +
                  (1 : ZMod 3) * a 3 * b 0 +
                (-5 : ZMod 3) * a 3 * b 1 +
              (1 : ZMod 3) * a 3 * b 2 +
            (1 : ZMod 3) * a 3 * b 3) *
          zero3
    · change
        (1 : ZMod 3) * (prod' a b 0) + (0 : ZMod 3) * (prod' a b 1) +
              (2 : ZMod 3) * (prod' a b 2) +
            (2 : ZMod 3) * (prod' a b 3) =
          ((1 : ZMod 3) * (a 0) + (0 : ZMod 3) * (a 1) + (2 : ZMod 3) * (a 2) +
              (2 : ZMod 3) * (a 3)) *
            ((1 : ZMod 3) * (b 0) + (0 : ZMod 3) * (b 1) + (2 : ZMod 3) * (b 2) +
              (2 : ZMod 3) * (b 3));
      simp only [prod', Matrix.cons_val];
      linear_combination
        ((1 : ZMod 3) * a 0 * b 0 + (1 : ZMod 3) * a 0 * b 1 + (-5 : ZMod 3) * a 0 * b 2 +
                              (1 : ZMod 3) * a 0 * b 3 +
                            (1 : ZMod 3) * a 1 * b 0 +
                          (2 : ZMod 3) * a 1 * b 1 +
                        (1 : ZMod 3) * a 1 * b 2 +
                      (-4 : ZMod 3) * a 1 * b 3 +
                    (-5 : ZMod 3) * a 2 * b 0 +
                  (1 : ZMod 3) * a 2 * b 1 +
                (1 : ZMod 3) * a 3 * b 0 +
              (-4 : ZMod 3) * a 3 * b 1 +
            (-1 : ZMod 3) * a 3 * b 3) *
          zero3
    · change
        (2 : ZMod 3) * (prod' a b 0) + (1 : ZMod 3) * (prod' a b 1) +
              (0 : ZMod 3) * (prod' a b 2) +
            (2 : ZMod 3) * (prod' a b 3) =
          ((2 : ZMod 3) * (a 0) + (1 : ZMod 3) * (a 1) + (0 : ZMod 3) * (a 2) +
              (2 : ZMod 3) * (a 3)) *
            ((2 : ZMod 3) * (b 0) + (1 : ZMod 3) * (b 1) + (0 : ZMod 3) * (b 2) +
              (2 : ZMod 3) * (b 3));
      simp only [prod', Matrix.cons_val];
      linear_combination
        ((-1 : ZMod 3) * a 0 * b 0 + (1 : ZMod 3) * a 0 * b 1 + (-4 : ZMod 3) * a 0 * b 2 +
                              (1 : ZMod 3) * a 1 * b 0 +
                            (1 : ZMod 3) * a 1 * b 1 +
                          (1 : ZMod 3) * a 1 * b 2 +
                        (-5 : ZMod 3) * a 1 * b 3 +
                      (-4 : ZMod 3) * a 2 * b 0 +
                    (1 : ZMod 3) * a 2 * b 1 +
                  (2 : ZMod 3) * a 2 * b 2 +
                (1 : ZMod 3) * a 2 * b 3 +
              (-5 : ZMod 3) * a 3 * b 1 +
            (1 : ZMod 3) * a 3 * b 2) *
          zero3
    · change
        (2 : ZMod 3) * (prod' a b 0) + (2 : ZMod 3) * (prod' a b 1) +
              (1 : ZMod 3) * (prod' a b 2) +
            (0 : ZMod 3) * (prod' a b 3) =
          ((2 : ZMod 3) * (a 0) + (2 : ZMod 3) * (a 1) + (1 : ZMod 3) * (a 2) +
              (0 : ZMod 3) * (a 3)) *
            ((2 : ZMod 3) * (b 0) + (2 : ZMod 3) * (b 1) + (1 : ZMod 3) * (b 2) +
              (0 : ZMod 3) * (b 3));
      simp only [prod', Matrix.cons_val];
      linear_combination
        ((-5 : ZMod 3) * a 0 * b 2 + (1 : ZMod 3) * a 0 * b 3 + (-1 : ZMod 3) * a 1 * b 1 +
                              (1 : ZMod 3) * a 1 * b 2 +
                            (-4 : ZMod 3) * a 1 * b 3 +
                          (-5 : ZMod 3) * a 2 * b 0 +
                        (1 : ZMod 3) * a 2 * b 1 +
                      (1 : ZMod 3) * a 2 * b 2 +
                    (1 : ZMod 3) * a 2 * b 3 +
                  (1 : ZMod 3) * a 3 * b 0 +
                (-4 : ZMod 3) * a 3 * b 1 +
              (1 : ZMod 3) * a 3 * b 2 +
            (2 : ZMod 3) * a 3 * b 3) *
          zero3
  exact chk i _ _

private noncomputable def split : T →+* (Fin 4 → ZMod 3)
    where
  toFun x i := dot i (red (iso.symm x))
  map_one' := by
    rw [← iso_one, LinearEquiv.symm_apply_apply];
    change (fun i ↦ dot i (red (fun _ ↦ -1))) = 1; decide +kernel
  map_zero' := by rw [iso.symm.map_zero]; funext i; change dot i (red 0) = 0; simp [red, dot]
  map_add' x y := by rw [iso.symm.map_add]; funext i; simp [red, dot]; ring
  map_mul' x
    y := by
    obtain ⟨a, rfl⟩ := iso.surjective x; obtain ⟨b, rfl⟩ := iso.surjective y;
    rw [← iso_mul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply];
    funext j; exact dot_mul j a b

private lemma split_surj : Function.Surjective split := by
  intro w;
  obtain ⟨v, h⟩ :=
    (show Function.Surjective (fun v : Fin 4 → ZMod 3 ↦ (fun i ↦ dot i v)) by decide +kernel)
      w
  refine ⟨iso (fun j ↦ ((v j).val : ℤ)), ?_⟩; change (fun i ↦ dot i (red (iso.symm _))) = w;
  rw [LinearEquiv.symm_apply_apply];
  have e : red (fun j ↦ ((v j).val : ℤ)) = v := by
    funext j;
    change ((((v j).val : ℤ) : ZMod 3)) = v j; norm_cast; exact ZMod.natCast_zmod_val _
  rw [e]; exact h

private lemma split_ker (x : T) : split x = 0 ↔ ∃ y : T, x = 3 * y := by
  constructor
  · obtain ⟨v, rfl⟩ := iso.surjective x; intro h;
    change (fun i ↦ dot i (red (iso.symm (iso v)))) = 0 at h;
    rw [LinearEquiv.symm_apply_apply] at h
    have r : red v = 0 :=
      (show Function.Injective (fun v : Fin 4 → ZMod 3 ↦ (fun i ↦ dot i v)) by decide +kernel)
        (h.trans (by funext i; simp [dot]))
    have d (i : Fin 4) : (3 : ℤ) ∣ v i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (congrFun r i)
    refine ⟨iso (fun j ↦ v j / 3), ?_⟩;
    rw [show (3 : T) * iso (fun j ↦ v j / 3) = (3 : ℤ) • iso (fun j ↦ v j / 3) by
        simp [zsmul_eq_mul],
      ← map_smul];
    apply congrArg iso; funext i; change v i = 3 * (v i / 3); have := d i; omega
  · rintro ⟨y, rfl⟩; rw [map_mul, map_ofNat];
    have Z : (3 : Fin 4 → ZMod 3) = 0 := by decide +kernel
    rw [Z, zero_mul]

private lemma universal_index (x : T) :
    3 ∣ (Algebra.adjoin ℤ ({ x } : Set T)).toSubmodule.toAddSubgroup.index := by
  obtain ⟨i, j, ij, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (split x) (by decide +kernel)
  let f : T →+ ZMod 3 :=
    (Pi.evalAddMonoidHom _ i).comp split.toAddMonoidHom -
      (Pi.evalAddMonoidHom _ j).comp split.toAddMonoidHom
  have sur : Function.Surjective f := by
    intro a; obtain ⟨y, h⟩ := split_surj (Pi.single i a);
    refine ⟨y, ?_⟩; change split y i - split y j = a; rw [h];
    simp [ ij.symm]
  have D : f.ker.index = 3 := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr sur,
      Nat.card_congr (AddSubgroup.topEquiv (G := ZMod 3)).toEquiv, Nat.card_zmod]
  have le : (Algebra.adjoin ℤ ({ x } : Set T)).toSubmodule.toAddSubgroup ≤ f.ker := by
    intro y h; change split y i - split y j = 0; apply sub_eq_zero.mpr;
    change y ∈ Algebra.adjoin ℤ ({ x } : Set T) at h
    induction h using Algebra.adjoin_induction with
    | mem a ha => rw [Set.mem_singleton_iff.mp ha]; exact eq
    | algebraMap n => simp
    | add a b _ _ ha hb => rw [split.map_add, Pi.add_apply, Pi.add_apply, ha, hb]
    | mul a b _ _ ha hb => rw [split.map_mul, Pi.mul_apply, Pi.mul_apply, ha, hb]
  exact D ▸ AddSubgroup.index_dvd_of_le le

private lemma spow (n : ℕ) (N : n.Coprime 13) (B : n < 13) (k : ℕ) :
    σ n N (z ^ k) = z ^ ((n * k) % 13) := by
  rw [map_pow, sz n N B, ← pow_mul];
  exact
    pow_eq_pow_mod _
      Z.pow_eq_one
        -- Sixteen short reductions verify the multiplier on every marked period.


-- Sixteen short reductions verify the multiplier on every marked period.
set_option maxHeartbeats 800000 in -- Check all sixteen multiplier and period pairs.
private lemma cycles (i j : Fin 4) :
    σ (2 ^ i.val) (by exact (by decide : Nat.Coprime 2 13).pow_left _) (e j) = e (j + i) := by
  fin_cases i <;> fin_cases j
  · change σ 1 _ (z ^ 1 + z ^ 3 + z ^ 9) = z ^ 1 + z ^ 3 + z ^ 9;
    simp only [map_add, spow 1 (by decide) (by decide)]
  · change σ 1 _ (z ^ 2 + z ^ 5 + z ^ 6) = z ^ 2 + z ^ 5 + z ^ 6;
    simp only [map_add, spow 1 (by decide) (by decide)]
  · change σ 1 _ (z ^ 4 + z ^ 10 + z ^ 12) = z ^ 4 + z ^ 10 + z ^ 12;
    simp only [map_add, spow 1 (by decide) (by decide)]
  · change σ 1 _ (z ^ 7 + z ^ 8 + z ^ 11) = z ^ 7 + z ^ 8 + z ^ 11;
    simp only [map_add, spow 1 (by decide) (by decide)]
  · change σ 2 _ (z ^ 1 + z ^ 3 + z ^ 9) = z ^ 2 + z ^ 5 + z ^ 6;
    simp only [map_add, spow 2 (by decide) (by decide)]; norm_num; ring
  · change σ 2 _ (z ^ 2 + z ^ 5 + z ^ 6) = z ^ 4 + z ^ 10 + z ^ 12;
    simp only [map_add, spow 2 (by decide) (by decide)]
  · change σ 2 _ (z ^ 4 + z ^ 10 + z ^ 12) = z ^ 7 + z ^ 8 + z ^ 11;
    simp only [map_add, spow 2 (by decide) (by decide)]; norm_num; ring
  · change σ 2 _ (z ^ 7 + z ^ 8 + z ^ 11) = z ^ 1 + z ^ 3 + z ^ 9;
    simp only [map_add, spow 2 (by decide) (by decide)]
  · change σ 4 _ (z ^ 1 + z ^ 3 + z ^ 9) = z ^ 4 + z ^ 10 + z ^ 12;
    simp only [map_add, spow 4 (by decide) (by decide)]; norm_num; ring
  · change σ 4 _ (z ^ 2 + z ^ 5 + z ^ 6) = z ^ 7 + z ^ 8 + z ^ 11;
    simp only [map_add, spow 4 (by decide) (by decide)]; norm_num; ring
  · change σ 4 _ (z ^ 4 + z ^ 10 + z ^ 12) = z ^ 1 + z ^ 3 + z ^ 9;
    simp only [map_add, spow 4 (by decide) (by decide)]; norm_num; ring
  · change σ 4 _ (z ^ 7 + z ^ 8 + z ^ 11) = z ^ 2 + z ^ 5 + z ^ 6;
    simp only [map_add, spow 4 (by decide) (by decide)]; norm_num; ring
  · change σ 8 _ (z ^ 1 + z ^ 3 + z ^ 9) = z ^ 7 + z ^ 8 + z ^ 11;
    simp only [map_add, spow 8 (by decide) (by decide)]; norm_num; ring
  · change σ 8 _ (z ^ 2 + z ^ 5 + z ^ 6) = z ^ 1 + z ^ 3 + z ^ 9;
    simp only [map_add, spow 8 (by decide) (by decide)]; norm_num; ring
  · change σ 8 _ (z ^ 4 + z ^ 10 + z ^ 12) = z ^ 2 + z ^ 5 + z ^ 6;
    simp only [map_add, spow 8 (by decide) (by decide)]; norm_num; ring
  · change σ 8 _ (z ^ 7 + z ^ 8 + z ^ 11) = z ^ 4 + z ^ 10 + z ^ 12;
    simp only [map_add, spow 8 (by decide) (by decide)]; norm_num; ring

private abbrev ECoord (i : Fin 4) : V :=
  Pi.single i 1

private lemma evalEC (i : Fin 4) : ev (ECoord i) = e i := by
  fin_cases i <;> simp [ECoord, ev]

private abbrev DCoord (i : Fin 4) : V :=
  ECoord (i + 1) - ECoord i

private lemma evalDC (i : Fin 4) : ev (DCoord i) = e (i + 1) - e i := by
  change lin (_ - _) = _; rw [lin.map_sub]; exact congrArg₂ (· - ·) (evalEC _) (evalEC _)

private lemma minimal (x : O) (Y : Fin 4 → O) (A : Function.Injective Y)
    (C : ∀ i, ∃ g : L ≃ₐ[ℚ] L, RingOfIntegers.mapRingHom g.toRingHom x = Y i) (f : ℚ[X])
    (M : f.Monic) (D : f.natDegree = 4) (R : aeval (x : L) f = 0) : minpoly ℚ (x : L) = f := by
  classical
  let q := minpoly ℚ (x : L); have mq : q.Monic := minpoly.monic x.isIntegral_coe.tower_top
  let F := q.map (algebraMap ℚ L); let S := Finset.univ.image (fun j ↦ ((Y j) : L));
  have inj : Function.Injective (fun j ↦ ((Y j) : L)) := fun _ _ e ↦ A (Subtype.ext e)
  have card : S.card = 4 := by rw [Finset.card_image_of_injective _ inj]; rfl
  have low :=
    Polynomial.card_le_degree_of_subset_roots (p := F) (Z := S)
      (by
        intro y hy; change y ∈ S at hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy;
        obtain ⟨g, G⟩ := C i;
        rw [mem_roots (mq.map _).ne_zero, IsRoot.def, eval_map, ← aeval_def, ← G];
        exact minpoly.aeval_algHom ℚ g.toAlgHom (x : L))
  rw [card, mq.natDegree_map] at low;
  exact (eq_of_monic_of_dvd_of_natDegree_le mq M (minpoly.dvd _ _ R) (D ▸ low)).symm

private lemma indexM (x : T) (H : (minpoly ℚ ((x : O) : L)).natDegree = 4)
    (M : Matrix (Fin 4) (Fin 4) ℤ) (P : ∀ j : Fin 4, iso (fun i ↦ M i j) = x ^ j.val) :
    (Algebra.adjoin ℤ ({ x } : Set T)).toSubmodule.toAddSubgroup.index = M.det.natAbs := by
  let F : T →ₐ[ℤ] L := ((algebraMap O L).toIntAlgHom).comp T.val;
  have inj : Function.Injective F := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have I : IsIntegral ℤ x := (isIntegral_algHom_iff F inj).mp (x : O).isIntegral_coe
  have im : IsIntegral ℤ ((x : O) : L) := (x : O).isIntegral_coe
  have rd := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ im
  have Z : (minpoly ℤ x).natDegree = 4 := by
    rw [rd, (minpoly.monic im).natDegree_map] at H;
    rw [← minpoly.algHom_eq F inj x]; exact H
  let pb := Algebra.adjoin.powerBasis' I;
  let BB := pb.basis.reindex (finCongr (Algebra.adjoin.powerBasis'_dim I |>.trans Z))
  let B := Module.Basis.ofEquivFun iso.symm
  have V (j : Fin 4) : ((BB j) : T) = x ^ j.val := by
    dsimp only [BB, pb];
    rw [Basis.reindex_apply, PowerBasis.basis_eq_pow, Algebra.adjoin.powerBasis'_gen]; rfl
  rw [AddSubgroup.index_eq_natAbs_det B _ BB, Basis.det_apply]; congr 2; ext i j;
  rw [Basis.toMatrix_apply, Basis.ofEquivFun_repr_apply, V, ← P j,
    LinearEquiv.symm_apply_apply]

private noncomputable abbrev period : T :=
  iso ![1, 0, 0, 0]

private lemma val_period : ((period : T) : O) = e 0 := by change ev _ = _; norm_num [ev]

private lemma min_period :
    minpoly ℚ (((period : T) : O) : L) = X ^ 4 + X ^ 3 + 2 * X ^ 2 - 4 * X + 3 := by
  rw [val_period]; apply minimal (e 0) e
  · intro i j e; apply (show Function.Injective ECoord by decide +kernel); apply ev_inj;
    rw [evalEC, evalEC]; exact e
  · intro i; refine ⟨τ (2 ^ i.val) ((by decide : Nat.Coprime 2 13).pow_left _), ?_⟩;
    change σ _ _ (e 0) = _
    simpa only [zero_add] using cycles i 0
  · monicity!
  · compute_degree!
  · let x : O := e 0;
    have h : x ^ 4 + x ^ 3 + 2 * x ^ 2 - 4 * x + 3 = 0 := by
      simp only [x, Matrix.cons_val];
      linear_combination
        (3 - 7 * z + 6 * z ^ 2 - 5 * z ^ 3 + 8 * z ^ 4 - 2 * z ^ 5 + 3 * z ^ 6 - 3 * z ^ 7 +
                                  3 * z ^ 8 -
                                9 * z ^ 9 +
                              11 * z ^ 10 -
                            5 * z ^ 11 +
                          6 * z ^ 12 -
                        z ^ 14 -
                      3 * z ^ 15 +
                    4 * z ^ 16 -
                  4 * z ^ 17 +
                4 * z ^ 18 -
              z ^ 23 +
            z ^ 24) *
          rel
    have a := congrArg (algebraMap O L) h;
    simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, aeval_X];
    simpa only [x, map_add, map_sub, map_pow, map_mul, map_ofNat, map_zero] using a

private abbrev pm_period : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 1, 0, -5], ![-1, 0, 1, -3], ![-1, 0, 2, -6], ![-1, 0, 0, -3]]

private lemma idx_period :
    (Algebra.adjoin ℤ ({ period } : Set T)).toSubmodule.toAddSubgroup.index = 3 := by
  have H : (minpoly ℚ (((period : T) : O) : L)).natDegree = 4 := by
    rw [min_period];
    compute_degree!
  have pows (j : Fin 4) : iso (fun i ↦ pm_period i j) = period ^ j.val := by
    fin_cases j
    · change iso _ = period ^ 0; rw [pow_zero, ← iso_one]; apply congrArg iso; decide +kernel
    · change iso _ = period ^ 1; rw [pow_one]; apply congrArg iso; decide +kernel
    · change iso _ = period ^ 2; rw [pow_two, ← iso_mul]; apply congrArg iso; decide +kernel
    · change iso _ = period ^ 3; rw [pow_succ, pow_two, ← iso_mul, ← iso_mul];
      apply congrArg iso; decide +kernel
  rw [indexM period H pm_period pows];
  rw [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four];
  norm_num [pm_period, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]

private noncomputable abbrev gap : T :=
  iso ![-1, 1, 0, 0]

private lemma val_gap : ((gap : T) : O) = (e 1 - e 0) := by
  change ev _ = _; norm_num [ev];
  ring

private lemma min_gap : minpoly ℚ (((gap : T) : O) : L) = X ^ 4 + 13 * X + 39 := by
  rw [val_gap]; apply minimal (e 1 - e 0) (fun i : Fin 4 ↦ e (i + 1) - e i)
  · intro i j e; apply (show Function.Injective DCoord by decide +kernel); apply ev_inj;
    rw [evalDC, evalDC]; exact e
  · intro i; refine ⟨τ (2 ^ i.val) ((by decide : Nat.Coprime 2 13).pow_left _), ?_⟩;
    change σ _ _ (e 1 - e 0) = _
    rw [map_sub, cycles, cycles, zero_add, add_comm (1 : Fin 4) i]
  · monicity!
  · compute_degree!
  · let x : O := (e 1 - e 0);
    have h : x ^ 4 + 13 * x + 39 = 0 := by
      simp only [x, e, Matrix.cons_val];
      linear_combination
        (39 - 52 * z + 26 * z ^ 2 - 26 * z ^ 3 + 14 * z ^ 4 + 8 * z ^ 5 + 14 * z ^ 6 -
                                        39 * z ^ 7 +
                                      31 * z ^ 8 -
                                    36 * z ^ 9 +
                                  19 * z ^ 10 +
                                2 * z ^ 11 +
                              15 * z ^ 12 +
                            4 * z ^ 14 -
                          26 * z ^ 15 +
                        2 * z ^ 16 -
                      2 * z ^ 17 +
                    10 * z ^ 18 +
                  4 * z ^ 19 -
                4 * z ^ 21 -
              z ^ 23 +
            z ^ 24) *
          rel
    have a := congrArg (algebraMap O L) h;
    simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, aeval_X];
    simpa only [x, map_add, map_sub, map_pow, map_mul, map_ofNat, map_zero] using a

private abbrev pm_gap : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, -1, -2, 11], ![-1, 1, -1, 10], ![-1, 0, 3, 15], ![-1, 0, 0, 3]]

private lemma idx_gap :
    (Algebra.adjoin ℤ ({ gap } : Set T)).toSubmodule.toAddSubgroup.index = 81 := by
  have H : (minpoly ℚ (((gap : T) : O) : L)).natDegree = 4 := by rw [min_gap]; compute_degree!
  have pows (j : Fin 4) : iso (fun i ↦ pm_gap i j) = gap ^ j.val := by
    fin_cases j
    · change iso _ = gap ^ 0; rw [pow_zero, ← iso_one]; apply congrArg iso; decide +kernel
    · change iso _ = gap ^ 1; rw [pow_one]; apply congrArg iso; decide +kernel
    · change iso _ = gap ^ 2; rw [pow_two, ← iso_mul]; apply congrArg iso; decide +kernel
    · change iso _ = gap ^ 3; rw [pow_succ, pow_two, ← iso_mul, ← iso_mul];
      apply congrArg iso; decide +kernel
  rw [indexM gap H pm_gap pows]; rw [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four];
  norm_num [pm_gap, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]

private lemma generates (x : T) (D : (minpoly ℚ ((x : O) : L)).natDegree = 4) :
    ℚ⟮((x : O) : L)⟯ = K := by
  let _ : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional { 13 } ℚ L
  have I : IsIntegral ℚ ((x : O) : L) := (x : O).isIntegral_coe.tower_top
  apply
    IntermediateField.eq_of_le_of_finrank_eq
      (IntermediateField.adjoin_simple_le_iff.mpr
        ((fieldBasis _).mpr ((T_mem _).mp x.property)))
  rw [IntermediateField.adjoin.finrank I, D, rankK]

private lemma lower (x : T) (gen : ℚ⟮((x : O) : L)⟯ = K) :
    3 ≤ (Algebra.adjoin ℤ ({ x } : Set T)).toSubmodule.toAddSubgroup.index := by
  let F : T →ₐ[ℤ] L := ((algebraMap O L).toIntAlgHom).comp T.val
  have inj : Function.Injective F := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have im : IsIntegral ℤ ((x : O) : L) := (x : O).isIntegral_coe
  have I : IsIntegral ℤ x := (isIntegral_algHom_iff F inj).mp im
  have D : (minpoly ℚ ((x : O) : L)).natDegree = 4 := by
    rw [← IntermediateField.adjoin.finrank im.tower_top, gen, rankK]
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ im,
    (minpoly.monic im).natDegree_map] at D
  have Z : (minpoly ℤ x).natDegree = 4 := by rw [← minpoly.algHom_eq F inj x]; exact D
  let A := Algebra.adjoin ℤ ({ x } : Set T); let pb := Algebra.adjoin.powerBasis' I
  let B := Module.Basis.ofEquivFun iso.symm;
  let _ : Module.Free ℤ T := Module.Free.of_basis B;
  let _ : Module.Finite ℤ T := Module.Finite.of_basis B
  have R : Module.finrank ℤ (↥A.toSubmodule) = Module.finrank ℤ T := by
    change Module.finrank ℤ (↥A) = _;
    rw [pb.finrank, Algebra.adjoin.powerBasis'_dim, Z, ← iso.finrank_eq]; simp [V]
  have finite := Submodule.finiteQuotientOfFreeOfRankEq A.toSubmodule R
  apply Nat.le_of_dvd _ (universal_index x); change 0 < Nat.card (T ⧸ A.toSubmodule);
  exact Nat.card_pos

end ThirteenthQuartic
open ThirteenthQuartic NumberField Polynomial IntermediateField IsCyclotomicExtension

/-- **The least power index in the quartic field of conductor thirteen.**

Let a multiplier of order three act on a primitive thirteenth root of unity. The four
sums over its cosets form an integral basis of its quartic fixed field. The first period
has minimal polynomial $T^4+T^3+2T^2-4T+3$ and power index $3$. The second period minus
the first generates the same field, with minimal polynomial $T^4+13T+39$ and index $81$.
Reduction of the integer ring modulo $3$ gives four copies of the field of three elements.
Every generator has equal values in at least two copies, so $3$ divides its index and the
first period attains the minimum.

Source: Keith Conrad, [*Galois Groups of Cubics and Quartics*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf#page=13),
Table 9, p. 13, gives the polynomial and its cyclic group. The period model, the integral
basis and the index comparison are derived here. -/
public theorem least_power_index_thirteenth_quartic :
    let L := CyclotomicField 13 ℚ;
    let O := 𝓞 L
    let _ : NeZero ((13 : ℕ) : ℚ) := ⟨by norm_num⟩
    let _ : IsCyclotomicExtension { 13 } ℚ L := CyclotomicField.isCyclotomicExtension 13 ℚ
    let z : O := (zeta_spec 13 ℚ L).toInteger
    let g :=
      (autEquivPow L (cyclotomic.irreducible_rat (by decide : 0 < 13))).symm
        (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 13))
    let K := IntermediateField.fixedField (Subgroup.zpowers g)
    let T := (RingOfIntegers.mapRingHom g.toRingHom).toIntAlgHom.equalizer (AlgHom.id ℤ O)
    let e : Fin 4 → O :=
      ![z ^ 1 + z ^ 3 + z ^ 9, z ^ 2 + z ^ 5 + z ^ 6, z ^ 4 + z ^ 10 + z ^ 12,
        z ^ 7 + z ^ 8 + z ^ 11]
    let E (a : Fin 4 → ℤ) :=
      (a 0 : O) * e 0 + (a 1 : O) * e 1 + (a 2 : O) * e 2 + (a 3 : O) * e 3
    let idx (x : T) := (Algebra.adjoin ℤ ({ x } : Set T)).toSubmodule.toAddSubgroup.index
    Module.finrank ℚ K = 4 ∧
      Function.Injective E ∧
        (∀ y : O, (y : L) ∈ K ↔ y ∈ T) ∧
          (∀ y : O, y ∈ T ↔ ∃ a, E a = y) ∧
            (∃ a b : T,
                (a : O) = e 0 ∧
                  (b : O) = e 1 - e 0 ∧
                    ℚ⟮((a : O) : L)⟯ = K ∧
                      ℚ⟮((b : O) : L)⟯ = K ∧
                        minpoly ℚ ((a : O) : L) = X ^ 4 + X ^ 3 + 2 * X ^ 2 - 4 * X + 3 ∧
                          minpoly ℚ ((b : O) : L) = X ^ 4 + 13 * X + 39 ∧
                            idx a = 3 ∧ idx b = 81) ∧
              (∃ f : T →+* (Fin 4 → ZMod 3),
                  Function.Surjective f ∧
                    (∀ x, f x = 0 ↔ ∃ y, x = 3 * y) ∧
                      ∀ x, ∃ i j : Fin 4, i ≠ j ∧ f x i = f x j) ∧
                ∀ x : T, 3 ∣ idx x ∧ (ℚ⟮((x : O) : L)⟯ = K → 3 ≤ idx x) := by
  intro L' O' _ _ z g K' T' e' E idx
  refine
    ⟨rankK, ev_inj, fun y ↦ (fieldBasis y).trans (T_mem y).symm, T_mem, ?_, ?_, fun x ↦
      ⟨universal_index x, lower x⟩⟩
  · refine
      ⟨period, gap, val_period, val_gap, generates period ?_, generates gap ?_, min_period,
        min_gap, idx_period, idx_gap⟩
    · rw [min_period]; compute_degree!
    · rw [min_gap]; compute_degree!
  · exact
      ⟨split, split_surj, split_ker, fun x ↦
        Fintype.exists_ne_map_eq_of_card_lt (split x) (by decide +kernel)⟩

/-- **The three-adic root clusters of the thirteenth quartic.**

The four three-adic roots of $X^4+13X+39$ reduce to $5,11,14,24$ modulo $27$.
Modulo $3$ their clusters have sizes $3,1$; modulo $9$ only the pair $5,14$ remains
together; modulo $27$ the four are separated. These are reductions of actual roots,
not a count of solutions to a polynomial congruence.

Source: Keith Conrad, [*Galois Groups of Cubics and Quartics*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf#page=13),
Table 9, p. 13. The polynomial is printed there; the local lifting and root clusters are
derived here. -/
public theorem three_adic_root_clusters_thirteenth_quartic :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ r : Fin 4 → ℤ_[3],
      Function.Injective r ∧
        (∀ x : ℤ_[3], x ^ 4 + 13 * x + 39 = 0 ↔ ∃ i, r i = x) ∧
          (∀ i,
              PadicInt.toZModPow 3 (r i) =
                ((![5, 11, 14, 24] : Fin 4 → ℕ) i : ZMod (3 ^ 3))) ∧
            (∀ i,
                (Finset.univ.filter
                      (fun j ↦
                        PadicInt.toZModPow 1 (r i) = PadicInt.toZModPow 1 (r j))).card =
                  (![3, 3, 3, 1] : Fin 4 → ℕ) i) ∧
              (∀ i,
                (Finset.univ.filter
                      (fun j ↦
                        PadicInt.toZModPow 2 (r i) = PadicInt.toZModPow 2 (r j))).card =
                  (![2, 1, 2, 1] : Fin 4 → ℕ) i) :=
  allRoots

end MetaMathlibExt
