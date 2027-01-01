/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MaximalHall.BinaryStabilizers
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import MathlibExt.LinearAlgebra.Matrix.TransvectionGeneration
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Abel
import Mathlib.GroupTheory.IndexNormal

/-!
# The general linear group in binary dimension five

The determinant and the center of the special linear group are trivial here.
We work with linear equivalences and use coordinates to recognize the elementary
transvections. In dimension four each elementary transvection is a square.
-/

namespace MaximalHall
open Matrix Module MulAction Submodule
local notation "F" => ZMod 2
local notation "V" => Fin 5 → F
local notation "G" => V ≃ₗ[F] V

private noncomputable def coordinates (n : ℕ) :
    GL (Fin n) F ≃* ((Fin n → F) ≃ₗ[F] (Fin n → F)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv F _)

private theorem onto (n : ℕ) : Function.Surjective
    (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) F →* GL (Fin n) F) := by
  intro g
  have h : g.val.det ≠ 0 := (isUnit_det_of_invertible g.val).ne_zero
  exact ⟨⟨g.val, (show ∀ a : F, a ≠ 0 → a = 1 by decide) _ h⟩, Units.ext rfl⟩

/-- A subgroup of the binary general linear group containing all elementary
transvections is the full group. This follows from
`Matrix.GeneralLinearGroup.range_toGL_eq_closure_transvections` since every
invertible binary matrix has determinant one. -/
private theorem generated {n : ℕ} (H : Subgroup (GL (Fin n) F))
    (all : ∀ g : GL (Fin n) F, ∀ i j c, i ≠ j → g.val = transvection i j c → g ∈ H) :
    H = ⊤ := by
  apply top_unique
  rw [← MonoidHom.range_eq_top.mpr (onto n),
    GeneralLinearGroup.range_toGL_eq_closure_transvections, Subgroup.closure_le]
  rintro g ⟨i, j, c, h, _, e⟩
  exact all g i j c h e

private theorem missing_transvection (H : Subgroup G) (ht : H ≠ ⊤) :
    ∃ y : V, y ≠ 0 ∧ ∃ f : Dual F V, ∃ h : f y = 0, LinearEquiv.transvection h ∉ H := by
  by_contra! hall
  have he : H.comap (coordinates 5).toMonoidHom = ⊤ := by
    apply generated
    intro g i j c hij hg
    let y : V := Pi.single i 1
    have hy : y ≠ 0 := fun h => one_ne_zero (by simpa [y] using congrFun h i : (1 : F) = 0)
    let f : Dual F V := c • LinearMap.proj j
    have hf : f y = 0 := by simp [f, y, hij.symm]
    have eq : coordinates 5 g = LinearEquiv.transvection hf := by
      apply LinearEquiv.ext; intro v
      change g.val *ᵥ v = v + (c * v j) • Pi.single i (1 : F)
      rw [hg, transvection, add_mulVec, one_mulVec, single_mulVec_eq]
    exact show coordinates 5 g ∈ H by rw [eq]; exact hall y hy f hf
  apply ht
  apply top_unique
  intro g _
  obtain ⟨u, rfl⟩ := (coordinates 5).surjective g
  exact show u ∈ H.comap (coordinates 5).toMonoidHom by rw [he]; trivial

private theorem square_transvection (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k)
    (hkj : k ≠ j) (c : F) :
    (transvection i k c * transvection k j (1 : F)) ^ 2 = transvection i j c := by
  have hsum (X : Matrix (Fin 4) (Fin 4) F) : X + X = 0 := by
    ext
    exact (show ∀ x : F, x + x = 0 by decide) _
  simp (disch := first | exact hij.symm | exact hkj.symm | exact hik.symm) only
    [sq, transvection, add_mul, mul_add, one_mul, mul_one, single_mul_single_of_ne,
      single_mul_single_same, add_zero]
  abel_nf
  simp [two_smul, hsum, show (3 : F) = 1 by decide]

private theorem no_half (H : Subgroup (GL (Fin 4) F)) (h : H.index = 2) : False := by
  have : H.Normal := Subgroup.normal_of_index_eq_two h
  have he : H = ⊤ := by
    apply generated
    intro g i j c hij hg
    obtain ⟨k, hik, hkj⟩ := (show ∀ i j : Fin 4, ∃ k, i ≠ k ∧ k ≠ j by decide) i j
    let A := GeneralLinearGroup.mk'' (transvection i k c)
      (by rw [det_transvection_of_ne _ _ hik]; exact isUnit_one)
    let B := GeneralLinearGroup.mk'' (transvection k j (1 : F))
      (by rw [det_transvection_of_ne _ _ hkj]; exact isUnit_one)
    have eq : g = (A * B) ^ 2 := by
      apply Units.ext
      rw [hg, Units.val_pow_eq_pow_val]
      exact (square_transvection i j k hij hik hkj c).symm
    rw [eq]
    simpa only [h] using H.pow_index_mem (A * B)
  rw [he, Subgroup.index_top] at h
  contradiction

private theorem stabilizer_size (H : Subgroup G) (ht : H ≠ ⊤)
    {x : V} (hx : x ≠ 0) (hd : 5 ∣ Nat.card (stabilizer H x))
    (tr : ∀ y : V, y ≠ 0 → ∃ g : H, g • y = x) :
    Nat.card (stabilizer H x) ∣ 20160 ∧ Nat.card (stabilizer H x) ≠ 160 ∧
      Nat.card (stabilizer H x) ≠ 10080 := by
  have hc : Nat.card V = 32 := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]; decide
  obtain ⟨ρ, hi⟩ := stabilizer_embedding hc H hx hd tr (missing_transvection H ht)
  let Q := V ⧸ F ∙ x
  have dim : finrank F Q = 4 := by
    have h := (F ∙ x).finrank_quotient_add_finrank
    rw [finrank_span_singleton hx, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    unfold Q
    omega
  let e := LinearEquiv.ofFinrankEq (R := F) Q (Fin 4 → F) (by simp [dim])
  let a := (LinearMap.GeneralLinearGroup.generalLinearEquiv F Q).symm.trans
    ((LinearMap.GeneralLinearGroup.congrLinearEquiv e).trans GeneralLinearGroup.toLin.symm)
  let K := (a.toMonoidHom.comp ρ).range
  have eq : Nat.card (stabilizer H x) = Nat.card K :=
    Nat.card_congr (MonoidHom.ofInjective (f := a.toMonoidHom.comp ρ)
      (a.injective.comp hi)).toEquiv
  have h4 : Nat.card (GL (Fin 4) F) = 20160 := by
    rw [card_GL_field, ZMod.card, Fin.prod_univ_four]
    decide
  rw [eq]
  refine ⟨K.card_subgroup_dvd_card.trans (dvd_of_eq h4), ?_, ?_⟩
  · have hn := no_subgroup_160
      (by rw [Module.natCard_eq_pow_finrank (K := F), dim, Nat.card_zmod]; decide) ρ.range
    rw [← eq, Nat.card_congr (MonoidHom.ofInjective hi).toEquiv]
    exact hn
  · intro half
    have he := K.card_mul_index
    rw [half, h4] at he
    exact no_half K (by omega)

/-- The automorphism group of the five-dimensional binary coordinate space has
order 9999360 and is isomorphic to the projective special linear group. -/
public theorem binary_group :
    Nat.card G = 9999360 ∧ Nonempty (G ≃* ProjectiveSpecialLinearGroup (Fin 5) F) := by
  constructor
  · rw [Nat.card_congr (coordinates 5).symm.toEquiv, card_GL_field,
      ZMod.card, Fin.prod_univ_five]
    decide
  · have e : Subgroup.center (SpecialLinearGroup (Fin 5) F) = ⊥ := by
      apply bot_unique
      intro A hA
      obtain ⟨r, hr, e⟩ := SpecialLinearGroup.mem_center_iff.mp hA
      have hr' : r = 1 := (show ∀ a : F, a ^ 5 = 1 → a = 1 by decide) _ (by simpa using hr)
      rw [Subgroup.mem_bot]
      apply Subtype.ext
      rw [← e, hr', map_one]
      rfl
    let a := MulEquiv.ofBijective _ ⟨SpecialLinearGroup.toGL_injective, onto 5⟩
    let b := (QuotientGroup.quotientMulEquivOfEq e).trans QuotientGroup.quotientBot
    exact ⟨(coordinates 5).symm.trans (a.symm.trans b.symm)⟩

private theorem move_point {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) : ∃ g : G, g x = y := by
  let a := LinearEquiv.toSpanNonzeroSingleton F V x hx
  let b := LinearEquiv.toSpanNonzeroSingleton F V y hy
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  have h := hg (a 1)
  rw [LinearEquiv.trans_apply, a.symm_apply_apply] at h
  change (1 : F) • y = g ((1 : F) • x) at h
  exact ⟨g, by simpa using h.symm⟩

/-- The linear automorphism group of the five-dimensional binary coordinate
space is simple and each maximal subgroup has order coprime to its index. -/
public theorem binary_linear :
    IsSimpleGroup G ∧ ∀ H : Subgroup G, IsCoatom H → Nat.Coprime (Nat.card H) H.index := by
  have hg := binary_group.1
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let X : SubMulAction G V :=
    ⟨{x | x ≠ 0}, fun g _ h => mt (smul_eq_zero_iff_eq g).mp h⟩
  have hx : Nat.card X = 31 := by
    change Nat.card (↑({0} : Set V)ᶜ) = 31
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, Nat.card_fun, Nat.card_fin,
      Nat.card_zmod]
    decide
  have : FaithfulSMul G X := by
    constructor
    intro g k h
    apply LinearEquiv.ext
    intro x
    by_cases h0 : x = 0
    · simp [h0]
    · exact congrArg (fun z : X => z.val) (h ⟨x, h0⟩)
  have : IsPretransitive G X := ⟨fun x y => by
    obtain ⟨g, h⟩ := move_point x.property y.property
    exact ⟨g, Subtype.ext h⟩⟩
  have stabs (H : Subgroup G) (ht : H ≠ ⊤) (tr : IsPretransitive H X) (x : X)
      (hd : 5 ∣ Nat.card (stabilizer H x)) :
      Nat.card (stabilizer H x) ∣ 20160 ∧ Nat.card (stabilizer H x) ≠ 160 ∧
        Nat.card (stabilizer H x) ≠ 10080 := by
    have st : stabilizer H x = stabilizer H x.val := by
      ext g
      exact Subtype.ext_iff
    rw [st] at hd ⊢
    apply stabilizer_size H ht x.property hd
    intro y hy
    obtain ⟨g, h⟩ := exists_smul_eq H (⟨y, hy⟩ : X) x
    exact ⟨g, congrArg (fun z : X => z.val) h⟩
  obtain ⟨simple, order⟩ := prime_degree_reduction hg hx stabs
  refine ⟨simple, fun H h => ?_⟩
  have he := H.card_mul_index
  rw [hg] at he
  by_cases irr : ∀ W : Submodule F V, (∀ g : H, ∀ v ∈ W, g • v ∈ W) → W = ⊥ ∨ W = ⊤
  · have tr : IsPretransitive H X := ⟨fun x y => by
      obtain ⟨g, e⟩ := transitive_of_irreducible H
        (by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]; decide) irr x.property y.property
      exact ⟨g, Subtype.ext e⟩⟩
    rw [order H h tr] at he ⊢
    rw [show H.index = 64512 by omega]
    decide
  push Not at irr
  obtain ⟨W, hw, hb, ht⟩ := irr
  rcases reducible_index (by simp) H h W hw hb ht with e | e
  · rw [e] at he ⊢
    rw [show Nat.card H = 322560 by omega]
    decide
  · rw [e] at he ⊢
    rw [show Nat.card H = 64512 by omega]
    decide

end MaximalHall
