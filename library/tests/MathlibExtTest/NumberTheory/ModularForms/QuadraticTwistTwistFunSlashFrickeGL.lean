/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.QuadraticTwistTwistFunSlashFrickeGL
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import MathlibExt.NumberTheory.ModularForms.AtkinLehnerProduct

/-!
Tests for `MathlibExt.NumberTheory.ModularForms.QuadraticTwistTwistFunSlashFrickeGL`: both signs
of `χ(-A)` for the character modulo `3`, a proper divisor `B` of the composite conductor `4`, the
extreme factorisations `N = N · 1` and `N = 1 · N`, the trivial character modulo `1`, and the
pointwise formula.
-/

open CongruenceSubgroup
open scoped ModularForm

namespace MathlibExtTest.NumberTheory.ModularForms.QuadraticTwistTwistFunSlashFrickeGL

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The quadratic character modulo a prime, with complex values. -/
private noncomputable def legendreChar (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- The nontrivial character modulo `4`, with complex values. -/
private noncomputable def fourChar : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private lemma legendreChar_eq {p : ℕ} [Fact p.Prime] {a : ZMod p} {e : ℤ}
    (h : quadraticChar (ZMod p) a = e) : legendreChar p a = e :=
  congrArg (Int.cast : ℤ → ℂ) h

private lemma fourChar_neg_one : fourChar (-1) = -1 := by
  have h : fourChar (-1) = ((-1 : ℤ) : ℂ) :=
    congrArg (Int.cast : ℤ → ℂ) (by decide : ZMod.χ₄ (-1) = -1)
  simpa using h

private lemma legendreChar_isQuadratic (p : ℕ) [Fact p.Prime] : (legendreChar p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

private lemma fourChar_isQuadratic : fourChar.IsQuadratic := ZMod.isQuadratic_χ₄.comp _

-- A nontrivial character modulo a prime is primitive.
private lemma isPrimitive_of_ne_one {p : ℕ} [hp : Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) : χ.IsPrimitive :=
  ((Nat.dvd_prime hp.out).mp χ.conductor_dvd_level).resolve_left fun h =>
    hχ (χ.eq_one_iff_conductor_eq_one.mpr h)

private lemma legendreChar_isPrimitive {p : ℕ} [Fact p.Prime] (hp : ringChar (ZMod p) ≠ 2) :
    (legendreChar p).IsPrimitive := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hp
  refine isPrimitive_of_ne_one fun h => ?_
  have h1 := legendreChar_eq ha
  rw [h, MulChar.one_apply a.isUnit] at h1
  norm_num at h1

-- Every unit modulo `4` is trivial modulo `2`, but the character is `-1` at `-1`.
private lemma fourChar_isPrimitive : fourChar.IsPrimitive := by
  by_contra hne
  have hdvd : fourChar.conductor ∣ 2 := by
    have hmem : fourChar.conductor ∈ Nat.divisors 4 :=
      Nat.mem_divisors.mpr ⟨fourChar.conductor_dvd_level, by norm_num⟩
    rw [show Nat.divisors 4 = {1, 2, 4} by decide] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact h ▸ one_dvd 2
    · exact h ▸ dvd_rfl
    · exact absurd h hne
  have hker := (DirichletCharacter.factorsThrough_iff_ker_unitsMap (by norm_num : 2 ∣ 4)).mp
    (DirichletCharacter.FactorsThrough.mono _ fourChar.factorsThrough_conductor hdvd (by norm_num))
  have hone : fourChar.toUnitHom (-1) = 1 :=
    hker (MonoidHom.mem_ker.mpr (Subsingleton.elim _ _))
  have h := congrArg (Units.val : ℂˣ → ℂ) hone
  rw [MulChar.coe_toUnitHom, Units.val_neg, Units.val_one, fourChar_neg_one, Units.val_one] at h
  norm_num at h

-- The theorem with the level and the sign written as numbers.
private lemma exists_of_eq {N A d L : ℕ} [NeZero N] [NeZero A] [NeZero d] [NeZero L]
    (hL : A * d ^ 2 = L) {ε : ℂ} (f : CuspForm (Gamma0 N) 2) {χ : DirichletCharacter ℂ d}
    (hε : χ (-(A : ZMod d)) = ε) (hχ : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (W : ModularForm.AtkinLehnerDatum N A) (hA : A.Coprime d) (hB : W.R ∣ d) :
    ∃ g : CuspForm (Gamma0 N) 2, ⇑g = ModularForm.alSlash W 2 ⇑f ∧
      CuspForm.twistFun 2 f χ ∣[(2 : ℤ)] ModularForm.frickeGL L = ε • CuspForm.twistFun 2 g χ := by
  subst hL hε
  exact CuspForm.twistFun_slash_frickeGL f hχ hquad W hA hB

/-- The matrix `[[7, 2], [21, 7]]` at `21 = 7 · 3`. -/
private def datumTwentyOne : ModularForm.AtkinLehnerDatum 21 7 := ⟨3, rfl, 1, 2, by norm_num⟩

/-- The matrix `[[22, 7], [33, 11]]` at `33 = 11 · 3`. -/
private def datumThirtyThree : ModularForm.AtkinLehnerDatum 33 11 := ⟨3, rfl, 2, 7, by norm_num⟩

/-- The matrix `[[13, 6], [26, 13]]` at `26 = 13 · 2`. -/
private def datumTwentySix : ModularForm.AtkinLehnerDatum 26 13 := ⟨2, rfl, 1, 6, by norm_num⟩

-- Level `21`, conductor `3`: the Fricke level is `63` and the sign is `χ(-7) = χ(2) = -1`.
example (f : CuspForm (Gamma0 21) 2) :
    ∃ g : CuspForm (Gamma0 21) 2, ⇑g = ModularForm.alSlash datumTwentyOne 2 ⇑f ∧
      CuspForm.twistFun 2 f (legendreChar 3) ∣[(2 : ℤ)] ModularForm.frickeGL 63 =
        -CuspForm.twistFun 2 g (legendreChar 3) := by
  have hε : legendreChar 3 (-((7 : ℕ) : ZMod 3)) = -1 := by
    simpa using legendreChar_eq (by decide : quadraticChar (ZMod 3) (-((7 : ℕ) : ZMod 3)) = -1)
  obtain ⟨g, hg, h⟩ := exists_of_eq (L := 63) (by norm_num) f hε
    (legendreChar_isPrimitive (by rw [ZMod.ringChar_zmod_n]; norm_num))
    (legendreChar_isQuadratic 3) datumTwentyOne (by norm_num) (dvd_refl 3)
  exact ⟨g, hg, by rw [h, neg_one_smul]⟩

-- Level `33`, conductor `3`: the Fricke level is `99` and the sign is `χ(-11) = χ(1) = 1`.
example (f : CuspForm (Gamma0 33) 2) :
    ∃ g : CuspForm (Gamma0 33) 2, ⇑g = ModularForm.alSlash datumThirtyThree 2 ⇑f ∧
      CuspForm.twistFun 2 f (legendreChar 3) ∣[(2 : ℤ)] ModularForm.frickeGL 99 =
        CuspForm.twistFun 2 g (legendreChar 3) := by
  have hε : legendreChar 3 (-((11 : ℕ) : ZMod 3)) = 1 := by
    simpa using legendreChar_eq (by decide : quadraticChar (ZMod 3) (-((11 : ℕ) : ZMod 3)) = 1)
  obtain ⟨g, hg, h⟩ := exists_of_eq (L := 99) (by norm_num) f hε
    (legendreChar_isPrimitive (by rw [ZMod.ringChar_zmod_n]; norm_num))
    (legendreChar_isQuadratic 3) datumThirtyThree (by norm_num) (dvd_refl 3)
  exact ⟨g, hg, by rw [h, one_smul]⟩

-- Level `26`, composite conductor `4` and `B = 2`, a proper divisor of it: the Fricke level is
-- `13 · 4² = 208` and the sign is `χ(-13) = χ(-1) = -1`.
example (f : CuspForm (Gamma0 26) 2) :
    ∃ g : CuspForm (Gamma0 26) 2, ⇑g = ModularForm.alSlash datumTwentySix 2 ⇑f ∧
      CuspForm.twistFun 2 f fourChar ∣[(2 : ℤ)] ModularForm.frickeGL 208 =
        -CuspForm.twistFun 2 g fourChar := by
  have hε : fourChar (-((13 : ℕ) : ZMod 4)) = -1 := by
    rw [show -((13 : ℕ) : ZMod 4) = -1 by decide, fourChar_neg_one]
  obtain ⟨g, hg, h⟩ := exists_of_eq (L := 208) (by norm_num) f hε fourChar_isPrimitive
    fourChar_isQuadratic datumTwentySix (by norm_num) (by decide : 2 ∣ 4)
  exact ⟨g, hg, by rw [h, neg_one_smul]⟩

-- The factorisation `N = N · 1`, for a conductor prime to `N`: if `f` satisfies the Fricke slash
-- equation with factor `e`, the twist satisfies the level-`N d²` slash equation with `χ(-N) e`.
private lemma twistFun_slash_of_fricke_eq {N d : ℕ} [NeZero N] [NeZero d]
    {f : CuspForm (Gamma0 N) 2} {e : ℂ} (hf : CuspForm.fricke N 2 f = e • f)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) (hquad : χ.IsQuadratic) (hN : N.Coprime d) :
    CuspForm.twistFun 2 f χ ∣[(2 : ℤ)] ModularForm.frickeGL (N * d ^ 2) =
      (χ (-(N : ZMod d)) * e) • CuspForm.twistFun 2 f χ := by
  let W : ModularForm.AtkinLehnerDatum N N := ⟨1, (mul_one N).symm, 1, N - 1, by push_cast; ring⟩
  obtain ⟨g, hg, h⟩ := CuspForm.twistFun_slash_frickeGL f hχ hquad W hN (one_dvd d)
  have hgf : g = e • f := by
    rw [← hf]
    exact DFunLike.coe_injective (hg.trans (CuspForm.alSlash_eq_fricke W f))
  rw [h, hgf, mul_smul]
  congr 1
  ext z
  simp only [CuspForm.twistFun, Pi.smul_apply, Finset.sum_apply, CuspForm.slash_twistTranslate,
    smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

-- Level 11 twisted by the Legendre character modulo 3: the Fricke slash factor remains `-1`.
example {f : CuspForm (Gamma0 11) 2} (hf : CuspForm.fricke 11 2 f = (-1 : ℂ) • f) :
    CuspForm.twistFun 2 f (legendreChar 3) ∣[(2 : ℤ)] ModularForm.frickeGL (11 * 3 ^ 2) =
      -CuspForm.twistFun 2 f (legendreChar 3) := by
  have hε : legendreChar 3 (-((11 : ℕ) : ZMod 3)) = 1 := by
    simpa using legendreChar_eq (by decide : quadraticChar (ZMod 3) (-((11 : ℕ) : ZMod 3)) = 1)
  rw [twistFun_slash_of_fricke_eq hf
    (legendreChar_isPrimitive (by rw [ZMod.ringChar_zmod_n]; norm_num))
    (legendreChar_isQuadratic 3) (by norm_num), hε, one_mul, neg_one_smul]

-- The factorisation `N = 1 · N`, for a conductor divisible by `N`: the twist satisfies the
-- level-`d²` Fricke slash identity with factor `χ(-1)`, for every `f`.
private lemma twistFun_slash_of_dvd {N d : ℕ} [NeZero N] [NeZero d] (f : CuspForm (Gamma0 N) 2)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) (hquad : χ.IsQuadratic) (hN : N ∣ d) :
    CuspForm.twistFun 2 f χ ∣[(2 : ℤ)] ModularForm.frickeGL (1 * d ^ 2) =
      χ (-1) • CuspForm.twistFun 2 f χ := by
  let W : ModularForm.AtkinLehnerDatum N 1 := ⟨N, (one_mul N).symm, 1, 0, by norm_num⟩
  obtain ⟨g, hg, h⟩ := CuspForm.twistFun_slash_frickeGL f hχ hquad W (Nat.coprime_one_left d) hN
  have hgf : g = f := DFunLike.coe_injective (hg.trans (CuspForm.alSlash_eq_self_of_one W f))
  rw [h, hgf, Nat.cast_one]

-- Level and conductor `11`: the Fricke slash factor is `χ(-1) = -1`.
example (f : CuspForm (Gamma0 11) 2) :
    CuspForm.twistFun 2 f (legendreChar 11) ∣[(2 : ℤ)] ModularForm.frickeGL (1 * 11 ^ 2) =
      -CuspForm.twistFun 2 f (legendreChar 11) := by
  have hε : legendreChar 11 (-1) = -1 := by
    simpa using legendreChar_eq (by decide : quadraticChar (ZMod 11) (-1) = -1)
  rw [twistFun_slash_of_dvd f (legendreChar_isPrimitive (by rw [ZMod.ringChar_zmod_n]; norm_num))
    (legendreChar_isQuadratic 11) dvd_rfl, hε, neg_one_smul]

-- The trivial character modulo `1`: the level-`N` Fricke slash is compatible with `twistFun`.
example {N : ℕ} [NeZero N] (f : CuspForm (Gamma0 N) 2)
    (W : ModularForm.AtkinLehnerDatum N N) (hW : W.R = 1) :
    CuspForm.twistFun 2 f (1 : DirichletCharacter ℂ 1) ∣[(2 : ℤ)]
        ModularForm.frickeGL (N * 1 ^ 2) =
      CuspForm.twistFun 2 (CuspForm.fricke N 2 f) (1 : DirichletCharacter ℂ 1) := by
  have hone : ∀ a : ZMod 1, (1 : DirichletCharacter ℂ 1) a = 1 := fun a =>
    MulChar.one_apply (isUnit_of_subsingleton a)
  obtain ⟨g, hg, h⟩ := CuspForm.twistFun_slash_frickeGL f
    DirichletCharacter.isPrimitive_one_level_one (fun a => Or.inr (Or.inl (hone a))) W
    (Nat.coprime_one_right N) hW.dvd
  have hgf : g = CuspForm.fricke N 2 f :=
    DFunLike.coe_injective (hg.trans (CuspForm.alSlash_eq_fricke W f))
  rw [h, hgf, hone, one_smul]

-- The slash by the Fricke matrix, pointwise in weight two.
private lemma slash_frickeGL_apply (L : ℕ) [NeZero L] (h : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) :
    (h ∣[(2 : ℤ)] ModularForm.frickeGL L) z =
      1 / (L * (z : ℂ) ^ 2) * h (ModularForm.frickeGL L • z) := by
  have hL : (L : ℂ) ≠ 0 := NeZero.ne _
  have hz : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
  rw [ModularForm.slash_apply]
  simp only [UpperHalfPlane.σ, ModularForm.det_frickeGL, UpperHalfPlane.denom,
    ModularForm.val_frickeGL]
  simp [NeZero.pos L]
  field_simp

-- The formula of the statement at a point: `w = -1/(L z)` with `L = A d²`.
example {N A d : ℕ} [NeZero N] [NeZero A] [NeZero d] (f : CuspForm (Gamma0 N) 2)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (W : ModularForm.AtkinLehnerDatum N A) (hA : A.Coprime d) (hB : W.R ∣ d) :
    ∃ g : CuspForm (Gamma0 N) 2, ⇑g = ModularForm.alSlash W 2 ⇑f ∧
      ∀ z w : UpperHalfPlane, (w : ℂ) = -1 / ((A * d ^ 2 : ℕ) * z) →
        1 / ((A * d ^ 2 : ℕ) * (z : ℂ) ^ 2) * CuspForm.twistFun 2 f χ w =
          χ (-(A : ZMod d)) * CuspForm.twistFun 2 g χ z := by
  obtain ⟨g, hg, h⟩ := CuspForm.twistFun_slash_frickeGL f hχ hquad W hA hB
  refine ⟨g, hg, fun z w hw => ?_⟩
  have hwz : w = ModularForm.frickeGL (A * d ^ 2) • z :=
    UpperHalfPlane.ext (hw.trans (UpperHalfPlane.coe_frickeGL_smul (A * d ^ 2) z).symm)
  rw [hwz, ← slash_frickeGL_apply, h, Pi.smul_apply, smul_eq_mul]

end MathlibExtTest.NumberTheory.ModularForms.QuadraticTwistTwistFunSlashFrickeGL
