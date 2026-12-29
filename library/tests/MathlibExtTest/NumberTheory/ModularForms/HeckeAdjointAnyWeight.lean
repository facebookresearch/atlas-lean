/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.HeckeAdjointAnyWeight
import MathlibExt.NumberTheory.ModularForms.HeckeEigenform
import MathlibExt.NumberTheory.ModularForms.PeterssonSesquilinear

/-! Tests for `MathlibExt.NumberTheory.ModularForms.HeckeAdjointAnyWeight`. -/

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

namespace MathlibExtTest.HeckeAdjointAnyWeight

-- Weight two, as in `CuspForm.petersson_heckeTLin`.
example {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N) (f g : CuspForm (Gamma0 N) 2) :
    (CuspForm.heckeTLin 2 hp hpN f).petersson g = f.petersson (CuspForm.heckeTLin 2 hp hpN g) :=
  CuspForm.petersson_heckeTLin_any_weight 2 hp hpN f g

-- `⟨T_p f, f⟩` is real in every weight.
example {N p : ℕ} [NeZero N] (k : ℤ) (hp : p.Prime) (hpN : ¬ p ∣ N) (f : CuspForm (Gamma0 N) k) :
    starRingEnd ℂ ((CuspForm.heckeTLin k hp hpN f).petersson f) =
      (CuspForm.heckeTLin k hp hpN f).petersson f := by
  rw [← CuspForm.petersson_conj_symm, CuspForm.petersson_heckeTLin_any_weight]

-- `T_p` has no eigenvalue `i` on a nonzero form.
example {N p : ℕ} [NeZero N] {k : ℤ} (hp : p.Prime) (hpN : ¬ p ∣ N) {f : CuspForm (Gamma0 N) k}
    (hf : f ≠ 0) : CuspForm.heckeTLin k hp hpN f ≠ Complex.I • f := fun h => by
  have hI := CuspForm.conj_eq_self_of_heckeTLin_eq_smul hp hpN hf h
  norm_num [Complex.ext_iff] at hI

-- The imaginary parts of the coefficients of a normalized eigenform of level one vanish.
example {k : ℤ} {f : CuspForm 𝒮ℒ k} (h1 : (qExpansion 1 f).coeff 1 = 1)
    (hT : ∀ p : ℕ, p.Prime → ModularForm.heckeT k p ⇑f = (qExpansion 1 f).coeff p • ⇑f) (n : ℕ) :
    ((qExpansion 1 f).coeff n).im = 0 :=
  Complex.conj_eq_iff_im.1 (CuspForm.conj_qExpansion_coeff_of_levelOne h1 hT n)

-- `S₁₂` is one-dimensional, so a form of weight `12` with `a₁ = 1` satisfies `T_p f = a_p f`.
private lemma heckeT_eq_smul_of_weight_twelve {f : CuspForm 𝒮ℒ 12}
    (h1 : (qExpansion 1 f).coeff 1 = 1) {p : ℕ} (hp : p.Prime) :
    ModularForm.heckeT 12 p ⇑f = (qExpansion 1 f).coeff p • ⇑f := by
  have hG : 𝒮ℒ = ((Gamma0 1 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) := by
    rw [show Gamma0 1 = ⊤ from eq_top_iff.2 fun γ _ => Gamma0_mem.2 (Subsingleton.elim _ _)]
    exact MonoidHom.range_eq_map _
  have hf : f ≠ 0 := fun h => by
    have h0 : ⇑f = 0 := congrArg DFunLike.coe h
    rw [h0, qExpansion_zero, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨t, ht⟩ : ∃ t : CuspForm 𝒮ℒ 12, ⇑t = ModularForm.heckeT 12 p ⇑f :=
    ⟨CuspForm.mcast rfl (CuspForm.heckeTLin 12 hp (fun h => hp.ne_one (Nat.dvd_one.mp h))
      (f.restrict (Subgroup.map_le_range _ (Gamma0 1)))) hG, rfl⟩
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' f hf).1
    (Module.rank_eq_one_iff_finrank_eq_one.1 CuspForm.rank_eq_one_of_weight_eq_twelve) t
  have hT : ModularForm.heckeT 12 p ⇑f = c • ⇑f := ht.symm.trans (FunLike.coe_smul c f)
  have h := (ModularFormClass.heckeT_eq_smul_iff f one_mem_strictPeriods_SL hp.ne_zero c).1 hT 1
  rw [ModularForm.coeffHeckeT_of_not_dvd _ hp.not_dvd_one, one_mul, ModularFormClass.qCoeff_eq,
    ModularFormClass.qCoeff_eq, h1, mul_one] at h
  rw [hT, h]

-- The hypotheses of the level-one statement hold for the discriminant `Δ`.
example (n : ℕ) : starRingEnd ℂ ((qExpansion 1 CuspForm.discriminant).coeff n) =
    (qExpansion 1 CuspForm.discriminant).coeff n := by
  have h1 : (qExpansion 1 CuspForm.discriminant).coeff 1 = 1 := by
    rw [CuspForm.coe_discriminant, ModularForm.discriminant_qExpansion_coeff_one]
  exact CuspForm.conj_qExpansion_coeff_of_levelOne h1
    (fun _ hp => heckeT_eq_smul_of_weight_twelve h1 hp) n

end MathlibExtTest.HeckeAdjointAnyWeight
