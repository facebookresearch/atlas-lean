/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeOperator
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import MathlibExt.NumberTheory.ModularForms.HeckeEigenform
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0
import Mathlib.Tactic

/-!
# The prime Hecke eigenvalue of the normalized discriminant

## References

* [J. S. Milne, *Modular Functions and Modular Forms*
  (v1.31, Proposition 5.5, p. 68, proved as Proposition 5.18, p. 75)][milneModularFunctions]
-/

namespace ModularForm
open UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm

private def transport {G H : Subgroup (GL (Fin 2) ℝ)} (e : G = H) {k : ℤ}
    (f : CuspForm G k) : CuspForm H k := e ▸ f

private lemma transport_fun {G H : Subgroup (GL (Fin 2) ℝ)} (e : G = H) {k : ℤ}
    (f : CuspForm G k) : ⇑(transport e f) = ⇑f := by subst H; rfl

/-- **The normalized modular discriminant is an eigenform of every prime Hecke operator.**
Use the weight-twelve level-one discriminant with first Fourier coefficient one. For every
prime $p$, applying the Hecke operator $T_p$ multiplies it by its $p$th Fourier coefficient,
Ramanujan's $\tau(p)$. The equality below is one of functions on the upper half-plane.

Source: [J. S. Milne, *Modular Functions and Modular Forms*
(v1.31, §5, Proposition 5.5, p. 68, proved as Proposition 5.18, p. 75)][milneModularFunctions].
In the same notes, Example 5.7 (p. 69) observes that $\Delta$ is a simultaneous eigenform of the
Hecke operators, and p. 67 defines $\tau(n)$ as the coefficients of $q\prod_n(1-q^n)^{24}$. -/
public theorem discriminant_prime_hecke_eigenvalue (p : ℕ) (hp : p.Prime) :
    heckeT 12 p discriminant = (qExpansion 1 discriminant).coeff p • discriminant := by
  have g0 : (CongruenceSubgroup.Gamma0 1 : Subgroup SL(2,ℤ))=⊤ := by
    ext A; simp [CongruenceSubgroup.Gamma0_mem,eq_iff_true_of_subsingleton]
  have G : ((CongruenceSubgroup.Gamma0 1 : Subgroup SL(2,ℤ)) : Subgroup (GL (Fin 2) ℝ))=𝒮ℒ := by
    rw [g0]; ext x; simp [Subgroup.mem_map,MonoidHom.mem_range]
  let d := transport G.symm CuspForm.discriminant
  have hd : ⇑d = discriminant := transport_fun _ _
  let T := CuspForm.heckeTLin 12 hp hp.not_dvd_one d
  obtain ⟨c,hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (transport G T)
  have eig : heckeT 12 p discriminant=c • discriminant := by
    have h := congrArg (fun f : CuspForm 𝒮ℒ 12 => ⇑f) hc
    rw [transport_fun] at h
    simpa only [T,CuspForm.coe_heckeTLin_apply,hd,FunLike.coe_smul,CuspForm.coe_discriminant]
      using h.symm
  have hh := (ModularFormClass.heckeT_eq_smul_iff d
    (CongruenceSubgroup.one_mem_strictPeriods_Gamma0 1) hp.ne_zero c).mp
      (by simpa only [hd] using eig) 1
  have c1 : ModularFormClass.qCoeff d 1=1 := by rw [hd]; exact discriminant_qExpansion_coeff_one
  rw [coeffHeckeT,ite_eq_right hp.not_dvd_one,c1] at hh
  have coeff : (qExpansion 1 discriminant).coeff p=c := by
    simpa only [one_mul,mul_one,mul_zero,add_zero,hd,ModularFormClass.qCoeff_eq] using hh
  rw [coeff]; exact eig

end ModularForm
