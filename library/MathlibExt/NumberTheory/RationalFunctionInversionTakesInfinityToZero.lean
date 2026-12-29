/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Valuation.IsTrivialOn

/-! # Inversion takes the place at infinity to the place at zero -/

namespace MetaMathlibExt
open Polynomial IntermediateField WithZero
open scoped Polynomial IntermediateField

open Classical in
/-- **Inverting the rational parameter takes the place at infinity to the place at zero.**
Over a field $k$, write $s=t^{-1}$. Under this coordinate change the valuation at infinity
of $k(t)$ is the $s$-adic valuation at zero. In particular, for nonzero polynomials $P,Q$,
the order at zero of $P(1/s)/Q(1/s)$ is $\deg Q-\deg P$; the multiplicative valuation
uses the negative of this order.

Source: W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf),
§13.3, equations (13.3.3)–(13.3.4), pp. 143–144, and the paragraph before Lemma 13.3.5. -/
public theorem rational_function_inversion_takes_infinity_to_zero (k : Type*) [Field k] :
    let v := (Polynomial.idealX k).valuation (RatFunc k)
    ∃ σ : RatFunc k ≃ₐ[k] RatFunc k, σ RatFunc.X = RatFunc.X⁻¹ ∧
      (∀ f, v (σ f) = RatFunc.inftyValuation k f) ∧
      ∀ P Q : k[X], P ≠ 0 → Q ≠ 0 → v (aeval (RatFunc.X⁻¹ : RatFunc k) P /
        aeval (RatFunc.X⁻¹ : RatFunc k) Q) = exp ((P.natDegree : ℤ) - Q.natDegree) := by
  classical
  let t : RatFunc k := RatFunc.X
  have tr : Transcendental k t⁻¹ := fun h ↦ RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)
  let A := IntermediateField.adjoin k ({t⁻¹} : Set (RatFunc k))
  have top : A=⊤ := by
    apply top_unique; rw [← RatFunc.adjoin_X]; apply IntermediateField.adjoin_le_iff.mpr
    intro z hz; obtain rfl := Set.mem_singleton_iff.mp hz
    have mem : t⁻¹ ∈ A := subset_adjoin _ _ (Set.mem_singleton _)
    change t ∈ A; simpa only [inv_inv] using A.inv_mem mem
  let σ := ((RatFunc.algEquivOfTranscendental t⁻¹ tr).trans (IntermediateField.equivOfEq top)).trans
    IntermediateField.topEquiv
  have st : σ t=t⁻¹ := RatFunc.algEquivOfTranscendental_X ..
  let v := (Polynomial.idealX k).valuation (RatFunc k)
  let w := v.comap σ.toRingEquiv.toRingHom
  have vt : v t⁻¹=exp (1:ℤ) := by rw [map_inv₀,Polynomial.valuation_X_eq_neg_one,← exp_neg]; rfl
  let : w.IsTrivialOn k := ⟨fun a ha ↦ by
    change v (σ (algebraMap k _ a))=1; rw [AlgEquiv.commutes]
    apply Valuation.IsTrivialOn.eq_one; exact ha⟩
  have wt : w t=exp (1:ℤ) := by change v (σ t)=_; rw [st,vt]
  have lt : 1<w RatFunc.X := by change 1<w t; rw [wt,← exp_zero]; exact exp_lt_exp.mpr (by decide)
  have poly (P : k[X]) (hp : P≠0) : v (aeval t⁻¹ P)=exp (P.natDegree:ℤ) := by
    have F := Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
      (v:=v) t⁻¹ (by rw [vt,← exp_zero]; exact exp_lt_exp.mpr (by decide)) hp
    rw [F,vt,← exp_nsmul]; congr 1; simp
  refine ⟨σ,st,?_,?_⟩
  · intro f; by_cases hf : f=0; · simp [hf]
    change w f=_; rw [RatFunc.valuation_eq_valuation_X_zpow_intDegree_of_one_lt_valuation_X lt hf]
    change (w t)^f.intDegree=_; rw [wt,← exp_zsmul,RatFunc.inftyValuation_apply,
      RatFunc.inftyValuation_of_ne_zero k hf]; simp
  · intro P Q hP hQ; change v (aeval t⁻¹ P / aeval t⁻¹ Q)=_
    rw [map_div₀,poly P hP,poly Q hQ,sub_eq_add_neg,exp_add,exp_neg,div_eq_mul_inv]

end MetaMathlibExt
