/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Analysis.Complex.Basic
import MathlibExt.NumberTheory.JacobiSum.CubicCharacter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Duplication by the quadratic character in a finite-field Gauss sum -/

namespace MetaMathlibExt
open Finset

/-- **Quadratic-twist duplication for finite-field Gauss sums.**
Let $K$ be a finite field of odd characteristic, let $\psi$ be a primitive additive character
of $K$ with complex values, and let $\chi$ be a nontrivial complex multiplicative character of
$K$. Multiplicative characters are extended by zero (they vanish at $0$; this includes the
trivial character, which arises as $\chi^2$ when $\chi = \eta$). Let $\eta$ be the quadratic
character of $K$, and write $G_\psi(\rho)=\sum_{x\in K}\rho(x)\psi(x)$. Then
$$G_\psi(\chi^2)\,G_\psi(\eta)=\chi(4)\,G_\psi(\chi)\,G_\psi(\chi\eta).$$

Source: [K. Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*
(Appendix A, (A.5) and footnote 8, p. 19)][conradGaussJacobiSums].
The cited text uses the trace character; the version for any primitive additive character
is derived here. -/
public theorem quadratic_twist_gauss_duplication {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h : ringChar K ≠ 2) (χ : MulChar K ℂ) (C : χ ≠ 1) (ψ : AddChar K ℂ) (hp : ψ.IsPrimitive) :
    let η := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
    gaussSum (χ ^ 2) ψ * gaussSum η ψ = χ 4 * gaussSum χ ψ * gaussSum (χ * η) ψ := by
  let η := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
  have q : η^2=1 := by
    apply MulChar.ext; intro x; rw [MulChar.pow_apply_coe,MulChar.one_apply x.isUnit]
    change ((quadraticChar K x:ℤ):ℂ)^2=1; exact_mod_cast (show (quadraticChar K x)^2=1 by
      rw [← MulChar.pow_apply_coe,(quadraticChar_isQuadratic K).sq_eq_one,
        MulChar.one_apply x.isUnit])
  have nη : η≠1 := by
    obtain ⟨a,A⟩ := quadraticChar_exists_neg_one (F:=K) h
    have na : a≠0 := by rintro rfl; simp at A
    intro H; have L := congrArg (fun c : MulChar K ℂ ↦ c a) H
    change ((quadraticChar K a:ℤ):ℂ)=_ at L
    rw [A,MulChar.one_apply na.isUnit] at L; norm_num at L
  by_cases Q : χ^2=1
  · obtain ⟨g,G⟩ := IsCyclic.exists_monoid_generator (α:=Kˣ)
    have determine {a b : MulChar K ℂ} (E : a g=b g) : a=b := by
      apply MulChar.ext; intro x; obtain ⟨n,rfl⟩ := G x
      simp only [Units.val_pow_eq_pow_val,map_pow,E]
    have val {a : MulChar K ℂ} (A : a≠1) (B : a^2=1) : a g= -1 := by
      have L := congrArg (fun c : MulChar K ℂ ↦ c g) B
      rw [MulChar.pow_apply_coe,MulChar.one_apply g.isUnit] at L
      exact (sq_eq_one_iff.mp L).resolve_left (fun H ↦
        A (determine (H.trans (MulChar.one_apply g.isUnit).symm)))
    have eq := determine ((val C Q).trans (val nη q).symm)
    have four : χ 4=1 := by
      have S := congrArg (fun c : MulChar K ℂ ↦ c (2:K)) Q
      rw [MulChar.pow_apply' _ (by decide : 2≠0),MulChar.one_apply (Ring.two_ne_zero h).isUnit] at S
      rw [show (4:K)=2^2 by norm_num,map_pow,S]
    change gaussSum (χ^2) ψ*gaussSum η ψ=χ 4*gaussSum χ ψ*gaussSum (χ*η) ψ
    rw [← eq,← pow_two,Q,four,one_mul,mul_comm]
  · have P : χ*η≠1 := by
      intro E; apply Q; have H := congrArg (fun c : MulChar K ℂ ↦ c^2) E
      simpa only [mul_pow,q,mul_one,one_pow] using H
    have J := jacobiSum_mul_nontrivial P ψ
    have L := jacobiSum_mul_nontrivial (show χ*χ≠1 by rwa [← pow_two]) ψ
    have V : jacobiSum χ η = χ 4 * jacobiSum χ χ :=
      (jacobiSum_comm χ η).trans (jacobiSum_quadraticChar_eq_mul_jacobiSum_self h C)
    rw [V] at J; rw [← pow_two] at L
    have gn := gaussSum_ne_zero_of_nontrivial (by exact_mod_cast Fintype.card_ne_zero) C hp
    apply mul_left_cancel₀ gn
    change gaussSum χ ψ * (gaussSum (χ^2) ψ*gaussSum η ψ)=_
    linear_combination -(gaussSum (χ^2) ψ)*J+(χ 4*gaussSum (χ*η) ψ)*L

end MetaMathlibExt
