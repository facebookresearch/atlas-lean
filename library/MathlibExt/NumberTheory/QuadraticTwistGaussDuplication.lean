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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Duplication by the quadratic character in a finite-field Gauss sum -/

namespace MetaMathlibExt
open Finset

private lemma doubled {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h : ringChar K ≠ 2) (χ : MulChar K ℂ) (C : χ ≠ 1) :
    jacobiSum χ ((quadraticChar K).ringHomComp (Int.castRingHom ℂ))=χ 4*jacobiSum χ χ := by
  classical
  have T := Ring.two_ne_zero h
  let e := (Equiv.mulLeft₀ (2:K) T).trans (Equiv.addRight (-1:K))
  have S (y : K) : ∑ x ∈ univ.filter (fun z : K ↦ z^2=y), χ (1-x^2) =
      (((quadraticChar K y:ℤ):ℂ)+1)*χ (1-y) := by
    have E (x : K) (hx : x∈univ.filter (fun z : K ↦ z^2=y)) : χ (1-x^2)=χ (1-y) := by
      rw [(mem_filter.mp hx).2]
    rw [sum_congr rfl E,sum_const,nsmul_eq_mul]
    have J := quadraticChar_card_sqrts h y
    have H : (↑(univ.filter (fun z : K ↦ z^2=y)).card:ℤ)=quadraticChar K y+1 := by
      simpa using J
    exact congrArg (fun z : ℂ ↦ z*χ (1-y)) (by exact_mod_cast H)
  have A := sum_fiberwise univ (fun z : K ↦ z^2) (fun x ↦ χ (1-x^2))
  simp_rw [S,add_mul,one_mul] at A; rw [sum_add_distrib] at A
  have Z : ∑ y : K, χ (1-y)=0 := by
    have H := Equiv.sum_comp (Equiv.subLeft (1:K)) (fun x ↦ χ x)
    exact H.trans (MulChar.sum_eq_zero_of_ne_one C)
  rw [Z,add_zero] at A
  rw [jacobiSum_comm]; change (∑ y : K, ((quadraticChar K y:ℤ):ℂ)*χ (1-y))=_
  rw [A,← Equiv.sum_comp e (fun y : K ↦ χ (1-y^2)),jacobiSum,mul_sum]
  apply sum_congr rfl; intro a _; change χ (1-(2*a+ -1)^2)=_
  rw [show 1-(2*a+ -1)^2=4*(a*(1-a)) by ring,map_mul,map_mul]

/-- **Quadratic-twist duplication for finite-field Gauss sums.**
Let $K$ be a finite field of odd characteristic, let $\psi$ be a primitive additive character
of $K$ with complex values, and let $\chi$ be a nontrivial complex multiplicative character of
$K$. Multiplicative characters are extended by zero (they vanish at $0$; this includes the
trivial character, which arises as $\chi^2$ when $\chi = \eta$). Let $\eta$ be the quadratic
character of $K$, and write $G_\psi(\rho)=\sum_{x\in K}\rho(x)\psi(x)$. Then
$$G_\psi(\chi^2)\,G_\psi(\eta)=\chi(4)\,G_\psi(\chi)\,G_\psi(\chi\eta).$$

Source: K. Conrad, [*Gauss and Jacobi sums on finite fields and Z/mZ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf),
Appendix A, equation (A.5) and footnote 8, p. 19.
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
    have V := doubled h χ C; change jacobiSum χ η=_ at V
    rw [V] at J; rw [← pow_two] at L
    have gn := gaussSum_ne_zero_of_nontrivial (by exact_mod_cast Fintype.card_ne_zero) C hp
    apply mul_left_cancel₀ gn
    change gaussSum χ ψ * (gaussSum (χ^2) ψ*gaussSum η ψ)=_
    linear_combination -(gaussSum (χ^2) ψ)*J+(χ 4*gaussSum (χ*η) ψ)*L

end MetaMathlibExt
