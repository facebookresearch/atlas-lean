/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Hurwitz divisibility of conjugate products in quadratic integer rings

## References

* F. Lemmermeyer, [*Quadratic number fields*](http://www.fen.bilkent.edu.tr/~franz/ant-st.pdf),
  Fall 2003, §7, Lemma 7.3, p. 11.
-/

namespace MetaMathlibExt
open Polynomial NumberField
open scoped NumberField

private lemma formulas {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (σ : K ≃ₐ[ℚ] K) (hs : σ ≠ 1) :
    (∀ x, ((Algebra.norm ℚ x : ℚ):K)=x*σ x) ∧
    (∀ x, ((Algebra.trace ℚ K x : ℚ):K)=x+σ x) ∧ ∀ x, σ (σ x)=x := by
  classical
  let : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have hc := (IsGalois.card_aut_eq_finrank ℚ K).trans hK
  have U : (Finset.univ : Finset (K ≃ₐ[ℚ] K))={1,σ} := by
    symm; apply Finset.eq_univ_of_card; rw [← Nat.card_eq_fintype_card,hc]; simp [Ne.symm hs]
  refine ⟨fun x ↦ ?_,fun x ↦ ?_,fun x ↦ ?_⟩
  · change algebraMap ℚ K (Algebra.norm ℚ x)=_; rw [Algebra.norm_eq_prod_automorphisms,U]
    simp [Ne.symm hs]
  · change algebraMap ℚ K (Algebra.trace ℚ K x)=_; rw [trace_eq_sum_automorphisms,U]
    simp [Ne.symm hs]
  · have H : σ*σ ∈ ({1,σ} : Finset (K ≃ₐ[ℚ] K)) := U ▸ Finset.mem_univ _
    simp only [Finset.mem_insert,Finset.mem_singleton] at H
    have h : σ*σ=1 := H.resolve_right (fun h ↦ hs (mul_left_cancel (h.trans (mul_one σ).symm)))
    exact congrArg (fun e : K ≃ₐ[ℚ] K ↦ e x) h

private lemma integral_from {K : Type*} [Field K] [CharZero K] (x y : K) (t n : ℤ)
    (hT : x + y = t) (hN : x * y = n) : IsIntegral ℤ x := by
  refine ⟨X^2-C t*X+C n,by monicity!,?_⟩
  change aeval x (X^2-C t*X+C n : ℤ[X])=0
  simp only [map_add,map_sub,map_pow,map_mul,aeval_X,aeval_C]
  change x^2-(t:K)*x+n=0
  linear_combination x*hT-hN

/-- **Hurwitz divisibility of mixed conjugate products.**
Let $K$ be a quadratic number field and $\sigma$ its nonidentity rational automorphism.
For algebraic integers $a,b$ and a positive rational integer $m$, suppose that $m$ divides
the integral norms of $a,b$ and the integral trace of $a\sigma(b)$. Then both $a\sigma(b)$
and $\sigma(a)b$ are divisible by $m$ in the full integer ring of $K$.

Source: F. Lemmermeyer, [*Quadratic number fields*](http://www.fen.bilkent.edu.tr/~franz/ant-st.pdf),
Lemma 7.3, p. 11. -/
public theorem hurwitz_cross_product_divisibility {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (σ : K ≃ₐ[ℚ] K) (hs : σ ≠ 1) (m : ℕ) (hm : 0 < m)
    (a b : 𝓞 K) : let conj (z : 𝓞 K) : 𝓞 K := ⟨σ (z:K),z.property.map (A := ℚ) σ⟩
    (m:ℤ) ∣ Algebra.norm ℤ a → (m:ℤ) ∣ Algebra.norm ℤ b →
    (m:ℤ) ∣ Algebra.trace ℤ (𝓞 K) (a*conj b) →
    (m:𝓞 K) ∣ a*conj b ∧ (m:𝓞 K) ∣ conj a*b := by
  dsimp only
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨T,hT⟩
  obtain ⟨hn,ht,hi⟩ := formulas hK σ hs
  have N (z : 𝓞 K) : ((Algebra.norm ℤ z:ℤ):K)=(z:K)*σ (z:K) := by
    have h := congrArg (fun r : ℚ ↦ (r:K)) (Algebra.coe_norm_int z)
    rw [Rat.cast_intCast] at h; exact h.trans (hn _)
  let w : 𝓞 K := a*⟨σ (b:K),b.property.map (A := ℚ) σ⟩
  have t := congrArg (fun r : ℚ ↦ (r:K)) (Algebra.coe_trace_int w)
  rw [Rat.cast_intCast,ht] at t
  change ((Algebra.trace ℤ (𝓞 K) w : ℤ):K)=(a:K)*σ (b:K)+σ ((a:K)*σ (b:K)) at t
  rw [map_mul,hi] at t; change Algebra.trace ℤ (𝓞 K) w=_ at hT
  have nA := N a; have nB := N b; rw [hA] at nA; rw [hB] at nB; rw [hT] at t
  push_cast at nA nB t
  let x := (a:K)*σ (b:K)/(m:K); let y := σ (a:K)*(b:K)/(m:K)
  have hm₀ : (m:K) ≠ 0 := by exact_mod_cast hm.ne'
  have h₁ : x+y=(T:K) := by dsimp [x,y]; field_simp; linear_combination -t
  have h₂ : x*y=((A*B:ℤ):K) := by
    push_cast; dsimp [x,y]; field_simp
    linear_combination -((b:K)*σ (b:K))*nA - ((m:K)*A)*nB
  refine ⟨⟨⟨x,integral_from x y T (A*B) h₁ h₂⟩,?_⟩,⟨⟨y,integral_from y x T (A*B)
    (by simpa only [add_comm y] using h₁) (by simpa only [mul_comm y] using h₂)⟩,?_⟩⟩
  · apply RingOfIntegers.ext; change (a:K)*σ (b:K)=(m:K)*x; dsimp [x]; field_simp
  · apply RingOfIntegers.ext; change σ (a:K)*(b:K)=(m:K)*y; dsimp [y]; field_simp

/-- **A half-integral cross product at discriminant minus fifteen.**
If $\theta^2=-15$ in a number field $K$, the cross product $4(1-\theta)$ divided by eight
is the algebraic integer $(1-\theta)/2$. It is not in the smaller order $\mathbb Z[\theta]$:
no integral coordinates $r+s\theta$ represent it. The relevant products of the conjugates
of $4$ and of $1+\theta$ are both $16$, and the sum of the two cross products is $8$.

Source: F. Lemmermeyer, [*Quadratic number fields*](http://www.fen.bilkent.edu.tr/~franz/ant-st.pdf),
§7, Lemma 7.3, p. 11; the discriminant-minus-fifteen example is derived here. -/
public theorem minus_fifteen_hurwitz_cross_example {K : Type*} [Field K] [CharZero K]
    (θ : K) (hθ : θ ^ 2 = -15) :
    let x := (1-θ)/2
    (1+θ)*(1-θ)=16 ∧ 4*(1+θ)+4*(1-θ)=8 ∧ 4*(1-θ)/8=x ∧ IsIntegral ℤ x ∧
      ∀ r s : ℤ, x ≠ r+s*θ := by
  refine ⟨by linear_combination -hθ,by ring,by ring,?_,?_⟩
  · apply integral_from _ ((1+θ)/2) 1 4
    · push_cast; ring
    · push_cast; linear_combination -hθ/4
  · intro r s hx
    have H : (2*(s:K)+1)*θ=1-2*r := by linear_combination -2*hx
    have HH : (1-2*(r:K))^2+15*(2*s+1)^2=0 := by
      rw [← H,mul_pow]; linear_combination (2*(s:K)+1)^2*hθ
    have HZ : (1-2*r)^2+15*(2*s+1)^2=0 := by exact_mod_cast HH
    have hs : (2*s+1)^2=0 := by nlinarith [sq_nonneg (1-2*r),sq_nonneg (2*s+1)]
    have := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hs; omega

end MetaMathlibExt
