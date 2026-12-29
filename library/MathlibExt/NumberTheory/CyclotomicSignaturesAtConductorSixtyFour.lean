/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace StanfordSigns
open Complex Real Finset Matrix
public abbrev J := Fin 16
public abbrev F := ZMod 2
public def oddRep (j : J) := 2*j.val+1
noncomputable def theta (b : J) := (oddRep b : ℝ)*Real.pi/64
noncomputable def E (t : ℝ) := Complex.exp ((t : ℂ)*Complex.I)
private lemma nz (t : ℝ) : E t ≠ 0 := Complex.exp_ne_zero _
private lemma expn (x : ℝ) (n : ℕ) : E ((n : ℝ)*x) = E x ^ n := by
  unfold E; push_cast; rw [mul_assoc,Complex.exp_nat_mul]
private lemma sine (x : ℝ) : (Real.sin x : ℂ) = (E x - (E x)⁻¹)/(2*Complex.I) := by
  rw [Complex.ofReal_sin,Complex.sin,neg_mul,Complex.exp_neg]
  change ((E x)⁻¹ - E x)*I/2 = _
  apply (eq_div_iff (mul_ne_zero (by norm_num) I_ne_zero)).mpr
  linear_combination ((E x)⁻¹-E x) * I_sq
private lemma basic (w x t : ℂ) (h : w ≠ 0) (hx : x ≠ 0) (ht : t ≠ 0)
    (hw : w - w⁻¹ ≠ 0) (f : w * t = x) :
    ((1-x^2)/(1-w^2))/t = ((x-x⁻¹)/(2*I))/((w-w⁻¹)/(2*I)) := by
  have v : 1-w^2 ≠ 0 := by
    intro h1; apply hw; field_simp; linear_combination -h1
  rw [div_div_div_cancel_right₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) I_ne_zero)]
  apply (eq_div_iff hw).mpr
  rw [div_mul_eq_mul_div,div_eq_iff ht,div_mul_eq_mul_div,div_eq_iff v]
  subst x; field_simp; ring
public noncomputable def root (b : J) := E (theta b)^2
public noncomputable def circular (b j : J) : ℂ := if j=0 then -1 else
  ((1-root b ^ oddRep j)/(1-root b))/(root b ^ j.val)
public noncomputable def value (b j : J) : ℝ := if j=0 then -1 else
  Real.sin ((oddRep j : ℝ)*theta b) / Real.sin (theta b)
private lemma denom (b : J) : 0 < Real.sin (theta b) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold theta; have h : 0 < (oddRep b : ℝ) := by
      exact_mod_cast (show 0<oddRep b by unfold oddRep; omega)
    positivity
  · unfold theta; have h : (oddRep b : ℝ) < 64 := by
      exact_mod_cast (show oddRep b<64 by unfold oddRep; omega)
    nlinarith only [mul_lt_mul_of_pos_right h Real.pi_pos]
private lemma actual (b j : J) : circular b j = (value b j : ℂ) := by
  by_cases e : j=0
  · simp [circular,value,e]
  simp only [circular,value,e,ite_false,Complex.ofReal_div,root]
  rw [sine,sine,expn]
  let w := E (theta b)
  have hw : w-w⁻¹ ≠ 0 := by
    intro bad; have h := sine (theta b); change (_ : ℂ) = (w-w⁻¹)/_ at h
    rw [bad,zero_div] at h; exact (denom b).ne' (by exact_mod_cast h)
  have g := basic w (w^oddRep j) ((w^2)^j.val) (nz _) (pow_ne_zero _ (nz _))
    (pow_ne_zero _ (pow_ne_zero _ (nz _))) hw (by rw [←pow_mul]; unfold oddRep; rw [pow_succ]; ring)
  simpa only [←pow_mul,Nat.mul_comm 2 (oddRep j),w] using g
private def M : Matrix J J F := fun b j => if j=0 then 1 else
  (((oddRep b*oddRep j/64)%2 : ℕ) : F)
private def invWeights : J → ℕ := ![1, 57969, 62988, 47301, 38322, 11954, 26058, 35576, 8017,
    21414, 19828, 19881, 41757, 12399, 36423, 20639]
private def U : Matrix J J F := fun j b => if (invWeights j).testBit b.val then 1 else 0
private lemma products : M*U = 1 ∧ U*M = 1 := by
  have l : ∀ i j : Fin 16, (∑ k : Fin 16, M i k * U k j) = (if i=j then 1 else 0) := by
    decide +kernel
  have r : ∀ i j : Fin 16, (∑ k : Fin 16, U i k * M k j) = (if i=j then 1 else 0) := by
    decide +kernel
  exact ⟨Matrix.ext (fun i j => by simpa [Matrix.mul_apply, Matrix.one_apply] using l i j),
    Matrix.ext (fun i j => by simpa [Matrix.mul_apply, Matrix.one_apply] using r i j)⟩
private lemma sinPart (b j : J) :
    Real.sin ((oddRep j : ℝ)*theta b) = (-1 : ℝ)^((oddRep b*oddRep j)/64) *
      Real.sin ((((oddRep b*oddRep j)%64 : ℕ) : ℝ)*Real.pi/64) := by
  let n := oddRep b*oddRep j
  have eq : (oddRep j : ℝ)*theta b = ((n%64 : ℕ) : ℝ)*Real.pi/64 + (n/64 : ℕ)*Real.pi := by
    have q : (((n%64 : ℕ) : ℝ) + 64*((n/64 : ℕ) : ℝ)) = n := by exact_mod_cast Nat.mod_add_div n 64
    unfold theta; dsimp only [n] at q ⊢; push_cast at q ⊢; linear_combination -Real.pi/64*q
  rw [eq,Real.sin_add_nat_mul_pi]
private lemma posPart (b j : J) :
    0 < Real.sin ((((oddRep b*oddRep j)%64 : ℕ) : ℝ)*Real.pi/64) := by
  have t : ∀ b j : J, 0 < (oddRep b*oddRep j)%64 ∧ (oddRep b*oddRep j)%64 < 64 := by decide +kernel
  obtain ⟨a,c⟩ := t b j
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have h := mul_lt_mul_of_pos_right (show (((oddRep b*oddRep j)%64 : ℕ) : ℝ)<64
    by exact_mod_cast c) Real.pi_pos
    linarith
private noncomputable def parity (x : ℝ) : F := if x<0 then 1 else 0
private lemma oneSign (b j : J) : value b j ≠ 0 ∧ parity (value b j) = M b j := by
  by_cases e : j=0
  · norm_num [value,M,e,parity]
  simp only [value,M,e,ite_false,sinPart]
  have h := posPart b j; have d := denom b
  let q := oddRep b*oddRep j/64
  rcases Nat.mod_two_eq_zero_or_one q with g|g
  · have q0 : Even q := Nat.even_iff.mpr g
    change _ ≠ 0 ∧ _ = ((q%2 : ℕ) : F)
    rw [show (-1 : ℝ)^q = 1 from q0.neg_one_pow,g]
    simp [parity,not_lt.mpr (div_pos h d).le,(div_pos h d).ne']
  · have q1 : Odd q := Nat.odd_iff.mpr g
    change _ ≠ 0 ∧ _ = ((q%2 : ℕ) : F)
    rw [show (-1 : ℝ)^q = -1 from q1.neg_one_pow,g]
    simp [parity,h.ne',d.ne',div_neg_of_neg_of_pos (neg_lt_zero.mpr h) d]
private lemma mulSign (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : parity (a*b) = parity a + parity b := by
  rcases lt_or_gt_of_ne ha with aa|aa <;> rcases lt_or_gt_of_ne hb with bb|bb
  · have t := mul_pos_of_neg_of_neg aa bb
    simp only [parity,aa,bb,t.not_gt,ite_false,ite_true]; decide
  · simp [parity,aa,bb.not_gt,mul_neg_of_neg_of_pos aa bb]
  · simp [parity,aa.not_gt,bb,mul_neg_of_pos_of_neg aa bb]
  · simp [parity,aa.not_gt,bb.not_gt,(mul_pos aa bb).not_gt]
public noncomputable def product (v : J → F) (b : J) : ℝ :=
  ∏ j, if v j=0 then 1 else value b j
public noncomputable def signature (v : J → F) (b : J) : F := parity (product v b)
private lemma linear (v : J → F) : signature v = M.mulVec v := by
  funext b; unfold signature product Matrix.mulVec dotProduct
  suffices h : ∀ s : Finset J, parity (∏ j ∈ s, if v j=0 then 1 else value b j) =
      ∑ j ∈ s, M b j*v j by exact h univ
  intro s; induction s using Finset.induction_on with
  | empty => norm_num [parity]
  | @insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj,mulSign,ih]
    · by_cases z : v j=0
      · simp [z,parity]
      · have eq : v j=1 := (by decide +kernel : ∀ x : F, x≠0 → x=1) _ z
        simp [eq,(oneSign b j).2]
    · split <;> simp [oneSign]
    · apply prod_ne_zero_iff.mpr; intro i _; split <;> simp [oneSign]
private lemma solve (x : J → F) : signature (U.mulVec x) = x := by
  rw [linear,Matrix.mulVec_mulVec,products.1,Matrix.one_mulVec]
private lemma unique (v : J → F) : U.mulVec (signature v) = v := by
  rw [linear,Matrix.mulVec_mulVec,products.2,Matrix.one_mulVec]
public def lengthOf (v : J → F) := (univ.filter (fun j => v j ≠ 0)).card
public def required : J → ℕ := ![9,7,8,7,8,8,8,8,7,8,8,7,7,7,7,7]
private lemma isolate (b : J) : lengthOf (U.col b) = required b :=
  (by decide +kernel : ∀ i : J, lengthOf (U.col i) = required i) b
end StanfordSigns
open StanfordSigns

/-- **Isolating real signs with circular units of conductor 64.**
Let $\zeta = e^{2\pi i/64}$ and, for odd $a$, $c_a = \zeta^{(1-a)/2}(1-\zeta^a)/(1-\zeta)$. For
$b = 0, \dots, 15$ let $\sigma_b$ be the embedding of $\mathbb{Q}(\zeta)$ into $\mathbb{C}$ with
$\sigma_b(\zeta) = \zeta^{2b+1}$, and let $\theta_b = (2b+1)\pi/64$. Then
$\sigma_b(c_a) = \sin(a\theta_b)/\sin\theta_b$ for $a = 3, 5, \dots, 31$. Each of the $2^{16}$
sign patterns $(\operatorname{sign}\sigma_b(u))_{0 \le b \le 15}$ is the sign pattern of the
product $u$ of exactly one subset of $\{-1, c_3, c_5, \dots, c_{31}\}$. The product that is
negative under $\sigma_b$ alone has $9, 7, 8, 7, 8, 8, 8, 8, 7, 8, 8, 7, 7, 7, 7, 7$ factors for
$b = 0, 1, \dots, 15$, counting $-1$; for $b = 0$ it is
$-c_3c_7c_{17}c_{23}c_{25}c_{27}c_{29}c_{31}$.

Source: Brian Conrad, Stanford Math 154, *Integer ring of prime-power cyclotomic field*,
[Lemma 0.4, p. 2](https://math.stanford.edu/~conrad/154Page/handouts/cycint.pdf#page=2).
The handout gives the cyclotomic unit quotient; the real signatures and their lengths are
derived here. -/
public theorem isolating_real_signs_with_circular_units_of_conductor_64 :
    (∀ b j : J, circular b j = (value b j : ℂ)) ∧ Function.Bijective signature ∧
    (∀ b : J, ∀ v : J → F, signature v = Pi.single b 1 → lengthOf v = required b) ∧
    (∀ v : J → F, signature v = Pi.single 0 1 → ∀ j : J,
      (v j ≠ 0 ↔ j.val ∈ ([0,1,3,8,11,12,13,14,15] : List ℕ))) := by
  refine ⟨actual,⟨fun a b h => (unique a).symm.trans ((congrArg U.mulVec h).trans (unique b)),
    fun x => ⟨_,solve x⟩⟩,?_,?_⟩
  · intro b v h; rw [←unique v,h,Matrix.mulVec_single_one]; exact isolate b
  · intro v h; rw [←unique v,h,Matrix.mulVec_single_one]; decide +kernel
end MetaMathlibExt
