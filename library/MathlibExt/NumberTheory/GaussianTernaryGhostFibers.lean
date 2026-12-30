/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic

namespace MetaMathlibExt
namespace GaussianGhost

/-- Gaussian residues with the two integer coordinates taken modulo n. -/
public abbrev G (n : ℕ) := QuadraticAlgebra (ZMod n) (-1) 0
private abbrev B := G 81
private abbrev V := Fin 4 → B
private abbrev D := B × G 27 × G 9 × G 3
private abbrev T := G 3 × G 9 × G 27
public local instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
private local instance finiteG (n : ℕ) [NeZero n] : Finite (G n) :=
  Finite.of_equiv _ (QuadraticAlgebra.equivProd _ _).symm
private lemma cardG (n : ℕ) [NeZero n] : Nat.card (G n)=n*n := by
  rw [Nat.card_congr (QuadraticAlgebra.equivProd _ _), Nat.card_prod]
  simp [Nat.card_eq_fintype_card, ZMod.card]
/-- Componentwise reduction of Gaussian residues. -/
public def red {m n : ℕ} (h : n ∣ m) : G m →+* G n where
  toFun z := ⟨ZMod.castHom h _ z.re, ZMod.castHom h _ z.im⟩
  map_one' := by apply QuadraticAlgebra.ext <;> first | exact map_one _ | exact map_zero _
  map_zero' := by ext <;> simp
  map_add' x y := by apply QuadraticAlgebra.ext <;> exact map_add _ _ _
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      map_add, map_mul, map_neg, map_one, map_zero]
private lemma onto {m n : ℕ} (h : n ∣ m) : Function.Surjective (red h) := by
  intro z
  obtain ⟨x,hx⟩ := ZMod.intCast_surjective z.re
  obtain ⟨y,hy⟩ := ZMod.intCast_surjective z.im
  refine ⟨⟨x,y⟩, QuadraticAlgebra.ext ?_ ?_⟩
  · exact (map_intCast (ZMod.castHom h (ZMod n)) x).trans hx
  · exact (map_intCast (ZMod.castHom h (ZMod n)) y).trans hy
private abbrev π3 := red (by decide : 3 ∣ 81)
private abbrev π9 := red (by decide : 9 ∣ 81)
private abbrev π27 := red (by decide : 27 ∣ 81)
/-- The three successive differences against Gaussian conjugation. -/
public def obstruction : (Fin 4 → G 81) →+ G 3 × G 9 × G 27 where
  toFun b := (red (by decide) (b 1-star (b 0)), red (by decide) (b 2-star (b 1)),
    red (by decide) (b 3-star (b 2)))
  map_zero' := by simp
  map_add' x y := by ext <;> simp <;> abel
private def digits : V →+ D where
  toFun x := (x 0, π27 (x 1), π9 (x 2), π3 (x 3))
  map_zero' := by simp
  map_add' _ _ := by simp
private lemma digSurj : Function.Surjective digits := by
  rintro ⟨a,b,c,d⟩
  obtain ⟨x,hx⟩ := onto (by decide : 27 ∣ 81) b
  obtain ⟨y,hy⟩ := onto (by decide : 9 ∣ 81) c
  obtain ⟨z,hz⟩ := onto (by decide : 3 ∣ 81) d
  exact ⟨![a,x,y,z], Prod.ext rfl (Prod.ext hx (Prod.ext hy hz))⟩
private lemma obsSurj : Function.Surjective obstruction := by
  rintro ⟨b,c,d⟩
  obtain ⟨x,hx⟩ := onto (by decide : 3 ∣ 81) b
  obtain ⟨y,hy⟩ := onto (by decide : 9 ∣ 81) c
  obtain ⟨z,hz⟩ := onto (by decide : 27 ∣ 81) d
  refine ⟨![0,x,y+star x,z+star (y+star x)], ?_⟩
  change (π3 (x-star 0), π9 (y+star x-star x), π27 (z+star (y+star x)-star (y+star x)))=_
  simp [hx,hy,hz,π3,π9,π27]
private def polynomialGhost (x : V) : V := ![x 0, x 0^3+3*x 1, x 0^9+3*x 1^3+9*x 2,
  x 0^27+3*x 1^9+9*x 2^3+27*x 3]
/-- The first four Witt ghost polynomials evaluated on a truncated vector. -/
public noncomputable def ghost (x : TruncatedWittVector 3 4 (G 81)) (i : Fin 4) : G 81 :=
  WittVector.ghostComponent (p := 3) i.val x.out
private lemma formula (x : TruncatedWittVector 3 4 B) : ghost x=polynomialGhost x := by
  funext j; fin_cases j <;> simp [ghost, WittVector.ghostComponent_apply,
    aeval_wittPolynomial, Finset.sum_range_succ, TruncatedWittVector.out,
    polynomialGhost, TruncatedWittVector.coeff] <;> ring
private lemma scale {R : Type*} [CommRing R] {m a b : R} (h : m * a = m * b) (k : ℕ) :
    m * a ^ k = m * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih => calc
      m*a^(k+1) = (m*a^k)*a := by ring
      _ = (m*a)*b^k := by rw [ih]; ring
      _ = m*b^(k+1) := by rw [h]; ring
private lemma coords (x y : V) : polynomialGhost x=polynomialGhost y ↔
    x 0=y 0 ∧ 3*x 1=3*y 1 ∧ 9*x 2=9*y 2 ∧ 27*x 3=27*y 3 := by
  constructor
  · intro e
    have h (i : Fin 4) := congrFun e i
    have h0 : x 0=y 0 := h 0
    have h1 : x 0^3+3*x 1=y 0^3+3*y 1 := h 1
    rw [h0, add_right_inj] at h1
    have h2 : x 0^9+3*x 1^3+9*x 2=y 0^9+3*y 1^3+9*y 2 := h 2
    rw [h0, scale h1, add_right_inj] at h2
    have h3 : x 0^27+3*x 1^9+9*x 2^3+27*x 3=y 0^27+3*y 1^9+9*y 2^3+27*y 3 := h 3
    rw [h0, scale h1, scale h2, add_right_inj] at h3
    exact ⟨h0,h1,h2,h3⟩
  · rintro ⟨h0,h1,h2,h3⟩; funext j; fin_cases j <;>
      simp [polynomialGhost,h0,h1,h2,h3,scale h1,scale h2]

private lemma redStar {m n : ℕ} (hd : n ∣ m) (z : G m) : red hd (star z)=star (red hd z) := by
  apply QuadraticAlgebra.ext
  · change ZMod.castHom hd (ZMod n) (z.re+0*z.im)=_+0*_
    simp only [zero_mul, add_zero]; rfl
  · exact map_neg (ZMod.castHom hd (ZMod n)) _
private lemma ann3 (z : B) : 3*z=0 ↔ π27 z=0 := by
  have test : ∀ a : ZMod 81,
       3*a=0 ↔ ZMod.castHom (by decide : 27 ∣ 81) (ZMod 27) a=0 := by decide +kernel
  obtain ⟨a,b⟩ := z
  change (⟨3*a+(-1)*0*b, 3*b+0*a+0*0*b⟩ : B)=0 ↔ _
  simp only [mul_zero, zero_mul, add_zero]
  rw [QuadraticAlgebra.ext_iff, QuadraticAlgebra.ext_iff]
  exact and_congr (test a) (test b)
private lemma annEq3 (a b : B) : 3*a=3*b ↔ π27 a=π27 b := by
  rw [← sub_eq_zero, ← mul_sub, ann3, map_sub, sub_eq_zero]
private lemma ann9 (z : B) : 9*z=0 ↔ π9 z=0 := by
  have test : ∀ a : ZMod 81,
       9*a=0 ↔ ZMod.castHom (by decide : 9 ∣ 81) (ZMod 9) a=0 := by decide +kernel
  obtain ⟨a,b⟩ := z
  change (⟨9*a+(-1)*0*b, 9*b+0*a+0*0*b⟩ : B)=0 ↔ _
  simp only [mul_zero, zero_mul, add_zero]
  rw [QuadraticAlgebra.ext_iff, QuadraticAlgebra.ext_iff]
  exact and_congr (test a) (test b)
private lemma annEq9 (a b : B) : 9*a=9*b ↔ π9 a=π9 b := by
  rw [← sub_eq_zero, ← mul_sub, ann9, map_sub, sub_eq_zero]
private lemma ann27 (z : B) : 27*z=0 ↔ π3 z=0 := by
  have test : ∀ a : ZMod 81,
       27*a=0 ↔ ZMod.castHom (by decide : 3 ∣ 81) (ZMod 3) a=0 := by decide +kernel
  obtain ⟨a,b⟩ := z
  change (⟨27*a+(-1)*0*b, 27*b+0*a+0*0*b⟩ : B)=0 ↔ _
  simp only [mul_zero, zero_mul, add_zero]
  rw [QuadraticAlgebra.ext_iff, QuadraticAlgebra.ext_iff]
  exact and_congr (test a) (test b)
private lemma annEq27 (a b : B) : 27*a=27*b ↔ π3 a=π3 b := by
  rw [← sub_eq_zero, ← mul_sub, ann27, map_sub, sub_eq_zero]
private lemma same (x y : V) : polynomialGhost x=polynomialGhost y ↔ digits x=digits y := by
  rw [coords, annEq3, annEq9, annEq27]; simp only [digits, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Prod.mk.injEq]
private lemma c3_3 (z : G 3) : z^3=(star z)^1 :=
  (by decide +kernel : ∀ a b : ZMod 3, let z : G 3 := ⟨a,b⟩; z^3=(star z)^1) z.re z.im
private lemma c9_9 (z : G 9) : z^9=(star z)^3 :=
  (by decide +kernel : ∀ a b : ZMod 9, let z : G 9 := ⟨a,b⟩; z^9=(star z)^3) z.re z.im
private lemma c9_3 (z : G 9) : 3*z^3=3*(star z)^1 :=
  (by decide +kernel : ∀ a b : ZMod 9, let z : G 9 := ⟨a,b⟩; 3*z^3=3*(star z)^1) z.re z.im
private lemma c27_27 (z : G 27) : z^27=(star z)^9 :=
  (by decide +kernel : ∀ a b : ZMod 27, let z : G 27 := ⟨a,b⟩; z^27=(star z)^9) z.re z.im
private lemma c27_9 (z : G 27) : 3*z^9=3*(star z)^3 :=
  (by decide +kernel : ∀ a b : ZMod 27, let z : G 27 := ⟨a,b⟩; 3*z^9=3*(star z)^3) z.re z.im
private lemma c27_3 (z : G 27) : 9*z^3=9*(star z)^1 :=
  (by decide +kernel : ∀ a b : ZMod 27, let z : G 27 := ⟨a,b⟩; 9*z^3=9*(star z)^1) z.re z.im
private lemma kernelOb (x : V) : obstruction (polynomialGhost x)=0 := by
  have z3 : (3 : G 3)=0 := by decide +kernel
  have z9 : (9 : G 9)=0 := by decide +kernel
  have z27 : (27 : G 27)=0 := by decide +kernel
  apply Prod.ext <;> try apply Prod.ext
  all_goals simp only [obstruction, AddMonoidHom.coe_mk, ZeroHom.coe_mk, polynomialGhost,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    map_sub, map_add, map_mul, map_pow, map_ofNat, redStar, star_add, star_pow, star_mul',
    star_ofNat, Prod.fst_zero, Prod.snd_zero]
  · simp [z3, c3_3]
  · have a : π9 3=(3:G 9) := by decide +kernel
    have b : π9 9=(0:G 9) := by decide +kernel
    simp [a,b,c9_9,c9_3]
  · have a : π27 3=(3:G 27) := by decide +kernel
    have b : π27 9=(9:G 27) := by decide +kernel
    have c : π27 27=(0:G 27) := by decide +kernel
    simp [a,b,c,c27_27,c27_9,c27_3]

private lemma countV : Nat.card V = 3^32 := by
  rw [Nat.card_fun, Nat.card_fin, cardG]; decide
private lemma countD : Nat.card D = 3^20 := by
  simp only [D, Nat.card_prod, cardG]; decide
private lemma countT : Nat.card T = 3^12 := by
  simp only [T, Nat.card_prod, cardG]; decide
private lemma countKernel {C : Type*} [AddCommGroup C] (f : V →+ C) (sur : Function.Surjective f) :
    Nat.card V = Nat.card C * Nat.card f.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f sur).toEquiv]
private lemma countObs : Nat.card obstruction.ker = 3^20 := by
  have h := countKernel obstruction obsSurj
  change Nat.card V = Nat.card T * Nat.card obstruction.ker at h
  rw [countV,countT] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3^12) (h.symm.trans (by decide))
private lemma countDigit : Nat.card digits.ker = 3^12 := by
  have h := countKernel digits digSurj; rw [countV,countD] at h; omega
private noncomputable def imageEquiv : D ≃ Set.range polynomialGhost := by
  let f (d : D) : Set.range polynomialGhost := ⟨polynomialGhost ((digSurj d).choose),
    (digSurj d).choose,rfl⟩
  apply Equiv.ofBijective f; constructor
  · intro d e h
    exact (digSurj d).choose_spec.symm.trans (((same _ _).mp (congrArg Subtype.val h)).trans
      (digSurj e).choose_spec)
  · rintro ⟨_,x,rfl⟩; refine ⟨digits x, Subtype.ext ?_⟩
    exact (same _ _).mpr (digSurj (digits x)).choose_spec
private lemma imageEq : Set.range polynomialGhost = (obstruction.ker : Set V) := by
  have inc : Set.range polynomialGhost ⊆ (obstruction.ker : Set V) := by
    rintro _ ⟨x,rfl⟩; exact kernelOb x
  apply Set.eq_of_subset_of_ncard_le inc
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr imageEquiv.symm, countD]
  exact countObs.le
private noncomputable def fiberEquiv (y : V) : {x : V // polynomialGhost x=polynomialGhost y} ≃
    digits.ker where
  toFun x := ⟨x.val-y, by rw [AddMonoidHom.mem_ker, map_sub, (same _ _).mp x.property, sub_self]⟩
  invFun x := ⟨x.val+y, (same _ _).mpr (by rw [map_add, x.property, zero_add])⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv x := Subtype.ext (add_sub_cancel_right _ _)
private lemma cardFiber (b : V) (h : obstruction b = 0) :
    Nat.card {x : TruncatedWittVector 3 4 B // ghost x=b} = 3^12 := by
  obtain ⟨y,rfl⟩ : b ∈ Set.range polynomialGhost := imageEq ▸ h
  simp_rw [formula]; exact (Nat.card_congr (fiberEquiv y)).trans countDigit
end GaussianGhost
open GaussianGhost
attribute [local instance] GaussianGhost.primeThree

/-- **The image and fibers of four ternary ghost components over the Gaussian integers.**
Reduce both Gaussian integer coordinates modulo 81 and take the first four ternary Witt ghost
components. Their values are exactly the quadruples whose consecutive terms agree after conjugation
modulo 3, 9 and 27, respectively. Two inputs have equal ghosts exactly when their digits agree
modulo 81, 27, 9 and 3. There are 3²⁰ image points and each has 3¹² preimages. The three
conjugate differences identify the additive cokernel with the product of the Gaussian residues
modulo 3, 9 and 27. Alternating 1+i and 1−i gives one concrete ghost quadruple.

Source: I. Kiming, [Witt vectors, pp. 1–2](https://web.math.ku.dk/~kiming/lecture_notes/2000-fontaine/witt.pdf#page=1),
Propositions 1–2 (not read; unverified). The finite quotient, fiber sizes and cokernel here are
deductions from the Witt polynomials, not an application of torsion-free injectivity to a ring
of characteristic 81. -/
public theorem the_image_and_fibers_of_four_ternary_ghost_components_over_the_gaussian_integers :
    Set.range ghost = (obstruction.ker : Set (Fin 4 → G 81)) ∧
    (∀ x y : TruncatedWittVector 3 4 (G 81), ghost x=ghost y ↔ x.coeff 0=y.coeff 0 ∧
      red (by decide : 27 ∣ 81) (x.coeff 1)=red (by decide) (y.coeff 1) ∧
      red (by decide : 9 ∣ 81) (x.coeff 2)=red (by decide) (y.coeff 2) ∧
      red (by decide : 3 ∣ 81) (x.coeff 3)=red (by decide) (y.coeff 3)) ∧
    Nat.card (Set.range ghost)=3^20 ∧
    (∀ b, obstruction b=0 → Nat.card {x // ghost x=b}=3^12) ∧
    Nonempty (((Fin 4 → G 81) ⧸ obstruction.ker) ≃+ G 3 × G 9 × G 27) ∧
    let a : Fin 4 → G 81 := ![⟨1,1⟩,⟨1,-1⟩,⟨-1,-1⟩,⟨301,-301⟩]
    ghost (TruncatedWittVector.mk 3 a) = ![⟨1,1⟩,⟨1,-1⟩,⟨1,1⟩,⟨1,-1⟩] := by
  have eq : ghost=polynomialGhost := funext formula
  refine ⟨eq ▸ imageEq, ?_, eq ▸ (Nat.card_congr imageEquiv.symm).trans countD, cardFiber,
    ⟨QuotientAddGroup.quotientKerEquivOfSurjective obstruction obsSurj⟩, ?_⟩
  · intro x y; rw [formula, formula]; exact (same x y).trans (by simp [digits]; rfl)
  · dsimp only; rw [formula]; decide +kernel

end MetaMathlibExt
