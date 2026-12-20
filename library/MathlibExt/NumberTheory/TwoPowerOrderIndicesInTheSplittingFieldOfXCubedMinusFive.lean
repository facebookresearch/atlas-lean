/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Tactic

/-! # Two power orders in the normal closure of the pure cubic of radicand five -/

namespace MetaMathlibExt
open Polynomial IntermediateField NumberField
open scoped NumberField BigOperators
private abbrev g {R : Type*} [Ring R] (t : R) := t^6+12*t^5+54*t^4+72*t^3+48*t^2+18*t+3
private abbrev p {R : Type*} [Ring R] (t : R) := t^6+36*t^4+12*t^2+3
private lemma theta {R : Type*} [CommRing R] (x y : R)
    (A : x ^ 3 = 5) (B : y ^ 2 + (4 + 2 * x + x ^ 2) * y + (12 + 7 * x + 4 * x ^ 2) = 0) :
    let u := y; let v : Fin 6 → R := ![1,x,x^2,y,x*y,x^2*y]
    let M : Matrix (Fin 6) (Fin 6) ℤ := !![1,0,-12,123,-848,4386;
      0,0,-7,72,-496,2565;
      0,0,-4,42,-290,1500;
      0,1,-4,24,-123,424;
      0,0,-2,14,-72,248;
      0,0,-1,8,-42,145]
    g u=0 ∧ (∀ j : Fin 6, u^j.val=∑ i, (M i j:R)*v i) ∧ M.det.natAbs=16 := by
  let u := y; let M : Matrix (Fin 6) (Fin 6) ℤ := !![1,0,-12,123,-848,4386;
      0,0,-7,72,-496,2565;
      0,0,-4,42,-290,1500;
      0,1,-4,24,-123,424;
      0,0,-2,14,-72,248;
      0,0,-1,8,-42,145]
  have h1 : u^1=y := by
    exact pow_one u
  have h2 : u^2=- 12 - 7*x - 4*x^2 - 4*y - 2*x*y - x^2*y := by
    rw [pow_succ u 1,h1]; dsimp only [u]
    linear_combination (1)*B
  have h3 : u^3=123 + 72*x + 42*x^2 + 24*y + 14*x*y + 8*x^2*y := by
    rw [pow_succ u 2,h2]; dsimp only [u]
    linear_combination (15 + 4*x + 4*y + x*y)*A+(- 4 - 2*x - x^2)*B
  have h4 : u^4=- 848 - 496*x - 290*x^2 - 123*y - 72*x*y - 42*x^2*y := by
    rw [pow_succ u 3,h3]; dsimp only [u]
    linear_combination (- 112 - 32*x - 30*y - 8*x*y)*A+(24 + 14*x + 8*x^2)*B
  have h5 : u^5=4386 + 2565*x + 1500*x^2 + 424*y + 248*x*y + 145*x^2*y := by
    rw [pow_succ u 4,h4]; dsimp only [u]
    linear_combination (582 + 168*x + 156*y + 42*x*y)*A+(- 123 - 72*x - 42*x^2)*B
  have h6 : u^6=- 15123 - 8844*x - 5172*x^2 := by
    rw [pow_succ u 5,h5]; dsimp only [u]
    linear_combination (- 2007 - 580*x - 538*y - 145*x*y)*A+(424 + 248*x + 145*x^2)*B
  refine ⟨?_,?_,?_⟩
  · change g u=0; dsimp only [g]; rw [h6,h4,h2,h5,h3]; dsimp [u]; ring
  · intro j; fin_cases j
    · change u^0=_; norm_num [M,Fin.sum_univ_succ]
    · change u^1=_; rw [h1]; norm_num [M,Fin.sum_univ_succ]
    · change u^2=_; rw [h2]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^3=_; rw [h3]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^4=_; rw [h4]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^5=_; rw [h5]; norm_num [M,Fin.sum_univ_succ]; ring
  · decide +kernel
private lemma eta {R : Type*} [CommRing R] (x y : R)
    (A : x ^ 3 = 5) (B : y ^ 2 + (4 + 2 * x + x ^ 2) * y + (12 + 7 * x + 4 * x ^ 2) = 0) :
    let u := 4 + 2 * x + x ^ 2 + 2*y; let v : Fin 6 → R := ![1,x,x^2,y,x*y,x^2*y]
    let M : Matrix (Fin 6) (Fin 6) ℤ := !![1,4,-12,-123,424,4386;
      0,2,-7,-72,248,2565;
      0,1,-4,-42,145,1500;
      0,2,0,-24,0,848;
      0,0,0,-14,0,496;
      0,0,0,-8,0,290]
    p u=0 ∧ (∀ j : Fin 6, u^j.val=∑ i, (M i j:R)*v i) ∧ M.det.natAbs=4232 := by
  let u := 4 + 2 * x + x ^ 2 + 2*y; let M : Matrix (Fin 6) (Fin 6) ℤ := !![1,4,-12,-123,424,4386;
      0,2,-7,-72,248,2565;
      0,1,-4,-42,145,1500;
      0,2,0,-24,0,848;
      0,0,0,-14,0,496;
      0,0,0,-8,0,290]
  have h1 : u^1=4 + 2 * x + x ^ 2 + 2*y := by
    exact pow_one u
  have h2 : u^2=- 12 - 7*x - 4*x^2 := by
    rw [pow_succ u 1,h1]; dsimp only [u]
    linear_combination (4 + x)*A+(4)*B
  have h3 : u^3=- 123 - 72*x - 42*x^2 - 24*y - 14*x*y - 8*x^2*y := by
    rw [pow_succ u 2,h2]; dsimp only [u]
    linear_combination (- 15 - 4*x)*A
  have h4 : u^4=424 + 248*x + 145*x^2 := by
    rw [pow_succ u 3,h3]; dsimp only [u]
    linear_combination (68 + 22*x + 30*y + 8*x*y)*A+(- 48 - 28*x - 16*x^2)*B
  have h5 : u^5=4386 + 2565*x + 1500*x^2 + 848*y + 496*x*y + 290*x^2*y := by
    rw [pow_succ u 4,h4]; dsimp only [u]
    linear_combination (538 + 145*x)*A
  have h6 : u^6=- 15123 - 8844*x - 5172*x^2 := by
    rw [pow_succ u 5,h5]; dsimp only [u]
    linear_combination (- 2463 - 820*x - 1076*y - 290*x*y)*A+(1696 + 992*x + 580*x^2)*B
  refine ⟨?_,?_,?_⟩
  · change p u=0; dsimp only [p]; rw [h6,h4,h2]; ring
  · intro j; fin_cases j
    · change u^0=_; norm_num [M,Fin.sum_univ_succ]
    · change u^1=_; rw [h1]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^2=_; rw [h2]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^3=_; rw [h3]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^4=_; rw [h4]; norm_num [M,Fin.sum_univ_succ]; ring
    · change u^5=_; rw [h5]; norm_num [M,Fin.sum_univ_succ]; ring
  · decide +kernel
private lemma irreducibles : Irreducible (g (X:ℚ[X])) ∧ Irreducible (p (X:ℚ[X])) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have work (f : ℤ[X]) (hm : f.Monic) (hd : f.natDegree=6) (c0 : f.coeff 0=3)
      (coeff : ∀ j<6, (3:ℤ)∣f.coeff j) : Irreducible (f.map (algebraMap ℤ ℚ)) := by
    apply (hm.irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp
    apply Polynomial.IsEisensteinAt.irreducible (𝓟:=Ideal.span {(3:ℤ)}) _
      (Int.ideal_span_isMaximal_of_prime 3).isPrime hm.isPrimitive (by omega)
    rw [isEisensteinAt_iff,hm.leadingCoeff,Ideal.span_singleton_pow,Ideal.mem_span_singleton,c0,
      Ideal.mem_span_singleton]
    exact ⟨by decide,fun {n} h ↦ Ideal.mem_span_singleton.mpr (coeff _ (hd ▸ h)),by decide⟩
  have G := work (g X) (by dsimp [g]; monicity!) (by dsimp [g]; compute_degree!)
    (by norm_num [g,coeff_zero_eq_eval_zero]) (by
      intro j hj; interval_cases j <;> norm_num [g,coeff_add,← Polynomial.C_ofNat,coeff_X_pow,
        coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_X])
  have P := work (p X) (by dsimp [p]; monicity!) (by dsimp [p]; compute_degree!)
    (by norm_num [p,coeff_zero_eq_eval_zero]) (by
      intro j hj; interval_cases j <;> norm_num [p,coeff_add,← Polynomial.C_ofNat,coeff_X_pow,
        coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_X])
  exact ⟨by simpa [g] using G,by simpa [p] using P⟩
private lemma indices {K : Type*} [Field K] [NumberField K] (e : Module.Basis (Fin 6) ℤ (𝓞 K))
    (u : 𝓞 K) (P : ℤ[X]) (mon : P.Monic) (deg : P.natDegree = 6)
    (irr : Irreducible (P.map (algebraMap ℤ ℚ))) (ann : aeval u P = 0)
    (M : Matrix (Fin 6) (Fin 6) ℤ) (eq : ∀ j : Fin 6, u^j.val=∑ i, (M i j:𝓞 K)*e i) :
    minpoly ℚ (u:K)=P.map (algebraMap ℤ ℚ) ∧ ℚ⟮(u:K)⟯=⊤ ∧
      (Algebra.adjoin ℤ {u}).toSubring.toAddSubgroup.index=M.det.natAbs := by
  have I := RingOfIntegers.isIntegral u
  have J := minpoly.isIntegrallyClosed_eq_field_fractions ℚ K I
  have Q := (minpoly.eq_of_irreducible_of_monic irr (x:=(u:K)) (by
    rw [aeval_map_algebraMap]; change aeval ((IsScalarTower.toAlgHom ℤ (𝓞 K) K) u) P=0
    rw [aeval_algHom_apply,ann,map_zero])
    (mon.map _)).symm
  have Z : minpoly ℤ u=P := Polynomial.map_injective _ (Int.cast_injective (α:=ℚ)) (J.symm.trans Q)
  let pb := Algebra.adjoin.powerBasis' I
  have d : pb.dim=6 := (Algebra.adjoin.powerBasis'_dim I).trans (Z ▸ deg)
  let b := pb.basis.reindex (finCongr d)
  have v (j : Fin 6) : (b j:𝓞 K)=u^j.val := by
    rw [Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
    rw [show pb.gen=⟨u,Algebra.subset_adjoin (Set.mem_singleton _)⟩ from
      Algebra.adjoin.powerBasis'_gen I]; rfl
  refine ⟨Q,IntermediateField.eq_of_le_of_finrank_le le_top ?_,?_⟩
  · rw [finrank_top',← RingOfIntegers.rank,Module.finrank_eq_card_basis e,
      adjoin.finrank (Algebra.IsIntegral.isIntegral _),Q,mon.natDegree_map,deg]; rfl
  · rw [AddSubgroup.index_eq_natAbs_det e _ b,Module.Basis.det_apply]; congr 2; ext i j
    rw [Module.Basis.toMatrix_apply,v,eq]; simp only [← zsmul_eq_mul,map_sum,map_smul,
      Module.Basis.repr_self]; simp [Finsupp.single_apply]

/-- **Two power orders in the splitting field of $X^3-5$ have unequal indices.**
Let $K$ be a number field and $t,\omega,\theta$ algebraic integers of $K$ with $t^3=5$,
$\omega^2+\omega+1=0$ and $(2-t)\theta=\omega-1$. Assume that $1,t,t^2,\theta,t\theta,t^2\theta$ is
a $\mathbb Z$-basis of the ring of integers $\mathcal O_K$ (for $k=\mathbb Q(t)$, the source's
Theorems 3 and 4 give $\mathcal O_k=\mathbb Z[t]$ and
$\mathcal O_K=\mathcal O_k\oplus\mathcal O_k\theta$).
Then some algebraic integer $\eta$ of $K$ satisfies $(2-t)\eta=1+2\omega$; $\theta$ and $\eta$ each
generate $K$ over $\mathbb Q$, with minimal polynomials $T^6+12T^5+54T^4+72T^3+48T^2+18T+3$ and
$T^6+36T^4+12T^2+3$ over $\mathbb Q$; and the orders $\mathbb Z[\theta]$ and $\mathbb Z[\eta]$ have
additive indices $16$ and $4232$ in $\mathcal O_K$.

Source: K. Conrad, [*The splitting field of X³−5 over ℚ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Qw5.pdf),
p. 5 and Theorems 3 and 4, pp. 4 and 7. The source prints the two sextics and the
discriminants of $\mathbb Z[\theta]$, $\mathbb Z[\eta]$ and $K$; it does not state the indices.
The exact additive indices are derived here. -/
public theorem two_power_order_indices_in_the_splitting_field_of_x_cubed_minus_five
    {K : Type*} [Field K] [NumberField K] (x w y : 𝓞 K) (A : x ^ 3 = 5)
    (W : w ^ 2 + w + 1 = 0) (Y : (2 - x) * y = w - 1)
    (e : Module.Basis (Fin 6) ℤ (𝓞 K)) (E : ⇑e = ![1, x, x ^ 2, y, x * y, x ^ 2 * y]) :
    ∃ z : 𝓞 K, (2-x)*z=1+2*w ∧ ℚ⟮(y:K)⟯=⊤ ∧ ℚ⟮(z:K)⟯=⊤ ∧
      minpoly ℚ (y:K)=X^6+12*X^5+54*X^4+72*X^3+48*X^2+18*X+3 ∧
      minpoly ℚ (z:K)=X^6+36*X^4+12*X^2+3 ∧
      (Algebra.adjoin ℤ {y}).toSubring.toAddSubgroup.index=16 ∧
      (Algebra.adjoin ℤ {z}).toSubring.toAddSubgroup.index=4232 := by
  have ne : (2-x)≠0 := by intro H; rw [← sub_eq_zero.mp H] at A; norm_num at A
  have pi : (2-x)*(4+2*x+x^2)=3 := by linear_combination -A
  have T : (2-x)^2*(12+7*x+4*x^2)=3 := by linear_combination (4*x-9)*A
  have B : y^2+(4+2*x+x^2)*y+(12+7*x+4*x^2)=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 ne)
    linear_combination ((2-x)*y+w+2)*Y+W+(2-x)*y*pi+T
  obtain ⟨gy,cy,dy⟩ := theta x y A B; obtain ⟨pz,cz,dz⟩ := eta x y A B
  let z := 4+2*x+x^2+2*y; refine ⟨z,by dsimp [z]; linear_combination pi+2*Y,?_⟩
  have iy := indices e y (g X) (by dsimp [g]; monicity!) (by dsimp [g]; compute_degree!)
    (by simpa [g] using irreducibles.1) (by simpa [g,map_ofNat] using gy) _ (E ▸ cy)
  have iz := indices e z (p X) (by dsimp [p]; monicity!) (by dsimp [p]; compute_degree!)
    (by simpa [p] using irreducibles.2) (by simpa [p,map_ofNat,z] using pz) _ (E ▸ cz)
  exact ⟨iy.2.1,iz.2.1,by simpa [g] using iy.1,by simpa [p] using iz.1,
    iy.2.2.trans dy,iz.2.2.trans dz⟩

end MetaMathlibExt
