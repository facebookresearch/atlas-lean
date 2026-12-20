/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic

/-!
# The extension of $\mathbb F_p(X,Y)$ by a root of $Z^{p^2}+XZ^p+Y$

Use $T$ as a parameter upstairs and put $Y=-T^{p^2}-XT^p$. The degree of this rational
function gives the extension degree. A separable degree-$p$ factor after base change would
force the coefficient $X$ to acquire a $p$th root, which is impossible in the upper field.

## References

* Brian Conrad, Math 210B, *Inseparable extensions*, Example 1.2, p. 1,
  <https://math.stanford.edu/~conrad/210BPage/handouts/insepdegree.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial IntermediateField Module
open scoped IntermediateField

private lemma lowdeg {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] (a b : k) :
    (X^p+C a*X+C b : k[X]).Monic ∧ (X^p+C a*X+C b : k[X]).natDegree=p := by
  have lt : (C a*X + C b : k[X]).natDegree < p := by
    rw [natDegree_add_C]
    exact (natDegree_C_mul_le ..).trans_lt (by simpa using hp.out.one_lt)
  rw [add_assoc]
  refine ⟨monic_X_pow_add (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr lt)),?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt (by simpa only [natDegree_X_pow] using lt),
    natDegree_X_pow]

private lemma forced {J L : Type*} [Field J] [Field L] [Algebra J L] (p : ℕ)
    [hp : Fact p.Prime] [CharP J p] (x : L) (a b : J)
    (d : (minpoly J x).natDegree = p) (hi : IsIntegral J x)
    (H : x ^ (p * p) + algebraMap J L a * x ^ p + algebraMap J L b = 0) (na : ∀ w : J, w^p ≠ a) :
    x^p ∈ (algebraMap J L).range := by
  let f := minpoly J x
  have fm : f.Monic := minpoly.monic hi
  have dv : f ∣ X^(p*p)+C a*X^p+C b := minpoly.dvd J x (by simpa using H)
  have der : f.derivative=0 := by
    by_contra h
    have sep := (separable_iff_derivative_ne_zero (minpoly.irreducible hi)).mpr h
    let A := AlgebraicClosure J; let i := algebraMap J A
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (i a) hp.out.pos
    obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (i b) hp.out.pos
    let g : A[X] := X^p+C u*X+C v
    have eq : g^p=(X^(p*p)+C a*X^p+C b).map i := by
      simp [g,add_pow_char,mul_pow,← map_pow,← pow_mul,hu,hv]
    have dvd : f.map i ∣ g :=
      ((show (f.map i).Separable from sep.map).squarefree.dvd_pow_iff_dvd hp.out.ne_zero).mp
      (by rw [eq]; exact map_dvd (mapRingHom i) dv)
    have same := eq_of_dvd_of_natDegree_le_of_leadingCoeff dvd
      (by rw [(lowdeg p u v).2,natDegree_map,d]) ((fm.map i).trans (lowdeg p u v).1.symm)
    have co := congrArg (fun q : A[X] ↦ q.coeff 1) same
    have coef : i (f.coeff 1)=u := by simpa [g,coeff_X_pow,hp.out.one_lt.ne] using co
    exact na (f.coeff 1) (i.injective (by rw [map_pow,coef,hu]))
  have eq := expand_contract (p := p) der hp.out.ne_zero
  let g := contract p f
  have dg : g.natDegree=1 := by
    have E := congrArg natDegree eq; rw [natDegree_expand,d] at E
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (by simpa [g] using E)
  have gm : g.Monic := by
    change (contract p f).leadingCoeff=1
    rw [← leadingCoeff_expand (p := p) hp.out.pos,eq]; exact fm
  have law : f=X^p+C (g.coeff 0) := by
    calc f = expand J p g := eq.symm
         _ = _ := by conv_lhs => rw [gm.eq_X_add_C dg,map_add,expand_X,expand_C]
  refine ⟨-(g.coeff 0),?_⟩; have H' := minpoly.aeval J x
  change aeval x f=0 at H'; rw [law] at H'; simp at H'; rw [map_neg]; linear_combination -H'

private lemma parameter_not_power (p : ℕ) [hp : Fact p.Prime] (w : RatFunc (RatFunc (ZMod p))) :
    w^p ≠ RatFunc.C (RatFunc.X : RatFunc (ZMod p)) := by
  intro e
  let k := RatFunc (ZMod p)
  have al : IsIntegral k w := ⟨X^p-C (RatFunc.X : k),monic_X_pow_sub_C _ hp.out.ne_zero,by
    change aeval w (X^p-C (RatFunc.X:k))=0
    simp only [map_sub,map_pow,aeval_X,aeval_C,e]; exact sub_self _⟩
  by_cases c : ∃ t, w=RatFunc.C t
  · obtain ⟨v,rfl⟩ := c; rw [← map_pow] at e
    have E := RatFunc.C_injective e
    have nz : v≠0 := by
      rintro rfl; rw [zero_pow hp.out.ne_zero] at E; exact RatFunc.X_ne_zero E.symm
    have D (n : ℕ) : (v^n).intDegree=(n:ℤ)*v.intDegree := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,RatFunc.intDegree_mul (pow_ne_zero _ nz) nz,ih]; push_cast; ring
    have one := congrArg RatFunc.intDegree E; rw [D,RatFunc.intDegree_X] at one
    have dvd : (p:ℤ) ∣ 1 := ⟨_,one.symm⟩; exact hp.out.not_dvd_one (by exact_mod_cast dvd)
  · exact (RatFunc.transcendental_of_ne_C w c) al.isAlgebraic

set_option maxHeartbeats 600000 in
-- The concrete function field introduces several layers of scalar restriction.
/-- **The extension of $\mathbb F_p(X,Y)$ by a root of $Z^{p^2}+XZ^p+Y$ has just one proper
intermediate field.**
Over $k=\mathbb F_p(X,Y)$ the polynomial $Z^{p^2}+XZ^p+Y$ is irreducible. If $t$ is a root,
$k(t^p)$ is the sole proper intermediate field: it is separable of degree $p$ over $k$,
and $k(t)$ is purely inseparable of degree $p$ over it. Here the upper field is parametrized
as $\mathbb F_p(X)(t)$ by solving for the transcendental element $Y$.

Source: Brian Conrad, Math 210B, *Inseparable extensions*, Example 1.2, p. 1,
<https://math.stanford.edu/~conrad/210BPage/handouts/insepdegree.pdf>. -/
public theorem mixed_inseparable_intermediate (p : ℕ) [hp : Fact p.Prime] :
    let K := RatFunc (ZMod p); let L := RatFunc K; let t : L := RatFunc.X
    let a : K := RatFunc.X; let Y : L := -(t^(p*p) + RatFunc.C a*t^p)
    let F := K⟮Y⟯; let E := F⟮t^p⟯
    Transcendental K Y ∧ minpoly F t = X^(p*p)+C (algebraMap K F a)*X^p+C (AdjoinSimple.gen K Y) ∧
    finrank F L=p*p ∧ finrank F E=p ∧ finrank E L=p ∧ IsSeparable F (t^p) ∧
    (∀ z : L, z^p ∈ E) ∧ ∀ J : IntermediateField F L, J ≠ ⊥ → J ≠ ⊤ → J=E := by
  classical
  intro K L t a Y F E
  let P : K[X] := -(X^(p*p)+C a*X^p)
  have PP : algebraMap K[X] L P=Y := by
    change algebraMap K[X] (RatFunc K) _ = _
    simp only [P,Y,t,map_neg,map_add,map_mul,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
  have degP : P.natDegree=p*p := by
    dsimp only [P]; rw [natDegree_neg,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    exact (natDegree_C_mul_le ..).trans_lt (by simp; nlinarith [hp.out.one_lt])
  have tr : Transcendental K Y := RatFunc.transcendental_of_ne_C _ (by
    rintro ⟨c,h⟩; have e := congrArg RatFunc.intDegree (PP.trans h)
    rw [RatFunc.intDegree_polynomial,degP,RatFunc.intDegree_C] at e
    exact_mod_cast (mul_ne_zero hp.out.ne_zero hp.out.ne_zero) (Int.natCast_eq_zero.mp e))
  have dim : finrank F L=p*p := by
    rw [show finrank F L=max Y.num.natDegree Y.denom.natDegree from
      RatFunc.finrank_eq_max_natDegree Y,← PP,RatFunc.num_algebraMap,
      RatFunc.denom_algebraMap,degP]; simp
  let := FiniteDimensional.of_finrank_pos (show 0<finrank F L by
    rw [dim]; exact Nat.mul_pos hp.out.pos hp.out.pos)
  have generates : F⟮t⟯=⊤ := RatFunc.IntermediateField.adjoin_X F
  have degmin (J : IntermediateField F L) : (minpoly J t).natDegree=finrank J L := by
    rw [← adjoin.finrank (.of_finite J t)]
    exact (RatFunc.IntermediateField.adjoinXEquiv (J.restrictScalars K)).toLinearEquiv.finrank_eq
  let A := algebraMap K F a; let B := AdjoinSimple.gen K Y
  have H : t^(p*p)+algebraMap F L A*t^p+algebraMap F L B=0 := by
    change t^(p*p)+RatFunc.C a*t^p+Y=0; dsimp [Y]; ring
  have mon : (X^(p*p)+C A*X^p+C B : F[X]).Monic := by
    rw [add_assoc]; apply monic_X_pow_add; apply lt_of_le_of_lt degree_le_natDegree
    apply WithBot.coe_lt_coe.mpr; rw [natDegree_add_C]
    exact (natDegree_C_mul_le ..).trans_lt (by simp; nlinarith [hp.out.one_lt])
  have degF : (minpoly F t).natDegree=p*p := by
    rw [← adjoin.finrank (.of_finite F t),generates,finrank_top',dim]
  have law := eq_of_dvd_of_natDegree_le_of_leadingCoeff (minpoly.dvd F t (by
    simpa using H : aeval t (X^(p*p)+C A*X^p+C B)=0))
    (by rw [degF]; compute_degree!; nlinarith [hp.out.one_lt])
    ((minpoly.monic (.of_finite F t)).trans mon.symm)
  have Egen : E⟮t⟯=⊤ := RatFunc.IntermediateField.adjoin_X (E.restrictScalars K)
  have wt : t^p ∈ E := mem_adjoin_simple_self F (t^p)
  have btm : aeval (t^p) (X^p+C A*X+C B : F[X])=0 := by simpa [← pow_mul] using H
  have d1 : finrank F E ≤ p := by
    rw [adjoin.finrank (.of_finite F (t^p))]
    exact (natDegree_le_of_dvd (minpoly.dvd _ _ btm) (lowdeg p A B).1.ne_zero).trans
      (lowdeg p A B).2.le
  have tp : aeval t (X^p-C (⟨t^p,wt⟩:E) : E[X])=0 := by simp
  have d2 : finrank E L ≤ p := by
    rw [← degmin]
    exact (natDegree_le_of_dvd (minpoly.dvd _ _ tp)
      (monic_X_pow_sub_C _ hp.out.ne_zero).ne_zero).trans
      (by simp)
  have dimmul := finrank_mul_finrank F E L; rw [dim] at dimmul
  have e1 : finrank F E=p := by
    by_contra! h; nlinarith [Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_ne d1 h) d2 hp.out.pos]
  have e2 : finrank E L=p := by rw [e1] at dimmul; nlinarith [hp.out.pos]
  refine ⟨tr,law,dim,e1,e2,?_,?_,?_⟩
  · apply Polynomial.Separable.of_dvd _ (minpoly.dvd _ _ btm)
    change IsCoprime _ _
    have ne : A ≠ 0 := (_root_.map_ne_zero (algebraMap K F)).mpr RatFunc.X_ne_zero
    simp only [derivative_add,derivative_pow,derivative_C,derivative_mul,derivative_X,
      CharP.cast_eq_zero,zero_mul,zero_add,add_zero,mul_one]
    exact ⟨0,C A⁻¹,by simp [← C_mul,ne]⟩
  · intro z; have hz : z∈F⟮t⟯ := generates ▸ trivial
    induction hz using adjoin_induction with
    | mem x hx => simpa using (Set.mem_singleton_iff.mp hx ▸ wt)
    | algebraMap x => exact E.pow_mem (E.algebraMap_mem x) p
    | add x y _ _ hx hy => simpa only [add_pow_char] using E.add_mem hx hy
    | inv x _ hx => simpa using E.inv_mem hx
    | mul x y _ _ hx hy => simpa only [mul_pow] using E.mul_mem hx hy
  · intro J bot top
    have d := finrank_mul_finrank F J L; rw [dim] at d
    have u := finrank_pos (R := F) (M := J); have v := finrank_pos (R := J) (M := L)
    have hdiv : finrank J L ∣ p^2 := ⟨_,by rw [sq,← d,mul_comm]⟩
    obtain ⟨k,hk,ek⟩ := (Nat.dvd_prime_pow hp.out).mp hdiv
    have degJ : finrank J L=p := by
      interval_cases k
      · exact (top (IntermediateField.finrank_eq_one_iff_eq_top.mp (by simpa using ek))).elim
      · simpa using ek
      · have he : finrank J L=p*p := by simpa [sq] using ek
        rw [← he,← one_mul (finrank J L)] at d
        have one : finrank F J=1 := by nlinarith [v]
        exact (bot (IntermediateField.finrank_eq_one_iff.mp one)).elim
    have HJ : t^(p*p)+algebraMap J L (algebraMap F J A)*t^p+algebraMap J L (algebraMap F J B)=0 := H
    obtain ⟨c,hc⟩ := forced p t _ _ ((degmin J).trans degJ) (.of_finite J t) HJ
      (fun w h ↦ parameter_not_power p (w:L) (by exact congrArg Subtype.val h))
    apply Eq.symm
    apply IntermediateField.eq_of_le_of_finrank_le (adjoin_simple_le_iff.mpr (hc ▸ c.prop))
    rw [e1]; rw [degJ] at d; nlinarith [hp.out.pos]

end MathlibExt.NumberTheory
