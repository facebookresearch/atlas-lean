/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-! # The normalized Gaussian places at three plus i and its conjugate quotient -/

namespace MetaMathlibExt
open Ideal IsDedekindDomain
private abbrev R := GaussianInt
private abbrev S := HeightOneSpectrum R
private abbrev K := FractionRing R
private abbrev u (c : ℤ) : R := ⟨1,c⟩
private def eval (p : ℕ) (c : ℤ) (h : (c : ZMod p) * c = -1) : R →+* ZMod p :=
  Zsqrtd.lift ⟨c,by simpa using h⟩

private lemma data (c : ℤ) (p : ℕ) (hp : p.Prime) (n : (p : ℤ) = 1 + c * c)
    (h : (c : ZMod p) * c = -1) : (span {u c}).IsPrime ∧ Nat.card (R ⧸ span {u c})=p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let e := eval p c h
  have sur : Function.Surjective e := by
    intro z; obtain ⟨b,B⟩ := ZMod.intCast_surjective z; exact ⟨b,by rw [map_intCast,B]⟩
  have ker : span {u c}=RingHom.ker e := by
    apply le_antisymm
    · apply (span_singleton_le_iff_mem _).mpr
      change ((1:ℤ):ZMod p)+(c:ZMod p)*c=0; norm_num [h]
    · rintro ⟨a,b⟩ H; change (a:ZMod p)+b*c=0 at H
      have V : (((a+b*c:ℤ):ZMod p))=0 := by push_cast; exact H
      obtain ⟨k,E⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp V
      rw [n] at E; apply mem_span_singleton.mpr; refine ⟨⟨k,b-c*k⟩,?_⟩
      apply Zsqrtd.ext
      · change a=1*k+(-1)*c*(b-c*k); linear_combination E
      · change b=1*(b-c*k)+c*k; ring
  rw [ker]; exact ⟨RingHom.ker_isPrime _, (Nat.card_congr
    (RingHom.quotientKerEquivOfSurjective sur).toEquiv).trans (by simp)⟩

open scoped Classical in
private lemma val (w : S) (r : R) (nr : r ≠ 0) (hp : (span {r}).IsPrime) :
    w.intValuation r=if w.asIdeal=span {r} then WithZero.exp (-1:ℤ) else 1 := by
  classical
  split_ifs with H
  · exact w.intValuation_singleton nr H
  · apply w.intValuation_eq_one_iff.mpr; intro m
    have mx := hp.isMaximal (span_singleton_eq_bot.not.mpr nr)
    exact H (mx.eq_of_le w.isPrime.ne_top ((span_singleton_le_iff_mem _).mpr m)).symm

open scoped Classical in
/-- **Normalized place factors of the Gaussian integer three plus i.**
For a height-one prime $w$ of $\mathbb Z[i]$ and $x$ in the fraction field, let $|x|_w$ be the
cardinality of $\mathbb Z[i]/w$ raised to the logarithm of the multiplicative $w$-adic valuation
of $x$. Let $z = 3+i$, $\bar z = 3-i$, $D = (1+i)$, $P = (1+2i)$ and $Q = (1-2i)$. Then $D$, $P$
and $Q$ are prime ideals and $P \ne Q$; for the complex absolute value, $|z|^2 = 10$ and
$|z/\bar z|^2 = 1$; and for every height-one prime $w$, $|z|_w$ is $1/2$ if $w = D$, otherwise
$1/5$ if $w = P$, otherwise $1$, while $|z/\bar z|_w$ is $1/5$ if $w = P$, otherwise $5$ if
$w = Q$, otherwise $1$.

Source: K. Conrad, [*Ostrowski’s theorem for number fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskinumbfield.pdf),
§4, Example 4.2, p. 6. The full quotient-by-conjugate profile is derived here. -/
public theorem gaussian_three_plus_i_normalized_place_profile :
    let z : GaussianInt := ⟨3,1⟩; let b : GaussianInt := ⟨3,-1⟩
    let K := FractionRing GaussianInt; let emb := algebraMap GaussianInt K
    let fac (w : HeightOneSpectrum GaussianInt) (x : K) : ℚ :=
      (Nat.card (GaussianInt ⧸ w.asIdeal):ℚ)^((w.valuation K x).log)
    let D := span {(⟨1,1⟩:GaussianInt)}; let P := span {(⟨1,2⟩:GaussianInt)}
    let Q := span {(⟨1,-2⟩:GaussianInt)}
    D.IsPrime ∧ P.IsPrime ∧ Q.IsPrime ∧ P≠Q ∧ ‖(z:ℂ)‖^2=10 ∧ ‖(z:ℂ)/(b:ℂ)‖^2=1 ∧
    ∀ w : HeightOneSpectrum GaussianInt,
      fac w (emb z)=(if w.asIdeal=D then 1/2 else if w.asIdeal=P then 1/5 else 1) ∧
      fac w (emb z/emb b)=(if w.asIdeal=P then 1/5 else if w.asIdeal=Q then 5 else 1) := by
  classical
  let D := span {u 1}; let P := span {u 2}; let Q := span {u (-2)}
  obtain ⟨dp,dn⟩ := data 1 2 (by decide) (by decide) (by decide)
  obtain ⟨pp,pn⟩ := data 2 5 (by decide) (by decide) (by decide)
  obtain ⟨qp,qn⟩ := data (-2) 5 (by decide) (by decide) (by decide)
  change Nat.card (R ⧸ D)=2 at dn; change Nat.card (R ⧸ P)=5 at pn; change Nat.card (R ⧸ Q)=5 at qn
  have neq : P≠Q := by
    let e := eval 5 2 (by decide)
    have le : P≤RingHom.ker e := (span_singleton_le_iff_mem _).mpr (by
      change e (u 2)=0; decide +kernel)
    intro H; have V : u (-2)∈P := H ▸ subset_span (by simp)
    exact (by decide +kernel : e (u (-2))≠0) (le V)
  have nd : D≠P := by intro E; rw [E] at dn; omega
  have nq : D≠Q := by intro E; rw [E] at dn; omega
  let z : R := ⟨3,1⟩; let b : R := ⟨3,-1⟩
  have arch (x : R) : ‖(x:ℂ)‖^2=(x.re:ℝ)^2+(x.im:ℝ)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,GaussianInt.toComplex_def₂]; simp [pow_two]
  have Z : ‖(z:ℂ)‖^2=10 := by rw [arch]; norm_num [z]
  have B : ‖(b:ℂ)‖^2=10 := by rw [arch]; norm_num [b]
  refine ⟨dp,pp,qp,neq,Z,by rw [norm_div,div_pow]; exact Z ▸ B ▸ (by norm_num : (10:ℝ)/10=1),?_⟩
  intro w; let v := w.intValuation
  have d : v (u 1)=if w.asIdeal=D then WithZero.exp (-1:ℤ) else 1 := val w _ (by decide) dp
  have p : v (u 2)=if w.asIdeal=P then WithZero.exp (-1:ℤ) else 1 := val w _ (by decide) pp
  have q : v (u (-2))=if w.asIdeal=Q then WithZero.exp (-1:ℤ) else 1 := val w _ (by decide) qp
  have zz : z=(⟨0,-1⟩:R)*(u 1)*(u 2) := by decide
  have bb : b=u 1*u (-2) := by decide
  have unit : v (⟨0,-1⟩:R)=1 := by
    have h : (⟨0,-1⟩:R)^4=1 := by decide
    have m := congrArg v h; rw [map_pow,map_one] at m
    exact (pow_left_inj₀ zero_le zero_le (by decide : 4≠0)).mp (m.trans (one_pow 4).symm)
  change _ ^ ((w.valuation K (algebraMap R K z)).log) = _ ∧
    _ ^ ((w.valuation K ((algebraMap R K z)/(algebraMap R K b))).log) = _
  simp only [map_div₀,HeightOneSpectrum.valuation_of_algebraMap]
  change _ ^ ((v z).log)=(if w.asIdeal=D then _ else if w.asIdeal=P then _ else _) ∧
    _ ^ ((v z/v b).log)=(if w.asIdeal=P then _ else if w.asIdeal=Q then _ else _)
  rw [zz,bb]; simp only [map_mul,unit,d,p,q,one_mul]
  by_cases hd : w.asIdeal=D <;> by_cases hp : w.asIdeal=P <;> by_cases hq : w.asIdeal=Q <;>
    simp_all only [ite_true,ite_false,mul_one,one_mul,
      div_self (WithZero.exp_ne_zero : WithZero.exp (-1:ℤ)≠0),
      WithZero.log_exp,WithZero.log_one,one_div,div_one,WithZero.inv_exp,neg_neg,
      Nat.cast_ofNat,zpow_neg_one,zpow_one,zpow_zero] <;> norm_num at *

end MetaMathlibExt
