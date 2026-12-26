/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.NumberTheory.Divisors
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ZagierBrackets
open PowerSeries Finset
/-- **Integer power series.** Formal power series in one variable $q$ with integer
coefficients. -/
public abbrev S := PowerSeries ℤ
/-- **Eisenstein-type $q$-expansion.** `E k c` is the formal power series
$1+c\sum_{n\ge1}\sigma_{k-1}(n)q^n$, where $\sigma_{k-1}(n)$ is the sum of the $(k-1)$-st
powers of the divisors of $n$. -/
public noncomputable def E (k : ℕ) (scale : ℤ) : S := PowerSeries.mk (fun n => if n=0 then 1
    else scale*∑ d∈n.divisors,(d:ℤ)^(k-1))
/-- **Monomial in $E_4$ and $E_6$.** `form a b` is $E_4^aE_6^b$, with $E_4$ = `E 4 240` and
$E_6$ = `E 6 (-504)`. -/
public noncomputable def form (a b : ℕ) := (E 4 240)^a*(E 6 (-504))^b
/-- **Weight of a monomial.** `wt a b` is $4a+6b$, the weight of $E_4^aE_6^b$. -/
@[expose] public def wt (a b : ℕ) := 4*a+6*b
/-- **Bracket data.** A quintuple $(a,b,c,d,r)$ standing for the order-$r$ bracket of
$E_4^aE_6^b$ with $E_4^cE_6^d$. -/
public abbrev P := ℕ×ℕ×ℕ×ℕ×ℕ
/-- **Admissible quintuples.** $(a,b,c,d,r)$ is admissible when both weights
$k=4a+6b$ and $l=4c+6d$ and the order $r$ are positive, $k+l+2r=24$, and
$(k,a,b)\le(l,c,d)$ lexicographically. -/
@[expose] public def allowed (t : P) : Prop := let (a,b,c,d,r):=t;let k:=wt a b;let l:=wt c d
  0<k ∧ 0<l ∧ 0<r ∧ k+l+2*r=24 ∧ (k<l ∨ (k=l ∧ (a<c ∨ a=c ∧ b≤d)))
/-- **Admissibility is decidable.** -/
public instance allowDec (t : P) : Decidable (allowed t) := by
  unfold allowed; infer_instance
/-- **Index set of the admissible quintuples.** -/
public abbrev I := Fin 27
/-- **The admissible quintuples, listed.** An explicit list of 27 quintuples. -/
public def inputs : I → P := ![(0,1,0,1,6),(0,1,0,2,3),(0,1,1,1,4),(0,1,1,2,1),(0,1,2,0,5),(0,
    1,2,1,2),(0,1,3,0,3),(0,1,4,0,1),(1,0,0,1,7),(1,0,0,2,4),(1,0,0,3,1),(1,0,1,0,8),(1,0,1,1,
      5),(1,0,1,2,2),(1,0,2,0,6),(1,0,2,1,3),(1,0,3,0,4),(1,0,3,1,1),(1,0,4,0,2),(1,1,0,2,1),
      (1,1,1,1,2),(1,1,3,0,1),(2,0,0,2,2),(2,0,1,1,3),(2,0,2,0,4),(2,0,2,1,1),(2,0,3,0,2)]
private lemma cover (a b c d r : ℕ) (ok : allowed (a, b, c, d, r)) : ∃ i,inputs i=(a,b,c,d,r) := by
  have h:=ok; unfold allowed wt at h; dsimp only at h
  have e : (24-wt a b-wt c d)/2=r := by unfold wt; omega
  have v := (by decide +kernel : ∀ (a b c d:Fin 6),let r:=(24-wt a.val b.val-wt c.val d.val)/2
    allowed (a.val,b.val,c.val,d.val,r) → ∃ i,inputs i=(a.val,b.val,c.val,d.val,r))
    ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ (by simpa only [e] using ok)
  simpa only [e] using v
private noncomputable def D (f : S) := X*PowerSeries.derivative f
private lemma derivC (f : S) (n r : ℕ) : coeff n (D^[r] f)=(n:ℤ)^r*coeff n f := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply']; cases n with
                 | zero => simp [D]
                 | succ n => rw [D,coeff_succ_X_mul,coeff_derivative,ih,pow_succ]; push_cast; ring
/-- **Rankin–Cohen bracket.** For $(a,b,c,d,r)$ with $k=4a+6b$ and $l=4c+6d$, the series
$\sum_{j=0}^{r}(-1)^j\binom{k+r-1}{r-j}\binom{l+r-1}{j}D^jF\,D^{r-j}G$, where
$F=E_4^aE_6^b$, $G=E_4^cE_6^d$ and $D=q\,d/dq$. This is Zagier's formula (59). -/
public noncomputable def bracket (t : P) : S := let (a,b,c,d,r):=t
  ∑ j∈range (r+1),PowerSeries.C ((-1:ℤ)^j*(wt a b+r-1).choose (r-j)*(wt c d+r-1).choose j)*
    (D^[j] (form a b)*D^[r-j] (form c d))
/-- **Cusp-basis coordinates of a bracket.** If the bracket has coefficients $u$ of $q$ and $v$
of $q^2$, then `coords` is $(u,v-696u)$, its coordinates in the basis $\Delta E_4^3,\Delta^2$
when the bracket is a cusp form of weight 24. -/
public noncomputable def coords (t : P) : ℤ×ℤ :=
  let f:=bracket t; (coeff 1 f,coeff 2 f-696*coeff 1 f)
private abbrev J := Fin 3
private abbrev T := J → ℤ
private noncomputable def trunc3 (f : S) : T := fun j => coeff j.val f
private def prod3 (v w : T) : T := fun i => ∑ j∈range (i.val+1),v (Fin.ofNat 3 j)*w
    (Fin.ofNat 3 (i.val-j))
private lemma mult3 (f g : S) : trunc3 (f*g)=prod3 (trunc3 f) (trunc3 g) := by
  funext i; rw [trunc3,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl; intro j hj; have := mem_range.mp hj; unfold trunc3
  simp only [Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (show j<3 by omega),Nat.mod_eq_of_lt (show i.val-j<3 by omega)]
private def pow3 (v : T) : ℕ → T
  | 0 => ![1,0,0]
  | n+1 => prod3 (pow3 v n) v
private lemma power3 (f : S) (n : ℕ) : trunc3 (f^n)=pow3 (trunc3 f) n := by
  induction n with
  | zero => funext j; rw [pow_zero,trunc3,coeff_one]; fin_cases j <;> rfl
  | succ n ih => rw [pow_succ,mult3,ih,pow3]
private def little (a b : ℕ) : T := prod3 (pow3 ![1,240,2160] a) (pow3 ![1,-504,-16632] b)
private lemma coeffs (a b : ℕ) : trunc3 (form a b)=little a b := by
  have e4 : trunc3 (E 4 240)= ![1,240,2160] := by
    funext j; fin_cases j <;> simp only [trunc3,E,coeff_mk] <;> decide +kernel
  have e6 : trunc3 (E 6 (-504))= ![1,-504,-16632] := by
    funext j; fin_cases j <;> simp only [trunc3,E,coeff_mk] <;> decide +kernel
  rw [form,mult3,power3,power3,e4,e6]; rfl
private def der3 (r : ℕ) (v : T) : T := fun j => (j.val:ℤ)^r*v j
private def series (t : P) (n : J) := let (a,b,c,d,r):=t
  ∑ j∈range (r+1),(-1:ℤ)^j*(wt a b+r-1).choose (r-j)*(wt c d+r-1).choose j*
    prod3 (der3 j (little a b)) (der3 (r-j) (little c d)) n
private lemma bridge (t : P) (n : J) : coeff n.val (bracket t)=series t n := by
  rcases t with ⟨a,b,c,d,r⟩; unfold bracket series; dsimp only; rw [map_sum]; apply sum_congr rfl
  intro j _; rw [coeff_C_mul]; congr 1
  have h (a b j:ℕ) : trunc3 (D^[j] (form a b))=der3 j (little a b) := by
    funext t; change coeff t.val _=_; rw [derivC]
    exact congrArg ((t.val:ℤ)^j*·) (congrFun (coeffs a b) t)
  exact congrFun ((mult3 _ _).trans (by rw [h,h])) n
/-- **The 27 coordinate vectors.** An explicit list of integer pairs, one for each admissible
quintuple. -/
public def V : I → ℤ×ℤ := ![(-465696,-701338176),(127008,73156608),(-393624,-191600640),(3456,
    -5971968),(520128,580608000),(-53424,13934592),(223776,-37158912),(13824,0),(-250560,
      -329080320),(292320,-7257600),(-10368,17915904),(79200,146361600),(-495264,-35481600),
      (24960,-28200960),(452160,269568000),(-134880,53084160),(352800,-116121600),(-3456,0),
      (42240,0),(-6912,11943936),(-29040,-40144896),(10368,0),(1152,51757056),(-137280,
      -145981440),(316800,446054400),(-6912,0),(63360,0)]
private lemma values (i : I) : coords (inputs i)=V i := by
  have e:= (by decide +kernel : ∀ i:I,(series (inputs i) 1,series (inputs i) 2-696*series
    (inputs i) 1)=V i) i
  have h : coeff 1 (bracket (inputs i))=series (inputs i) 1 := bridge _ (1:J)
  have h2 : coeff 2 (bracket (inputs i))=series (inputs i) 2 := bridge _ (2:J)
  unfold coords; dsimp only; rw [h,h2]; exact e
/-- **Integral span of the coordinate vectors.** `span z` says that $z$ is an integral
combination of the vectors `coords (inputs i)`. -/
public def span (z : ℤ × ℤ) := ∃ c:I → ℤ, z.1 = ∑ i, c i * (coords (inputs i)).1
    ∧ z.2 = ∑ i, c i * (coords
    (inputs i)).2
private def left0 : ℤ := (14781347890246543015837077509083155984*10^45+
  254725754966914264172433408068482453816463808)
private def left1 : ℤ := (619497739607081199086101535248499237992*10^45+
  244532567035223794063413663820260609855209512)
private def left2 : ℤ := (182407675880547178467162586814303683972*10^45+
  45592919629671528807541922563598044518425059)
private def left3 : ℤ := (704276740851533507595222346255029470*10^45+
  89540640197620845363528344658156938752317921)
private def left12 : ℤ := -(102380686270029583892313177243062*10^45+
  868167659783164636387708676657147303015719759)
private def left : I → ℤ := ![left0,left1,left2,left3,0,0,0,-52844264791559189704681205560,0,
    0,0,0,left12,12346472338520,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def right0 : ℤ := -(1197212246945220722157792*10^45+
  10885976533145172949378815862576425687329697)
private def right1 : ℤ := -(50176092621557828409309595*10^45+
  658501871277575575247904947330158821358721427)
private def right2 : ℤ := -(14774072373000821510705607*10^45+
  967218592882987749874669993497374905413563536)
private def right3 : ℤ := -(57042750474906646759481*10^45+
  112113280894939193324650304684993606787479240)
private def right12 : ℤ := (8292302729307551498*10^45+
  688924569454992723083618263287677096787827838)
private def right : I → ℤ := ![right0,right1,right2,right3,0,0,0,4280110410703253,0,0,0,0,
    right12,-1,0,0,0,0,0,0,0,0,0,0,0,0,0]
private lemma spanIff (z : ℤ × ℤ) : span z ↔ 24 ∣ z.1 ∧ 576 ∣ z.2 := by
  have D := (by decide +kernel : ∀ i:I,(24:ℤ)∣(V i).1 ∧ (576:ℤ)∣(V i).2)
  unfold span; simp_rw [values]; constructor
  · rintro ⟨v,a,b⟩; rw [a,b]
    exact ⟨Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (D i).1 _),Finset.dvd_sum
      (fun i _ => dvd_mul_of_dvd_right (D i).2 _)⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩; refine ⟨fun i => a*left i+b*right i,?_,?_⟩
    all_goals simp only [add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
    · rw [show (∑ i,left i*(V i).1)=24 by decide +kernel,show (∑ i,right i*(V i).1)=0
      by decide +kernel,ha]; ring
    · rw [show (∑ i,left i*(V i).2)=0 by decide +kernel,show (∑ i,right i*(V i).2)=576
      by decide +kernel,hb]; ring
end ZagierBrackets
open ZagierBrackets

/-- **The integral Rankin–Cohen coefficient lattice in weight twenty-four.**
For monomials $F=E_4^aE_6^b$, $G=E_4^cE_6^d$ of positive weights $k,l$, take their
Rankin–Cohen brackets of orders $r\ge1$ with $k+l+2r=24$. Keep
$(k,a,b)\le_{\rm lex}(l,c,d)$ to avoid interchanging the inputs. There are 27 choices.
If $u,v$ are the first two nonconstant Fourier coefficients of the bracket, the vectors
$(u,v-696u)$ generate exactly $24\mathbb Z\times576\mathbb Z$, of index 13824. Both
axis generators are integral combinations of brackets. These are coordinates in the
weight-24 cusp basis $\Delta E_4^3,\Delta^2$ recalled by Zagier.

Source: Don Zagier, *Elliptic Modular Forms and Their Applications*, in *The 1-2-3 of Modular
Forms*, Springer (2008), pp. 1–103:
[§5.2, eq. (59) and Proposition 18, pp. 53–54; cusp basis on p. 39](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-74119-0_1/fulltext.pdf#page=53). -/
public theorem the_integral_rankin_cohen_coefficient_lattice_in_weight_twenty_four :
    Function.Injective inputs ∧ (∀ t:P, allowed t ↔ ∃ i,inputs i=t) ∧
    (∀ i:I,coords (inputs i)=V i) ∧ (∀ z:ℤ×ℤ,span z ↔ 24∣z.1 ∧ 576∣z.2) ∧ 24*576=13824 := by
  refine ⟨by decide +kernel,?_,values,spanIff,by decide +kernel⟩
  rintro ⟨a,b,c,d,r⟩; constructor; · exact cover a b c d r
  rintro ⟨i,e⟩; rw [←e]; exact (by decide +kernel : ∀ i:I,allowed (inputs i)) i
end MetaMathlibExt
