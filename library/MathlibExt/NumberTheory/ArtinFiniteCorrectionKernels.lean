/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ArtinSign
open Finset
/-- A choice of unit slope and of translation, restricted to translation zero if q divides h.
For prime q a unit slope is precisely a nonzero slope. -/
public abbrev Local (q h : ℕ) := (ZMod q)ˣ × Fin (if q∣h then 1 else q)
private def off (q h : ℕ) (x : Local q h) : ZMod q := x.2.val
/-- The affine map represented by a local choice. -/
public def affine {q h : ℕ} (x : Local q h) (t : ZMod q) := (x.1:ZMod q)*t+off q h x
private def identity (q h : ℕ) [NeZero q] : Local q h := (1,⟨0,by split <;> first | decide |
    exact NeZero.pos _⟩)
/-- For prime q, the number of affine choices at q. In general `Local` uses units, so for example
q=4, h=1 gives 8 choices rather than n=12. -/
public def n (q h : ℕ) := if q∣h then q-1 else q*(q-1)
private lemma cardL (q h : ℕ) [hp : Fact q.Prime] : Fintype.card (Local q h)=n q h := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_units,ZMod.card]; unfold n
  split <;> simp [Nat.mul_comm]
private lemma nontriv (q h : ℕ) (hp : q.Prime) (odd : Odd h) : 1<n q h := by
  unfold n; have hh := hp.one_lt; split_ifs with dv
  · have ne : q≠2 := by rintro rfl; obtain ⟨k,e⟩ := odd; omega
    omega
  · exact lt_of_lt_of_le hh (Nat.le_mul_of_pos_right _ (by omega))
private def slopeSign {q : ℕ} [Fact q.Prime] (a : (ZMod q)ˣ) : ℚ := (quadraticChar (ZMod q)
    (a:ZMod q):ℤ)
private def sgn (q h d : ℕ) [Fact q.Prime] (x : Local q h) : ℚ :=
  if q=2 then (if x.2.val=0 then 1 else -1) else if q∣d then slopeSign x.1 else 1
private lemma slopePM {q : ℕ} [Fact q.Prime] (a : (ZMod q)ˣ) : slopeSign a=1 ∨ slopeSign a= -1 := by
  rcases quadraticChar_dichotomy a.ne_zero with v|v <;> simp [slopeSign,v]
private lemma pm (q h d : ℕ) [Fact q.Prime] (x : Local q h) : sgn q h d x=1 ∨ sgn q h d x= -1 := by
  unfold sgn; by_cases two : q=2
  · rw [ite_eq_left two]; split <;> simp
  · rw [ite_eq_right two]; split
    · exact slopePM (q:=q) x.1
    · exact Or.inl rfl
private lemma slopeZero (q : ℕ) [Fact q.Prime] (ne : q ≠ 2) : ∑ a : (ZMod q)ˣ, slopeSign a = 0 := by
  have n := quadraticChar_exists_neg_one' (F:=ZMod q) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨u,hc⟩ := n
  have eq := Equiv.sum_comp (Equiv.mulLeft u) slopeSign
  change ∑ a : (ZMod q)ˣ,slopeSign (u*a)=_ at eq
  have v (a : (ZMod q)ˣ) : slopeSign (u*a)= -slopeSign a := by simp [slopeSign,map_mul,hc]
  simp only [v,sum_neg_distrib] at eq; linarith
private lemma total (q h d : ℕ) [hp : Fact q.Prime] (odd : Odd h) :
    ∑ x : Local q h,sgn q h d x=if q=2 ∨ q∣d then (0:ℚ) else (n q h:ℚ) := by
  by_cases two : q=2
  · subst q; have nh : ¬2∣h := by obtain ⟨k,e⟩ := odd; omega
    have tr : (if 2∣h then 1 else 2)=2 := ite_eq_right nh
    change (∑ x : (ZMod 2)ˣ × Fin (if 2∣h then 1 else 2),if x.2.val=0 then (1:ℚ) else -1)=_
    rw [tr]; norm_num [Fintype.sum_prod_type,Fin.sum_univ_two]
  · by_cases active : q∣d
    · simp only [sgn,ite_eq_right two,ite_eq_left active,ite_eq_left (Or.inr active),
        Fintype.sum_prod_type,sum_const,nsmul_eq_mul,card_univ,←mul_sum,slopeZero q two,mul_zero]
    · simp only [sgn,ite_eq_right two,ite_eq_right active,not_or.mpr ⟨two,active⟩,
        ite_false,sum_const,card_univ,nsmul_eq_mul,mul_one,cardL]
private lemma atId (q h d : ℕ) [Fact q.Prime] : sgn q h d (identity q h)=1 := by
  unfold sgn identity; split_ifs <;> simp [slopeSign]
private def weight (q h : ℕ) [NeZero q] (x : Local q h) : ℚ := if x=identity q h then 0 else 1
private lemma weightSum (q h : ℕ) [Fact q.Prime] : ∑ x : Local q h,weight q h x=(n q h:ℚ)-1 := by
  have e (x : Local q h) : weight q h x=1-(if x=identity q h then 1 else 0) := by
    unfold weight; split_ifs <;> norm_num
  simp_rw [e]; rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,cardL]; simp
private lemma weightedSign (q h d : ℕ) [Fact q.Prime] (odd : Odd h) :
    ∑ x : Local q h,weight q h x*sgn q h d x=(if q=2 ∨ q∣d then -1 else (n q h:ℚ)-1) := by
  have e (x : Local q h) : weight q h x*sgn q h d x=sgn q h d x-(if x=identity q h then 1
    else 0) := by
    by_cases v : x=identity q h <;> simp [weight,v,atId]
  simp_rw [e]; rw [sum_sub_distrib,total _ _ _ odd]; simp; split_ifs <;> ring
private lemma countSigns {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι
    → Type*} [∀ i, Fintype (X i)]
    (f g : (i : ι) → X i → ℚ) (wf : ∀ i x, f i x = 0 ∨ f i x = 1)
      (sg : ∀ i x, g i x = 1 ∨ g i x = -1) :
    2*((univ.filter (fun x : ∀ i,X i => (∀ i,f i (x i)=1) ∧ (∏ i,g i (x i))=1)).card:ℚ)=
      (∏ i,∑ x,f i x)+(∏ i,∑ x,f i x*g i x) := by
  have signs (x : ∀ i,X i) : ∀ s : Finset ι,(∏ i∈s,g i (x i))=1 ∨ (∏ i∈s,g i (x i))= -1 := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [prod_insert hi]
      rcases sg i (x i) with a|a <;> rcases ih with b|b <;> simp [a,b]
  have e (x : ∀ i,X i) : (if (∀ i,f i (x i)=1) ∧ (∏ i,g i (x i))=1 then (2:ℚ) else 0)=
      (∏ i,f i (x i))+(∏ i,f i (x i)*g i (x i)) := by
    rw [prod_mul_distrib]; by_cases a : ∀ i,f i (x i)=1
    · rcases signs x univ with b|b <;> norm_num [a,b]
    · obtain ⟨i,v⟩ := not_forall.mp a; have w := (wf i (x i)).resolve_right v
      rw [show (∏ j,f j (x j))=0 from prod_eq_zero (mem_univ i) w]; simp [a]
  have z := sum_congr (s₁:=univ) rfl (fun x _ => e x)
  rw [sum_add_distrib,←Fintype.prod_sum f,←Fintype.prod_sum (fun i j => f i j*g i j)] at z
  simpa only [←sum_filter,sum_const,nsmul_eq_mul,card_univ,mul_comm _ (2:ℚ)] using z

/-- The finite sign-kernel experiment for a prime set S, power exponent h and |d|=D. -/
public noncomputable def fraction (S : Finset ℕ) (pr : ∀ q ∈ S, q.Prime) (h D : ℕ) : ℚ := by
  classical
  let localPrime (i : S) : Fact i.val.Prime := ⟨pr _ i.prop⟩
  let X := (i : S) → Local i.val h
  let sign (x : X) := ∏ i : S,sgn i.val h D (x i)
  exact (Nat.card {x : X // (∀ i,x i≠identity i.val h) ∧ sign x=1}:ℚ) /
    (Nat.card {x : X // sign x=1}:ℚ)
private def localRatio (q h : ℕ) : ℚ :=
  (1-1/(n q h:ℚ))/(1-1/((q:ℚ)*(q-1)))
/-- The correction multiplier. For positive h and a squarefree absolute discriminant D it depends
only on the prime divisors of h and of D. -/
public noncomputable def correction (D h : ℕ) : ℚ :=
  (∏ q ∈ h.primeFactors, localRatio q h) *
  (1 - (ArithmeticFunction.moebius D:ℚ) * ∏ q ∈ D.primeFactors, 1/((n q h:ℚ)-1))
private lemma model (S : Finset ℕ) (pr : ∀ q ∈ S, q.Prime) (h D : ℕ) (odd : Odd h)
    (hs : 2 ∈ S) (do' : Odd D) (sf : Squarefree D) (inc : D.primeFactors ⊆ S) :
    fraction S pr h D = (∏ q∈S,(1-1/(n q h:ℚ))) *
    (1-(ArithmeticFunction.moebius D:ℚ)*∏ q∈D.primeFactors,1/((n q h:ℚ)-1)) := by
  classical
  let localPrime (i : S) : Fact i.val.Prime := ⟨pr _ i.prop⟩
  let X := (i : S) → Local i.val h
  let g (i : S) := sgn i.val h D
  let w (i : S) := weight i.val h
  let k := (univ.filter (fun x : X => (∏ i,g i (x i))=1)).card
  let a := (univ.filter (fun x : X => (∀ i,w i (x i)=1) ∧ (∏ i,g i (x i))=1)).card
  have val : fraction S pr h D=(a:ℚ)/k := by
    unfold fraction; simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
    dsimp only [a,k,w,g,X]; simp only [weight,ite_eq_right_iff,zero_ne_one,imp_false]
  have den := countSigns (fun (i : S) (_ : Local i.val h) => (1:ℚ)) g (fun _ _ => Or.inr rfl)
    (fun i => pm _ _ _)
  have z : (∏ i : S, ∑ x : Local i.val h,g i x)=0 := prod_eq_zero (mem_univ (⟨2,hs⟩ : S))
    (by simp [g,total _ _ _ odd])
  simp only [one_mul,z,add_zero,sum_const,card_univ,nsmul_eq_mul,mul_one,cardL] at den
  have ee : (univ.filter (fun x : X => (∀ _ : S, True) ∧ (∏ i,g i (x i))=1)) = univ.filter
    (fun x : X => (∏ i,g i (x i))=1) := by
    apply Finset.filter_congr; intro x _; exact and_iff_right (fun _ => trivial)
  rw [ee] at den
  change 2*(k:ℚ)=_ at den
  have num := countSigns w g (fun i x => by unfold w weight; split <;> simp) (fun i => pm _ _ _)
  change 2*(a:ℚ)=_ at num; simp only [w,g,weightSum,weightedSign _ _ _ odd] at num
  have attach (f : ℕ → ℚ) : (∏ i : S,f i.val)=∏ q∈S,f q := Finset.prod_attach S f
  rw [attach (fun q => (n q h:ℚ))] at den
  rw [attach (fun q => (n q h:ℚ)-1),attach (fun q => if q=2 ∨ q∣D then (-1:ℚ) else
    (n q h:ℚ)-1)] at num
  have pos (q : ℕ) (hq : q∈S) : (1:ℚ)<n q h := by exact_mod_cast nontriv q h (pr q hq) odd
  let N := ∏ q∈S,(n q h:ℚ); let B := ∏ q∈S,((n q h:ℚ)-1)
  have nN : N≠0 := prod_ne_zero_iff.mpr fun q hq => (lt_trans (by norm_num) (pos q hq)).ne'
  have nB : B≠0 := prod_ne_zero_iff.mpr fun q hq => sub_ne_zero.mpr (pos q hq).ne'
  let T := insert 2 D.primeFactors
  have twoND : ¬2∣D := by obtain ⟨r,e⟩ := do'; omega
  have fresh : 2∉D.primeFactors := by simp [Nat.mem_primeFactors,twoND]
  have Tsub : T ⊆ S := insert_subset hs inc
  have Teq : S.filter (fun q => q=2 ∨ q∣D)=T := by
    ext q; simp only [mem_filter,mem_insert,Nat.mem_primeFactors,T]; constructor
    · rintro ⟨hq,hq'|dv⟩
      · exact Or.inl hq'
      · exact Or.inr ⟨pr q hq,dv,sf.ne_zero⟩
    · rintro (rfl|⟨pp,dv,nz⟩)
      · exact ⟨hs,Or.inl rfl⟩
      · exact ⟨inc (Nat.mem_primeFactors.mpr ⟨pp,dv,nz⟩),Or.inr dv⟩
  have splitQ (q : ℕ) (hq : q∈S) : (if q=2 ∨ q∣D then (-1:ℚ) else (n q h:ℚ)-1)=
      ((n q h:ℚ)-1)*(if q=2 ∨ q∣D then -1/((n q h:ℚ)-1) else 1) := by
    split_ifs <;> field_simp [(sub_ne_zero.mpr (pos q hq).ne')]
  have z2 : n 2 h=2 := by
    have nh : ¬2∣h := by obtain ⟨r,e⟩ := odd; omega
    simp [n,nh]
  have es : (∏ q∈S,(if q=2 ∨ q∣D then (-1:ℚ) else (n q h:ℚ)-1))=
      -B*((ArithmeticFunction.moebius D:ℚ)*∏ q∈D.primeFactors,1/((n q h:ℚ)-1)) := by
    rw [prod_congr rfl splitQ,prod_mul_distrib,←prod_filter,Teq,prod_insert fresh,z2]
    rw [ArithmeticFunction.moebius_apply_of_squarefree sf,ArithmeticFunction.cardFactors_apply]
    simp only [Int.cast_pow,Int.cast_neg,Int.cast_one]
    have e : (∏ q∈D.primeFactors,-1/((n q h:ℚ)-1))=
        (-1:ℚ)^D.primeFactors.card*(∏ q∈D.primeFactors,1/((n q h:ℚ)-1)) := by
      simp only [neg_div,←neg_one_mul (1/(_-1):ℚ),prod_mul_distrib,prod_const]
    have card : D.primeFactors.card=D.primeFactorsList.length := List.toFinset_card_of_nodup
      sf.nodup_primeFactorsList
    rw [e,card]; push_cast; ring
  have scaled : (∏ q∈S,(1-1/(n q h:ℚ)))=B/N := by
    dsimp only [B,N]; rw [←Finset.prod_div_distrib]; apply prod_congr rfl
    intro q hq; have nz : (n q h:ℚ)≠0 := (lt_trans (by norm_num : (0:ℚ)<1) (pos q hq)).ne'
    field_simp [nz]
  rw [es] at num; rw [val,scaled]; change 2*(k:ℚ)=N at den
  have nk : (k:ℚ)≠0 := by intro e; rw [e,mul_zero] at den; exact nN den.symm
  let C := (ArithmeticFunction.moebius D:ℚ)*∏ q∈D.primeFactors,1/((n q h:ℚ)-1)
  change 2*(a:ℚ)=B + -B*C at num
  change (a:ℚ)/k=B/N*(1-C)
  rw [←den]; field_simp [nk]; linear_combination (norm:=ring) num

/-- The unmodified local product at the finite prime set S. -/
public def baseline (S : Finset ℕ) : ℚ := ∏ q∈S,(1-1/((q:ℚ)*(q-1)))
private lemma relativeProduct (S : Finset ℕ) (pr : ∀ q ∈ S, q.Prime) (h D : ℕ) (odd : Odd h)
    (hs : 2 ∈ S) (od : Odd D) (sf : Squarefree D) (inc : D.primeFactors ⊆ S)
      (ih : h.primeFactors ⊆ S) :
    fraction S pr h D=baseline S*correction D h := by
  let b (q : ℕ) : ℚ := 1-1/((q:ℚ)*(q-1))
  have nz (q : ℕ) (hq : q∈S) : b q≠0 := by
    have k : (2:ℚ)≤q := by exact_mod_cast (pr q hq).two_le
    have gt : 1<(q:ℚ)*(q-1) := by nlinarith [sq_nonneg ((q:ℚ)-2)]
    unfold b; exact sub_ne_zero.mpr (ne_of_gt ((div_lt_one (by linarith : 0<(q:ℚ)*(q-1))).mpr gt))
  have factor (q : ℕ) (hq : q∈S) : 1-1/(n q h:ℚ)=b q*(if q∣h then localRatio q h else 1) := by
    by_cases a : q∣h
    · rw [ite_eq_left a]; unfold localRatio; change _=b q*(_/b q); field_simp [nz q hq]
    · rw [ite_eq_right a,mul_one,n,ite_eq_right a,Nat.cast_mul,Nat.cast_sub (pr q hq).one_le,
      Nat.cast_one]
  have ex : S.filter (·∣h)=h.primeFactors := by
    ext q; simp only [mem_filter,Nat.mem_primeFactors]; constructor
    · rintro ⟨m,d⟩; exact ⟨pr q m,d,by obtain ⟨k,e⟩ := odd; omega⟩
    · rintro ⟨p,d,nn⟩; exact ⟨ih (Nat.mem_primeFactors.mpr ⟨p,d,nn⟩),d⟩
  rw [model S pr h D odd hs od sf inc,prod_congr rfl factor,prod_mul_distrib,←prod_filter,ex]
  unfold baseline correction b; ring
private lemma values : correction 5 1=20/19 ∧ correction 15 1=94/95 ∧
    correction 65 1=2944/2945 ∧ correction 65 5=464/589 := by
  have f1 : (1:ℕ).primeFactors=∅ := by decide +kernel
  have f5 : (5:ℕ).primeFactors={5} := by decide +kernel
  have f15 : (15:ℕ).primeFactors={3,5} := by decide +kernel
  have f65 : (65:ℕ).primeFactors={5,13} := by decide +kernel
  have m5 : ArithmeticFunction.moebius 5= -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have m15 : ArithmeticFunction.moebius 15=1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree (by decide +kernel),
      ArithmeticFunction.cardFactors_apply]; decide +kernel
  have m65 : ArithmeticFunction.moebius 65=1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree (by decide +kernel),
      ArithmeticFunction.cardFactors_apply]; decide +kernel
  norm_num [correction,localRatio,n,f1,f5,f15,f65,m5,m15,m65]
end ArtinSign
open ArtinSign

/-- **Quadratic sign constraints in finite Artin products.**
Let h be positive and odd and let D be the absolute value of an odd squarefree
discriminant. Let S be any finite set of primes containing 2 and all prime divisors of
Dh. At q∈S choose x↦ax+b on 𝔽q, with a≠0, and require b=0 if q divides h. Thus
n(q)=q(q−1) when q∤h and n(q)=q−1 otherwise. At 2 take the sign (−1)ᵇ; at odd q|D take
the quadratic sign of a; all other signs are +1. Among choices for which the product of
signs is +1, the fraction with no identity coordinate is exactly
(∏_{q∈S}(1−1/n(q)))·(1−μ(D)∏_{q|D}1/(n(q)−1)), where the divisors in the product are
prime. Relative to B(S)=∏_{q∈S}(1−1/(q(q−1))), the multiplier is
(∏_{q|h} (1−1/n(q))/(1−1/(q(q−1))))·(1−μ(D)∏_{q|D}1/(n(q)−1)).
For the bases 5, −15, 65 and 65⁵, the respective pairs (D,h) are (5,1), (15,1),
(65,1), (65,5). Their multipliers are 1+1/19=20/19, 1−1/(5·19)=94/95,
1−1/(19·155)=2944/2945 and (15/19)(1−1/(3·155))=464/589.
These are identities of finite counts for every such S, not densities of primes.

Source: Pieter Moree, *Artin’s primitive root conjecture — a survey*,
[§§4–5, equation (10)](https://arxiv.org/pdf/math/0412262#page=10) and
[§7, character averages](https://arxiv.org/pdf/math/0412262#page=16). The finite
sign-kernel model and the four rational evaluations are proved here. -/
public theorem quadratic_sign_constraints_in_finite_artin_products :
    (∀ (S : Finset ℕ) (pr : ∀ q∈S,q.Prime) (h D : ℕ),Odd h → 2∈S → Odd D → Squarefree D →
      D.primeFactors⊆S → h.primeFactors⊆S →
      fraction S pr h D=(∏ q∈S,(1-1/(n q h:ℚ)))*(1-(ArithmeticFunction.moebius D:ℚ)*
        ∏ q∈D.primeFactors,1/((n q h:ℚ)-1)) ∧ fraction S pr h D=baseline S*correction D h) ∧
    correction 5 1=20/19 ∧ correction 15 1=94/95 ∧ correction 65 1=2944/2945 ∧
    correction 65 5=464/589 := ⟨fun S pr h d o t od sf di hi =>
      ⟨model S pr h d o t od sf di,relativeProduct S pr h d o t od sf di hi⟩,values⟩
end MetaMathlibExt
