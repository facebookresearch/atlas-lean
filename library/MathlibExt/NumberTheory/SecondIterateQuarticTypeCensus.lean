/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace MetaMathlibExt
namespace QuarticCensus
open Finset Polynomial
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
/-- The second iterate of X²+c. -/
public noncomputable def quartic (c : K) : K[X] := (X^2+C c)^2+C c
local notation "χ" => quadraticChar _
private def allowed (c : K) := c≠0 ∧ c≠ -1
private def rootOK (r : K) := r≠0 ∧ r≠1 ∧ r≠ -1
private instance decAllowed (c : K) : Decidable (allowed c) := by unfold allowed; infer_instance
private instance decRoot (r : K) : Decidable (rootOK r) := by unfold rootOK; infer_instance
omit [DecidableEq K] [Fintype K] in
private lemma twoNZ (h : ringChar K ≠ 2) : (2:K) ≠ 0 := by
  intro e; have d : ringChar K∣2 := (CharP.cast_eq_zero_iff K (ringChar K) 2).mp (by simpa using e)
  have ne : ringChar K≠1 := by
    intro z; have g := CharP.cast_eq_zero K (ringChar K)
    rw [z,Nat.cast_one] at g; exact one_ne_zero g
  exact h (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left ne)
private lemma mobius (d : K) (hd : d ≠ 0) (h : ringChar K ≠ 2) :
    ∑ x : K,χ (x*(x+d))= -1 := by
  let e : K ≃ K := { toFun x := 1+d/x,invFun y := d/(y-1),
                        left_inv x := by by_cases z : x=0 <;> simp [z,hd],
                        right_inv y := by by_cases z : y=1 <;> simp [z,hd] }
  have form (x : K) : χ (x*(x+d))=χ (e x)-(if x=0 then 1 else 0) := by
    by_cases z : x=0
    · simp [z,e]
    · have eq : x*(x+d)=x^2*(1+d/x) := by field_simp
      rw [eq,map_mul,quadraticChar_sq_one' z]; simp [e,z]
  simp_rw [form]; rw [sum_sub_distrib,e.sum_comp (quadraticChar K),quadraticChar_sum_zero h]; simp
private lemma shifted (h : ringChar K ≠ 2) : ∑ x : K, χ (x ^ 2 - 1) = -1 := by
  have e : ∀ x : K,χ (x^2-1)=χ ((x-1)*((x-1)+2)) := fun x => congrArg χ (by ring)
  simp_rw [e]
  exact ((Equiv.subRight (1:K)).sum_comp (fun x => χ (x*(x+2)))).trans (mobius 2 (twoNZ h) h)
private lemma rootsFiber (a : K) (h : ringChar K ≠ 2) :
    ((Finset.univ.filter fun r : K => -r^2=a).card:ℤ)=χ (-a)+1 := by
  have e : (Finset.univ.filter fun r : K => -r^2=a)={r : K | r^2= -a}.toFinset := by
    ext; simp [neg_eq_iff_eq_neg]
  rw [e]; exact quadraticChar_card_sqrts h _
omit [DecidableEq K] [Fintype K] in
private lemma rootEqu (r : K) : allowed (-r^2) ↔ rootOK r := by
  simp only [allowed,rootOK,neg_ne_zero,sq_eq_zero_iff,ne_eq,neg_inj,sq_eq_one_iff,not_or]
private def splitType (α β : ℤ) : Fin 5 :=
  if α=1 then (if β=1 then 0 else 1) else if β=1 then 1 else 2
private lemma symmType (a b : ℤ) : splitType a b=splitType b a := by
  unfold splitType; split_ifs <;> rfl
private def A (r : K) := χ (r*(r+1))
private def B (r : K) := χ (r*(r-1))
private lemma signs (r : K) (hr : rootOK r) : (A r=1 ∨ A r= -1) ∧ (B r=1 ∨ B r= -1) := by
  have p : r+1≠0 := by intro z; exact hr.2.2 (eq_neg_of_add_eq_zero_left z)
  exact ⟨quadraticChar_dichotomy (mul_ne_zero hr.1 p),
    quadraticChar_dichotomy (mul_ne_zero hr.1 (sub_ne_zero.mpr hr.2.1))⟩
private lemma AB (r : K) (hr : r ≠ 0) : A r * B r = χ (r ^ 2 - 1) := by
  rw [A,B,←map_mul,show r*(r+1)*(r*(r-1))=r^2*(r^2-1) by ring,map_mul,
    quadraticChar_sq_one' hr,one_mul]
/-- For odd characteristic and c≠0,−1 only, factor degrees (1,1,1,1), (1,1,2), (2,2) with split
or irreducible parent, and (4). -/
public noncomputable def kind (c : K) : Fin 5 :=
  if e : ∃ r : K,r^2= -c then splitType (A e.choose) (B e.choose)
  else if χ (c*(c+1))=1 then 3 else 4
private lemma onRoot (r : K) : kind (-r^2)=splitType (A r) (B r) := by
  have h : ∃ t : K,t^2= -(-r^2) := ⟨r,by simp⟩; rw [kind,dite_eq_left h]
  have e : h.choose^2=r^2 := h.choose_spec.trans (neg_neg _)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with v|v
  · rw [v]
  · rw [v,show A (-r)=B r from congrArg χ (by ring),
    show B (-r)=A r from congrArg χ (by ring),symmType]
private lemma weighted (w : K → ℤ) (h : ringChar K ≠ 2) :
    ∑ r : K,w (-r^2)=∑ c : K,(χ (-c)+1)*w c := by
  have fiber (c : K) : ∑ r : K,(if -r^2=c then w c else 0)=(χ (-c)+1)*w c := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,rootsFiber _ h]
  rw [←sum_congr rfl (fun c _ => fiber c),sum_comm]; congr 1; ext r; simp
private noncomputable def cw (c : K) (j : Fin 5) : ℤ := if allowed c ∧ kind c=j then 1 else 0
/-- Number of admissible parameters of one factorization type in the field. -/
public noncomputable def number (K : Type*) [Field K] [Fintype K] [DecidableEq K] (j : Fin 5) :=
  (Finset.univ.filter fun c : K => c≠0 ∧ c≠ -1 ∧ kind c=j).card
private lemma countW (j : Fin 5) : ∑ c : K,cw c j=(number K j:ℤ) := by
  classical
  simp [number,cw,allowed,and_assoc]
private def rwgt (r : K) (j : Fin 5) : ℤ := if rootOK r ∧ splitType (A r) (B r)=j then 1 else 0
private lemma rootSum (h : ringChar K ≠ 2) (j : Fin 5) (hj : j.val < 3) :
    ∑ r : K,rwgt r j=2*(number K j:ℤ) := by
  have a (r : K) : rwgt r j=cw (-r^2) j := by simp [rwgt,cw,rootEqu,onRoot]
  have b (c : K) : (χ (-c)+1)*cw c j=2*cw c j := by
    by_cases hc : allowed c ∧ kind c=j
    · have z : -c≠0 := neg_ne_zero.mpr hc.1.1
      by_cases s : ∃ r : K,r^2= -c
      · obtain ⟨r,e⟩ := s
        rw [(quadraticChar_one_iff_isSquare z).mpr ⟨r,e.symm.trans (pow_two _)⟩]; ring
      · have e := hc.2; rw [kind,dite_eq_right s] at e; split at e <;> subst j <;> norm_num at hj
    · simp [cw,hc]
  simp_rw [a]; rw [weighted (fun c => cw c j) h]; simp_rw [b]; rw [←mul_sum,countW]
private def validSum (u : K → ℤ) := ∑ r : K, if rootOK r then u r else 0
private lemma removeThree (h : ringChar K ≠ 2) (u : K → ℤ) :
    validSum u=∑ r : K,u r-(u 0+u 1+u (-1)) := by
  have ne : (1:K)≠ -1 := by intro v; exact twoNZ h (by linear_combination v)
  have e (r : K) : (if rootOK r then u r else 0)=
      u r-((if r=0 then u 0 else 0)+(if r=1 then u 1 else 0)+
        (if r= -1 then u (-1) else 0)) := by
    by_cases a : r=0 <;> by_cases b : r=1 <;> by_cases c : r= -1 <;> simp_all [rootOK]
  unfold validSum; simp_rw [e]; simp [sum_sub_distrib,sum_add_distrib]
private lemma moments (h : ringChar K ≠ 2) :
    validSum (fun _ : K => (1:ℤ))=Fintype.card K-3 ∧ validSum (A (K:=K))= -1-χ (2:K) ∧
    validSum (B (K:=K))= -1-χ (2:K) ∧ validSum (fun r : K => χ (r^2-1))= -1-χ (-1:K) := by
  have sa := mobius (1:K) one_ne_zero h; have sb := mobius (-1:K) (neg_ne_zero.mpr one_ne_zero) h
  have e : ∑ r : K,B r= -1 := by simpa [B,sub_eq_add_neg] using sb
  have a : ∑ r : K,A r= -1 := sa
  simp only [removeThree h,a,e,shifted h]; simp [A,B]; ring_nf

private lemma sums (h : ringChar K ≠ 2) :
    let N := fun j : Fin 5 => (number K j:ℤ)
    let q : ℤ := Fintype.card K
    8*N 0=q-6-2*χ (2:K)-χ (-1:K) ∧ 4*N 1=q-2+χ (-1:K) ∧
    8*N 2=q-2+2*χ (2:K)-χ (-1:K) ∧ 4*N 3=q-2+χ (-1:K) ∧ 4*N 4=q-χ (-1:K) := by
  dsimp only; obtain ⟨m0,ma,mb,mc⟩ := moments h
  let W := @rwgt K _ _ _
  have v (r : K) (hr : rootOK r) : (A r=1 ∨ A r= -1) ∧ (B r=1 ∨ B r= -1) := signs r hr
  have all (r : K) : W r 0+W r 1+W r 2=if rootOK r then 1 else 0 := by
    by_cases hr : rootOK r
    · obtain ⟨a|a,b|b⟩ := v r hr <;> simp [W,rwgt,hr,splitType,a,b]
    · simp [W,rwgt,hr]
  have ab (r : K) : W r 0-W r 1+W r 2=if rootOK r then χ (r^2-1) else 0 := by
    by_cases hr : rootOK r
    · rw [ite_eq_left hr,←AB r hr.1]; obtain ⟨a|a,b|b⟩ := v r hr <;> simp [W,rwgt,hr,splitType,a,b]
    · simp [W,rwgt,hr]
  have linear (r : K) : 2*(W r 0-W r 2)=
      (if rootOK r then A r else 0)+(if rootOK r then B r else 0) := by
    by_cases hr : rootOK r
    · obtain ⟨a|a,b|b⟩ := v r hr <;> simp [W,rwgt,hr,splitType,a,b]
    · simp [W,rwgt,hr]
  have sAll := sum_congr (s₁:=(univ : Finset K)) rfl (fun r _ => all r)
  have sAb := sum_congr (s₁:=(univ : Finset K)) rfl (fun r _ => ab r)
  have sLin := sum_congr (s₁:=(univ : Finset K)) rfl (fun r _ => linear r)
  simp only [W,sum_add_distrib,sum_sub_distrib,←mul_sum,
    rootSum h 0 (by decide),rootSum h 1 (by decide),rootSum h 2 (by decide)] at sAll sAb sLin
  have total (c : K) : cw c 0+cw c 1+cw c 2+cw c 3+cw c 4=if allowed c then 1 else 0 := by
    by_cases hc : allowed c
    · generalize z : kind c=k; unfold cw; rw [z]; fin_cases k <;> simp [hc]
    · simp [cw,hc]
  have value (c : K) : cw c 0-cw c 1+cw c 2+cw c 3-cw c 4=χ (c*(c+1)) := by
    by_cases hc : allowed c
    · by_cases e : ∃ r : K,r^2= -c
      · obtain ⟨r,he⟩ := e; have eq : c= -r^2 := by rw [he,neg_neg]
        subst c; have hr := (rootEqu r).mp hc
        rw [show -r^2*(-r^2+1)=r^2*(r^2-1) by ring,map_mul,quadraticChar_sq_one' hr.1,
          one_mul,←AB r hr.1]
        obtain ⟨a|a,b|b⟩ := v r hr <;> simp [cw,hc,onRoot,splitType,a,b]
      · have nz := mul_ne_zero hc.1 (show c+1≠0 from fun e => hc.2 (eq_neg_of_add_eq_zero_left e))
        rcases quadraticChar_dichotomy nz with s|s <;> simp [cw,hc,kind,e,s]
    · unfold allowed at hc; push Not at hc; rcases eq_or_ne c 0 with rfl|n
      · simp [cw,allowed]
      · obtain rfl := hc n; simp [cw,allowed]
  have cntA : ∑ c : K,(if allowed c then (1:ℤ) else 0)=(Fintype.card K:ℤ)-2 := by
    have e (c : K) : (if allowed c then (1:ℤ) else 0)=
        1-(if c=0 then 1 else 0)-(if c= -1 then 1 else 0) := by
      by_cases v : c=0 <;> by_cases w : c= -1 <;> simp_all [allowed]
    simp_rw [e]; simp [sum_sub_distrib]; ring
  have st := sum_congr (s₁:=(univ : Finset K)) rfl (fun c _ => total c)
  have sv := sum_congr (s₁:=(univ : Finset K)) rfl (fun c _ => value c)
  simp only [sum_add_distrib,sum_sub_distrib,countW,cntA,mobius (1:K) one_ne_zero h] at st sv
  change _=validSum (fun _ : K => (1:ℤ)) at sAll
  change _=validSum (fun r : K => χ (r^2-1)) at sAb
  change _=validSum (A (K:=K))+validSum (B (K:=K)) at sLin
  rw [m0] at sAll; rw [mc] at sAb; rw [ma,mb] at sLin
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- A monic irreducible factorization with prescribed degrees, counted with multiplicity. -/
public def Degrees {K : Type*} [Field K] (P : K[X]) (M : Multiset ℕ) :=
  ∃ v : Multiset K[X],v.prod=P ∧ (∀ Q∈v,Q.Monic ∧ Irreducible Q) ∧ v.map natDegree=M
omit [Fintype K] [DecidableEq K] in
private lemma dSingle {p : K[X]} (mon : p.Monic) (h : Irreducible p) : Degrees p {p.natDegree} :=
  ⟨{p},by simp,by simpa using And.intro mon h,by simp⟩
omit [Fintype K] [DecidableEq K] in
private lemma dMul {p q : K[X]} {M N : Multiset ℕ} (a : Degrees p M) (b : Degrees q N) :
    Degrees (p*q) (M+N) := by
  obtain ⟨u,rfl,hu,rfl⟩ := a; obtain ⟨v,rfl,hv,rfl⟩ := b
  exact ⟨u+v,by simp,fun r h => (Multiset.mem_add.mp h).elim (hu r) (hv r),by simp⟩
omit [Fintype K] [DecidableEq K] in
private lemma noRoot {c : K} (ns : ¬IsSquare (-c)) (x : K) : ¬(quartic c).IsRoot x := by
  intro h; apply ns
  exact ⟨x^2+c,by simpa [quartic,IsRoot.def,←pow_two] using
    (eq_neg_of_add_eq_zero_left (show (x^2+c)^2+c=0 by simpa [quartic,IsRoot.def] using h)).symm⟩
omit [Fintype K] [DecidableEq K] in
private lemma qFac (a b : K) (no : ∀ x : K, x^2+a*x+b≠0) : Irreducible (X^2+C a*X+C b) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have deg : (X^2+C a*X+C b).natDegree=2 := by compute_degree!
    rw [deg]; decide
  · intro x; simpa [IsRoot.def] using no x
private lemma rootDegrees (a : K) (nz : a ≠ 0) :
    Degrees (X^2-C a) (if χ a=1 then ({1,1}:Multiset ℕ) else {2}) := by
  by_cases eq : χ a=1
  · obtain ⟨r,hr⟩ := (quadraticChar_one_iff_isSquare nz).mp eq
    have dg (z : K) : Degrees (X-C z) {1} := by
      simpa using dSingle (monic_X_sub_C z) (irreducible_X_sub_C z)
    rw [ite_eq_left eq,show X^2-C a=(X-C r)*(X-C (-r)) by rw [hr,map_mul,map_neg]; ring]
    exact dMul (dg r) (dg (-r))
  · have ns : ¬IsSquare a := fun s => eq ((quadraticChar_one_iff_isSquare nz).mpr s)
    have i := qFac (0:K) (-a) (fun x h => ns ⟨x,by linear_combination -h⟩)
    rw [ite_eq_right eq]; have dg : ((X:K[X])^2-C a).natDegree=2 := by compute_degree!
    simpa only [dg] using dSingle (monic_X_pow_sub_C a (by decide : 2≠0))
      (by simpa [sub_eq_add_neg] using i)
/-- The factor degrees in each of the five cases. -/
public def pattern (i : Fin 5) :=
  (![({1,1,1,1}:Multiset ℕ),{1,1,2},{2,2},{2,2},{4}]:Fin 5 → Multiset ℕ) i
private lemma splitParent (r : K) (hr : rootOK r) :
    Degrees (quartic (-r^2)) (pattern (kind (-r^2))) := by
  let a := r*(r+1); let b := r*(r-1)
  have na : a≠0 := mul_ne_zero hr.1 (fun e => hr.2.2 (eq_neg_of_add_eq_zero_left e))
  have nb : b≠0 := mul_ne_zero hr.1 (sub_ne_zero.mpr hr.2.1)
  have eq : quartic (-r^2)=(X^2-C a)*(X^2-C b) := by simp [quartic,a,b]; ring
  rw [eq,onRoot]; have both := dMul (rootDegrees a na) (rootDegrees b nb)
  change Degrees _ (pattern (splitType (χ a) (χ b)))
  by_cases α : χ a=1 <;> by_cases β : χ b=1 <;>
    simp only [splitType,α,β,ite_true,ite_false] at both ⊢ <;>
    convert both using 1 <;> decide +kernel
omit [Fintype K] [DecidableEq K] in
private lemma quadPoly (p : K[X]) (hm : p.Monic) (hd : p.natDegree = 2) :
    p=X^2+C (p.coeff 1)*X+C (p.coeff 0) := by
  ext n; by_cases hn : n≤2
  · have c2 : p.coeff 2=1 := hd ▸ hm.coeff_natDegree
    interval_cases n <;> simp [coeff_X_pow,c2]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by compute_degree!; omega)]
omit [Fintype K] [DecidableEq K] in
private lemma monQuart (c : K) : (quartic c).Monic ∧ (quartic c).natDegree=4 := by
  unfold quartic; constructor
  · monicity!
  · compute_degree!
omit [Fintype K] [DecidableEq K] in
private lemma quartIrr (c : K) (ns : ¬IsSquare (-c))
    (nd : ¬IsSquare (c*(c+1))) : Irreducible (quartic c) := by
  obtain ⟨mon,deg⟩ := monQuart c
  apply (mon.irreducible_iff_lt_natDegree_lt (fun h => by simp [h] at deg)).mpr
  intro q mq low dv; rw [deg] at low; have d := mem_Ioc.mp low
  rcases (by omega : q.natDegree=1 ∨ q.natDegree=2) with dq|dq
  · have h : q.IsRoot (-(q.coeff 0)) := by rw [mq.eq_X_add_C dq]; simp [IsRoot.def]
    exact noRoot ns _ (h.dvd dv)
  · obtain ⟨t,eq⟩ := dv; have mt : t.Monic := mq.of_mul_monic_left (eq ▸ mon)
    have dt : t.natDegree=2 := by rw [eq,natDegree_mul mq.ne_zero mt.ne_zero,dq] at deg; omega
    let a := q.coeff 1; let b := q.coeff 0; let u := t.coeff 1; let v := t.coeff 0
    rw [quadPoly q mq dq,quadPoly t mt dt] at eq
    change quartic c=(X^2+C a*X+C b)*(X^2+C u*X+C v) at eq
    have e (x : K) := congrArg (eval x) eq
    have cv : c*c+c=b*v := by simpa [quartic,pow_two] using e 0
    have poly : quartic c-(X^2+C a*X+C b)*(X^2+C u*X+C v)=
        C (-(a+u))*X^3+C (2*c-(b+v+a*u))*X^2+C (-(a*v+u*b))*X+C (c*c+c-b*v) := by
      simp [quartic,map_ofNat]; ring
    rw [eq,sub_self] at poly
    have i3 := congrArg (fun z : K[X] => z.coeff 3) poly
    have i2 := congrArg (fun z : K[X] => z.coeff 2) poly
    have i1 := congrArg (fun z : K[X] => z.coeff 1) poly
    simp only [coeff_zero,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at i3 i2 i1
    norm_num at i3 i2 i1
    have uv : u= -a := by linear_combination i3
    have k : a*(v-b)=0 := by rw [uv] at i1; linear_combination i1
    rcases mul_eq_zero.mp k with z|z
    · rw [z,neg_zero] at uv; rw [z,uv] at i2; apply ns; refine ⟨b-c,?_⟩
      linear_combination (norm:=ring) -b*i2-cv
    · apply nd; exact ⟨b,by rw [sub_eq_zero.mp z] at cv; linear_combination cv⟩
omit [Fintype K] [DecidableEq K] in
private lemma doubleParent (finiteK : Finite K) (c : K) (h : ringChar K ≠ 2) (ns : ¬IsSquare (-c))
    (sq : IsSquare (c * (c + 1))) : Degrees (quartic c) {2, 2} := by
  classical
  let ft := Fintype.ofFinite K
  obtain ⟨v,hv⟩ := sq
  have prod : (2*(v-c))*(2*(-v-c))=4*(-c) := by linear_combination 4*hv
  have ch : χ (2*(v-c))*χ (2*(-v-c))= -1 := by
    rw [←map_mul,prod,map_mul,show (4:K)=(2:K)^2 by ring,
      quadraticChar_sq_one' (twoNZ h),one_mul,quadraticChar_neg_one_iff_not_isSquare.mpr ns]
  have chose : ∃ w : K,w*w=c*(c+1) ∧ IsSquare (2*(w-c)) := by
    by_cases e : IsSquare (2*(v-c))
    · exact ⟨v,hv.symm,e⟩
    · refine ⟨-v,by simpa using hv.symm,?_⟩; by_contra n
      rw [quadraticChar_neg_one_iff_not_isSquare.mpr e,
        quadraticChar_neg_one_iff_not_isSquare.mpr n] at ch
      norm_num at ch
  obtain ⟨w,hw,u,hu⟩ := chose
  let q (z : K) : K[X] := X^2+C z*X+C w
  have eq : quartic c=q u*q (-u) := by
    unfold quartic q; have p := congrArg (C (R:=K)) hw; have z := congrArg (C (R:=K)) hu
    simp only [map_mul,map_sub,map_add,map_one,map_ofNat,map_neg] at p z ⊢
    linear_combination -(X:K[X])^2*z-p
  have ir (z : K) (hz : q z∣quartic c) : Irreducible (q z) :=
    qFac z w (fun x e => noRoot ns x
      ((show (q z).IsRoot x by simpa [q,IsRoot.def] using e).dvd hz))
  have dg (z : K) : (q z).natDegree=2 := by unfold q; compute_degree!
  have mon (z : K) : (q z).Monic := by unfold q; monicity!
  rw [eq]; simpa [dg] using dMul (dSingle (mon u) (ir u (eq ▸ dvd_mul_right ..)))
    (dSingle (mon (-u)) (ir _ (eq ▸ dvd_mul_left ..)))

private lemma classification (h : ringChar K ≠ 2) (c : K) (hc : allowed c) :
    Degrees (quartic c) (pattern (kind c)) := by
  by_cases e : ∃ r : K,r^2= -c
  · obtain ⟨r,eq⟩ := e; obtain rfl : c= -r^2 := by rw [eq,neg_neg]
    exact splitParent r ((rootEqu r).mp hc)
  · have ns : ¬IsSquare (-c) := by rintro ⟨s,v⟩; exact e ⟨s,(pow_two s).trans v.symm⟩
    have nz : c*(c+1)≠0 := mul_ne_zero hc.1 (fun v => hc.2 (eq_neg_of_add_eq_zero_left v))
    rw [kind,dite_eq_right e]; by_cases sq : IsSquare (c*(c+1))
    · rw [ite_eq_left ((quadraticChar_one_iff_isSquare nz).mpr sq)]
      exact doubleParent inferInstance c h ns sq
    · rw [ite_eq_right (fun v => sq ((quadraticChar_one_iff_isSquare nz).mp v))]
      have ir := quartIrr c ns sq; have mon := monQuart c
      change Degrees (quartic c) {4}; rw [←mon.2]; exact dSingle mon.1 ir
omit [DecidableEq K] [Fintype K] in
private lemma sep (c : K) (h : ringChar K ≠ 2) (hc : allowed c) : (quartic c).Separable := by
  let p := quartic c; let q : K[X] := X^2+C c
  have n : c*(c+1)≠0 := mul_ne_zero hc.1 (fun z => hc.2 (eq_neg_of_add_eq_zero_left z))
  have u : IsCoprime p X := by
    refine ⟨C (c*(c+1))⁻¹,-C (c*(c+1))⁻¹*(X^3+2*C c*X),?_⟩
    have e := congrArg (C (R:=K)) (inv_mul_cancel₀ n); simp only [map_mul,map_add,map_one] at e
    dsimp only [p,quartic]; linear_combination e
  have v : IsCoprime p q := by
    refine ⟨C c⁻¹,-C c⁻¹*q,?_⟩
    have e := congrArg (C (R:=K)) (inv_mul_cancel₀ hc.1); simp only [map_mul,map_one] at e
    change _*(q^2+C c)+_ = _; linear_combination e
  have non4 : (4:K)≠0 := by convert mul_ne_zero (twoNZ h) (twoNZ h) using 1; ring
  have w : IsCoprime p (C (4:K)) := by
    refine ⟨0,C ((4:K)⁻¹),?_⟩; rw [zero_mul,zero_add,←map_mul,inv_mul_cancel₀ non4,map_one]
  change IsCoprime p p.derivative
  have d : p.derivative=C (4:K)*X*q := by dsimp [p,quartic,q]; simp [derivative_pow,map_ofNat]; ring
  rw [d]; exact (w.mul_right u).mul_right v
/-- The two singular parameter values give explicit repeated factors. -/
public def Exceptional (K : Type*) [Field K] [Fintype K] [DecidableEq K] :=
  quartic (0:K)=X^4 ∧ quartic (-1:K)=X^2*(X^2-C 2) ∧
  Degrees (X^2-C (2:K)) (if quadraticChar K 2=1 then ({1,1}:Multiset ℕ) else {2})
private lemma exc (h : ringChar K ≠ 2) : Exceptional K := by
  refine ⟨by simp [quartic]; ring,by simp [quartic,map_ofNat]; ring,rootDegrees 2 (twoNZ h)⟩
public local instance p11 : Fact (Nat.Prime 11) := ⟨by decide⟩
public local instance p17 : Fact (Nat.Prime 17) := ⟨by decide⟩
private lemma examples : (∀ j : Fin 5,number (ZMod 11) j=(![1,2,1,2,3]:Fin 5 → ℕ) j) ∧
    (∀ j : Fin 5,number (ZMod 17) j=(![1,4,2,4,4]:Fin 5 → ℕ) j) := by
  have a := sums (K:=ZMod 11) (by rw [ZMod.ringChar_zmod_n]; decide)
  have b := sums (K:=ZMod 17) (by rw [ZMod.ringChar_zmod_n]; decide)
  have x : quadraticChar (ZMod 11) 2= -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by decide +kernel)
  have y : quadraticChar (ZMod 11) (-1)= -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by decide +kernel)
  have u : quadraticChar (ZMod 17) 2=1 :=
    (quadraticChar_one_iff_isSquare (by decide)).mpr (by decide +kernel)
  have v : quadraticChar (ZMod 17) (-1)=1 :=
    (quadraticChar_one_iff_isSquare (by decide)).mpr (by decide +kernel)
  simp only [x,y,ZMod.card] at a; simp only [u,v,ZMod.card] at b
  constructor <;> intro j <;> fin_cases j <;> dsimp <;> omega
end QuarticCensus
open QuarticCensus Polynomial
attribute [local instance] p11 p17

/-- **The complete factorization census for second iterates of x²+c over finite fields.**
Let 𝔽q be any finite field of odd characteristic. Put f(X)=X²+c, P(X)=f²(X)=X⁴+2cX²+c²+c,
ε=χ(−1) and δ=χ(2), where χ is the quadratic character of 𝔽q. For c other than 0 and −1,
P is squarefree. If −c=r², the two factors are X²−r(r+1) and X²−r(r−1). Both split, one
splits, or neither splits, giving degrees (1,1,1,1), (1,1,2), or (2,2). If −c is a
nonsquare, P has two irreducible quadratic factors when c(c+1) is a square and is
irreducible otherwise. The numbers of c in these five cases, in that order, are
(q−6−2δ−ε)/8, (q−2+ε)/4, (q−2+2δ−ε)/8, (q−2+ε)/4, and (q−ε)/4.
At q=11 these are 1,2,1,2,3; at q=17 they are 1,4,2,4,4. The excluded polynomials are
P₀=X⁴ and P₋₁=X²(X²−2). The latter has two simple nonzero roots if δ=1 and an irreducible
quadratic factor if δ=−1. All counts range over parameters in the specified finite field.

Source: Rafe Jones, *Galois representations from pre-image trees: an arboreal survey*,
[§2.2, pp. 8–9](https://arxiv.org/pdf/1402.6018#page=9) and [§5, p. 26](https://arxiv.org/pdf/1402.6018#page=26).
The exact parameter counts are derived here from quadratic character sums. -/
public theorem
    the_complete_factorization_census_for_second_iterates_of_x_squared_plus_c_over_finite_fields :
    (∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K],ringChar K≠2 →
      (∀ c : K,c≠0 → c≠ -1 → (quartic c).Separable ∧ Degrees (quartic c) (pattern (kind c))) ∧
      Exceptional K ∧
      let q : ℤ := Fintype.card K; let ε := quadraticChar K (-1); let δ := quadraticChar K 2
      8*(number K 0:ℤ)=q-6-2*δ-ε ∧ 4*(number K 1:ℤ)=q-2+ε ∧ 8*(number K 2:ℤ)=q-2+2*δ-ε ∧
      4*(number K 3:ℤ)=q-2+ε ∧ 4*(number K 4:ℤ)=q-ε) ∧
    (∀ j : Fin 5,number (ZMod 11) j=(![1,2,1,2,3]:Fin 5 → ℕ) j) ∧
    (∀ j : Fin 5,number (ZMod 17) j=(![1,4,2,4,4]:Fin 5 → ℕ) j) :=
  ⟨fun _ _ _ _ h => ⟨fun c a b => ⟨sep c h ⟨a,b⟩,classification h c ⟨a,b⟩⟩,exc h,sums h⟩,examples⟩
end MetaMathlibExt
