/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SteinExtrema
noncomputable section
/-- `roots n` is the number of solutions of $x^2=1$ in `ZMod n`. -/
public def roots (n : ℕ) := Nat.card {x:ZMod n // x^2=1}
private abbrev tors (A : Type*) [CommGroup A] := (powMonoidHom 2:A→*A).ker
private lemma units (n : ℕ) : roots n=Nat.card (tors (ZMod n)ˣ) := by
  apply Nat.card_congr; exact {
    toFun:=fun ⟨x,h⟩ => ⟨⟨x,x,by simpa [pow_two] using h,by simpa [pow_two] using h⟩,
      by apply Units.ext; exact h⟩
    invFun:=fun ⟨u,h⟩ => ⟨u.val,congrArg Units.val (show u^2=1 from h)⟩
    left_inv:=by intro x; rfl
    right_inv:=by intro u; apply Subtype.ext; apply Units.ext; rfl }
private lemma transport {A B : Type*} [CommGroup A] [CommGroup B] (e : A ≃* B) : Nat.card
    (tors A)=Nat.card (tors B) := by
  apply Nat.card_congr
  exact e.toEquiv.subtypeEquiv (by intro a; change a^2=1 ↔ (e a)^2=1; rw [←map_pow,←e.map_one,
    e.injective.eq_iff])
private lemma prodCard (A B : Type*) [CommGroup A] [CommGroup B] : Nat.card (tors
    (A×B))=Nat.card (tors A)*Nat.card (tors B) := by
  rw [←Nat.card_prod]; apply Nat.card_congr
  exact (Equiv.subtypeEquivProp (show (fun x:A×B => x∈tors (A×B))=(fun x => x.1∈tors A ∧
    x.2∈tors B) by
    funext x; apply propext; exact Prod.ext_iff)).trans Equiv.subtypeProdEquivProd
private lemma crt {m n : ℕ} (h : m.Coprime n) : roots (m*n)=roots m*roots n := by
  rw [units,transport ((Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans
    MulEquiv.prodUnits),prodCard,←units,←units]
private lemma oddpow {p e : ℕ} (hp : p.Prime) (h : p ≠ 2) (he : 0 < e) : roots (p ^ e) = 2 := by
  let _ : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ := ZMod.isCyclic_units_of_prime_pow p hp h e
  rw [units,IsCyclic.card_powMonoidHom_ker,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  apply Nat.gcd_eq_right
  have hp2 := hp.two_le
  have big : 2 < p^e := lt_of_lt_of_le (by omega : 2 < p) (Nat.le_pow he)
  exact even_iff_two_dvd.mp (Nat.totient_even big)
private def dy (e : ℕ) := if e<2 then 0 else if e=2 then 1 else 2
private lemma dyadic (e : ℕ) : roots (2 ^ e) = 2 ^ (dy e) := by
  match e with
  | 0 => change Nat.card {x:ZMod 1 // x^2=1}=1; rw [Nat.card_eq_fintype_card]; decide +kernel
  | 1 => change Nat.card {x:ZMod 2 // x^2=1}=1; rw [Nat.card_eq_fintype_card]; decide +kernel
  | 2 => change Nat.card {x:ZMod 4 // x^2=1}=2; rw [Nat.card_eq_fintype_card]; decide +kernel
  | j+3 =>
    let n:=2^(j+3); let H:=Subgroup.zpowers (ZMod.unitFive (n:=j+3)); let K:=Subgroup.zpowers
      (-1:(ZMod n)ˣ)
    let f : H × K →* (ZMod n)ˣ := {
      toFun := fun x => x.1.val*x.2.val
      map_one' := by simp
      map_mul' := by intro a b; simp [mul_mul_mul_comm] }
    have hf:Function.Bijective f:=ZMod.isComplement'_zpowers_unitFive_neg_one (j+3)
    rw [units,←transport (MulEquiv.ofBijective f hf),prodCard,IsCyclic.card_powMonoidHom_ker,
      IsCyclic.card_powMonoidHom_ker]
    have size : 2<n := by
      dsimp [n]; rw [pow_add]
      have h : 0 < (2:ℕ)^j := by positivity
      omega
    let _ : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
    simp only [H,K,Nat.card_zpowers,ZMod.orderOf_unitFive,Units.orderOf_neg_one,
      ZMod.ringChar_zmod_n,ite_eq_right size.ne']
    have div:2∣2^(j+3-2) := dvd_pow_self _ (by omega)
    rw [Nat.gcd_eq_right div]; norm_num [dy]
private lemma oddroots (a : ℕ) (ha : Odd a) : roots a=2^a.primeFactors.card := by
  induction a using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    have h:p≠2 := by rintro rfl; have h:=ha.not_two_dvd_nat; exact h (dvd_pow_self _ he.ne')
    rw [oddpow hp h he,Nat.primeFactors_prime_pow he.ne' hp]; simp
  | zero => exact False.elim (Nat.not_odd_zero ha)
  | one => simpa [dy] using dyadic 0
  | coprime a b ha' hb' co h1 h2 =>
    obtain ⟨ao,bo⟩:=Nat.odd_mul.mp ha
    rw [crt co,h1 ao,h2 bo,Nat.primeFactors_mul (by omega) (by omega),
      Finset.card_union_of_disjoint co.disjoint_primeFactors,pow_add]
/-- A table indexed by `r : Fin 12`; the main theorem shows that `first r` is the least positive
$n$ with `roots n` at least $2^{r+1}$. -/
public def first : Fin 12 → ℕ := ![3,8,24,120,840,9240,120120,2042040,38798760,892371480,
    25878772920,802241960520]
/-- A table indexed by `r : Fin 12`; the main theorem shows that `second r` is the second least
positive $n$ with `roots n` at least $2^{r+1}$. -/
public def second : Fin 12 → ℕ := ![4,12,40,168,1320,10920,157080,2282280,46966920,1125164040,
    27663515880,957514598040]
private def ps : Fin 13 → ℕ := ![3,5,7,11,13,17,19,23,29,31,37,41,43]
private def p (j : ℕ) := ps (Fin.ofNat 13 j)
private def prim (j : ℕ) := ∏ i ∈ Finset.range j,p i
private def alt (j : ℕ) := if j=0 then 3 else prim (j-1)*p j
private lemma oddlower (a k : ℕ) (ao : Odd a) (hk : k ≤ 12)
    (hc : k ≤ a.primeFactors.card) : a = prim k ∨
    alt k≤a := by
  have az:a≠0 := Nat.ne_of_odd_add ao
  by_cases kz:k=0
  · subst k; simp [prim,alt]; obtain ⟨t,ht⟩:=ao; omega
  let f:=a.primeFactors.orderEmbOfFin rfl
  let rho (i:Fin k) : ℕ := f ⟨i.val,lt_of_lt_of_le i.isLt hc⟩
  have mem (i:Fin k) : rho i∈a.primeFactors := a.primeFactors.orderEmbOfFin_mem rfl _
  have inc : StrictMono rho := fun _ _ h => f.strictMono h
  have small (i:Fin k) : p i.val≤rho i := by
    by_contra! lt
    let J:Fin 13:=⟨i.val,by omega⟩
    let pool:=(Finset.range (p i.val)).filter (fun v => v.Prime ∧ Odd v)
    have cnt:pool.card=i.val := by
      simpa only [pool,Nat.odd_iff] using (by decide +kernel : ∀ j:Fin 13,((Finset.range
        (p j.val)).filter (fun v => v.Prime ∧ v%2=1)).card=j.val) J
    let rr (t:Fin (i.val+1)):Fin k:=⟨t.val,by omega⟩
    have inside (t:Fin (i.val+1)) : rho (rr t)∈pool := by
      have less:=inc.monotone (show rr t ≤ i from (show t.val ≤ i.val by omega))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt less lt),
        Nat.prime_of_mem_primeFactors (mem _),ao.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem _))⟩
    let embed (t:Fin (i.val+1)) : pool := ⟨rho (rr t),inside t⟩
    have inj : Function.Injective embed := by
      intro x y h; have he : rho (rr x)=rho (rr y) := congrArg (fun z:pool => z.val) h
      apply Fin.ext; exact congrArg (fun t:Fin k => t.val) (inc.injective he)
    have bad:=Fintype.card_le_of_injective embed inj; simp [cnt] at bad
  let pool:=(Finset.range (p k)).filter (fun v => v.Prime ∧ Odd v)
  have card:pool.card=k := by
    simpa only [pool,Nat.odd_iff] using (by decide +kernel : ∀ j:Fin 13,((Finset.range
      (p j.val)).filter (fun v => v.Prime ∧ v%2=1)).card=j.val) ⟨k,by omega⟩
  let chosen:=Finset.univ.image rho
  have cC:chosen.card=k := by simp [chosen,Finset.card_image_of_injective _ inc.injective]
  have subset:chosen⊆a.primeFactors := by
    intro x h; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h; exact mem i
  have dv:(∏ i:Fin k,rho i)∣a := by
    have d:=dvd_trans (Finset.prod_dvd_prod_of_subset chosen a.primeFactors id subset)
      (Nat.prod_primeFactors_dvd a)
    simpa [chosen,Finset.prod_image inc.injective.injOn] using d
  by_cases low:∀ i:Fin k,rho i<p k
  · have sb:chosen⊆pool := by
      intro x h; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (low i),Nat.prime_of_mem_primeFactors
        (mem _),ao.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem _))⟩
    have eq:=Finset.eq_of_subset_of_card_le sb (by omega)
    have prodPool:(∏ v∈pool,v)=prim k := by
      simpa only [pool,Nat.odd_iff] using (by decide +kernel : ∀ k:Fin 13,(∏ v∈(Finset.range
        (p k.val)).filter (fun v => v.Prime ∧ v%2=1),v)=prim k.val) ⟨k,by omega⟩
    have e:(∏ i:Fin k,rho i)=prim k := by
      rw [←prodPool,←eq]; simp [chosen,Finset.prod_image inc.injective.injOn]
    obtain ⟨b,hb⟩:=e ▸ dv; by_cases one:b=1
    · left; simpa [one] using hb
    · right; have hp : 0<prim k := by
        rw [←e]; exact Finset.prod_pos (fun i _ => (Nat.prime_of_mem_primeFactors (mem i)).pos)
      have t := (by decide +kernel : ∀ i:Fin 13,i.val≠0 → alt i.val≤2*prim i.val) ⟨k,by omega⟩ kz
      have b2:2≤b := by by_contra! h; interval_cases b <;> simp_all
      rw [hb]; exact le_trans t (by nlinarith)
  · push Not at low; obtain ⟨i,large⟩:=low; let last:Fin k:=⟨k-1,by omega⟩
    have big : p k≤rho last := large.trans (inc.monotone (show i ≤ last from
      (show i.val ≤ k-1 by omega)))
    let f2 (i:Fin k) := if i=last then p k else p i.val
    have mult : (∏ i:Fin k,f2 i)≤∏ i:Fin k,rho i := by
      apply Finset.prod_le_prod; intro i _; by_cases h:i=last
      · subst i; simpa [f2] using big
      · simpa [f2,h] using small i
    have eval : (∏ i:Fin k,f2 i)=alt k := by
      have htest := (by decide +kernel : ∀ q:Fin 13,q.val≠0 →
        (∏ i:Fin q.val,if i.val=q.val-1 then p q.val else p i.val)=alt q.val) ⟨k,by omega⟩ kz
      simpa only [f2,last,Fin.ext_iff] using htest
    right; rw [←eval]; exact mult.trans (Nat.le_of_dvd (by omega) dv)
private lemma sample (j : Fin 12) : 2^(j.val+1)≤roots (first j) ∧ 2^(j.val+1)≤roots (second j) := by
  have rOne:roots 1=1 := dyadic 0
  have addP (p m:ℕ) (hp:p.Prime) (h:p≠2) (co:p.Coprime m) : roots (p*m)=2*roots m := by
    rw [crt co,show roots p=2 by simpa only [pow_one] using oddpow (e:=1) hp h (by decide)]
  fin_cases j
  · constructor
    · change 2^1≤roots 3
      rw [show 3=3*1 by decide,addP 3 1 (by decide) (by decide) (by decide)]
      rw [show 1=(2:ℕ)^0 by decide,dyadic]; decide
    · change 2^1≤roots 4
      rw [show 4=(2:ℕ)^2 by decide,dyadic]; decide
  · constructor
    · change 2^2≤roots 8
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
    · change 2^2≤roots 12
      rw [show 12=3*4 by decide,addP 3 4 (by decide) (by decide) (by decide)]
      rw [show 4=(2:ℕ)^2 by decide,dyadic]; decide
  · constructor
    · change 2^3≤roots 24
      rw [show 24=3*8 by decide,addP 3 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
    · change 2^3≤roots 40
      rw [show 40=5*8 by decide,addP 5 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
  · constructor
    · change 2^4≤roots 120
      rw [show 120=3*40 by decide,addP 3 40 (by decide) (by decide) (by decide)]
      rw [show 40=5*8 by decide,addP 5 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
    · change 2^4≤roots 168
      rw [show 168=3*56 by decide,addP 3 56 (by decide) (by decide) (by decide)]
      rw [show 56=7*8 by decide,addP 7 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
  · constructor
    · change 2^5≤roots 840
      rw [show 840=3*280 by decide,addP 3 280 (by decide) (by decide) (by decide)]
      rw [show 280=5*56 by decide,addP 5 56 (by decide) (by decide) (by decide)]
      rw [show 56=7*8 by decide,addP 7 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
    · change 2^5≤roots 1320
      rw [show 1320=3*440 by decide,addP 3 440 (by decide) (by decide) (by decide)]
      rw [show 440=5*88 by decide,addP 5 88 (by decide) (by decide) (by decide)]
      rw [show 88=11*8 by decide,addP 11 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
  · constructor
    · change 2^6≤roots 9240
      rw [show 9240=3*3080 by decide,addP 3 3080 (by decide) (by decide) (by decide)]
      rw [show 3080=5*616 by decide,addP 5 616 (by decide) (by decide) (by decide)]
      rw [show 616=7*88 by decide,addP 7 88 (by decide) (by decide) (by decide)]
      rw [show 88=11*8 by decide,addP 11 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
    · change 2^6≤roots 10920
      rw [show 10920=3*3640 by decide,addP 3 3640 (by decide) (by decide) (by decide)]
      rw [show 3640=5*728 by decide,addP 5 728 (by decide) (by decide) (by decide)]
      rw [show 728=7*104 by decide,addP 7 104 (by decide) (by decide) (by decide)]
      rw [show 104=13*8 by decide,addP 13 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
  · constructor
    · change 2^7≤roots 120120
      rw [show 120120=3*40040 by decide,addP 3 40040 (by decide) (by decide) (by decide)]
      rw [show 40040=5*8008 by decide,addP 5 8008 (by decide) (by decide) (by decide)]
      rw [show 8008=7*1144 by decide,addP 7 1144 (by decide) (by decide) (by decide)]
      rw [show 1144=11*104 by decide,addP 11 104 (by decide) (by decide) (by decide)]
      rw [show 104=13*8 by decide,addP 13 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
    · change 2^7≤roots 157080
      rw [show 157080=3*52360 by decide,addP 3 52360 (by decide) (by decide) (by decide)]
      rw [show 52360=5*10472 by decide,addP 5 10472 (by decide) (by decide) (by decide)]
      rw [show 10472=7*1496 by decide,addP 7 1496 (by decide) (by decide) (by decide)]
      rw [show 1496=11*136 by decide,addP 11 136 (by decide) (by decide) (by decide)]
      rw [show 136=17*8 by decide,addP 17 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
  · constructor
    · change 2^8≤roots 2042040
      rw [show 2042040=3*680680 by decide,addP 3 680680 (by decide) (by decide) (by decide)]
      rw [show 680680=5*136136 by decide,addP 5 136136 (by decide) (by decide) (by decide)]
      rw [show 136136=7*19448 by decide,addP 7 19448 (by decide) (by decide) (by decide)]
      rw [show 19448=11*1768 by decide,addP 11 1768 (by decide) (by decide) (by decide)]
      rw [show 1768=13*136 by decide,addP 13 136 (by decide) (by decide) (by decide)]
      rw [show 136=17*8 by decide,addP 17 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
    · change 2^8≤roots 2282280
      rw [show 2282280=3*760760 by decide,addP 3 760760 (by decide) (by decide) (by decide)]
      rw [show 760760=5*152152 by decide,addP 5 152152 (by decide) (by decide) (by decide)]
      rw [show 152152=7*21736 by decide,addP 7 21736 (by decide) (by decide) (by decide)]
      rw [show 21736=11*1976 by decide,addP 11 1976 (by decide) (by decide) (by decide)]
      rw [show 1976=13*152 by decide,addP 13 152 (by decide) (by decide) (by decide)]
      rw [show 152=19*8 by decide,addP 19 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
  · constructor
    · change 2^9≤roots 38798760
      rw [show 38798760=3*12932920 by decide,addP 3 12932920 (by decide) (by decide) (by decide)]
      rw [show 12932920=5*2586584 by decide,addP 5 2586584 (by decide) (by decide) (by decide)]
      rw [show 2586584=7*369512 by decide,addP 7 369512 (by decide) (by decide) (by decide)]
      rw [show 369512=11*33592 by decide,addP 11 33592 (by decide) (by decide) (by decide)]
      rw [show 33592=13*2584 by decide,addP 13 2584 (by decide) (by decide) (by decide)]
      rw [show 2584=17*152 by decide,addP 17 152 (by decide) (by decide) (by decide)]
      rw [show 152=19*8 by decide,addP 19 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
    · change 2^9≤roots 46966920
      rw [show 46966920=3*15655640 by decide,addP 3 15655640 (by decide) (by decide) (by decide)]
      rw [show 15655640=5*3131128 by decide,addP 5 3131128 (by decide) (by decide) (by decide)]
      rw [show 3131128=7*447304 by decide,addP 7 447304 (by decide) (by decide) (by decide)]
      rw [show 447304=11*40664 by decide,addP 11 40664 (by decide) (by decide) (by decide)]
      rw [show 40664=13*3128 by decide,addP 13 3128 (by decide) (by decide) (by decide)]
      rw [show 3128=17*184 by decide,addP 17 184 (by decide) (by decide) (by decide)]
      rw [show 184=23*8 by decide,addP 23 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
  · constructor
    · change 2^10≤roots 892371480
      rw [show 892371480=3*297457160 by decide,addP 3 297457160 (by decide) (by decide) (by decide)]
      rw [show 297457160=5*59491432 by decide,addP 5 59491432 (by decide) (by decide) (by decide)]
      rw [show 59491432=7*8498776 by decide,addP 7 8498776 (by decide) (by decide) (by decide)]
      rw [show 8498776=11*772616 by decide,addP 11 772616 (by decide) (by decide) (by decide)]
      rw [show 772616=13*59432 by decide,addP 13 59432 (by decide) (by decide) (by decide)]
      rw [show 59432=17*3496 by decide,addP 17 3496 (by decide) (by decide) (by decide)]
      rw [show 3496=19*184 by decide,addP 19 184 (by decide) (by decide) (by decide)]
      rw [show 184=23*8 by decide,addP 23 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
    · change 2^10≤roots 1125164040
      rw [show 1125164040=3*375054680 by decide,addP 3 375054680 (by decide) (by decide)
        (by decide)]
      rw [show 375054680=5*75010936 by decide,addP 5 75010936 (by decide) (by decide) (by decide)]
      rw [show 75010936=7*10715848 by decide,addP 7 10715848 (by decide) (by decide) (by decide)]
      rw [show 10715848=11*974168 by decide,addP 11 974168 (by decide) (by decide) (by decide)]
      rw [show 974168=13*74936 by decide,addP 13 74936 (by decide) (by decide) (by decide)]
      rw [show 74936=17*4408 by decide,addP 17 4408 (by decide) (by decide) (by decide)]
      rw [show 4408=19*232 by decide,addP 19 232 (by decide) (by decide) (by decide)]
      rw [show 232=29*8 by decide,addP 29 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
  · constructor
    · change 2^11≤roots 25878772920
      rw [show 25878772920=3*8626257640 by decide,addP 3 8626257640 (by decide) (by decide)
        (by decide)]
      rw [show 8626257640=5*1725251528 by decide,addP 5 1725251528 (by decide) (by decide)
        (by decide)]
      rw [show 1725251528=7*246464504 by decide,addP 7 246464504 (by decide) (by decide)
        (by decide)]
      rw [show 246464504=11*22405864 by decide,addP 11 22405864 (by decide) (by decide) (by decide)]
      rw [show 22405864=13*1723528 by decide,addP 13 1723528 (by decide) (by decide) (by decide)]
      rw [show 1723528=17*101384 by decide,addP 17 101384 (by decide) (by decide) (by decide)]
      rw [show 101384=19*5336 by decide,addP 19 5336 (by decide) (by decide) (by decide)]
      rw [show 5336=23*232 by decide,addP 23 232 (by decide) (by decide) (by decide)]
      rw [show 232=29*8 by decide,addP 29 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
    · change 2^11≤roots 27663515880
      rw [show 27663515880=3*9221171960 by decide,addP 3 9221171960 (by decide) (by decide)
        (by decide)]
      rw [show 9221171960=5*1844234392 by decide,addP 5 1844234392 (by decide) (by decide)
        (by decide)]
      rw [show 1844234392=7*263462056 by decide,addP 7 263462056 (by decide) (by decide)
        (by decide)]
      rw [show 263462056=11*23951096 by decide,addP 11 23951096 (by decide) (by decide) (by decide)]
      rw [show 23951096=13*1842392 by decide,addP 13 1842392 (by decide) (by decide) (by decide)]
      rw [show 1842392=17*108376 by decide,addP 17 108376 (by decide) (by decide) (by decide)]
      rw [show 108376=19*5704 by decide,addP 19 5704 (by decide) (by decide) (by decide)]
      rw [show 5704=23*248 by decide,addP 23 248 (by decide) (by decide) (by decide)]
      rw [show 248=31*8 by decide,addP 31 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
  · constructor
    · change 2^12≤roots 802241960520
      rw [show 802241960520=3*267413986840 by decide,addP 3 267413986840 (by decide)
        (by decide) (by decide)]
      rw [show 267413986840=5*53482797368 by decide,addP 5 53482797368 (by decide)
        (by decide) (by decide)]
      rw [show 53482797368=7*7640399624 by decide,addP 7 7640399624 (by decide) (by decide)
        (by decide)]
      rw [show 7640399624=11*694581784 by decide,addP 11 694581784 (by decide) (by decide)
        (by decide)]
      rw [show 694581784=13*53429368 by decide,addP 13 53429368 (by decide) (by decide) (by decide)]
      rw [show 53429368=17*3142904 by decide,addP 17 3142904 (by decide) (by decide) (by decide)]
      rw [show 3142904=19*165416 by decide,addP 19 165416 (by decide) (by decide) (by decide)]
      rw [show 165416=23*7192 by decide,addP 23 7192 (by decide) (by decide) (by decide)]
      rw [show 7192=29*248 by decide,addP 29 248 (by decide) (by decide) (by decide)]
      rw [show 248=31*8 by decide,addP 31 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
    · change 2^12≤roots 957514598040
      rw [show 957514598040=3*319171532680 by decide,addP 3 319171532680 (by decide)
        (by decide) (by decide)]
      rw [show 319171532680=5*63834306536 by decide,addP 5 63834306536 (by decide)
        (by decide) (by decide)]
      rw [show 63834306536=7*9119186648 by decide,addP 7 9119186648 (by decide) (by decide)
        (by decide)]
      rw [show 9119186648=11*829016968 by decide,addP 11 829016968 (by decide) (by decide)
        (by decide)]
      rw [show 829016968=13*63770536 by decide,addP 13 63770536 (by decide) (by decide) (by decide)]
      rw [show 63770536=17*3751208 by decide,addP 17 3751208 (by decide) (by decide) (by decide)]
      rw [show 3751208=19*197432 by decide,addP 19 197432 (by decide) (by decide) (by decide)]
      rw [show 197432=23*8584 by decide,addP 23 8584 (by decide) (by decide) (by decide)]
      rw [show 8584=29*296 by decide,addP 29 296 (by decide) (by decide) (by decide)]
      rw [show 296=37*8 by decide,addP 37 8 (by decide) (by decide) (by decide)]
      rw [show 8=(2:ℕ)^3 by decide,dyadic]; decide
private lemma firstOnly (j : Fin 12) (n : ℕ) (hn : 0 < n) (hi : n < second j)
    (r : 2 ^ (j.val + 1) ≤ roots n) :
    n=first j := by
  let e:=n.factorization 2; let a:=n/2^e; have e0 : 2^e*a=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have ao:Odd a := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hn.ne')
  have e1 := crt (m:=2^e) (n:=a) ((Nat.coprime_two_left.mpr ao).pow_left e)
  rw [e0,dyadic,oddroots a ao,←pow_add] at e1; rw [e1] at r
  have need:j.val+1-dy e≤a.primeFactors.card := by
    have t:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp r; omega
  have bound:=oddlower a (j.val+1-dy e) ao (by omega) need
  have eBound:e<40 := by
    by_contra! lo; have far:=Nat.pow_le_pow_right (by decide : 0<2) lo
    have top:=(by decide +kernel : ∀ j:Fin 12,second j<2^40) j
    have az : 0<a := Nat.ordCompl_pos 2 hn.ne'
    have :=Nat.le_mul_of_pos_right (2^e) az; omega
  have z:=(by decide +kernel : ∀ (j:Fin 12) (e:Fin 40),let k:=j.val+1-dy e.val
    (2^e.val*prim k=first j ∨ second j≤2^e.val*prim k) ∧ second j≤2^e.val*alt k) j ⟨e,eBound⟩
  dsimp only at z
  rcases bound with he|he
  · rw [he] at e0; rcases z.1 with o|o <;> omega
  · have t:=Nat.mul_le_mul_left (2^e) he; omega
end
end SteinExtrema
open SteinExtrema

/-- **The first two moduli with each of twelve square-root counts.**
For $1\le r\le12$ consider all positive $n$ with at least $2^r$ solutions of
$x^2=1\pmod n$. The least and second least moduli, in order of $r$, are $(3,4),(8,12)$,
$(24,40),(120,168),(840,1320),(9240,10920),(120120,157080),(2042040,2282280)$,
$(38798760,46966920),(892371480,1125164040),(25878772920,27663515880)$ and
$(802241960520,957514598040)$. Each odd prime-power factor contributes two roots;
the dyadic factors $2,4,2^e$ with $e\ge3$ contribute one, two and four respectively.
The sharp minima refine the existence question in the exercise.

Source: The underlying problem is posed as an exercise in William Stein,
*Elementary Number Theory: Primes, Congruences, and Secrets*, version of January 23, 2017,
[Exercise 2.26, p. 47](https://wstein.org/ent/ent.pdf#page=54). -/
public theorem the_first_two_moduli_with_each_of_twelve_square_root_counts :
    (∀ j:Fin 12,0<first j ∧ first j<second j ∧ 2^(j.val+1)≤roots (first j) ∧
      2^(j.val+1)≤roots (second j) ∧ ∀ n:ℕ,0<n → 2^(j.val+1)≤roots n → n=first j ∨ second j≤n) ∧
    (∀ (p e:ℕ),p.Prime → p≠2 → 0<e → roots (p^e)=2) ∧
    ∀ e:ℕ,roots (2^e)=if e<2 then 1 else if e=2 then 2 else 4 := by
  refine ⟨?_,fun p e hp h he => oddpow hp h he,?_⟩
  · intro j; have h:=(by decide : ∀ j:Fin 12,0<first j ∧ first j<second j) j
    refine ⟨h.1,h.2,(sample j).1,(sample j).2,?_⟩; intro n hn r; by_cases hi:n<second j
    · exact Or.inl (firstOnly j n hn hi r)
    · exact Or.inr (by omega)
  · intro e; rw [dyadic]; unfold dy; split_ifs <;> decide
end MetaMathlibExt
