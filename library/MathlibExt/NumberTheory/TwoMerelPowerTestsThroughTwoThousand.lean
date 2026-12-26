/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace PersiflageMerel
/-- **Eligible levels.** $N$ is prime and $N\equiv1\pmod p$. -/
public abbrev eligible (p N : ℕ) := N.Prime ∧ N%p=1
/-- **The invariant $M_j$.** With $m=(N-1)/p$, the product $\prod_{k=1}^{p-1}((mk)!)^{k^j}$ in
$\mathbb Z/N$. -/
public def invariant (p N j : ℕ) : ZMod N := ∏ k ∈ Finset.range (p-1),
  (((N-1)/p*(k+1)).factorial:ZMod N)^((k+1)^j)
/-- **$p$-th power test.** Some $z$ in $\mathbb Z/N$ has $z^p=a$. -/
public def power (p N : ℕ) (a : ZMod N) := ∃ z : ZMod N,z^p=a
private def fp {A : Type*} [Monoid A] (a : A) : ℕ → A
  | 0 => 1
  | n+1 => let t:=fp a ((n+1)/2); if (n+1)%2=0 then t*t else t*t*a
private lemma fp_eq {A : Type*} [Monoid A] (a : A) (n : ℕ) : fp a n=a^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [fp]
    | succ n =>
      rw [fp,ih _ (by omega)]; split <;> rename_i hp
      · rw [←pow_add]; congr 1; omega
      · dsimp only
        rw [←pow_add,←pow_succ]; congr 1; omega
private def seg (N o : ℕ) : ℕ → ZMod N
  | 0 => 1
  | k+1 => seg N o k*((o+k+1:ℕ):ZMod N)
private def chunk (N : ℕ) : ℕ → ZMod N
  | 0 => 1
  | j+1 => chunk N j*seg N (32*j) 32
private def fac (N n : ℕ) := chunk N (n/32)*seg N (32*(n/32)) (n%32)
private lemma prodSeg (N o k : ℕ) : (o.factorial:ZMod N)*seg N o k=((o+k).factorial:ZMod N) := by
  induction k with
  | zero => simp [seg]
  | succ k ih =>
    rw [seg,←mul_assoc,ih,show o+(k+1)=(o+k)+1 by omega,Nat.factorial_succ (o+k),Nat.cast_mul,
      mul_comm]
private lemma chunks (N j : ℕ) : chunk N j=((32*j).factorial:ZMod N) := by
  induction j with
  | zero => simp [chunk]
  | succ j ih => rw [chunk,ih,prodSeg,Nat.mul_succ]
private lemma fac_eq (N n : ℕ) : fac N n=(n.factorial:ZMod N) := by
  rw [fac,chunks,prodSeg,show 32*(n/32)+n%32=n by omega]
private def calcM (p N j : ℕ) : ZMod N := ∏ k ∈ Finset.range (p-1),fp (fac N ((N-1)/p*(k+1)))
    ((k+1)^j)
private lemma merelEq (p N j : ℕ) : invariant p N j=calcM p N j := by
  simp [invariant,calcM,fp_eq,fac_eq]
private lemma test {p N : ℕ} [Fact N.Prime] (x : ZMod N) (root : ZMod N) (hp : 0 < p)
    (hd : p * ((N - 1) / p) = N - 1)
    (flag : Bool) (h : if flag then fp root p = x else x ≠ 0 ∧ fp x ((N - 1) / p) ≠ 1) :
    power p N x ↔
      flag=true := by
  cases flag with
  | true => exact iff_of_true ⟨root,(fp_eq root p).symm.trans h⟩ rfl
  | false =>
    refine iff_of_false ?_ (by decide); rintro ⟨z,rfl⟩
    have hz : z≠0 := by rintro rfl; exact h.1 (zero_pow hp.ne')
    apply h.2; rw [fp_eq,←pow_mul,hd,ZMod.pow_card_sub_one_eq_one hz]
/-- **Levels for $p=5$.** The 73 eligible primes up to 2000, in increasing order; the main theorem
shows that they are exactly the eligible primes up to 2000. -/
public def q5 : Fin 73 → ℕ := ![11,31,41,61,71,101,131,151,181,191,211,241,251,271,281,311,
    331,401,421,431,461,491,521,541,571,601,631,641,661,691,701,751,761,811,821,881,911,941,
      971,991,1021,1031,1051,1061,1091,1151,1171,1181,1201,1231,1291,1301,1321,1361,1381,1451,
      1471,1481,1511,1531,1571,1601,1621,1721,1741,1801,1811,1831,1861,1871,1901,1931,1951]
/-- **Values of $M_1$ at $p=5$.** A table; the main theorem shows
`invariant 5 (q5 i) 1 = vals5 i`. -/
public def vals5 (i : Fin 73) : ZMod (q5 i) := (#[2,30,30,30,59,78,130,108,180,7,63,46,6,209,
    92,258,237,179,151,255,141,480,501,298,555,
    327,56,205,113,330,127,478,136,86,209,149,33,116,955,89,622,280,832,463,603,479,51,
    524,26,1173,389,1027,272,1158,568,727,501,692,158,206,1172,779,59,1622,121,31,1533,
    1137,541,859,231,18,1380] : Array ℕ).getD i.val 0
/-- **First root.** The smaller residue among the two roots of $x^2+x-1$ modulo `q5 i`;
the main theorem shows that `v5_1 i` and `v5_2 i` are all the roots. -/
public def v5_1 (i : Fin 73) : ZMod (q5 i) := (#[3,12,6,17,8,22,11,27,13,88,32,51,117,16,37,
    58,116,111,110,90,21,73,99,172,273,136,109,
    278,57,221,26,210,91,28,212,326,67,227,173,31,457,106,72,459,211,558,113,533,77,269,
    627,267,452,82,609,282,477,38,345,87,567,605,175,41,320,426,185,778,363,671,97,943,
      146] : Array ℕ).getD i.val 0
/-- **Second root.** The larger residue among the two roots of $x^2+x-1$ modulo `q5 i`. -/
public def v5_2 (i : Fin 73) : ZMod (q5 i) := (#[7,18,34,43,62,78,119,123,167,102,178,189,133,
    254,243,252,214,289,310,340,439,417,421,
    368,297,464,521,362,603,469,674,540,669,782,608,554,843,713,797,959,563,924,978,601,
    879,592,1057,647,1123,961,663,1033,868,1278,771,1168,993,1442,1165,1443,1003,995,1445,
    1679,1420,1374,1625,1052,1497,1199,1803,987,1804] : Array ℕ).getD i.val 0
/-- **Fifth-power flags for $M_1$.** The main theorem shows that `flag5_0 i` is true exactly
when `vals5 i` is a fifth power modulo `q5 i`. -/
public def flag5_0 (i : Fin 73) := (#[false,true,false,false,false,false,true,false,true,false,
    true,false,false,false,true,
    false,false,true,false,false,false,false,false,true,true,false,false,false,false,true,
    true,true,true,false,false,false,false,true,true,false,false,false,false,false,true,
    false,false,false,false,false,true,false,false,false,true,false,true,false,true,true,
    true,false,false,false,false,false,false,true,true,true,false,false,false] : Array
      Bool).getD i.val false
/-- **Fifth-power flags for the roots.** The main theorem shows that `flag5_1 i` is true exactly
when `v5_1 i` is a fifth power modulo `q5 i`, and also exactly when `v5_2 i` is. -/
public def flag5_1 (i : Fin 73) := (#[false,false,false,false,false,false,false,false,false,
    false,true,false,false,false,
    true,false,false,false,true,false,true,false,true,false,false,false,false,false,false,
    true,false,false,false,false,false,true,false,false,false,true,false,true,false,false,
    false,true,false,false,false,false,false,false,false,false,false,false,false,false,
    true,false,false,true,false,false,false,false,false,false,false,true,false,false,
      true] : Array Bool).getD i.val false
private def wit5_0 (i : Fin 73) : ZMod (q5 i) := (#[0,15,0,0,0,0,42,0,46,0,8,0,0,0,13,0,0,113,0,
    0,0,0,0,121,85,0,0,0,0,31,26,413,42,0,0,0,
    0,369,70,0,0,0,0,0,229,0,0,0,0,0,75,0,0,0,10,0,116,0,71,570,310,0,0,0,0,0,0,62,66,455,
    0,0,0] : Array ℕ).getD i.val 0
private def wit5_1 (i : Fin 73) : ZMod (q5 i) := (#[0,0,0,0,0,0,0,0,0,0,2,0,0,0,65,0,0,0,39,0,
    76,0,71,0,0,0,0,0,0,36,0,0,0,0,0,279,0,0,0,
    80,0,46,0,0,0,61,0,0,0,0,0,0,0,0,0,0,0,0,962,0,0,328,0,0,0,0,0,0,0,44,0,0,
      657] : Array ℕ).getD i.val 0
private def wit5_2 (i : Fin 73) : ZMod (q5 i) := (#[0,0,0,0,0,0,0,0,0,0,52,0,0,0,3,0,0,0,90,0,
    165,0,22,0,0,0,0,0,0,207,0,0,0,0,0,291,0,0,
    0,332,0,381,0,0,0,70,0,0,0,0,0,0,0,0,0,0,0,0,24,0,0,477,0,0,0,0,0,0,0,319,0,0,
      254] : Array ℕ).getD i.val 0
set_option maxHeartbeats 1500000 in
-- Check the congruence and primality of every candidate up to 2000.
private lemma covered5 (N : ℕ) (hn : N ≤ 2000) : eligible 5 N ↔ ∃ i, q5 i = N := by
  constructor
  · rintro ⟨pr,hc⟩
    let t:Fin 401:=⟨N/5,by omega⟩
    have eq : N=5*t.val+1 := by dsimp [t]; omega
    rw [eq] at pr hn ⊢
    exact (by decide +kernel : ∀ t:Fin 401,let n:=5*t.val+1
      n≤2000 → n.Prime → ∃ i,q5 i=n) t hn pr
  · rintro ⟨i,rfl⟩; exact (by decide +kernel : ∀ i,eligible 5 (q5 i)) i
private lemma fact5_1_0 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (0+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_4 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (4+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_8 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (8+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_12 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (12+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_16 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (16+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_20 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (20+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_24 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (24+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_28 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (28+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_32 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (32+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_36 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (36+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_40 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (40+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_44 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (44+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_48 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (48+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_52 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (52+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_56 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (56+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_60 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (60+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_64 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (64+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_68 : ∀ k:Fin 4,let i:=Fin.ofNat 73 (68+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma fact5_1_72 : ∀ k:Fin 1,let i:=Fin.ofNat 73 (72+k.val)
    calcM 5 (q5 i) 1=vals5 i := by decide +kernel
private lemma cert5_1 (i : Fin 73) : calcM 5 (q5 i) 1=vals5 i := by
  by_cases e0:i.val<4
  · let k:Fin 4:=⟨i.val-0,by omega⟩
    have eq : Fin.ofNat 73 (0+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_0 k
  by_cases e4:i.val<8
  · let k:Fin 4:=⟨i.val-4,by omega⟩
    have eq : Fin.ofNat 73 (4+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_4 k
  by_cases e8:i.val<12
  · let k:Fin 4:=⟨i.val-8,by omega⟩
    have eq : Fin.ofNat 73 (8+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_8 k
  by_cases e12:i.val<16
  · let k:Fin 4:=⟨i.val-12,by omega⟩
    have eq : Fin.ofNat 73 (12+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_12 k
  by_cases e16:i.val<20
  · let k:Fin 4:=⟨i.val-16,by omega⟩
    have eq : Fin.ofNat 73 (16+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_16 k
  by_cases e20:i.val<24
  · let k:Fin 4:=⟨i.val-20,by omega⟩
    have eq : Fin.ofNat 73 (20+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_20 k
  by_cases e24:i.val<28
  · let k:Fin 4:=⟨i.val-24,by omega⟩
    have eq : Fin.ofNat 73 (24+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_24 k
  by_cases e28:i.val<32
  · let k:Fin 4:=⟨i.val-28,by omega⟩
    have eq : Fin.ofNat 73 (28+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_28 k
  by_cases e32:i.val<36
  · let k:Fin 4:=⟨i.val-32,by omega⟩
    have eq : Fin.ofNat 73 (32+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_32 k
  by_cases e36:i.val<40
  · let k:Fin 4:=⟨i.val-36,by omega⟩
    have eq : Fin.ofNat 73 (36+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_36 k
  by_cases e40:i.val<44
  · let k:Fin 4:=⟨i.val-40,by omega⟩
    have eq : Fin.ofNat 73 (40+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_40 k
  by_cases e44:i.val<48
  · let k:Fin 4:=⟨i.val-44,by omega⟩
    have eq : Fin.ofNat 73 (44+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_44 k
  by_cases e48:i.val<52
  · let k:Fin 4:=⟨i.val-48,by omega⟩
    have eq : Fin.ofNat 73 (48+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_48 k
  by_cases e52:i.val<56
  · let k:Fin 4:=⟨i.val-52,by omega⟩
    have eq : Fin.ofNat 73 (52+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_52 k
  by_cases e56:i.val<60
  · let k:Fin 4:=⟨i.val-56,by omega⟩
    have eq : Fin.ofNat 73 (56+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_56 k
  by_cases e60:i.val<64
  · let k:Fin 4:=⟨i.val-60,by omega⟩
    have eq : Fin.ofNat 73 (60+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_60 k
  by_cases e64:i.val<68
  · let k:Fin 4:=⟨i.val-64,by omega⟩
    have eq : Fin.ofNat 73 (64+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_64 k
  by_cases e68:i.val<72
  · let k:Fin 4:=⟨i.val-68,by omega⟩
    have eq : Fin.ofNat 73 (68+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact5_1_68 k
  let k:Fin 1:=⟨i.val-72,by omega⟩
  have eq : Fin.ofNat 73 (72+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
  exact eq ▸ fact5_1_72 k
set_option maxHeartbeats 1500000 in
-- Verify the two power tests at each eligible prime.
private lemma result5 (i : Fin 73) : invariant 5 (q5 i) 1=vals5 i ∧
    (∀ x:ZMod (q5 i),x^2+x-1=0 ↔ x=v5_1 i ∨ x=v5_2 i) ∧
    (power 5 (q5 i) (vals5 i) ↔ flag5_0 i=true) ∧
    (power 5 (q5 i) (v5_1 i) ↔ flag5_1 i=true) ∧
    (power 5 (q5 i) (v5_2 i) ↔ flag5_1 i=true) := by
  let pr : Fact (q5 i).Prime := ⟨(by decide +kernel : ∀ i,(q5 i).Prime) i⟩
  have eq := (by decide +kernel : ∀ i,5*((q5 i-1)/5)=q5 i-1) i
  refine ⟨(merelEq ..).trans ?_,?_,?_⟩
  · exact cert5_1 i
  · intro x; have roots := (by decide +kernel : ∀ i:Fin 73,v5_1 i+v5_2 i= -1 ∧ v5_1 i*v5_2 i= -1) i
    have e : x^2+x-1=(x-v5_1 i)*(x-v5_2 i) := by linear_combination x*roots.1-roots.2
    rw [e,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  · have eq0 := (by decide +kernel : ∀ i:Fin 73,if flag5_0 i then fp (wit5_0 i) 5=vals5 i
    else vals5 i≠0 ∧ fp (vals5 i) ((q5 i-1)/5)≠1) i
    have eq1 := (by decide +kernel : ∀ i:Fin 73,if flag5_1 i then fp (wit5_1 i) 5=v5_1 i else
      v5_1 i≠0 ∧ fp (v5_1 i) ((q5 i-1)/5)≠1) i
    have eq2 := (by decide +kernel : ∀ i:Fin 73,if flag5_1 i then fp (wit5_2 i) 5=v5_2 i else
      v5_2 i≠0 ∧ fp (v5_2 i) ((q5 i-1)/5)≠1) i
    exact ⟨test _ _ (by decide) eq _ eq0,test _ _ (by decide) eq _ eq1,test _ _
      (by decide) eq _ eq2⟩
/-- **Levels for $p=7$.** The 45 eligible primes up to 2000, in increasing order; the main theorem
shows that they are exactly the eligible primes up to 2000. -/
public def q7 : Fin 45 → ℕ := ![29,43,71,113,127,197,211,239,281,337,379,421,449,463,491,547,
    617,631,659,673,701,743,757,827,883,911,953,967,1009,1051,1093,1163,1289,1303,1373,1429,
      1471,1499,1583,1597,1667,1709,1723,1877,1933]
/-- **Values of $M_1$ at $p=7$.** A table; the main theorem shows
`invariant 7 (q7 i) 1 = vals7 i`. -/
public def vals7 (i : Fin 45) : ZMod (q7 i) := (#[14,30,65,52,28,171,177,130,190,29,157,189,
    426,352,19,522,54,345,604,352,635,292,743,
    54,788,429,824,407,981,171,209,778,1238,17,1361,261,439,189,1307,1118,87,471,1059,197,
    975] : Array ℕ).getD i.val 0
/-- **Values of $M_3$ at $p=7$.** A table; the main theorem shows
`invariant 7 (q7 i) 3 = v7_1 i`. -/
public def v7_1 (i : Fin 45) : ZMod (q7 i) := (#[26,34,35,11,101,16,57,119,260,105,181,190,
    222,221,442,228,42,44,645,549,70,689,139,
    512,283,632,535,693,162,577,19,1081,662,5,32,802,533,622,1022,1278,133,653,57,1074,
    1357] : Array ℕ).getD i.val 0
/-- **Seventh-power flags for $M_1$.** The main theorem shows that `flag7_0 i` is true exactly
when `vals7 i` is a seventh power modulo `q7 i`. -/
public def flag7_0 (i : Fin 45) := (#[false,false,false,false,true,false,false,false,false,
    false,false,false,false,false,
    false,false,false,false,false,false,false,false,false,false,false,true,false,false,
    false,false,false,false,true,false,false,false,false,false,false,false,false,false,
    false,false,false] : Array Bool).getD i.val false
/-- **Seventh-power flags for $M_3$.** The main theorem shows that `flag7_1 i` is true exactly
when `v7_1 i` is a seventh power modulo `q7 i`. -/
public def flag7_1 (i : Fin 45) := (#[false,false,false,false,false,false,false,false,false,
    true,false,false,false,false,
    false,false,false,true,true,false,false,false,false,false,false,false,false,false,
    false,false,false,false,false,true,false,false,false,false,false,false,false,false,
    true,false,false] : Array Bool).getD i.val false
private def wit7_0 (i : Fin 45) : ZMod (q7 i) := (#[0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,66,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,
    0,0,0] : Array ℕ).getD i.val 0
private def wit7_1 (i : Fin 45) : ZMod (q7 i) := (#[0,0,0,0,0,0,0,0,0,109,0,0,0,0,0,0,0,44,50,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,165,0,0,0,0,0,0,
    0,0,72,0,0] : Array ℕ).getD i.val 0
set_option maxHeartbeats 1500000 in
-- Check the congruence and primality of every candidate up to 2000.
private lemma covered7 (N : ℕ) (hn : N ≤ 2000) : eligible 7 N ↔ ∃ i, q7 i = N := by
  constructor
  · rintro ⟨pr,hc⟩
    let t:Fin 286:=⟨N/7,by omega⟩
    have eq : N=7*t.val+1 := by dsimp [t]; omega
    rw [eq] at pr hn ⊢
    exact (by decide +kernel : ∀ t:Fin 286,let n:=7*t.val+1
      n≤2000 → n.Prime → ∃ i,q7 i=n) t hn pr
  · rintro ⟨i,rfl⟩; exact (by decide +kernel : ∀ i,eligible 7 (q7 i)) i
private lemma fact7_1_0 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (0+k.val)
    calcM 7 (q7 i) 1=vals7 i := by decide +kernel
private lemma fact7_1_4 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (4+k.val)
    calcM 7 (q7 i) 1=vals7 i := by decide +kernel
private lemma fact7_1_8 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (8+k.val)
    calcM 7 (q7 i) 1=vals7 i := by decide +kernel
private lemma fact7_1_12 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (12+k.val)
    calcM 7 (q7 i) 1=vals7 i := by decide +kernel
private lemma fact7_1_16 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (16+k.val)
    calcM 7 (q7 i) 1=vals7 i := by decide +kernel
private lemma fact7_1_20 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (20+k.val)
    calcM 7 (q7 i) 1=vals7 i := by decide +kernel
private lemma fact7_1_24 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (24+k.val)
    calcM 7 (q7 i) 1=vals7 i := by decide +kernel
private lemma fact7_1_28 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (28+k.val)
    calcM 7 (q7 i) 1=vals7 i := by decide +kernel
private lemma fact7_1_32 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (32+k.val)
    calcM 7 (q7 i) 1=vals7 i := by decide +kernel
private lemma fact7_1_36 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (36+k.val)
    calcM 7 (q7 i) 1=vals7 i := by decide +kernel
private lemma fact7_1_40 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (40+k.val)
    calcM 7 (q7 i) 1=vals7 i := by decide +kernel
private lemma fact7_1_44 : ∀ k:Fin 1,let i:=Fin.ofNat 45 (44+k.val)
    calcM 7 (q7 i) 1=vals7 i := by decide +kernel
private lemma cert7_1 (i : Fin 45) : calcM 7 (q7 i) 1=vals7 i := by
  by_cases e0:i.val<4
  · let k:Fin 4:=⟨i.val-0,by omega⟩
    have eq : Fin.ofNat 45 (0+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_1_0 k
  by_cases e4:i.val<8
  · let k:Fin 4:=⟨i.val-4,by omega⟩
    have eq : Fin.ofNat 45 (4+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_1_4 k
  by_cases e8:i.val<12
  · let k:Fin 4:=⟨i.val-8,by omega⟩
    have eq : Fin.ofNat 45 (8+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_1_8 k
  by_cases e12:i.val<16
  · let k:Fin 4:=⟨i.val-12,by omega⟩
    have eq : Fin.ofNat 45 (12+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_1_12 k
  by_cases e16:i.val<20
  · let k:Fin 4:=⟨i.val-16,by omega⟩
    have eq : Fin.ofNat 45 (16+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_1_16 k
  by_cases e20:i.val<24
  · let k:Fin 4:=⟨i.val-20,by omega⟩
    have eq : Fin.ofNat 45 (20+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_1_20 k
  by_cases e24:i.val<28
  · let k:Fin 4:=⟨i.val-24,by omega⟩
    have eq : Fin.ofNat 45 (24+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_1_24 k
  by_cases e28:i.val<32
  · let k:Fin 4:=⟨i.val-28,by omega⟩
    have eq : Fin.ofNat 45 (28+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_1_28 k
  by_cases e32:i.val<36
  · let k:Fin 4:=⟨i.val-32,by omega⟩
    have eq : Fin.ofNat 45 (32+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_1_32 k
  by_cases e36:i.val<40
  · let k:Fin 4:=⟨i.val-36,by omega⟩
    have eq : Fin.ofNat 45 (36+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_1_36 k
  by_cases e40:i.val<44
  · let k:Fin 4:=⟨i.val-40,by omega⟩
    have eq : Fin.ofNat 45 (40+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_1_40 k
  let k:Fin 1:=⟨i.val-44,by omega⟩
  have eq : Fin.ofNat 45 (44+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
  exact eq ▸ fact7_1_44 k
private lemma fact7_3_0 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (0+k.val)
    calcM 7 (q7 i) 3=v7_1 i := by decide +kernel
private lemma fact7_3_4 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (4+k.val)
    calcM 7 (q7 i) 3=v7_1 i := by decide +kernel
private lemma fact7_3_8 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (8+k.val)
    calcM 7 (q7 i) 3=v7_1 i := by decide +kernel
private lemma fact7_3_12 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (12+k.val)
    calcM 7 (q7 i) 3=v7_1 i := by decide +kernel
private lemma fact7_3_16 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (16+k.val)
    calcM 7 (q7 i) 3=v7_1 i := by decide +kernel
private lemma fact7_3_20 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (20+k.val)
    calcM 7 (q7 i) 3=v7_1 i := by decide +kernel
private lemma fact7_3_24 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (24+k.val)
    calcM 7 (q7 i) 3=v7_1 i := by decide +kernel
private lemma fact7_3_28 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (28+k.val)
    calcM 7 (q7 i) 3=v7_1 i := by decide +kernel
private lemma fact7_3_32 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (32+k.val)
    calcM 7 (q7 i) 3=v7_1 i := by decide +kernel
private lemma fact7_3_36 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (36+k.val)
    calcM 7 (q7 i) 3=v7_1 i := by decide +kernel
private lemma fact7_3_40 : ∀ k:Fin 4,let i:=Fin.ofNat 45 (40+k.val)
    calcM 7 (q7 i) 3=v7_1 i := by decide +kernel
private lemma fact7_3_44 : ∀ k:Fin 1,let i:=Fin.ofNat 45 (44+k.val)
    calcM 7 (q7 i) 3=v7_1 i := by decide +kernel
private lemma cert7_3 (i : Fin 45) : calcM 7 (q7 i) 3=v7_1 i := by
  by_cases e0:i.val<4
  · let k:Fin 4:=⟨i.val-0,by omega⟩
    have eq : Fin.ofNat 45 (0+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_3_0 k
  by_cases e4:i.val<8
  · let k:Fin 4:=⟨i.val-4,by omega⟩
    have eq : Fin.ofNat 45 (4+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_3_4 k
  by_cases e8:i.val<12
  · let k:Fin 4:=⟨i.val-8,by omega⟩
    have eq : Fin.ofNat 45 (8+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_3_8 k
  by_cases e12:i.val<16
  · let k:Fin 4:=⟨i.val-12,by omega⟩
    have eq : Fin.ofNat 45 (12+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_3_12 k
  by_cases e16:i.val<20
  · let k:Fin 4:=⟨i.val-16,by omega⟩
    have eq : Fin.ofNat 45 (16+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_3_16 k
  by_cases e20:i.val<24
  · let k:Fin 4:=⟨i.val-20,by omega⟩
    have eq : Fin.ofNat 45 (20+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_3_20 k
  by_cases e24:i.val<28
  · let k:Fin 4:=⟨i.val-24,by omega⟩
    have eq : Fin.ofNat 45 (24+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_3_24 k
  by_cases e28:i.val<32
  · let k:Fin 4:=⟨i.val-28,by omega⟩
    have eq : Fin.ofNat 45 (28+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_3_28 k
  by_cases e32:i.val<36
  · let k:Fin 4:=⟨i.val-32,by omega⟩
    have eq : Fin.ofNat 45 (32+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_3_32 k
  by_cases e36:i.val<40
  · let k:Fin 4:=⟨i.val-36,by omega⟩
    have eq : Fin.ofNat 45 (36+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_3_36 k
  by_cases e40:i.val<44
  · let k:Fin 4:=⟨i.val-40,by omega⟩
    have eq : Fin.ofNat 45 (40+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
    exact eq ▸ fact7_3_40 k
  let k:Fin 1:=⟨i.val-44,by omega⟩
  have eq : Fin.ofNat 45 (44+k.val)=i := by apply Fin.ext; dsimp [k,Fin.ofNat]; omega
  exact eq ▸ fact7_3_44 k
set_option maxHeartbeats 1500000 in
-- Verify the two power tests at each eligible prime.
private lemma result7 (i : Fin 45) : invariant 7 (q7 i) 1=vals7 i ∧
    invariant 7 (q7 i) 3=v7_1 i ∧
    (power 7 (q7 i) (vals7 i) ↔ flag7_0 i=true) ∧
    (power 7 (q7 i) (v7_1 i) ↔ flag7_1 i=true) := by
  let pr : Fact (q7 i).Prime := ⟨(by decide +kernel : ∀ i,(q7 i).Prime) i⟩
  have eq := (by decide +kernel : ∀ i,7*((q7 i-1)/7)=q7 i-1) i
  refine ⟨(merelEq ..).trans ?_,?_,?_⟩
  · exact cert7_1 i
  · rw [merelEq]; exact cert7_3 i
  · have eq0 := (by decide +kernel : ∀ i:Fin 45,if flag7_0 i then fp (wit7_0 i) 7=vals7 i
    else vals7 i≠0 ∧ fp (vals7 i) ((q7 i-1)/7)≠1) i
    have eq1 := (by decide +kernel : ∀ i:Fin 45,if flag7_1 i then fp (wit7_1 i) 7=v7_1 i else
      v7_1 i≠0 ∧ fp (v7_1 i) ((q7 i-1)/7)≠1) i
    exact ⟨test _ _ (by decide) eq _ eq0,test _ _ (by decide) eq _ eq1⟩
/-- **Flag counts.** The number of indices $i$ with `f i = a` and `g i = b`. -/
public def counts {m : ℕ} (f g : Fin m → Bool) (a b : Bool) :=
  (Finset.univ.filter fun i => f i=a ∧ g i=b).card
end PersiflageMerel
open PersiflageMerel

/-- **Fifth and seventh power tests for Merel invariants through two thousand.**
Let $p=5$ or $7$ and let $N\le2000$ be prime with $N\equiv1\pmod p$.
For $m=(N-1)/p$ put $M_j=\prod_{k=1}^{p-1}((mk)!)^{k^j}$ in $\mathbb F_N^\times$.
At five test $M_1$ and a root of $a^2+a-1=0$ for being fifth powers. Both roots give
the same answer. The counts for neither, only $M_1$, only the root, and both are
$40,19,9,5$. Both tests hold at $211,281,691,1511,1871$. At seven test $M_1,M_3$
for being seventh powers: the counts are $37,3,5,0$. Only $M_3$ is a seventh power
at $337,631,659,1303,1723$; at 337 the invariants are 29 and 105.

Source: L. Merel, *L'accouplement de Weil entre le sous-groupe de Shimura et le sous-groupe
cuspidal de $J_0(p)$*, J. reine angew. Math. 477 (1996), DOI 10.1515/crll.1996.477.71, §5.2,
Corollaire 6 (also Introduction, Théorème 2, and Corollaire 1 for $q=5$), for $M_1$ and its
$p$-th power criterion; Merel's $p$ and $q$ are $N$ and $p$ here. F. Calegari, *Persiflage: Math
Blog Posts* (a compilation of posts 2012–2024; no version stated),
[§93, “Schaefer and Stubley on class groups”, pp. 189–191](https://www.math.uchicago.edu/~fcale/papers/blog.pdf#page=189)
(post of 29 October 2017), Theorems 93.2 ($p=5$) and 93.3 ($p=7$), for the higher invariants
$M_n$, the two tests and the example $N=337$. As reported there, $M_n$ is due to Lecouturier and
to K. Schaefer and E. Stubley, *Class groups of Kummer extensions via cup products in Galois
cohomology*, Trans. Amer. Math. Soc. 372 (2019), no. 10, 6927–6980 (not read; unverified). -/
public theorem fifth_and_seventh_power_tests_for_merel_invariants_through_two_thousand :
    (∀ N≤2000,eligible 5 N ↔ ∃ i,q5 i=N) ∧ (∀ N≤2000,eligible 7 N ↔ ∃ i,q7 i=N) ∧
    Function.Injective q5 ∧ Function.Injective q7 ∧
    (∀ i:Fin 73,invariant 5 (q5 i) 1=vals5 i ∧ (∀ x:ZMod (q5 i),x^2+x-1=0 ↔ x=v5_1 i ∨ x=v5_2 i) ∧
      (power 5 (q5 i) (vals5 i) ↔ flag5_0 i=true) ∧ (power 5 (q5 i) (v5_1 i) ↔ flag5_1 i=true) ∧
      (power 5 (q5 i) (v5_2 i) ↔ flag5_1 i=true)) ∧
    (∀ i:Fin 45,invariant 7 (q7 i) 1=vals7 i ∧ invariant 7 (q7 i) 3=v7_1 i ∧
      (power 7 (q7 i) (vals7 i) ↔ flag7_0 i=true) ∧ (power 7 (q7 i) (v7_1 i) ↔ flag7_1 i=true)) ∧
    (∀ a b:Bool,counts flag5_0 flag5_1 a b=if a then (if b then 5 else 19) else
      (if b then 9 else 40)) ∧
    (∀ a b:Bool,counts flag7_0 flag7_1 a b=if a then (if b then 0 else 3) else
      (if b then 5 else 37)) ∧
    (∀ i:Fin 73,(flag5_0 i && flag5_1 i)=true ↔ q5 i∈([211,281,691,1511,1871]:List ℕ)) ∧
    (∀ i:Fin 45,(!flag7_0 i && flag7_1 i)=true ↔ q7 i∈([337,631,659,1303,1723]:List ℕ)) ∧
    invariant 7 337 1=29 ∧ invariant 7 337 3=105 := by
  refine ⟨covered5,covered7,?_,?_,result5,result7,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_,?_⟩
  · exact (by decide +kernel : ∀ i j,q5 i=q5 j → i=j)
  · exact (by decide +kernel : ∀ i j,q7 i=q7 j → i=j)
  all_goals rw [merelEq]; decide +kernel
end MetaMathlibExt
