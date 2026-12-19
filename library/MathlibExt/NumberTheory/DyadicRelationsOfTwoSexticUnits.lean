/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SteinSextic
open Polynomial Matrix
public abbrev K := Fin 8
public def n (k : K) := 2^k.val
public abbrev B (k : K) := ZMod (2^(k.val+1))
public noncomputable def poly (k : K) : (B k)[X] := X^6+X+1
public abbrev R (k : K) := AdjoinRoot (poly k)
public noncomputable def x (k : K) : R k := AdjoinRoot.root (poly k)
private lemma mon (k : K) : (poly k).Monic := by unfold poly; monicity; norm_num
private lemma deg (k : K) : (poly k).natDegree=6 := by
  unfold poly; compute_degree; norm_num; exact (by decide +kernel : ∀ k : K, (1 : B k) ≠ 0) k
private abbrev V (k : K) := Fin 6 → B k
private noncomputable def base (k : K) : Module.Basis (Fin 6) (B k) (R k) :=
  (AdjoinRoot.powerBasis' (mon k)).basis.reindex (finCongr (deg k))
private noncomputable def ev {k : K} := (base k).equivFun.symm
private lemma basisEntry (k : K) (i : Fin 6) : base k i=(x k)^i.val := by
  rw [base,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]; rfl
private lemma polyEq (k : K) : x k^6+x k+1=0 := by
  have e := AdjoinRoot.mk_self (f := poly k)
  change AdjoinRoot.mk (poly k) (X^6+X+1)=0 at e
  simpa only [map_add,map_pow,map_one,AdjoinRoot.mk_X,x] using e
private noncomputable abbrev C (k : K) := algebraMap (B k) (R k)
private lemma expr {k : K} (a : V k) : ev a = C k (a 0)+C k (a 1)*x k+C k (a 2)*x k^2+
    C k (a 3)*x k^3+C k (a 4)*x k^4+C k (a 5)*x k^5 := by
  unfold ev; rw [Module.Basis.equivFun_symm_apply]
  simp [basisEntry,Fin.sum_univ_succ,Algebra.smul_def]; ring
private def c0 {k : K} (a b : V k) :=
  a 0*b 0 - a 1*b 5 - a 2*b 4 - a 3*b 3 - a 4*b 2 - a 5*b 1
private def c1 {k : K} (a b : V k) :=
  a 0*b 1 + a 1*b 0 - a 1*b 5 - a 2*b 4 - a 2*b 5 - a 3*b 3 - a 3*b 4 - a 4*b 2 - a 4*b 3 - a
    5*b 1 - a 5*b 2
private def c2 {k : K} (a b : V k) :=
  a 0*b 2 + a 1*b 1 + a 2*b 0 - a 2*b 5 - a 3*b 4 - a 3*b 5 - a 4*b 3 - a 4*b 4 - a 5*b 2 - a 5*b 3
private def c3 {k : K} (a b : V k) :=
  a 0*b 3 + a 1*b 2 + a 2*b 1 + a 3*b 0 - a 3*b 5 - a 4*b 4 - a 4*b 5 - a 5*b 3 - a 5*b 4
private def c4 {k : K} (a b : V k) :=
  a 0*b 4 + a 1*b 3 + a 2*b 2 + a 3*b 1 + a 4*b 0 - a 4*b 5 - a 5*b 4 - a 5*b 5
private def c5 {k : K} (a b : V k) :=
  a 0*b 5 + a 1*b 4 + a 2*b 3 + a 3*b 2 + a 4*b 1 + a 5*b 0 - a 5*b 5
private def times {k : K} (a b : V k) : V k := ![c0 a b, c1 a b, c2 a b, c3 a b, c4 a b, c5 a b]
private lemma correct {k : K} (a b : V k) : ev (times a b)=ev a*ev b := by
  rw [expr,expr,expr]; simp [times,c0,c1,c2,c3,c4,c5,C];
  linear_combination (norm := ring) -(
(AdjoinRoot.of (poly k) (a 1)*AdjoinRoot.of (poly k) (b 5) + AdjoinRoot.of (poly k)
  (a 2)*AdjoinRoot.of (poly k) (b 4) + AdjoinRoot.of (poly k) (a 3)*AdjoinRoot.of (poly k)
    (b 3) + AdjoinRoot.of (poly k) (a 4)*AdjoinRoot.of (poly k) (b 2) + AdjoinRoot.of
      (poly k) (a 5)*AdjoinRoot.of (poly k) (b 1))*x k^0 +
    (AdjoinRoot.of (poly k) (a 2)*AdjoinRoot.of (poly k) (b 5) + AdjoinRoot.of (poly k)
      (a 3)*AdjoinRoot.of (poly k) (b 4) + AdjoinRoot.of (poly k) (a 4)*AdjoinRoot.of
        (poly k) (b 3) + AdjoinRoot.of (poly k) (a 5)*AdjoinRoot.of (poly k) (b 2))*x k^1 +
    (AdjoinRoot.of (poly k) (a 3)*AdjoinRoot.of (poly k) (b 5) + AdjoinRoot.of (poly k)
      (a 4)*AdjoinRoot.of (poly k) (b 4) + AdjoinRoot.of (poly k) (a 5)*AdjoinRoot.of
        (poly k) (b 3))*x k^2 +
    (AdjoinRoot.of (poly k) (a 4)*AdjoinRoot.of (poly k) (b 5) + AdjoinRoot.of (poly k)
      (a 5)*AdjoinRoot.of (poly k) (b 4))*x k^3 +
    (AdjoinRoot.of (poly k) (a 5)*AdjoinRoot.of (poly k) (b 5))*x k^4)*polyEq k
private def oneV (k : K) : V k := ![1,0,0,0,0,0]
private def uV (k : K) : V k := ![0,1,0,0,0,0]
private def vV (k : K) : V k := ![0,1,0,1,0,0]
private def wV (k : K) : V k := ![-9,0,2,-4,6,-8]
private lemma ev1 (k : K) : ev (oneV k)=1 := by rw [expr]; simp [oneV,C]
private lemma evU (k : K) : ev (uV k)=x k := by rw [expr]; simp [uV,C]
private lemma evV (k : K) : ev (vV k)=x k^3+x k := by rw [expr]; simp [vV,C,add_comm]
private def pw {k : K} (a : V k) (j : ℕ) : V k :=
  if h : j=0 then oneV k else
    let b := pw a (j/2)
    let c := times b b
    if j%2=0 then c else times a c
termination_by j
private lemma expEq {k : K} (a : V k) (j : ℕ) : ev (pw a j)=(ev a)^j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [pw]; split
    · subst j; simp [ev1]
    · rename_i hn; have e := ih (j/2) (by omega)
      split
      · rename_i hz; rw [correct,e,← pow_add]; congr 1; omega
      · rename_i hz; rw [correct,correct,e,← pow_add,← pow_succ']; congr 1; omega
private def size (k : K) := 63*n k
private def inv13 (k : K) := times (wV k) (pw (uV k) 13)
private def negV (k : K) : V k := ![-1,0,0,0,0,0]
private lemma evNeg (k : K) : ev (negV k)= -1 := by rw [expr]; simp [negV,C]
private lemma verified (k : K) : inv13 k = vV k ∧ pw (uV k) (size k)=oneV k ∧
    pw (wV k) (n k)=oneV k ∧ pw (uV k) (size k/2) ≠ pw (wV k) (n k/2) ∧
    (∀ p : Fin 8, p.val.Prime → p.val ∣ size k → pw (uV k) (size k/p.val) ≠ oneV k) ∧
    (k.val ≠ 0 → pw (wV k) (n k/2) ≠ oneV k) ∧
    (k.val ≠ 0 → ∀ s t : Bool,
      times (if s then pw (uV k) (size k/2) else oneV k)
        (if t then pw (wV k) (n k/2) else oneV k) ≠ negV k) := by
  fin_cases k <;> decide +kernel
private lemma orders (k : K) : orderOf (ev (uV k)) = size k ∧ orderOf (ev (wV k))=n k := by
  obtain ⟨_,hu,hw,_,pr,prw,_⟩ := verified k
  have pu : (ev (uV k))^(size k)=1 := by rw [←expEq,hu,ev1]
  have pw' : (ev (wV k))^(n k)=1 := by rw [←expEq,hw,ev1]
  constructor
  · apply orderOf_eq_of_pow_and_pow_div_prime pu; intro p hp d
    have b : p<8 := by
      have split := hp.dvd_mul.mp d
      rcases split with h|h
      · have h' : p ∈ Nat.divisors 63 := Nat.mem_divisors.mpr ⟨h,by decide⟩
        have data : Nat.divisors 63 = {1,3,7,9,21,63} := by decide
        rw [data] at h'; simp only [Finset.mem_insert,Finset.mem_singleton] at h'
        rcases h' with h|h|h|h|h|h <;> subst p <;> first | decide | norm_num at hp
      · have h2 := hp.dvd_of_dvd_pow h
        exact (Nat.le_of_dvd (by decide : 0<2) h2).trans_lt (by decide)
    rw [← expEq,← ev1 k]; exact (ev (k := k)).injective.ne (pr ⟨p,b⟩ hp d)
  · apply orderOf_eq_of_pow_and_pow_div_prime pw'; intro p hp d
    have h2 := hp.dvd_of_dvd_pow d
    have p2 := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h2
    have eq : p=2 := p2.resolve_left hp.ne_one; subst p
    have nz : k.val ≠ 0 := by intro h; change 2 ∣ 2^k.val at d; rw [h] at d; norm_num at d
    rw [← expEq,← ev1 k]; exact (ev (k := k)).injective.ne (prw nz)
private lemma upos (k : K) : 0<size k := by dsimp [size,n]; positivity
private lemma wpos (k : K) : 0<n k := by dsimp [n]; positivity
public noncomputable def u (k : K) : (R k)ˣ := (isOfFinOrder_iff_pow_eq_one.mpr
  ⟨size k,upos k,(orders k).1 ▸ pow_orderOf_eq_one (ev (uV k))⟩).unit
public noncomputable def w (k : K) : (R k)ˣ := (isOfFinOrder_iff_pow_eq_one.mpr
  ⟨n k,wpos k,(orders k).2 ▸ pow_orderOf_eq_one (ev (wV k))⟩).unit
public noncomputable def v (k : K) := w k * u k^13
private lemma vval (k : K) : (v k : R k)=x k^3+x k := by
  change ev (wV k)*(ev (uV k))^13=_; rw [← expEq,←correct]; change ev (inv13 k)=_
  rw [(verified k).1,evV]
private lemma ou (k : K) : orderOf (u k)=size k := by
  rw [← orderOf_injective (Units.coeHom _) Units.val_injective]; exact (orders k).1
private lemma ow (k : K) : orderOf (w k)=n k := by
  rw [← orderOf_injective (Units.coeHom _) Units.val_injective]; exact (orders k).2
private lemma halves {G : Type*} [Group G] (g : G) (N : ℕ) (nPos : 0 < N) (ord : orderOf g = N)
    (a : ℤ) (sq : (g ^ a) ^ 2 = 1) : g ^ a = 1 ∨ g ^ a = g ^ (N / 2) := by
  let r : ℤ := a%N
  have eq : g^r=g^a := by dsimp [r]; rw [←ord,zpow_mod_orderOf]
  have zero : 0≤r := Int.emod_nonneg _ (by exact_mod_cast nPos.ne')
  have lt : r<N := Int.emod_lt_of_pos _ (by exact_mod_cast nPos)
  have d : (N : ℤ) ∣ 2*r := by
    rw [← ord,orderOf_dvd_iff_zpow_eq_one,mul_comm,zpow_mul,eq,zpow_ofNat]; exact sq
  by_cases small : 2*r<N
  · have rr := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0≤2*r) small d
    have : r=0 := by omega
    left; rw [← eq,this,zpow_zero]
  · have dvd : (N : ℤ) ∣ 2*r-N := dvd_sub d dvd_rfl
    have rr := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0≤2*r-N) (by omega : 2*r-N<N) dvd
    have : r=((N/2 : ℕ) : ℤ) := by omega
    right; rw [←eq,this,zpow_natCast]
private lemma diffHalf (k : K) : u k^(size k/2) ≠ w k^(n k/2) := by
  intro e; apply (verified k).2.2.2.1; apply (ev (k := k)).injective
  rw [expEq,expEq]; exact congrArg Units.val e
private lemma intersectAux (k : K) (j : ℕ) (a b : ℤ) (eq : u k ^ a = w k ^ b)
    (h : (u k ^ a) ^ (2 ^ j) = 1) : u k ^ a = 1 := by
  induction j generalizing a b with
  | zero => simpa using h
  | succ j ih =>
    have step (v : (R k)ˣ) (c : ℤ) : v^(c*2)=(v^c)^2 := zpow_mul ..
    have he : u k^(a*2)=w k^(b*2) := by rw [step,step,eq]
    have endSq : (u k^(a*2))^(2^j)=1 := by
      rw [step,← pow_mul,Nat.mul_comm 2,←pow_succ]; exact h
    have sq : (u k^a)^2=1 := (step (u k) a) ▸ ih (a*2) (b*2) he endSq
    rcases halves _ _ (upos k) (ou k) a sq with z|hz
    · exact z
    rcases halves _ _ (wpos k) (ow k) b (eq ▸ sq) with z|hw
    · exact eq.trans z
    · exact (diffHalf k (hz.symm.trans (eq.trans hw))).elim
private lemma indep (k : K) (a b : ℤ) : u k^a*w k^b=1 ↔
    (size k : ℤ) ∣ a ∧ (n k : ℤ) ∣ b := by
  have u1 : u k^a=1 ↔ (size k : ℤ) ∣ a := by rw [← ou,orderOf_dvd_iff_zpow_eq_one]
  have w1 : w k^b=1 ↔ (n k : ℤ) ∣ b := by rw [← ow,orderOf_dvd_iff_zpow_eq_one]
  constructor
  · intro h; have eq : u k^a=w k^(-b) := by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h
    have fin : w k^(2^k.val)=1 := by change w k^(n k)=1; rw [←ow,pow_orderOf_eq_one]
    have top : (u k^a)^(2^k.val)=1 := by
      rw [eq,← zpow_natCast,←zpow_mul,mul_comm,zpow_mul,zpow_natCast,fin,one_zpow]
    have h1 := intersectAux k k.val _ _ eq top
    exact ⟨u1.mp h1,w1.mp (by simpa [h1] using h)⟩
  · rintro ⟨a,b⟩; rw [u1.mpr a,w1.mpr b,one_mul]
private lemma rewriteV (k : K) (a b : ℤ) : u k^a*v k^b = u k^(a+13*b)*w k^b := by
  have h : ((u k)^13)^b = u k^((13 : ℤ)*b) := by
    simpa only [zpow_ofNat] using (zpow_mul (u k) (13 : ℤ) b).symm
  rw [v,mul_zpow,h,zpow_add]; simp only [mul_assoc,mul_comm]
private lemma negOff (k : K) (nz : k.val ≠ 0) (a b : ℤ) : u k^a*w k^b ≠ -1 := by
  intro h
  have hh : u k^(a*2)*w k^(b*2)=1 := by
    rw [zpow_mul,zpow_mul,zpow_ofNat,zpow_ofNat,←mul_pow,h]; simp
  obtain ⟨da,db⟩ := (indep k _ _).mp hh
  have ua := ((orderOf_dvd_iff_zpow_eq_one (x := u k)).mp ((ou k).symm ▸ da))
  have wb := ((orderOf_dvd_iff_zpow_eq_one (x := w k)).mp ((ow k).symm ▸ db))
  rw [zpow_mul] at ua wb
  have ver := (verified k).2.2.2.2.2.2 nz
  have exc (s t : Bool) : (if s then u k^(size k/2) else 1)*(if t then w k^(n k/2) else 1) ≠
    -1 := by
    intro e; apply ver s t; apply (ev (k := k)).injective
    rw [correct,evNeg]; cases s <;> cases t <;> simp only [Bool.false_eq_true,ite_false,ite_true,
      expEq,ev1] at * <;> exact congrArg Units.val e
  rcases halves _ _ (upos k) (ou k) a ua with a|a <;>
    rcases halves _ _ (wpos k) (ow k) b wb with b|b
  · rw [a,b] at h; exact exc false false h
  · rw [a,b] at h; exact exc false true h
  · rw [a,b] at h; exact exc true false h
  · rw [a,b] at h; exact exc true true h
public def Signed (k : K) := {z : (R k)ˣ | ∃ (s : Bool) (a b : ℤ),
  z=(if s then -1 else 1)*u k^a*v k^b}
private noncomputable def signedEquiv (k : K) (nz : k.val ≠ 0) :
    Bool × Fin (size k) × Fin (n k) ≃ Signed k := by
  let E (a b : ℤ) := u k^a*w k^b
  have product (a b c d : ℤ) : E a b / E c d = E (a-c) (b-d) := by
    dsimp [E]; rw [mul_div_mul_comm,zpow_sub,zpow_sub,div_eq_mul_inv,div_eq_mul_inv]
  let S (s : Bool) : (R k)ˣ := if s then -1 else 1
  let φ (i : Bool × Fin (size k) × Fin (n k)) : Signed k :=
    ⟨S i.1 * E i.2.1.val i.2.2.val, i.1, (i.2.1.val : ℤ)-13*i.2.2.val,i.2.2.val,by
      rw [mul_assoc,rewriteV]; simp [E,S]⟩
  apply Equiv.ofBijective φ; constructor
  · rintro ⟨s,a,b⟩ ⟨t,c,d⟩ eq
    have e := congrArg Subtype.val eq
    change S s * E a.val b.val = S t * E c.val d.val at e
    have sign : s=t := by
      by_contra ne; have ms : S t / S s = -1 := by cases s <;> cases t <;> simp_all [S]
      have q : E a.val b.val / E c.val d.val = S t / S s := by
        apply div_eq_div_iff_mul_eq_mul.mpr; simpa [mul_comm] using e
      rw [product,ms] at q; exact negOff k nz _ _ q
    subst t; have e' := mul_left_cancel e
    have q : E ((a.val:ℤ)-c.val) ((b.val:ℤ)-d.val)=1 := by rw [←product,e',div_self']
    obtain ⟨da,db⟩ := (indep k _ _).mp q
    have same {N : ℕ} (i j : Fin N) (h : (N:ℤ) ∣ (i.val:ℤ)-j.val) : i=j := by
      have eq := Int.modEq_iff_dvd.mpr h; change (j.val:ℤ)%N=(i.val:ℤ)%N at eq
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt),
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)] at eq
      exact Fin.ext (by exact_mod_cast eq.symm)
    obtain rfl := same a c da; obtain rfl := same b d db; rfl
  · rintro ⟨z,s,a,b,rfl⟩
    let rr (N : ℕ) (hN : 0<N) (c : ℤ) : Fin N :=
      ⟨(c%N).toNat,by have := Int.emod_lt_of_pos c (by exact_mod_cast hN : (0:ℤ)<N); omega⟩
    have rrval (N : ℕ) (hN : 0<N) (c : ℤ) : ((rr N hN c).val : ℤ)=c%N := by
      dsimp [rr]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hN.ne'))
    refine ⟨⟨s,rr _ (upos k) (a+13*b),rr _ (wpos k) b⟩,Subtype.ext ?_⟩
    change S s * (u k^(_ : ℤ)*w k^(_ : ℤ))=S s*u k^a*v k^b
    rw [rrval,rrval,←ou,←ow,zpow_mod_orderOf,
      zpow_mod_orderOf,mul_assoc,rewriteV] <;> first | exact upos k | exact wpos k
end SteinSextic
open SteinSextic

/-- **Relations of $X$ and $X^3+X$ in $(\mathbb Z/2^k\mathbb Z)[X]/(X^6+X+1)$.**
For $1≤k≤8$, in the ring $(\mathbb Z/2^k\mathbb Z)[X]/(X^6+X+1)$ the elements $u=X$ and
$v=X^3+X$ are units; put $n=2^{k-1}$. For integers $a,b$, the equality $u^a v^b=1$ holds
exactly when $n$ divides $b$ and $63n$ divides $a+13b$. The units $u$ and $vu^{-13}$ have
orders $63n$ and $n$. For $k≥2$ the units $\pm u^a v^b$, with $a,b$ integers, form a set of
$2\cdot 63n\cdot n$ elements, so adjoining $-1$ doubles the group; at $k=8$ this set has
$2064384$ elements. At $k=1$ one has $-1=1$, so adjoining $-1$ adds nothing.

Source: William Stein, *Algebraic Number Theory, a Computational Approach*,
[§8.2.2, p. 95](https://wstein.org/books/ant/ant.pdf#page=95).
Stein computes that the field defined by $X^6+X+1$ has signature $(0,3)$ and that $a$ and
$a^3+a$, together with $-1$, generate its unit group. Their finite relations and the role
of the sign at each dyadic modulus are derived here. -/
public theorem dyadic_relations_of_two_units_in_a_totally_complex_sextic_order :
    (∀ k : K, (u k : R k)=x k ∧ (v k : R k)=x k^3+x k ∧
      orderOf (u k)=63*n k ∧ orderOf (w k)=n k) ∧
    (∀ (k : K) (a b : ℤ), u k^a*v k^b=1 ↔ (n k : ℤ) ∣ b ∧ (63*(n k : ℤ)) ∣ a+13*b) ∧
    (∀ k : K, k.val ≠ 0 → Nat.card (Signed k)=2*(63*n k)*(n k)) ∧
    Nat.card (Signed 7)=2064384 ∧ (-1 : R 0)=1 := by
  have card (k : K) (nz : k.val ≠ 0) : Nat.card (Signed k)=2*(63*n k)*n k := by
    rw [← Nat.card_congr (signedEquiv k nz),Nat.card_prod,Nat.card_prod]; simp [size,mul_assoc]
  refine ⟨fun k => ⟨evU k,vval k,ou k,ow k⟩,?_,card,card 7 (by decide),?_⟩
  · intro k a b; rw [rewriteV,indep]; dsimp [size]; tauto
  · rw [← evNeg,←ev1]; apply (ev (k := 0)).congr_arg; decide +kernel
end MetaMathlibExt
