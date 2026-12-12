/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # Dyadic binomial roots and the first omitted term at power-of-two cutoffs -/

namespace MetaMathlibExt
open Finset Filter Topology Polynomial
private abbrev K := ℚ_[2]
private noncomputable abbrev t (u x : K) (n : ℕ) := Ring.choose u n*x^n
private noncomputable abbrev s (h : ℕ) : K := (2^h:K)⁻¹
private lemma np : ‖(2:K)‖=(2:ℝ)⁻¹ := by simpa [one_div] using Padic.norm_p (p:=2)
private lemma prod (n : ℕ) (x : K) : Ring.choose x n*(n.factorial:K)=∏ j∈range n,(x-j) := by
  rw [Ring.choose_eq_smul,smul_eq_mul,mul_comm,← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr
      n.factorial_ne_zero),one_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right,smeval_mul,prod_range_succ,ih];simp [smeval_sub,smeval_X,
        smeval_natCast]
private lemma ns (h : ℕ) : ‖s h‖=(2:ℝ)^h := by rw [s,norm_inv,norm_pow,np,inv_pow,inv_inv]
private lemma major (u x : K) (h n : ℕ) (U : ‖u‖ ≤ (2 : ℝ) ^ h)
    (X : ‖x‖ ≤ (2 : ℝ) ^ (-(h : ℤ) - 2)) :
    ‖t u x n‖≤((2:ℝ)⁻¹)^n := by
  have D := congrArg norm (prod n u);rw [norm_mul,norm_prod] at D
  have f (j : ℕ) : ‖u-(j:K)‖≤(2:ℝ)^h := by
    rw [sub_eq_add_neg]; apply (IsUltrametricDist.norm_add_le_max ..).trans;rw [norm_neg]
    have N : ‖(j:K)‖≤1 := by exact_mod_cast Padic.norm_int_le_one (p:=2) (j:ℤ)
    exact max_le U (N.trans (one_le_pow₀ (by norm_num)))
  have A : ‖Ring.choose u n‖*‖(n.factorial:K)‖≤((2:ℝ)^h)^n := by
    rw [D];calc
      _ ≤ ∏ _j∈range n,(2:ℝ)^h := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ f j)
      _ = _ := by simp
  have V : ‖(n.factorial:K)‖=(2:ℝ)^(-(multiplicity 2 n.factorial:ℤ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr n.factorial_ne_zero),
        Padic.valuation_natCast];rfl
  have A' : ‖Ring.choose u n‖≤(2:ℝ)^((h:ℤ)*n+multiplicity 2 n.factorial) := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0<(2:ℝ)^(-(multiplicity 2 n.factorial:ℤ)))).mp
    rw [← zpow_add₀ (by norm_num : (2:ℝ)≠0),add_neg_cancel_right,← V];simpa only [zpow_mul,
        zpow_natCast] using A
  rw [t,norm_mul,norm_pow];apply (mul_le_mul A' (pow_le_pow_left₀ (norm_nonneg _) X n)
      (by positivity) (by positivity)).trans
  rw [← zpow_natCast ((2:ℝ)^(-(h:ℤ)-2)) n,← zpow_mul,← zpow_add₀ (by norm_num : (2:ℝ)≠0),inv_pow,
      ← zpow_natCast (2:ℝ) n,← zpow_neg]
  apply zpow_le_zpow_right₀ (by norm_num);have B : (multiplicity 2 n.factorial:ℤ)≤(n:ℤ) :=
      by exact_mod_cast multiplicity_factorial_le (p:=2) n
  nlinarith only [B]
private lemma nc (h n : ℕ) (H : 0 < h) : ‖Ring.choose (s h) n‖ =
    (2 : ℝ) ^ ((h : ℤ) * n + multiplicity 2 n.factorial) := by
  have E := congrArg norm (prod n (s h));rw [norm_mul,norm_prod] at E
  have C (j : ℕ) : ‖s h-(j:K)‖=(2:ℝ)^h := by
    have z : ‖(j:K)‖≤1 := by exact_mod_cast Padic.norm_int_le_one (p:=2) (j:ℤ)
    have l : ‖(j:K)‖<‖s h‖ := by rw [ns];exact z.trans_lt (one_lt_pow₀ (by norm_num) H.ne')
    rw [sub_eq_add_neg,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [norm_neg];exact l.ne'),norm_neg,max_eq_left l.le,ns]
  simp_rw [C] at E;rw [prod_const,card_range] at E
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr n.factorial_ne_zero),
      Padic.valuation_natCast] at E
  apply (mul_left_inj' (by positivity : (2:ℝ)^(-(multiplicity 2 n.factorial:ℤ))≠0)).mp
  rw [← zpow_add₀ (by norm_num : (2:ℝ)≠0),
      add_neg_cancel_right];norm_num only [Nat.cast_ofNat] at E;simpa only [zpow_mul,
      zpow_natCast] using E
private lemma norms (u x : K) (h : ℕ) (U : ‖u‖ ≤ (2 : ℝ) ^ h)
    (X : ‖x‖ ≤ (2 : ℝ) ^ (-(h : ℤ) - 2)) : Summable (fun n : ℕ ↦ ‖t u x n‖) :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num)).of_nonneg_of_le (fun n ↦
      norm_nonneg _) (fun n ↦ major u x h n U X)
private lemma fac (k : ℕ) : multiplicity 2 (2^k).factorial+1=2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',multiplicity_factorial_mul];omega
private lemma shellTerm (h n : ℕ) (H : 0 < h) (x : K) (X : ‖x‖ = (2 : ℝ) ^ (-(h : ℤ) - 2)) :
    ‖t (s h) x n‖=(2:ℝ)^((multiplicity 2 n.factorial:ℤ)-2*n) := by
  rw [t,norm_mul,norm_pow,nc _ _ H,X,← zpow_natCast ((2:ℝ)^(-(h:ℤ)-2)) n,← zpow_mul,← zpow_add₀
      (by norm_num : (2:ℝ)≠0)];congr 1;ring
private lemma tail (h k : ℕ) (H : 0 < h) (x : K) (X : ‖x‖ = (2 : ℝ) ^ (-(h : ℤ) - 2)) :
    let f := t (s h) x; ‖(∑' n,f n)-∑ n∈range (2^k),f n‖=(2:ℝ)^(-((2^k:ℕ):ℤ)-1) := by
  intro f;let N : ℕ := 2^k;have ne : N≠0 := by positivity
  have A : ‖f N‖=(2:ℝ)^(-(N:ℤ)-1) := by
    change ‖t (s h) x N‖=_;rw [shellTerm h N H x X];congr 1;have B :=
        fac k;change multiplicity 2 N.factorial+1=N at B;omega
  have B (i : ℕ) : ‖f (i+(N+1))‖≤(2:ℝ)^(-(N:ℤ)-2) := by
    change ‖t (s h) x (i+(N+1))‖≤(2:ℝ)^(-(N:ℤ)-2)
    rw [shellTerm h _ H x X];apply zpow_le_zpow_right₀ (by norm_num)
    have Hn : i+(N+1)≠0 := Nat.ne_of_gt (Nat.add_pos_right i (Nat.succ_pos N))
    have L := multiplicity_factorial_lt_of_ne_zero 2 Hn
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one];omega
  have M := (norms _ x h (ns h).le X.le).of_norm
  have R := (IsUltrametricDist.norm_tsum_le (fun i ↦ f (i+(N+1)))).trans (ciSup_le B)
  have L : ‖∑' i,f (i+(N+1))‖<‖f N‖ := by
    rw [A];exact R.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by omega))
  have E := M.sum_add_tsum_nat_add (N+1);change _+_=∑' i,f i at E;rw [sum_range_succ] at E
  have eq : (∑' i,f i)-∑ j∈range N,f j=f N+∑' i,f (i+(N+1)) := by rw [← E];abel
  rw [eq,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm L.ne',max_eq_left L.le,A]
private lemma domain (h : ℕ) (H : 0 < h) (x : K) : Summable (t (s h) x) ↔
    ‖x‖ ≤ (2 : ℝ) ^ (-(h : ℤ) - 2) := by
  refine ⟨?_,fun X ↦ (norms _ _ _ (ns h).le X).of_norm⟩; intro T;by_contra! L
  have nz : x≠0 := by
    rintro rfl;rw [norm_zero] at L;exact (zpow_pos (by norm_num : (0:ℝ)<2) _).not_gt L
  have V := Padic.norm_eq_zpow_neg_valuation nz; change ‖x‖=(2:ℝ)^(-x.valuation) at V
  rw [V] at L;have a := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp L
  have K (k : ℕ) : (2:ℝ)⁻¹≤‖t (s h) x (2^k)‖ := by
    rw [t,norm_mul,norm_pow,nc _ _ H,V,← zpow_natCast ((2:ℝ)^(-x.valuation)),← zpow_mul,
        ← zpow_add₀ (by norm_num : (2:ℝ)≠0),← zpow_neg_one];apply zpow_le_zpow_right₀ (by norm_num)
    have F := fac k;have A : x.valuation≤(h:ℤ)+1 := by omega
    have e := mul_le_mul_of_nonneg_right A (by positivity : (0:ℤ)≤(2^k:ℕ));push_cast at *;nlinarith
  have Z := (T.tendsto_atTop_zero.norm.comp (tendsto_pow_atTop_atTop_of_one_lt
      (by decide : 1<(2:ℕ))));rw [norm_zero] at Z
  have e := (tendsto_order.mp Z).2 (2:ℝ)⁻¹ (by norm_num);obtain ⟨n,N⟩ := eventually_atTop.mp
      e;exact (K n).not_gt (N n le_rfl)
private lemma square (h : ℕ) (x : K) (X : ‖x‖ ≤ (2 : ℝ) ^ (-(h : ℤ) - 2)) :
    (∑' n,t (s h+s h) x n)=(∑' n,t (s h) x n)^2 := by
  have M := norms _ _ _ (ns h).le X;rw [pow_two];apply HasSum.tsum_eq
  refine (hasSum_sum_range_mul_of_summable_norm M M).congr_fun ?_;intro n
  rw [t,Ring.add_choose_eq n (Commute.all ..),Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_mul];apply sum_congr rfl;intro k K
  have E : k+(n-k)=n := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp K));simp only [t]
  calc _=(Ring.choose (s h) k*Ring.choose (s h) (n-k))*(x^k*x^(n-k)) := by rw [← pow_add,E]
       _=_ := by ring
private lemma root (h : ℕ) (x : K) (X : ‖x‖ ≤ (2 : ℝ) ^ (-(h : ℤ) - 2)) : (∑' n,
    t (s h) x n) ^ (2 ^ h) = 1 + x := by
  induction h with
  | zero =>
    have zero (n : ℕ) : t (s 0) x (n+2)=0 := by
      rw [t,show s 0=((1:ℕ):K) by simp [s],Ring.choose_natCast,Nat.choose_eq_zero_of_lt
          (by omega)];simp
    have T : HasSum (fun n : ℕ ↦ t (s 0) x (n+2)) 0 := by simp only [zero];exact hasSum_zero
    simpa [s,t,Finset.sum_range_succ] using T.sum_range_add.tsum_eq
  | succ h ih =>
    have L : ‖x‖≤(2:ℝ)^(-(h:ℤ)-2) := X.trans (zpow_le_zpow_right₀ (by norm_num)
        (by push_cast;omega))
    have E : s (h+1)+s (h+1)=s h := by dsimp [s];rw [pow_succ];field_simp;ring
    rw [pow_succ',pow_mul,← square _ _ X,E];exact ih L
private lemma liftSq (a : K) (A : ‖a - 1‖ ≤ (4 : ℝ)⁻¹) : ‖a ^ 2 - 1‖ = ‖a - 1‖/2 := by
  have L : ‖a-1‖<‖(2:K)‖ := A.trans_lt (by rw [np];norm_num)
  have P : ‖a+1‖=‖(2:K)‖ := by
    rw [show a+1=(a-1)+2 by ring,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm L.ne,
        max_eq_right L.le]
  rw [show a^2-1=(a-1)*(a+1) by ring,norm_mul,P,np];ring
private lemma uniqueSq (a b : K) (A : ‖a - 1‖ ≤ (4 : ℝ)⁻¹) (B : ‖b - 1‖ ≤ (4 : ℝ)⁻¹) (e : a ^ 2 =
    b ^ 2) : a = b := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with v|v
  · exact v
  · have H := (IsUltrametricDist.norm_add_le_max (a-1) (b-1)).trans
        (max_le A B);rw [show (a-1)+(b-1)= -2 by rw [v];ring,norm_neg,np] at H;norm_num at H
private lemma uniq (h : ℕ) (a b : K) (A : ‖a - 1‖ ≤ (4 : ℝ)⁻¹) (B : ‖b - 1‖ ≤ (4 : ℝ)⁻¹)
    (e : a ^ (2 ^ h) = b ^ (2 ^ h)) : a = b := by
  induction h generalizing a b with
  | zero => simpa using e
  | succ h ih =>
    apply uniqueSq a b A B;apply ih
    · rw [liftSq _ A];linarith [norm_nonneg (a-1)]
    · rw [liftSq _ B];linarith [norm_nonneg (b-1)]
    · rwa [pow_succ',pow_mul,pow_mul] at e
private lemma near (h : ℕ) (x : K) (X : ‖x‖ ≤ (2 : ℝ) ^ (-(h : ℤ) - 2)) : ‖(∑' n,
    t (s h) x n) - 1‖ ≤ (4 : ℝ)⁻¹ := by
  have M := (norms _ x h (ns h).le X).of_norm
  have E := M.sum_add_tsum_nat_add 1;rw [Finset.sum_range_one,show t (s h) x 0=1 by simp [t]] at E
  rw [← E,add_sub_cancel_left];apply
      (IsUltrametricDist.norm_tsum_le _).trans;apply ciSup_le;intro i;cases i with
  | zero =>
    simp only [zero_add,t,Ring.choose_one_right,pow_one,norm_mul,
        ns];apply (mul_le_mul_of_nonneg_left X (by positivity)).trans_eq;rw [← zpow_natCast,
        ← zpow_add₀ (by norm_num : (2:ℝ)≠0),show (h:ℤ)+(-h-2)= -2 by ring];norm_num
  | succ i =>
    apply (major _ _ h _ (ns h).le X).trans
    have P : ((2:ℝ)⁻¹)^(i+1+1)≤((2:ℝ)⁻¹)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by omega)
    exact P.trans_eq (by norm_num)
private lemma negThree (h : ℕ) : ‖(-3:K)^(2^h)-1‖=(2:ℝ)^(-(h:ℤ)-2) := by
  induction h with
  | zero =>
    norm_num only [pow_zero,pow_one,Nat.cast_zero,neg_zero,
        zero_sub];rw [show (-4:K)= -(2^2) by ring,norm_neg,norm_pow,np];norm_num
  | succ h ih =>
    have L : (2:ℝ)^(-(h:ℤ)-2)≤4⁻¹ := by
      convert zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2) (by omega : -(h:ℤ)-2≤ -2) using 1
      norm_num
    rw [pow_succ,pow_mul,liftSq _ (ih.le.trans L),ih,Nat.cast_succ]
    rw [show -((h:ℤ)+1)-2=(-h-2)+(-1) by ring,zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_neg_one]
    ring

/-- **Sharp truncation errors for the dyadic binomial inverse to every two-power.**
The binomial series of exponent $2^{-h}$, for $h\ge1$, converges exactly on $2^{h+2}ℤ₂$.
It gives the unique $2^h$-th root of $1+x$ congruent to one modulo four. On the outer
shell the error from omitting all degrees $n\ge 2^k$ has valuation exactly $2^k+1$.

Source: K. Conrad, [*Infinite series in p-adic fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf),
Remark 9.7, p. 35. The inverse tower and the exact error formula are derived here. -/
public theorem sharp_truncation_errors_for_the_dyadic_binomial_inverse_to_every_two_power
    (h : ℕ) (H : 0 < h) :
    let f (x : ℚ_[2]) (n : ℕ) := Ring.choose (2^h:ℚ_[2])⁻¹ n*x^n
    (∀ x, Summable (f x) ↔ ‖x‖≤(2:ℝ)^(-(h:ℤ)-2)) ∧
      (∀ x, ‖x‖≤(2:ℝ)^(-(h:ℤ)-2) → ∀ y : ℚ_[2],
        (y^(2^h)=1+x ∧ ‖y-1‖≤(4:ℝ)⁻¹) ↔ y=∑' n,f x n) ∧
      (∀ x, ‖x‖=(2:ℝ)^(-(h:ℤ)-2) → ∀ k : ℕ,
        ‖(∑' n,f x n)-∑ n∈range (2^k),f x n‖=(2:ℝ)^(-((2^k:ℕ):ℤ)-1)) ∧
      (∑' n,f ((3:ℚ_[2])^(2^h)-1) n)= -3 := by
  intro f; have R (x : K) (X : ‖x‖≤(2:ℝ)^(-(h:ℤ)-2)) (y : K) :
      (y^(2^h)=1+x ∧ ‖y-1‖≤(4:ℝ)⁻¹) ↔ y=∑' n,f x n := by
    have N := near h x X;have E := root h x X
    exact ⟨fun ⟨p,q⟩ ↦ uniq h _ _ q N (p.trans E.symm),fun T ↦ T ▸ ⟨E,N⟩⟩
  refine ⟨domain h H,R,fun x X k ↦ tail h k H x X,?_⟩
  have Q : Even (2^h) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero H.ne'
    exact ⟨2^j,by rw [pow_succ];ring⟩
  have E := Q.neg_pow (3:K); have L := negThree h;rw [E] at L
  apply Eq.symm;apply (R _ L.le _).mp;refine ⟨by rw [E];ring,?_⟩;have J :=
      negThree 0;convert J.le using 1 <;> norm_num

end MetaMathlibExt
