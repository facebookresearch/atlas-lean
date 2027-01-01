/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Bias-uniform work penalty for restarting silent homogeneous blocks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, iid-bit sources and Definition 6.1, pp. 167–168. Vadhan describes pair extraction under
unknown iid-bit bias. The sharp relative cost of restarting versus multilevel silent-block
recycling is proved here.
-/

@[expose] public section

namespace MathlibExt.Probability.HomogeneousAbortRecycling

/-- **Expected work with independent restarts after a finite number of recycling levels.**
For all real $u,v,c$, `work 0 u v c` is the `tsum` $\sum_j (u+v)^j c$. It equals
$c/(1-(u+v))$ when $|u+v|<1$ and is $0$ when $|u+v|\ge 1$, because a non-summable `tsum`
is $0$. Also `work (k+1) u v c = work k (u^2) (v^2) ((1+u+v) c)`. In the intended model a
base round costs $c$ on average and has two distinct silent outcomes with probabilities
$u,v$; all other outcomes terminate. One recycling level runs a second independent round
only after silence: two different silent types then terminate, and only two silences of
the same type stay silent. After the given number $k$ of levels, the scheme restarts
independently after each remaining silence. For probabilities $u,v$ the value is the
expected work of this scheme whenever $u^{2^k}+v^{2^k}<1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, iid-bit sources and Definition 6.1, pp. 167–168. Vadhan describes pair extraction for iid
bits of unknown bias. This expected-work function for recursively recycling two silent types is
defined here. -/
noncomputable def work : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, u, v, c => ∑' j : ℕ, (u+v)^j*c
  | k+1, u, v, c => work k (u^2) (v^2) ((1+u+v)*c)

/-- **Reference cost ratio for doubling homogeneous silent blocks at the fair bias.**
For every $n$, `factor k n` is the product of $(4^m-2)/(4^m-4)$ over
$m=n,2n,\ldots,2^{k-1}n$, one factor per extra recycling level; it is $1$ when $k=0$.
For $n=1$ and $k\ge 1$ the first factor divides by zero, so the value is $0$ by the
convention $x/0=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, iid-bit sources and Definition 6.1, pp. 167–168. Vadhan considers unknown iid-bit bias.
This finite-depth reference factor is defined here. -/
noncomputable def factor : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k+1, n => (((4:ℝ)^n-2)/(4^n-4))*factor k (2*n)

private theorem mass {p q : ℝ} (pp : 0 < p) (qp : 0 < q) (sum : p + q = 1) (n : ℕ) (two : 2 ≤ n) :
    p^n+q^n<1 := by
  have pl : p<1 := by linarith
  have ql : q<1 := by linarith
  have h (x : ℝ) (pos : 0<x) (lt : x<1) : x^n<x := by
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le two; rw [e,pow_add]
    have z : x^k≤1 := pow_le_one₀ pos.le lt.le
    nlinarith only [mul_le_mul_of_nonneg_left z (sq_nonneg x),mul_pos pos (sub_pos.mpr lt)]
  linarith only [h _ pp pl,h _ qp ql,sum]

private theorem four (n : ℕ) (two : 2 ≤ n) : 16 ≤ (4 : ℝ) ^ n := by
  calc (16:ℝ) = 4^2 := by norm_num
       _ ≤ _ := pow_le_pow_right₀ (by norm_num) two

-- Pair the complementary mixed terms without enumerating the binomial coefficients.
private theorem cross {p q : ℝ} (pp : 0 < p) (qp : 0 < q) (sum : p + q = 1) (m : ℕ) :
    ((4:ℝ)^(m+1)-2)*(p*q)^(m+1) ≤ 1-p^(2*(m+1))-q^(2*(m+1)) := by
  have t := mul_pos pp qp
  have am : 4*(p*q)≤1 := by nlinarith only [sq_nonneg (p-q),congrArg (fun x : ℝ ↦ x^2) sum]
  induction m with
  | zero => norm_num; nlinarith only [congrArg (fun x : ℝ ↦ x^2) sum]
  | succ m ih =>
    let n := m+1
    have f : 0≤(4:ℝ)^n-2 := by
      dsimp [n]; rw [pow_succ]; nlinarith only [one_le_pow₀ (n := m) (by norm_num : (1:ℝ)≤4)]
    have a := mul_le_mul_of_nonneg_right am (mul_nonneg f (pow_nonneg t.le n))
    have x := sq_nonneg (p^n*q-q^n*p)
    have y := mul_nonneg (sq_nonneg (p^n-q^n)) (show 0≤2*p*q by positivity)
    change ((4:ℝ)^n-2)*(p*q)^n ≤ 1-p^(2*n)-q^(2*n) at ih
    change ((4:ℝ)^(n+1)-2)*(p*q)^(n+1) ≤ 1-p^(2*(n+1))-q^(2*(n+1))
    rw [pow_succ (4:ℝ) n,pow_succ (p*q) n,show 2*(n+1)=n*2+2 by omega,
      pow_add p (n*2) 2,pow_add q (n*2) 2]
    rw [Nat.mul_comm 2 n,pow_mul,pow_mul q] at ih
    rw [pow_mul p n 2,pow_mul q n 2]; rw [mul_pow] at a ih ⊢
    have h₁ := congrArg (fun z : ℝ ↦ (p^n)^2*z^2) sum
    have h₂ := congrArg (fun z : ℝ ↦ (q^n)^2*z^2) sum
    nlinarith only [ih,a,x,y,h₁,h₂]

private theorem stepBound {p q : ℝ} (pp : 0 < p) (qp : 0 < q) (sum : p + q = 1) (n : ℕ) (two :
    2 ≤ n) :
    let gain := (1-(p^n)^2-(q^n)^2)/(1-(p^n+q^n)^2)
    gain≤((4:ℝ)^n-2)/(4^n-4) ∧ (gain=((4:ℝ)^n-2)/(4^n-4) ↔ p=q) := by
  intro gain
  have s := mass pp qp sum n two
  have U : 0<1-(p^n+q^n)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr s) (show 0<1+(p^n+q^n) by positivity)]
  have F := four n two; have V : 0<(4:ℝ)^n-4 := by linarith
  obtain ⟨m,em⟩ := Nat.exists_eq_add_of_le two
  have eqn : n=m+1+1 := by omega
  have base := cross pp qp sum (m+1); rw [←eqn,Nat.mul_comm 2 n,pow_mul,pow_mul q,mul_pow] at base
  have cmp : gain≤((4:ℝ)^n-2)/(4^n-4) := by
    dsimp [gain]; apply (div_le_div_iff₀ U V).mpr
    nlinarith only [base]
  refine ⟨cmp,?_,?_⟩
  · intro exactGain; by_contra ne
    let h := m+1
    have t := mul_pos pp qp
    have strict : 4*(p*q)<1 := by
      nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne),congrArg (fun z : ℝ ↦ z^2) sum]
    have pos4 : 0<(4:ℝ)^h-2 := by
      dsimp [h]
      rw [pow_succ]
      nlinarith only [one_le_pow₀ (n := m) (by norm_num : (1:ℝ)≤4)]
    have a := mul_lt_mul_of_pos_right strict (mul_pos pos4 (pow_pos t h))
    have prev := cross pp qp sum m
    change ((4:ℝ)^h-2)*(p*q)^h ≤ 1-p^(2*h)-q^(2*h) at prev
    rw [Nat.mul_comm 2 h,pow_mul,pow_mul q,mul_pow] at prev
    have x := sq_nonneg (p^h*q-q^h*p)
    have y := mul_nonneg (sq_nonneg (p^h-q^h)) (show 0≤2*p*q by positivity)
    have h₁ := congrArg (fun z : ℝ ↦ (p^h)^2*z^2) sum
    have h₂ := congrArg (fun z : ℝ ↦ (q^h)^2*z^2) sum
    have e := (div_eq_div_iff U.ne' V.ne').mp exactGain
    change n=h+1 at eqn; rw [eqn] at e
    simp only [pow_succ p h,pow_succ q h,pow_succ (4:ℝ) h] at e
    rw [mul_pow] at a
    nlinarith only [a,prev,x,y,h₁,h₂,e]
  · rintro rfl; have half : p=1/2 := by linarith
    apply (div_eq_div_iff U.ne' V.ne').mpr
    rw [half,one_div_pow]
    have h : (4:ℝ)^n=((2:ℝ)^n)^2 := by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
    rw [h]; field_simp; ring

/-- **A fair coin uniquely maximizes the relative work saved by deeper silent-block recycling.**
Fix a block length $n≥2$, positive mean round work, and an iid coin with head probability
strictly between zero and one. Only the all-head and all-tail records are silent. Compare
independent restart at this cutoff to any positive finite number of recycling levels.
The ratio of their expected costs is at most the reference product, with equality exactly
at head probability one half; for every other bias the ratio is strictly below the
reference product. Uniformly in the number of extra levels,
multiplying the reference product by $1-4/4^n$ gives at most one. The base round need not
read all $n$ bits on successful paths; the same base mean work is used for both costs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, iid-bit sources and Definition 6.1, pp. 167–168. Vadhan describes von Neumann's pair rule
on iid bits of unknown bias. The sharp multilevel relative-work bound for recycling silent
homogeneous blocks is proved here. -/
theorem worst (n k : ℕ) (two : 2 ≤ n) (depth : 0 < k) (p c : ℝ) (pp : 0 < p) (pl : p < 1) (cp :
    0 < c) :
    let rel := work 0 (p^n) ((1-p)^n) c / work k (p^n) ((1-p)^n) c
    rel≤factor k n ∧ (rel=factor k n ↔ p=1/2) ∧ (1-4/(4:ℝ)^n)*factor k n≤1 := by
  let q := 1-p; have qp : 0<q := sub_pos.mpr pl; have sum : p+q=1 := by dsimp [q]; ring
  let gain := fun n : ℕ ↦ (1-(p^n)^2-(q^n)^2)/(1-(p^n+q^n)^2)
  have form (n) (h : 2≤n) (k) (c : ℝ) (cc : 0<c) : 0<work k (p^n) (q^n) c := by
    induction k generalizing n c with
    | zero =>
      dsimp only [work]
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (mass pp qp sum n h)]
      positivity [sub_pos.mpr (mass pp qp sum n h)]
    | succ k ih =>
      rw [work, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]
      apply ih _ (by omega) _ (by positivity)
  have base (n) (h : 2≤n) (c : ℝ) : work 0 (p^n) (q^n) c=c/(1-p^n-q^n) := by
    dsimp only [work]
    rw [tsum_mul_right,tsum_geometric_of_lt_one (by positivity) (mass pp qp sum n h)]
    rw [show 1-(p^n+q^n)=1-p^n-q^n by ring,div_eq_mul_inv,mul_comm]
  have recu (n) (h : 2≤n) (k) (c : ℝ) (cc : 0<c) :
      work 0 (p^n) (q^n) c / work (k+1) (p^n) (q^n) c = gain n *
        (work 0 (p^(2*n)) (q^(2*n)) ((1+p^n+q^n)*c) /
          work k (p^(2*n)) (q^(2*n)) ((1+p^n+q^n)*c)) := by
    have next : work (k+1) (p^n) (q^n) c =
        work k (p^(2*n)) (q^(2*n)) ((1+p^n+q^n)*c) := by
      change work k ((p^n)^2) ((q^n)^2) _ = _
      rw [Nat.mul_comm 2 n,pow_mul p n 2,pow_mul q n 2]
    rw [next,base n h,base (2*n) (by omega),←mul_div_assoc]
    congr 1
    dsimp only [gain]; have z := mass pp qp sum n h; have z₂ := mass pp qp sum (2*n) (by omega)
    rw [Nat.mul_comm 2 n,pow_mul p n 2,pow_mul q n 2] at z₂ ⊢
    have e : 0<1-(p^n+q^n)^2 := by
      nlinarith only [mul_pos (sub_pos.mpr z) (show 0<1+(p^n+q^n) by positivity)]
    apply (div_eq_iff (show 1-p^n-q^n≠0 by linarith)).mpr
    field_simp [e.ne',show 1-(p^n)^2-(q^n)^2≠0 by linarith]; ring
  have all (k n : ℕ) (h : 2≤n) (c : ℝ) (cc : 0<c) :
      let x := work 0 (p^n) (q^n) c / work k (p^n) (q^n) c
      0<x ∧ x≤factor k n ∧ (p=q → x=factor k n) ∧ (0<k → p≠q → x<factor k n) := by
    induction k generalizing n c with
    | zero => have z := form n h 0 c cc; simp [factor,z.ne']
    | succ k ih =>
      intro x; have r := recu n h k c cc
      obtain ⟨pos,le,eq,_⟩ := ih (2*n) (by omega) ((1+p^n+q^n)*c) (by positivity)
      obtain ⟨bound,whenEq⟩ := stepBound pp qp sum n h
      change gain n≤_ at bound; change gain n=_ ↔ _ at whenEq
      have fp : 0<((4:ℝ)^n-2)/(4^n-4) := by have := four n h; apply div_pos <;> linarith
      refine ⟨div_pos (form n h 0 c cc) (form n h _ c cc),?_,?_,?_⟩
      · exact r.le.trans (mul_le_mul bound le pos.le fp.le)
      · intro e; exact r.trans (by rw [whenEq.mpr e,eq e]; rfl)
      · intro _ ne
        exact r.le.trans_lt ((mul_lt_mul_of_pos_right (lt_of_le_of_ne bound (fun a ↦ ne
            (whenEq.mp a))) pos).trans_le (mul_le_mul_of_nonneg_left le fp.le))
  have uniform (k n : ℕ) (h : 2≤n) : (1-4/(4:ℝ)^n)*factor k n ≤ 1-4/(4:ℝ)^(2^k*n) := by
    induction k generalizing n with
    | zero => simp [factor]
    | succ k ih =>
      have u := four n h
      have fpos := ((all k (2*n) (by omega) c cp).1.trans_le (all k (2*n) (by omega) c cp).2.1).le
      have step : (1-4/(4:ℝ)^n)*((4^n-2)/(4^n-4)) ≤ 1-4/(4:ℝ)^(2*n) := by
        rw [Nat.mul_comm 2 n,pow_mul (4:ℝ) n 2]
        let X : ℝ := 4^n
        change 16 ≤ X at u
        change (1-4/X)*((X-2)/(X-4)) ≤ 1-4/X^2
        have xp : 0<X := by linarith only [u]
        have t : (1-4/X)*((X-2)/(X-4))=(X-2)/X := by
          field_simp [xp.ne',show X-4≠0 by linarith only [u]]
        rw [t,show 1-4/X^2=(X^2-4)/X^2 by field_simp [xp.ne']]
        apply (div_le_div_iff₀ xp (sq_pos_of_pos xp)).mpr
        nlinarith only [mul_nonneg xp.le (show 0≤2*X-4 by linarith only [u])]
      simpa only [factor,pow_succ (2:ℕ) k,mul_assoc] using
        (mul_le_mul_of_nonneg_right step fpos).trans (ih (2*n) (by omega))
  intro rel
  obtain ⟨_,bd,eq,strict⟩ := all k n two c cp
  refine ⟨bd,⟨fun e ↦ ?_,fun e ↦ ?_⟩,(uniform k n two).trans (sub_le_self _ (by positivity))⟩
  · by_contra ne; exact (strict depth (fun h ↦ ne (by dsimp [q] at h; linarith))).ne e
  · apply eq; dsimp [q]; linarith

end MathlibExt.Probability.HomogeneousAbortRecycling
