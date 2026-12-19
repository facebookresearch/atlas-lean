/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Reduced
public import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Landau's classification of the single reduced primitive form at discriminant minus four n

## References

* P. L. Clark, [*8430 Handout 3*](https://web.archive.org/web/20130728113549id_/http://math.uga.edu/~pete/8430notes3.pdf),
  Theorem 8, p. 14.
-/

namespace MetaMathlibExt
open BinaryQuadraticForm
private def good (n : ℕ) (a b c : ℤ) := IsGaussReduced a b c ∧ discrim a b c= -4*n ∧
  Int.gcd (Int.gcd a b : ℤ) c=1
private def bad (n : ℕ) := ∃ a b c : ℤ, 1<a ∧ good n a b c
private def small (n : ℕ) := n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=7

private lemma split_even {N : ℕ} (hN : 0 < N) (he : N % 2 = 0) :
    (∃ u v : ℕ, 1<u ∧ u≤v ∧ u.Coprime v ∧ N=u*v) ∨ ∃ k : ℕ, N=2^k := by
  obtain ⟨k,v,hv,h⟩ := Nat.exists_eq_two_pow_mul_odd hN.ne'
  by_cases h1 : v=1; · exact Or.inr ⟨k,by rwa [h1,mul_one] at h⟩
  have pos : 1<v := by obtain ⟨m,hm⟩ := hv; omega
  have hk : k≠0 := by intro hk; rw [hk,pow_zero,one_mul] at h; obtain ⟨m,hm⟩ := hv; omega
  have hu : 1<2^k := Nat.one_lt_pow hk (by decide)
  have co := (Nat.coprime_two_left.mpr hv).pow_left k
  rcases le_total (2^k) v with hh|hh
  · exact Or.inl ⟨_,_,hu,hh,co,h⟩
  · exact Or.inl ⟨_,_,pos,hh,co.symm,h.trans (mul_comm ..)⟩

private lemma split_bad {n u v : ℕ} (hu : 1 < u) (hv : u ≤ v) (hc : u.Coprime v)
    (he : n = u * v ∨ n + 1 = u * v) : bad n := by
  have cop (j : ℕ) : Int.gcd ((Int.gcd (u:ℤ) j):ℤ) (v:ℤ)=1 :=
    (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left u j) hc).gcd_eq_one
  rcases he with he|he
  · refine ⟨u,0,v,by exact_mod_cast hu,?_,?_,cop 0⟩
    · refine ⟨by positivity,?_,by simp,by exact_mod_cast hv,fun _ ↦ le_rfl⟩
      have hprod : (0:ℤ)<(u:ℤ)*v := by exact_mod_cast Nat.mul_pos (by omega : 0<u) (by omega : 0<v)
      unfold discrim; nlinarith
    · rw [he]; push_cast; unfold discrim; ring
  · have hh : (n:ℤ)+1=(u:ℤ)*v := by exact_mod_cast he
    have hd : discrim (u:ℤ) 2 v= -4*(n:ℤ) := by unfold discrim; linear_combination -4*hh.symm
    refine ⟨u,2,v,by exact_mod_cast hu,?_,hd,cop 2⟩
    · refine ⟨by positivity,?_,by norm_num; omega,by exact_mod_cast hv,fun _ ↦ by decide⟩
      rw [hd]; have : 0<n := by nlinarith [Nat.mul_le_mul hu.le (hu.le.trans hv)]
      omega

private lemma others {n : ℕ} (hn : 0 < n) (h : ¬small n) : bad n := by
  by_cases hn2 : n%2=0
  · rcases split_even hn hn2 with ⟨u,v,hu,hv,hc,he⟩|⟨k,hk⟩
    · exact split_bad hu hv hc (Or.inl he)
    · by_cases H : k<4
      · interval_cases k <;> norm_num [small] at * <;> subst n <;> try contradiction
        exact ⟨3,2,3,by decide,by norm_num [good,IsGaussReduced,discrim]; decide⟩
      · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 4≤k by omega)
        let z := 2^j; have hz : 0<z := by dsimp [z]; positivity
        have hN : n=16*z := by rw [hk,hj,pow_add]; rfl
        refine ⟨4,4,(4*z+1:ℕ),by decide,?_,?_,?_⟩
        · unfold IsGaussReduced discrim; push_cast; norm_num; omega
        · rw [hN]; unfold discrim; push_cast; ring
        · change Nat.gcd 4 (4*z+1)=1; rw [Nat.gcd_rec]; simp
  · rcases split_even (Nat.succ_pos n) (show (n+1)%2=0 by omega) with ⟨u,v,hu,hv,hc,he⟩|⟨k,hk⟩
    · exact split_bad hu hv hc (Or.inr he)
    · by_cases H : k<6
      · have E : n=15 ∨ n=31 := by
          interval_cases k <;> norm_num [small] at * <;> omega
        rcases E with rfl|rfl
        · exact ⟨3,0,5,by decide,by norm_num [good,IsGaussReduced,discrim]; decide⟩
        · exact ⟨5,4,7,by decide,by norm_num [good,IsGaussReduced,discrim]; decide⟩
      · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 6≤k by omega)
        let z := 2^j; have hz : 0<z := by dsimp [z]; positivity
        have hN : n+1=64*z := by change n+1=2^k at hk; rw [hk,hj,pow_add]; rfl
        refine ⟨8,6,(8*z+1:ℕ),by decide,?_,?_,?_⟩
        · unfold IsGaussReduced discrim; push_cast; norm_num; omega
        · unfold discrim; push_cast; omega
        · change Nat.gcd 2 (8*z+1)=1; rw [Nat.gcd_rec]; rw [show (8*z+1)%2=1 by omega]; decide

private lemma unique_small {n : ℕ} (hn : small n) {a b c : ℤ} (H : good n a b c) :
    (a,b,c)=(1,0,(n:ℤ)) := by
  obtain ⟨h,hd,hp⟩ := H; obtain ⟨hb₁,hb₂⟩ := h.loose_bounds
  have ha := h.pos; have hac := h.le; have hb := h.boundary; unfold discrim at hd
  have Hn : n≤7 := by rcases hn with h|h|h|h|h <;> omega
  have hs : 3*a^2≤4*(n:ℤ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hac) ha.le,
      mul_nonneg (sub_nonneg.mpr hb₂) (show 0≤a+b by omega)]
  have h3 : a≤3 := by
    by_contra! hh; nlinarith [mul_nonneg (by omega : 0≤a-4) (by omega : 0≤a+4)]
  interval_cases a <;> interval_cases b <;> norm_num at * <;> rcases hn with hn|hn|hn|hn|hn <;>
    subst n <;> norm_num at * <;> try omega
  all_goals have hdvd : 2 ∣ c := by omega
  all_goals have eq := Int.gcd_eq_left (a := 2) (by decide) hdvd
  all_goals omega

/-- **Landau's classification of discriminants minus four n with a unique primitive reduced form.**
For a positive integer $n$, the principal form $X^2+nY^2$ is the only primitive positive
Gauss-reduced integral binary form of discriminant $-4n$ precisely when $n$ is one of
$1,2,3,4,7$. This includes nonfundamental discriminants; primitivity means the three
coefficients have greatest common divisor one.

Source: P. L. Clark, [*8430 Handout 3*](https://web.archive.org/web/20130728113549id_/http://math.uga.edu/~pete/8430notes3.pdf),
Theorem 8 (Landau), p. 14, states the classification for every positive integer $n$. -/
public theorem landau_unique_reduced_form_neg_four_n (n : ℕ) (hn : 0 < n) :
    (∀ a b c : ℤ, (IsGaussReduced a b c ∧ discrim a b c= -4*n ∧ Int.gcd (Int.gcd a b : ℤ) c=1) ↔
      (a,b,c)=(1,0,(n:ℤ))) ↔ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=7 := by
  constructor
  · intro H; by_contra! hh; obtain ⟨a,b,c,ha,h⟩ := others hn (by unfold small; omega)
    have he := (H a b c).mp h; simp only [Prod.mk.injEq] at he; omega
  · intro h a b c; refine ⟨unique_small h,?_⟩; intro eqn
    simp only [Prod.mk.injEq] at eqn; obtain ⟨rfl,rfl,rfl⟩ := eqn
    refine ⟨⟨by decide,?_,by decide,by exact_mod_cast hn,fun _ ↦ le_rfl⟩,?_,?_⟩
    · unfold discrim; norm_num; omega
    · unfold discrim; ring
    · simp

end MetaMathlibExt
