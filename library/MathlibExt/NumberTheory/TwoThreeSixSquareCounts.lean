/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A two-by-three obstruction to multiplicativity of square representation counts

## References

* P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
  Chapter 8, §2.6, Theorem 8.16, p. 103.
-/

namespace MetaMathlibExt
private abbrev S (k : ℕ) (n : ℤ) := {v : Fin k → ℤ // ∑ i, (v i)^2=n}
private noncomputable abbrev R (k : ℕ) (n : ℤ) : ℚ := Nat.card (S k n)
private def headVal (i : Fin 5) : ℤ := i.val-2
private lemma coord_bound {k : ℕ} {n : ℤ} (hn : n ≤ 6) (s : S k n) (i : Fin k) :
    -2 ≤ s.val i ∧ s.val i ≤ 2 := by
  have h := Finset.single_le_sum (fun (j : Fin k) (_ : j ∈ Finset.univ) ↦ sq_nonneg (s.val j))
    (Finset.mem_univ i); rw [s.property] at h
  constructor <;> by_contra! hh
  · nlinarith [mul_nonneg (by omega : 0 ≤ -s.val i-3) (by omega : 0 ≤ -s.val i+3)]
  · nlinarith [mul_nonneg (by omega : 0 ≤ s.val i-3) (by omega : 0 ≤ s.val i+3)]
private lemma finite_sol {k : ℕ} {n : ℤ} (hn : n ≤ 6) : Finite (S k n) := by
  let f (s : S k n) (i : Fin k) : Fin 5 := ⟨(s.val i+2).toNat,by have := coord_bound hn s i; omega⟩
  apply Finite.of_injective f; intro x y h; apply Subtype.ext; funext i
  have hh := congrArg (fun w : Fin k → Fin 5 ↦ (w i).val) h
  change (x.val i+2).toNat=(y.val i+2).toNat at hh
  have := coord_bound hn x i; have := coord_bound hn y i; omega
private lemma rec_count (k : ℕ) (n : ℤ) (hn : n ≤ 6) :
    R (k+1) n=R k n+2*R k (n-1)+2*R k (n-4) := by
  let T := Σ j : Fin 5, S k (n-(headVal j)^2)
  let f (t : T) : S (k+1) n := ⟨Fin.cons (headVal t.1) t.2.val,by
    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ,t.2.property]; omega⟩
  have hinj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h; have h0 := congrArg (fun v ↦ v.val 0) h
    have he : i=j := Fin.ext (by change (i.val:ℤ)-2=j.val-2 at h0; omega)
    subst j; congr 1; apply Subtype.ext; funext a; exact congrArg (fun w ↦ w.val a.succ) h
  have hsur : Function.Surjective f := by
    intro s; have h := coord_bound hn s 0
    let i : Fin 5 := ⟨(s.val 0+2).toNat,by omega⟩
    have hi : headVal i=s.val 0 := by dsimp [headVal,i]; omega
    have H := s.property; rw [Fin.sum_univ_succ] at H
    refine ⟨⟨i,⟨fun j ↦ s.val j.succ,?_⟩⟩,?_⟩
    · change (∑ j : Fin k, (s.val j.succ)^2)=n-headVal i^2; rw [hi]; omega
    · apply Subtype.ext; change Fin.cons (headVal i) (Fin.tail s.val)=s.val
      rw [hi,Fin.cons_self_tail]
  let (j : Fin 5) : Finite (S k (n-(headVal j)^2)) :=
    finite_sol (by nlinarith [sq_nonneg (headVal j)])
  have H := Nat.card_congr (Equiv.ofBijective f ⟨hinj,hsur⟩)
  change Nat.card (Σ j : Fin 5, S k (n-headVal j^2))=_ at H; rw [Nat.card_sigma] at H
  change (Nat.card (S (k+1) n):ℚ)=_; rw [← H]; push_cast
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change R k (n-(-2)^2)+(R k (n-(-1)^2)+(R k (n-0^2)+(R k (n-1^2)+R k (n-2^2))))=_
  norm_num; ring
private lemma neg_count (k : ℕ) {n : ℤ} (hn : n < 0) : R k n=0 := by
  have h : IsEmpty (S k n) := ⟨fun s ↦ hn.not_ge (s.property ▸ Finset.sum_nonneg
    (fun i _ ↦ sq_nonneg (s.val i)))⟩
  simp [R]
private lemma empty_count (n : ℤ) : R 0 n=if n=0 then 1 else 0 := by
  split_ifs with h
  · subst n; have : Nonempty (S 0 0) := ⟨⟨Fin.elim0,by simp⟩⟩
    change (Nat.card (S 0 0):ℚ)=1; rw [Nat.card_unique]; rfl
  · have h' : IsEmpty (S 0 n) := ⟨fun s ↦ h (by simpa using s.property.symm)⟩
    simp [R]

private def poly (k : ℚ) : Fin 7 → ℚ := ![
  1,
  2*k,
  2*k*(k-1),
  4/3*k*(k-1)*(k-2),
  2/3*k*(k-1)*(k-2)*(k-3)+2*k,
  4/15*k*(k-1)*(k-2)*(k-3)*(k-4)+4*k*(k-1),
  4/45*k*(k-1)*(k-2)*(k-3)*(k-4)*(k-5)+4*k*(k-1)*(k-2)]

private lemma counts (k : ℕ) (i : Fin 7) : R k i.val=poly k i := by
  induction k generalizing i with
  | zero => fin_cases i <;> rw [empty_count] <;> norm_num [poly]
  | succ k ih =>
    have h0 : R k 0=poly k 0 := ih 0
    have h1 : R k 1=poly k 1 := ih 1
    have h2 : R k 2=poly k 2 := ih 2
    have h3 : R k 3=poly k 3 := ih 3
    have h4 : R k 4=poly k 4 := ih 4
    have h5 : R k 5=poly k 5 := ih 5
    have h6 : R k 6=poly k 6 := ih 6
    fin_cases i
    · change R (k+1) 0 = _; rw [rec_count k 0 (by decide)]
      norm_num only [Int.reduceSub,Int.reduceNeg] at *
      rw [h0, neg_count k (n := -1) (by decide), neg_count k (n := -4) (by decide)]
      dsimp [poly]; ring
    · change R (k+1) 1 = _; rw [rec_count k 1 (by decide)]
      norm_num only [Int.reduceSub,Int.reduceNeg] at *
      rw [h1, h0, neg_count k (n := -3) (by decide)]
      dsimp [poly]; push_cast; ring
    · change R (k+1) 2 = _; rw [rec_count k 2 (by decide)]
      norm_num only [Int.reduceSub,Int.reduceNeg] at *
      rw [h2, h1, neg_count k (n := -2) (by decide)]
      dsimp [poly]; push_cast; ring
    · change R (k+1) 3 = _; rw [rec_count k 3 (by decide)]
      norm_num only [Int.reduceSub,Int.reduceNeg] at *
      rw [h3, h2, neg_count k (n := -1) (by decide)]
      dsimp [poly]; push_cast; ring
    · change R (k+1) 4 = _; rw [rec_count k 4 (by decide)]
      norm_num only [Int.reduceSub,Int.reduceNeg] at *
      rw [h4, h3, h0]
      dsimp [poly]; push_cast; ring
    · change R (k+1) 5 = _; rw [rec_count k 5 (by decide)]
      norm_num only [Int.reduceSub,Int.reduceNeg] at *
      rw [h5, h4, h1]
      dsimp [poly]; push_cast; ring
    · change R (k+1) 6 = _; rw [rec_count k 6 (by decide)]
      norm_num only [Int.reduceSub,Int.reduceNeg] at *
      rw [h6, h5, h2]
      dsimp [poly]; push_cast; ring

/-- **One coprime pair detects the obstruction to multiplicativity of square counts.**
For a positive integer $k$, let $R_k(n)$ be the number of ordered signed representations of
$n$ by $k$ integer squares, and put $T_k(n)=R_k(n)/(2k)$. The difference
$T_k(6)-T_k(2)T_k(3)$ is $2k(k-1)(k-2)(k-4)(k-8)/45$. Consequently this coprime pair
alone rules out multiplicativity for every $k$ other than $1,2,4,8$; the test does not
assert global multiplicativity in the four surviving dimensions.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
Chapter 8, §2.6, Theorem 8.16, p. 103. The single-pair obstruction and explicit defect are
derived here by counting the representations at two, three, and six. -/
public theorem normalized_square_counts_two_three_defect (k : ℕ) (hk : 0 < k) :
    let T (n : ℤ) : ℚ := (Nat.card {v : Fin k → ℤ // ∑ i, (v i)^2=n} : ℚ)/(2*k)
    T 6-T 2*T 3=2/45*k*(k-1)*(k-2)*(k-4)*(k-8) ∧
      (T 6=T 2*T 3 ↔ k=1 ∨ k=2 ∨ k=4 ∨ k=8) := by
  let T (n : ℤ) := R k n/(2*k:ℚ)
  have hn : (k:ℚ)≠0 := by exact_mod_cast hk.ne'
  have H : T 6-T 2*T 3=2/45*k*(k-1)*(k-2)*(k-4)*(k-8) := by
    dsimp only [T]; rw [show R k 6=_ from counts k 6,show R k 2=_ from counts k 2,
      show R k 3=_ from counts k 3]; dsimp [poly]; field_simp; ring
  refine ⟨H,?_⟩; change T 6=T 2*T 3 ↔ _; rw [← sub_eq_zero,H]
  simp only [mul_eq_zero,sub_eq_zero]; norm_num [hn]; norm_cast; simp only [or_assoc]

end MetaMathlibExt
