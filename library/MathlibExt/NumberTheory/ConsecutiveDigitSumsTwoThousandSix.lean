/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Consecutive decimal digit sums divisible by 2006

## References

* F. Lemmermeyer, [*Elementary Number Theory*, Homework 4 solutions](http://www.fen.bilkent.edu.tr/~franz/nth06/hwnt04a.pdf),
  Spring 2006, problem 2, pp. 1–2.
-/

namespace MetaMathlibExt
private abbrev S (N : ℕ) := (Nat.digits 10 N).sum
private abbrev T (N : ℕ) := ((Nat.digits 10 N).takeWhile (· == 9)).length
private lemma carry (N : ℕ) : S (N+1)+9*T N=S N+1 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : N=0; · subst N; decide
    let q := N/10; let r := N%10
    have hN : N=r+10*q := by dsimp [r,q]; omega
    have hr : r<10 := Nat.mod_lt _ (by decide)
    have hd : Nat.digits 10 N=r::Nat.digits 10 q := by
      conv_lhs => rw [hN]
      exact Nat.digits_add 10 (by decide) r q hr (by omega)
    by_cases hn : r=9
    · have H := ih q (show q<N by dsimp [q]; omega)
      have ds : Nat.digits 10 (N+1)=0::Nat.digits 10 (q+1) := by
        rw [show N+1=0+10*(q+1) by omega]; apply Nat.digits_add <;> omega
      simp only [S,T,hd,ds,hn,List.sum_cons,
        List.takeWhile_cons_of_pos (p := fun i : ℕ ↦ i==9) (a := 9) (by decide),
        List.length_cons,zero_add] at *; omega
    · have ds : Nat.digits 10 (N+1)=(r+1)::Nat.digits 10 q := by
        rw [show N+1=(r+1)+10*q by omega]; apply Nat.digits_add <;> omega
      simp only [S,T,hd,ds,List.sum_cons,
        List.takeWhile_cons_of_neg (p := fun i : ℕ ↦ i==9) (a := r) (by simpa using hn),
        List.length_nil]; omega

/-- **Trailing nines determine when two consecutive decimal digit sums are divisible by 2006.**
Let $S(N)$ be the decimal digit sum of a natural number $N$, and $T(N)$ its number of trailing
nines. If $2006$ divides $S(N)$, it divides $S(N+1)$ exactly when $T(N)$ is $223$ modulo
$2006$. The least possible $T(N)$ for such a pair is $223$: the number formed by $2005$ ones
followed by $223$ nines has digit sum $4012$, and its successor has digit sum $2006$.

Source: F. Lemmermeyer, [*Elementary Number Theory*, Homework 4 solutions](http://www.fen.bilkent.edu.tr/~franz/nth06/hwnt04a.pdf),
problem 2, pp. 1–2, gives the decimal carry identity, the congruence on the number of nines, and
the displayed construction. The iff, least attainable count and exact sums are derived here. -/
public theorem consecutive_digit_sums_2006_trailing_nines :
    let s (n : ℕ) := (Nat.digits 10 n).sum
    let t (n : ℕ) := ((Nat.digits 10 n).takeWhile (· == 9)).length
    let w := Nat.ofDigits 10 (List.replicate 223 9 ++ List.replicate 2005 1)
    (∀ n, 2006 ∣ s n → (2006 ∣ s (n+1) ↔ t n % 2006 = 223)) ∧
      (∀ n, 2006 ∣ s n → 2006 ∣ s (n+1) → 223 ≤ t n) ∧ t w=223 ∧ s w=4012 ∧ s (w+1)=2006 := by
  have both (n : ℕ) (h : 2006 ∣ S n) : 2006 ∣ S (n+1) ↔ T n%2006=223 := by
    have H := carry n
    constructor
    · intro h'; obtain ⟨a,ha⟩ := h; obtain ⟨b,hb⟩ := h'; omega
    · intro ht; omega
  let l := List.replicate 223 9 ++ List.replicate 2005 1
  let w := Nat.ofDigits 10 l
  have values (d : ℕ) (hd : d ∈ l) : d=9 ∨ d=1 := by
    rcases List.mem_append.mp hd with h|h
    · exact Or.inl (List.mem_replicate.mp h).2
    · exact Or.inr (List.mem_replicate.mp h).2
  have dl : Nat.digits 10 w=l := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd; have := values d hd; omega
    · intro h he; have hm : 0 ∈ l := he ▸ List.getLast_mem h
      exact (by decide : ¬(0=9 ∨ 0=1)) (values 0 hm)
  have tw : T w=223 := by change (List.takeWhile _ _).length=223; rw [dl]; decide +kernel
  have sw : S w=4012 := by
    change List.sum _=4012; rw [dl]; change (List.replicate 223 9 ++ List.replicate 2005 1).sum=4012
    rw [List.sum_append,List.sum_replicate,List.sum_replicate]; decide
  refine ⟨both,fun n h h' ↦ ?_,tw,sw,?_⟩
  · change 223 ≤ T n; have H := (both n h).mp h'; omega
  · change S (w+1)=2006; have H := carry w; omega

end MetaMathlibExt
