/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-! # Exact outcomes of four Fermat tests through ten thousand -/

namespace MetaMathlibExt

private def compositeCheck (n : ℕ) : Bool :=
  (List.range' 2 99).any fun d ↦ decide (d<n) && n%d==0

private lemma compositeCheck_iff {n : ℕ} (lo : 4 ≤ n) (hi : n ≤ 10000) :
    compositeCheck n ↔ ¬n.Prime := by
  rw [compositeCheck,List.any_eq_true]
  simp only [List.mem_range',Nat.one_mul,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨d,⟨i,_,rfl⟩,lt,dvd⟩; exact Nat.not_prime_of_dvd_of_lt dvd (by omega) lt
  · intro h; have M := Nat.minFac_sq_le_self (by omega : 0<n) h
    have d := (Nat.minFac_prime (by omega : n≠1)).two_le
    have bound : n.minFac≤100 := by nlinarith
    have lt : n.minFac<n := by nlinarith
    exact ⟨n.minFac,⟨n.minFac-2,by omega,by omega⟩,lt,Nat.minFac_dvd n⟩

private abbrev pass (a n : ℕ) : Bool := decide (a^(n-1) ≡ 1 [MOD n])
private abbrev screen (bs : List ℕ) := (List.range 10001).filter fun n ↦
  decide (4≤n ∧ ¬n.Prime) && bs.all (fun a ↦ pass a n)

private lemma filter_tail (bs : List ℕ) : screen (2::bs)=
    (screen [2]).filter (fun n ↦ bs.all fun a ↦ pass a n) := by
  unfold screen; rw [List.filter_filter]; apply List.filter_congr; intro n _
  simp [Bool.and_comm,Bool.and_assoc,Bool.and_left_comm]

private abbrev first := [341,561,645,1105,1387,1729,1905,2047,2465,2701,2821,3277,4033,4369,
  4371,4681,5461,6601,7957,8321,8481,8911]

private def checkTwo (n : ℕ) : Bool := (2^(n-1)%n==1) && decide (4≤n) && compositeCheck n

private lemma first_screen : screen [2]=first := by
  have same : screen [2]=(List.range 10001).filter checkTwo := by
    apply List.filter_congr; intro n hn; rw [List.mem_range] at hn
    apply Bool.eq_iff_iff.mpr
    by_cases lo : 4≤n
    · have m : 1%n=1 := Nat.mod_eq_of_lt (by omega)
      simp only [checkTwo,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,lo,true_and,and_true,
        compositeCheck_iff lo (by omega : n≤10000),List.all_cons,List.all_nil,pass]
      change (¬n.Prime ∧ 2^(n-1)%n=1%n) ↔ 2^(n-1)%n=1 ∧ ¬n.Prime
      rw [m,and_comm]
    · simp [checkTwo,lo]
  rw [same]
  set_option maxRecDepth 65536 in decide +kernel

/-- **Four Fermat bases detect every composite through ten thousand.**
Say a composite $n$ with $4\le n\le10000$ passes base $a$ when $a^{n-1}\equiv1\pmod n$.
In increasing order, the composites in this range passing base $2$ are exactly the twenty-two
numbers $341, 561, 645, 1105, 1387, 1729, 1905, 2047, 2465, 2701, 2821, 3277, 4033, 4369, 4371,
4681, 5461, 6601, 7957, 8321, 8481, 8911$. Those passing both bases $2$ and $3$ are exactly the
seven numbers $1105, 1729, 2465, 2701, 2821, 6601, 8911$, and none passes all of the bases
$2,3,5,7$.

Source: K. Conrad, [*Fermat’s test*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/fermattest.pdf),
paragraph after Example 2.9, p. 3. The complete base-two list and finite certificates are
derived here; the count and the seven two-base exceptions are stated in the source. -/
public theorem four_base_fermat_screen_through_ten_thousand :
    let S (bs : List ℕ) := (List.range 10001).filter fun n ↦
      decide (4≤n ∧ ¬n.Prime) && bs.all (fun a ↦ decide (a^(n-1) ≡ 1 [MOD n]))
    S [2] = [341,561,645,1105,1387,1729,1905,2047,2465,2701,2821,3277,4033,4369,4371,4681,
      5461,6601,7957,8321,8481,8911] ∧ (S [2]).length=22 ∧
    S [2,3] = [1105,1729,2465,2701,2821,6601,8911] ∧ S [2,3,5,7] = [] := by
  change screen [2]=first ∧ (screen [2]).length=22 ∧ screen [2,3]=_ ∧ screen [2,3,5,7]=_
  rw [filter_tail [3],filter_tail [3,5,7],first_screen]; decide +kernel

end MetaMathlibExt
