/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.FibonacciPrimitivePart
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import MathlibExt.NumberTheory.Recurrences.FibonacciPrimeDivisibility
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic

/-! # Dyadic Fibonacci quotients in Lucas's progression argument -/

namespace MetaMathlibExt
open Nat
private abbrev A (k : ℕ) :=
  fib (2 ^ (k + 1)) / fib (2 ^ k)

private lemma form (k : ℕ) : A k = 2 * fib (2 ^ k + 1) - fib (2 ^ k) := by
  unfold A;
  rw [pow_succ', fib_two_mul, Nat.mul_div_cancel_left _ (fib_pos.mpr (by positivity))]

private lemma double (k : ℕ) : fib (2 ^ (k + 1)) = fib (2 ^ k) * A k := by
  rw [form, pow_succ', fib_two_mul]

private abbrev states (x y : ZMod 10) :=
  (x, y) ∈ ([(3, 5), (1, 4), (7, 7), (9, 8)] : List (ZMod 10 × ZMod 10))

private lemma residue (k : ℕ) (K : 2 ≤ k) : A k % 10 = 7 := by
  have H (k : ℕ) (hk : 2 ≤ k) : states (fib (2 ^ k)) (fib (2 ^ k + 1)) := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ n h ih =>
      let x := fib (2 ^ n); let y := fib (2 ^ n + 1);
      have L : x ≤ 2 * y := by have := Nat.fib_le_fib_succ (n := 2 ^ n); omega
      have S : ∀ x y : ZMod 10, states x y → states (x * (2 * y - x)) (y ^ 2 + x ^ 2) := by
        decide +kernel
      rw [pow_succ', fib_two_mul, fib_two_mul_add_one];
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
        Nat.cast_sub (show fib (2 ^ n) ≤ 2 * fib (2 ^ n + 1) from L), Nat.cast_ofNat];
      exact S _ _ ih
  have L : fib (2 ^ k) ≤ 2 * fib (2 ^ k + 1) := by
    have := Nat.fib_le_fib_succ (n := 2 ^ k);
    omega
  have T := (by decide : ∀ x y : ZMod 10, states x y → 2 * y - x = 7) _ _ (H k K)
  have E : (A k : ZMod 10) = 7 := by
    rw [form, Nat.cast_sub L, Nat.cast_mul, Nat.cast_ofNat];
    exact T
  exact (ZMod.natCast_eq_natCast_iff (A k) 7 10).mp (by simpa using E)

private lemma least {p n : ℕ} (N : 0 < n) (H : p ∣ fib n) :
    0 < fibEntryPoint p ∧ ∀ m : ℕ, p ∣ fib m ↔ fibEntryPoint p ∣ m := by
  let M : Set ℕ := {i | 0 < i ∧ p ∣ fib i}; have E : M.Nonempty := ⟨n, N, H⟩;
  have J := Nat.sInf_mem E; change 0 < fibEntryPoint p ∧ p ∣ fib (fibEntryPoint p) at J
  refine ⟨J.1, fun m ↦ ⟨fun T ↦ ?_, fun T ↦ J.2.trans (Nat.fib_dvd _ _ T)⟩⟩
  let g := Nat.gcd (fibEntryPoint p) m;
  have G : p ∣ fib g := by dsimp only [g]; rw [Nat.fib_gcd]; exact Nat.dvd_gcd J.2 T
  have L : fibEntryPoint p ≤ g := Nat.sInf_le ⟨Nat.gcd_pos_of_pos_left _ J.1, G⟩
  have eq : g = fibEntryPoint p := le_antisymm (Nat.gcd_le_left m J.1) L
  exact eq ▸ Nat.gcd_dvd_right (fibEntryPoint p) m

private lemma rank (k p : ℕ) (K : 1 ≤ k) (hp : p.Prime) :
    p ∣ A k ↔ fibEntryPoint p = 2 ^ (k + 1) := by
  have odd : ¬2 ∣ A k := by
    rcases eq_or_lt_of_le K with rfl | H
    · decide
    · have X := residue k H; omega
  have sep (P : p ∣ A k) : ¬p ∣ fib (2 ^ k) := by
    intro F; have H := form k; have L := Nat.fib_le_fib_succ (n := 2 ^ k);
    have dvd : p ∣ 2 * fib (2 ^ k + 1) := by
      rw [← show fib (2 ^ k) + A k = 2 * fib (2 ^ k + 1) by omega]; exact dvd_add F P
    rcases hp.dvd_mul.mp dvd with D | D
    · exact odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp D ▸ P)
    · have := Nat.dvd_gcd F D; rw [Nat.fib_coprime_fib_succ] at this;
      exact hp.not_dvd_one this
  constructor
  · intro D; have F : p ∣ fib (2 ^ (k + 1)) := (double k) ▸ dvd_mul_of_dvd_right D _
    obtain ⟨_, H⟩ := least (by positivity) F;
    obtain ⟨l, hl, E⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((H _).mp F)
    by_contra N;
    have L : l ≤ k := by
      by_contra! V; have : l = k + 1 := by omega
      exact N (this ▸ E)
    exact sep D ((H _).mpr (E ▸ pow_dvd_pow 2 L))
  · intro E;
    have J : {i : ℕ | 0 < i ∧ p ∣ fib i}.Nonempty := by
      by_contra H; rw [Set.not_nonempty_iff_eq_empty] at H;
      have T : fibEntryPoint p = 0 := by simp [fibEntryPoint, H]
      rw [T] at E; exact (pow_ne_zero _ (by decide : 2 ≠ 0)) E.symm
    have T := Nat.sInf_mem J; change 0 < fibEntryPoint p ∧ p ∣ fib (fibEntryPoint p) at T;
    rw [E, double] at T; rcases hp.dvd_mul.mp T.2 with F | D
    · have V := (least (by positivity) F).2 _ |>.mp F;
      rw [E, Nat.pow_dvd_pow_iff_le_right (by decide)] at V; omega
    · exact D

private lemma pc8490913 : Nat.Prime 8490913 := by
  apply
    Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5) (factorization :=
      [(2, 5), (3, 1), (241, 1), (367, 1)])
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true];
    exact
      ⟨(by norm_num : Nat.Prime 2), (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 241), (by norm_num : Nat.Prime 367)⟩
  · decide +kernel

private lemma pc11934847 : Nat.Prime 11934847 := by
  apply
    Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3) (factorization :=
      [(2, 1), (3, 2), (7, 1), (11, 1), (79, 1), (109, 1)])
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true];
    exact
      ⟨(by norm_num : Nat.Prime 2), (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 79),
        (by norm_num : Nat.Prime 109)⟩
  · decide +kernel

private lemma pc48968441 : Nat.Prime 48968441 := by
  apply
    Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 6) (factorization :=
      [(2, 3), (5, 1), (227, 1), (5393, 1)])
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true];
    exact
      ⟨(by norm_num : Nat.Prime 2), (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 227), (by norm_num : Nat.Prime 5393)⟩
  · decide +kernel

private lemma pc2056608571 : Nat.Prime 2056608571 := by
  apply
    Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2) (factorization :=
      [(2, 1), (3, 1), (5, 1), (4049, 1), (16931, 1)])
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true];
    exact
      ⟨(by norm_num : Nat.Prime 2), (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 4049), (by norm_num : Nat.Prime 16931)⟩
  · decide +kernel

private lemma pc6919030777 : Nat.Prime 6919030777 := by
  apply
    Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 10) (factorization :=
      [(2, 3), (3, 1), (7, 1), (269, 1), (283, 1), (541, 1)])
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true];
    exact
      ⟨(by norm_num : Nat.Prime 2), (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 269), (by norm_num : Nat.Prime 283),
        (by norm_num : Nat.Prime 541)⟩
  · decide +kernel

private lemma pc37999510217 : Nat.Prime 37999510217 := by
  apply
    Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3) (factorization :=
      [(2, 3), (97, 1), (48968441, 1)])
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true];
    exact ⟨(by norm_num : Nat.Prime 2), (by norm_num : Nat.Prime 97), pc48968441⟩
  · decide +kernel

private lemma pc73327699969 : Nat.Prime 73327699969 := by
  apply
    Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7) (factorization :=
      [(2, 11), (3, 1), (11934847, 1)])
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true];
    exact ⟨(by norm_num : Nat.Prime 2), (by norm_num : Nat.Prime 3), pc11934847⟩
  · decide +kernel

private lemma pc415141846621 : Nat.Prime 415141846621 := by
  apply
    Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 10) (factorization :=
      [(2, 2), (3, 1), (5, 1), (6919030777, 1)])
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true];
    exact
      ⟨(by norm_num : Nat.Prime 2), (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5),
        pc6919030777⟩
  · decide +kernel

private lemma pc12592040960827 : Nat.Prime 12592040960827 := by
  apply
    Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5) (factorization :=
      [(2, 1), (3, 3), (29, 1), (947, 1), (8490913, 1)])
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true];
    exact
      ⟨(by norm_num : Nat.Prime 2), (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 29),
        (by norm_num : Nat.Prime 947), pc8490913⟩
  · decide +kernel

private lemma pc6252036210112261 : Nat.Prime 6252036210112261 := by
  apply
    Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 10) (factorization :=
      [(2, 2), (3, 1), (5, 1), (251, 1), (415141846621, 1)])
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true];
    exact
      ⟨(by norm_num : Nat.Prime 2), (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 251), pc415141846621⟩
  · decide +kernel

private lemma pc4698167634523379875583 : Nat.Prime 4698167634523379875583 := by
  apply
    Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5) (factorization :=
      [(2, 1), (73, 1), (5147, 1), (6252036210112261, 1)])
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true];
    exact
      ⟨(by norm_num : Nat.Prime 2), (by norm_num : Nat.Prime 73),
        (by norm_num : Nat.Prime 5147), pc6252036210112261⟩
  · decide +kernel

private lemma pc125960894984050328038716298487435392001 :
    Nat.Prime 125960894984050328038716298487435392001 := by
  apply
    Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3) (factorization :=
      [(2, 10), (5, 3), (2056608571, 1), (37999510217, 1), (12592040960827, 1)])
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true];
    exact
      ⟨(by norm_num : Nat.Prime 2), (by norm_num : Nat.Prime 5), pc2056608571, pc37999510217,
        pc12592040960827⟩
  · decide +kernel

/-- **The dyadic Fibonacci quotients in Lucas’s progression argument.**

For $n\ge2$ the ratio $a_n=F_{2^n}/F_{2^{n-1}}$ is an integer. A prime divides it exactly
when its first positive Fibonacci index is $2^n$, and such a prime is congruent to the
quadratic character of five modulo $2^n$. For $n\ge3$ the quotient ends in seven. Among
$n\ge3$, the first two quotients without a prime divisor congruent to two modulo five occur
at eight and nine.
They are $a_8=119809\cdot4698167634523379875583$ and
$a_9=34303\cdot73327699969\cdot125960894984050328038716298487435392001$, products of primes.

Source: Keith Conrad, [*Euclidean Proofs of Dirichlet’s Theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dirichleteuclid.pdf#page=2),
Remark 3, p. 2 (the counterexamples and their residue patterns). The exact prime factors,
last digit and uniform entry-point test are derived here. -/
public theorem dyadic_fibonacci_quotient_counterexamples :
    let a (n : ℕ) := Nat.fib (2 ^ n) / Nat.fib (2 ^ (n - 1))
    (∀ n, 2 ≤ n → Nat.fib (2 ^ n) = Nat.fib (2 ^ (n - 1)) * a n) ∧
      (∀ n, 3 ≤ n → a n % 10 = 7) ∧
        (∀ n p,
            2 ≤ n →
              (hp : Nat.Prime p) →
                ((p ∣ a n ↔ fibEntryPoint p = 2 ^ n) ∧
                  (p ∣ a n →
                    p ≠ 2 ∧ p ≠ 5 ∧ (p : ℤ) ≡ @legendreSym p ⟨hp⟩ 5 [ZMOD (2 : ℤ) ^ n]))) ∧
          a 8 = 119809 * 4698167634523379875583 ∧
            a 9 = 34303 * 73327699969 * 125960894984050328038716298487435392001 ∧
              (∀ p : ℕ,
                  p ∈
                      [119809, 4698167634523379875583, 34303, 73327699969,
                        125960894984050328038716298487435392001] →
                    p.Prime) ∧
                ∀ n, 3 ≤ n → n ≤ 9 → ((∃ p : ℕ, p.Prime ∧ p ∣ a n ∧ p % 5 = 2) ↔ n ≤ 7) := by
  intro a
  have val (n : ℕ) : a (n + 1) = A n := rfl
  have V8 : a 8 = 119809 * 4698167634523379875583 := by dsimp [a]; norm_num
  have V9 : a 9 = 34303 * 73327699969 * 125960894984050328038716298487435392001 := by
    dsimp [a]; norm_num
  refine ⟨?_, ?_, ?_, V8, V9, ?_, ?_⟩
  · rintro (_ | n) N
    · omega
    · exact double n
  · rintro (_ | n) N
    · omega
    · exact residue n (by omega)
  · rintro (_ | n) p N hp
    · omega
    · have K : 1 ≤ n := by omega
      refine ⟨rank n p K hp, ?_⟩; intro D; have R := (rank n p K hp).mp D
      have N2 : p ≠ 2 := by
        rintro rfl; rw [fibEntryPoint_two] at R;
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ n + 1); omega
      have N5 : p ≠ 5 := by rintro rfl; rw [fibEntryPoint_five, pow_succ] at R; omega
      refine ⟨N2, N5, ?_⟩; let _ : Fact p.Prime := ⟨hp⟩;
      have L := fib_prime_dvd_fib_of_legendre_sub p N5 (by have := hp.two_le; omega)
      have Z : (5 : ZMod p) ≠ 0 := by
        intro E;
        have dvd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using E);
        exact N5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp dvd)
      have Q :=
        (least (n := 2 ^ (n + 1)) (by positivity) ((double n) ▸ dvd_mul_of_dvd_right D _)).2
            _ |>.mp
          L;
      rw [R] at Q
      rcases legendreSym.eq_one_or_neg_one p (a := 5) (by simpa using Z) with E | E <;>
        simp only [E, ite_true, ite_false, Int.reduceNeg,
          show (-1 : ℤ) ≠ 1 by decide] at Q ⊢
      · obtain ⟨x, X⟩ := Q; rw [Int.modEq_iff_dvd]; use -(x : ℤ);
        have W := congrArg (fun y : ℕ ↦ (y : ℤ)) X;
        push_cast [Nat.one_le_of_lt hp.one_lt] at W; linarith
      · obtain ⟨x, X⟩ := Q; rw [Int.modEq_iff_dvd]; use -(x : ℤ);
        have W := congrArg (fun y : ℕ ↦ (y : ℤ)) X; push_cast at W; linarith
  · intro p P; simp only [List.mem_cons, List.not_mem_nil, or_false] at P;
    rcases P with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact pc4698167634523379875583
      | exact pc73327699969
      | exact pc125960894984050328038716298487435392001
      | norm_num
  · intro n N M; constructor
    · rintro ⟨p, hp, D, C⟩; by_contra! L
      have E : n = 8 ∨ n = 9 := by omega
      have obstruction (q : ℕ) (Q : q.Prime) (r : q % 5 ≠ 2) (d : p ∣ q) : False :=
        r ((Nat.prime_dvd_prime_iff_eq hp Q).mp d ▸ C)
      rcases E with rfl | rfl
      · rw [V8] at D; rcases hp.dvd_mul.mp D with H | H
        · exact obstruction _ (by norm_num) (by decide) H
        · exact obstruction _ pc4698167634523379875583 (by decide) H
      · rw [V9] at D; rcases hp.dvd_mul.mp D with H | H
        · rcases hp.dvd_mul.mp H with H | H
          · exact obstruction _ (by norm_num) (by decide) H
          · exact obstruction _ pc73327699969 (by decide) H
        · exact obstruction _ pc125960894984050328038716298487435392001 (by decide) H
    · intro N7; interval_cases n
      · exact ⟨7, by norm_num, by norm_num [a], by decide⟩
      · exact ⟨47, by norm_num, by norm_num [a], by decide⟩
      · exact ⟨2207, by norm_num, by norm_num [a], by decide⟩
      · exact ⟨1087, by norm_num, by norm_num [a], by decide⟩
      · exact ⟨127, by norm_num, by norm_num [a], by decide⟩

end MetaMathlibExt
