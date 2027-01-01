/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# The turn in the shared-denominator approximations to Euler's constant
-/

namespace EulerTurning
open Finset
private def W (u q : ℕ → ℚ) (n : ℕ) : ℚ :=
  u (n + 1) * q n - u n * q (n + 1)

private def den (q : ℕ → ℚ) : Prop :=
  q 0 = 1 ∧ q 1 = 2 ∧ ∀ n, q (n + 2) = 2 * (n + 2 : ℕ) * q (n + 1) - (n + 1 : ℕ) ^ 2 * q n

private def num (u : ℕ → ℚ) (g : ℕ → ℚ) : Prop :=
  u 0 = 0 ∧
    u 1 = 1 ∧ ∀ n, u (n + 2) = 2 * (n + 2 : ℕ) * u (n + 1) - (n + 1 : ℕ) ^ 2 * u n - g n

private def force (n : ℕ) : ℚ :=
  (n : ℚ) / (n + 2)

private lemma positive {q : ℕ → ℚ} (h : den q) (n : ℕ) :
    0 < q n ∧ ((n + 1 : ℕ) : ℚ) * q n < q (n + 1) := by
  induction n with
  | zero => rw [h.1, h.2.1]; norm_num
  | succ n
    ih =>
    have p : 0 < q (n + 1) := by
      have v : 0 < ((n + 1 : ℕ) : ℚ) := by positivity
      linarith [mul_pos v ih.1]
    refine ⟨p, ?_⟩; rw [h.2.2]; push_cast at ih ⊢
    nlinarith [mul_lt_mul_of_pos_left ih.2 (by positivity : 0 < (n : ℚ) + 1)]

private lemma advance {q u g : ℕ → ℚ} (hq : den q) (hu : num u g) (n : ℕ) :
    W u q (n + 1) = ((n + 1 : ℕ) : ℚ) ^ 2 * W u q n - g n * q (n + 1) := by
  unfold W
  rw [hu.2.2, hq.2.2]; push_cast; ring

private def fact (n : ℕ) : ℚ :=
  (n.factorial : ℚ) ^ 2

private lemma fpos (n : ℕ) : 0 < fact n := by dsimp [fact]; positivity

private lemma fsucc (n : ℕ) : fact (n + 1) = ((n + 1 : ℕ) : ℚ) ^ 2 * fact n := by
  simp [fact, Nat.factorial_succ, mul_pow]

private lemma explicitW {q u g : ℕ → ℚ} (hq : den q) (hu : num u g) (n : ℕ) :
    W u q n / fact n = 1 - ∑ j ∈ range n, g j * q (j + 1) / fact (j + 1) := by
  induction n with
  | zero => norm_num [W, fact, hu.1, hu.2.1, hq.1]
  | succ n ih =>
    rw [advance hq hu, sum_range_succ, fsucc]
    have m : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [sub_div, mul_div_mul_left _ _ (pow_ne_zero 2 m), ih]; ring

private lemma ratio {u q : ℕ → ℚ} (hq : den q) (n : ℕ) :
    u (n + 1) / q (n + 1) - u n / q n = W u q n / (q n * q (n + 1)) := by
  have a := (positive hq n).1.ne'; have b := (positive hq (n + 1)).1.ne'; dsimp [W]
  field_simp

private lemma first {p q : ℕ → ℚ} (hp : num p force) (hq : den q) :
    W p q 0 = 1 ∧ W p q 1 = 1 ∧ W p q 2 = 5 / 3 ∧ W p q 3 = -2 ∧ p 3 / q 3 = 59 / 102 := by
  have q2 := hq.2.2 0; have q3 := hq.2.2 1; have p2 := hp.2.2 0; have p3 := hp.2.2 1
  norm_num [hq.1, hq.2.1, hp.1, hp.2.1, force] at q2 p2
  norm_num [hq.2.1, hp.2.1, q2, p2, force] at q3 p3
  have w0 : W p q 0 = 1 := by norm_num [W, hp.1, hp.2.1, hq.1]
  have w1 := advance hq hp 0; norm_num [force, w0] at w1
  have w2 := advance hq hp 1; norm_num [force, w1, q2] at w2; have w3 := advance hq hp 2
  norm_num [force, w2, q3] at w3; exact ⟨w0, w1, w2, w3, by norm_num [p3, q3]⟩

private lemma negW {p q : ℕ → ℚ} (hp : num p force) (hq : den q) (n : ℕ) (hn : 3 ≤ n) :
    W p q n < 0 := by
  induction n, hn using Nat.le_induction with
  | base => rw [(first hp hq).2.2.2.1]; norm_num
  | succ n _ ih =>
    rw [advance hq hp]; have a : 0 < ((n + 1 : ℕ) : ℚ) ^ 2 := by positivity
    have g : 0 ≤ force n := by dsimp [force]; positivity
    linarith [mul_neg_of_pos_of_neg a ih, mul_nonneg g (positive hq (n + 1)).1.le]

private lemma increase {p s q : ℕ → ℚ} (hp : num p force) (hs : num s (fun _ => 0))
    (hq : den q) :
    StrictMono (fun n => s n / q n) ∧
      (∀ n : ℕ, (p n / q n < p (n + 1) / q (n + 1) ↔ n < 3)) ∧
        (∀ n : ℕ, 3 ≤ n → p (n + 1) / q (n + 1) < p n / q n) ∧
          ∀ n : ℕ, n ≠ 3 → p n / q n < 59 / 102 := by
  have sw (n : ℕ) : W s q n = fact n := by
    have h := explicitW hq hs n
    simp only [zero_mul, zero_div, sum_const_zero, sub_zero] at h
    exact (div_eq_one_iff_eq (fpos n).ne').mp h
  have cross (u : ℕ → ℚ) (n : ℕ) : u n / q n < u (n + 1) / q (n + 1) ↔ 0 < W u q n := by
    rw [← sub_pos, ratio hq]
    exact div_pos_iff_of_pos_right (mul_pos (positive hq n).1 (positive hq _).1)
  have pos (n : ℕ) (h : n < 3) : 0 < W p q n := by
    interval_cases n <;> rcases first hp hq with ⟨a, b, c, _, _⟩ <;> linarith
  have dec (n : ℕ) (h : 3 ≤ n) : p (n + 1) / q (n + 1) < p n / q n := by
    rw [← sub_neg, ratio hq]
    exact
      div_neg_of_neg_of_pos (negW hp hq n h) (mul_pos (positive hq n).1 (positive hq _).1)
  have dir (n : ℕ) : p n / q n < p (n + 1) / q (n + 1) ↔ n < 3 := by
    rw [cross]
    exact ⟨fun h => by by_contra! no; exact (negW hp hq _ no).not_gt h, fun h => pos n h⟩
  refine
    ⟨strictMono_nat_of_lt_succ (fun n => (cross s n).mpr ((sw n).symm ▸ fpos n)), dir,
      dec, ?_⟩
  intro n hn; rw [← (first hp hq).2.2.2.2]; rcases lt_or_gt_of_ne hn with h | h
  · have a := (dir 0).mpr (by decide); have b := (dir 1).mpr (by decide)
    have c := (dir 2).mpr (by decide); interval_cases n <;> linarith
  · have anti : StrictAnti (fun k : ℕ => p (k + 3) / q (k + 3)) :=
      strictAnti_nat_of_succ_lt
        (fun k => by
          simpa only [show k + 1 + 3 = k + 3 + 1 by omega] using dec (k + 3) (by omega))
    obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le h.le; rw [e, add_comm 3 k]
    exact anti (a := 0) (b := k) (by omega)

/-- **A turning point for two Euler approximants.**
Let $q_0=1,q_1=2$ and $p_0=s_0=0,p_1=s_1=1$. The denominators $q$ and
numerators $s$ obey $u_{n+2}=2(n+2)u_{n+1}-(n+1)^2u_n$. The recurrence
for $p$ has the additional term $-n/(n+2)$. For
$W_n(u)=u_{n+1}q_n-u_nq_{n+1}$ one has $W_n(s)=(n!)^2$ and
$$\frac{W_n(p)}{(n!)^2}=1-\sum_{j=0}^{n-1}\frac{j q_{j+1}}{(j+2)((j+1)!)^2}.$$
All denominators are positive. The Euler–Gompertz approximants $s_n/q_n$
increase strictly. The Euler-constant approximants $p_n/q_n$ increase up
to $p_3/q_3=59/102$ and decrease strictly thereafter. In particular,
$W_2(p)=5/3$ and $W_3(p)=-2$. No asymptotic input is needed.

Source: Jeffrey C. Lagarias, [Euler’s constant: Euler’s work and modern developments](https://arxiv.org/pdf/1303.1856#page=71),
§3.15, equation (3.15.7), Theorems 3.15.3–4 and Table 2, pp. 71–72.
The recurrences come from the survey; the sign change and unique maximum
are derived here. -/
public theorem a_unique_turning_point_for_the_shared_denominator_euler_approximants :
    ∀ p s q : ℕ → ℚ,
      q 0 = 1 →
        q 1 = 2 →
          p 0 = 0 →
            p 1 = 1 →
              s 0 = 0 →
                s 1 = 1 →
                  (∀ n, q (n + 2) = 2 * (n + 2 : ℕ) * q (n + 1) - (n + 1 : ℕ) ^ 2 * q n) →
                    (∀ n,
                        s (n + 2) = 2 * (n + 2 : ℕ) * s (n + 1) - (n + 1 : ℕ) ^ 2 * s n) →
                      (∀ n,
                          p (n + 2) =
                            2 * (n + 2 : ℕ) * p (n + 1) - (n + 1 : ℕ) ^ 2 * p n -
                              (n : ℚ) / (n + 2)) →
                        let W (u : ℕ → ℚ) (n : ℕ) := u (n + 1) * q n - u n * q (n + 1)
                        (∀ n,
                            0 < q n ∧
                              W s n = (n.factorial : ℚ) ^ 2 ∧
                                W p n / (n.factorial : ℚ) ^ 2 =
                                  1 -
                                    ∑ j ∈ range n,
                                      (j : ℚ) * q (j + 1) /
                                        ((j + 2) * ((j + 1).factorial : ℚ) ^ 2)) ∧
                          W p 2 = 5 / 3 ∧
                            W p 3 = -2 ∧
                              StrictMono (fun n => s n / q n) ∧
                                (∀ n, p n / q n < p (n + 1) / q (n + 1) ↔ n < 3) ∧
                                  (∀ n, 3 ≤ n → p (n + 1) / q (n + 1) < p n / q n) ∧
                                    p 3 / q 3 = 59 / 102 ∧
                                      ∀ n, n ≠ 3 → p n / q n < 59 / 102 := by
  intro p s q q0 q1 p0 p1 s0 s1 qr sr pr _; have hq : den q := ⟨q0, q1, qr⟩
  have hp : num p force := ⟨p0, p1, pr⟩
  have hs : num s (fun _ => 0) := ⟨s0, s1, fun n => by rw [sr, sub_zero]⟩
  obtain ⟨_, _, a, b, c⟩ := first hp hq; obtain ⟨d, e, f, g⟩ := increase hp hs hq
  refine ⟨?_, a, b, d, e, f, c, g⟩
  intro n; have t := explicitW hq hs n
  simp only [zero_mul, zero_div, sum_const_zero, sub_zero] at t
  refine ⟨(positive hq n).1, (div_eq_one_iff_eq (fpos n).ne').mp t, ?_⟩
  change W p q n / (n.factorial : ℚ) ^ 2 = _
  rw [show
      W p q n / (n.factorial : ℚ) ^ 2 =
        1 - ∑ j ∈ range n, force j * q (j + 1) / fact (j + 1)
      from explicitW hq hp n]
  congr 1; apply sum_congr rfl; intro j _; unfold force fact; field_simp


end EulerTurning
