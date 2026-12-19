/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.IntegerComplexityBounds
public import MathlibExt.NumberTheory.IntegerComplexityTwoPowMulThreePow
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper bounds and extremal expressions for integer complexity

Proves the remaining four statements from Juan Arias de Reyna, *Complexity of Natural Numbers*,
INTEGERS 24 (2024), Article A19 (<https://math.colgate.edu/~integers/y19/y19.pdf>):

* `complexity_le_lengthL` (Proposition 3): `‖n‖ ≤ L(n)` for every `n ≥ 1`, where `L` is
  determined by `L(1) = 1`, `L(p) = 1 + L(p - 1)` for primes `p`, and
  `L(p₁ ⋯ p_k) = L(p₁) + ⋯ + L(p_k)` for products of `k ≥ 2` primes.
* `lengthL_le_three_div_log_two_mul_log` (Proposition 4): `L(n) ≤ (3 / log 2) log n` for every
  `n ≥ 2`.
* `three_logb_three_le_complexity_le_lengthL` (Corollary 3):
  `3 log n / log 3 ≤ ‖n‖ ≤ L(n) ≤ 3 log n / log 2` for every `n ≥ 2`.
* `isGreatest_eval_of_count` (Proposition 5): for every `n ≥ 2`, the maximum value of an
  expression with `n` ones is `3^(n/3)`, `4 * 3^(n/3 - 1)`, or `2 * 3^(n/3)` according as
  `n % 3` is `0`, `1`, or `2`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.IntegerComplexityWanted

open IntegerComplexity

private theorem cx_one : cx 1 = 1 := by
  rw [cx, dite_eq_left (by omega : 0 < 1)]
  exact IntegerComplexity.complexity_one

private theorem cx_add_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    cx (a + b) ≤ cx a + cx b := by
  rw [cx, dite_eq_left (by omega : 0 < a + b), cx, dite_eq_left ha, cx, dite_eq_left hb]
  exact IntegerComplexity.complexity_add_le ⟨a, ha⟩ ⟨b, hb⟩

private theorem cx_mul_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    cx (a * b) ≤ cx a + cx b := by
  rw [cx, dite_eq_left (Nat.mul_pos ha hb), cx, dite_eq_left ha, cx, dite_eq_left hb]
  exact IntegerComplexity.complexity_mul_le ⟨a, ha⟩ ⟨b, hb⟩

private theorem cx_list_prod_le (l : List ℕ) (hl : ∀ p ∈ l, 0 < p) (hne : l ≠ []) :
    cx l.prod ≤ (l.map cx).sum := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      have ha : 0 < a := hl a (by simp)
      have ht : ∀ p ∈ b :: t', 0 < p := fun p hp => hl p (by simp [hp])
      have hprod_pos : 0 < (b :: t').prod := List.prod_pos ht
      calc
        cx (a :: b :: t').prod = cx (a * (b :: t').prod) := by simp
        _ ≤ cx a + cx (b :: t').prod := cx_mul_le ha hprod_pos
        _ ≤ cx a + ((b :: t').map cx).sum := Nat.add_le_add_left (ih ht (by simp)) _
        _ = ((a :: b :: t').map cx).sum := by simp

private theorem lengthL_mul (L : ℕ → ℕ)
    (hLprod : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → 2 ≤ l.length →
      L l.prod = (l.map L).sum)
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : L (a * b) = L a + L b := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hla : 1 ≤ a.primeFactorsList.length := by
    have hne : a.primeFactorsList ≠ [] := by
      intro h
      have := Nat.prod_primeFactorsList ha0
      rw [h] at this
      simp at this
      omega
    exact List.length_pos_of_ne_nil hne
  have hlb : 1 ≤ b.primeFactorsList.length := by
    have hne : b.primeFactorsList ≠ [] := by
      intro h
      have := Nat.prod_primeFactorsList hb0
      rw [h] at this
      simp at this
      omega
    exact List.length_pos_of_ne_nil hne
  have hsum (x : ℕ) (hx : 2 ≤ x) : L x = (x.primeFactorsList.map L).sum := by
    have hx0 : x ≠ 0 := by omega
    by_cases hlen : 2 ≤ x.primeFactorsList.length
    · have hp : ∀ p ∈ x.primeFactorsList, p.Prime :=
        fun p hp => Nat.prime_of_mem_primeFactorsList hp
      rw [← hLprod x.primeFactorsList hp hlen, Nat.prod_primeFactorsList hx0]
    · have hne : x.primeFactorsList ≠ [] := by
        intro h
        have := Nat.prod_primeFactorsList hx0
        rw [h] at this
        simp at this
        omega
      have hlen1 : x.primeFactorsList.length = 1 := by
        have := List.length_pos_of_ne_nil hne
        omega
      obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hlen1
      have hprod := Nat.prod_primeFactorsList hx0
      rw [hp, List.prod_singleton] at hprod
      rw [hp, List.map_singleton, List.sum_singleton, hprod]
  have hall : ∀ p ∈ a.primeFactorsList ++ b.primeFactorsList, p.Prime := by
    intro p hp
    rcases List.mem_append.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactorsList h
  have hlen : 2 ≤ (a.primeFactorsList ++ b.primeFactorsList).length := by
    rw [List.length_append]; omega
  have hprod : (a.primeFactorsList ++ b.primeFactorsList).prod = a * b := by
    rw [List.prod_append, Nat.prod_primeFactorsList ha0, Nat.prod_primeFactorsList hb0]
  rw [← hprod, hLprod _ hall hlen, List.map_append, List.sum_append, ← hsum a ha, ← hsum b hb]

/-- **Proposition 3**: `‖n‖ ≤ L(n)` for every positive `n`,
where `L` is the function of Definition 1, given by its
defining equations `L(1) = 1`, `L(p) = 1 + L(p - 1)` for
primes `p`, and `L(p₁ ⋯ p_k) = L(p₁) + ⋯ + L(p_k)` for
products of `k ≥ 2` primes.

Source: Juan Arias de Reyna, *Complexity of Natural
Numbers*, INTEGERS 24 (2024), Article A19, Definition 1 and
Proposition 3 (`integers-2024-A19-prop-3`). -/
theorem complexity_le_lengthL (L : ℕ → ℕ) (hL1 : L 1 = 1)
    (hLp : ∀ p : ℕ, p.Prime → L p = 1 + L (p - 1))
    (hLprod : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → 2 ≤ l.length →
      L l.prod = (l.map L).sum)
    (n : ℕ) (hn : 1 ≤ n) :
    cx n ≤ L n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [cx_one, hL1]
    · by_cases hp : n.Prime
      · rw [hLp n hp]
        have h1 : 1 ≤ n - 1 := by omega
        have hlt : n - 1 < n := by omega
        calc
          cx n = cx (1 + (n - 1)) := by congr 1; omega
          _ ≤ cx 1 + cx (n - 1) := cx_add_le (by omega) (by omega)
          _ = 1 + cx (n - 1) := by rw [cx_one]
          _ ≤ 1 + L (n - 1) := Nat.add_le_add_left (ih (n - 1) hlt h1) 1
      · have hne : n ≠ 0 := by omega
        have hlen : 2 ≤ n.primeFactorsList.length := by
          by_contra hlt
          have hne_list : n.primeFactorsList ≠ [] := by
            intro h
            have := Nat.prod_primeFactorsList hne
            rw [h] at this
            simp at this
            omega
          have hlen1 : n.primeFactorsList.length = 1 := by
            have := List.length_pos_of_ne_nil hne_list
            omega
          obtain ⟨p, hpf⟩ := List.length_eq_one_iff.mp hlen1
          have hprod := Nat.prod_primeFactorsList hne
          rw [hpf, List.prod_singleton] at hprod
          have hp' : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpf]; simp)
          exact hp (hprod ▸ hp')
        have hall : ∀ p ∈ n.primeFactorsList, p.Prime :=
          fun p hp => Nat.prime_of_mem_primeFactorsList hp
        have hpos : ∀ p ∈ n.primeFactorsList, 0 < p := fun p hp => (hall p hp).pos
        have hne_list : n.primeFactorsList ≠ [] := by
          intro h; rw [h] at hlen; simp at hlen
        have hle_sum : (n.primeFactorsList.map cx).sum ≤ (n.primeFactorsList.map L).sum := by
          apply List.sum_le_sum
          intro p hp_mem
          have hprime : p.Prime := hall p hp_mem
          have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactorsList hp_mem
          have hlt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) (by
            rintro rfl; exact hp hprime)
          exact ih p hlt hprime.one_lt.le
        calc
          cx n = cx n.primeFactorsList.prod := by rw [Nat.prod_primeFactorsList hne]
          _ ≤ (n.primeFactorsList.map cx).sum := cx_list_prod_le _ hpos hne_list
          _ ≤ (n.primeFactorsList.map L).sum := hle_sum
          _ = L n.primeFactorsList.prod := (hLprod _ hall hlen).symm
          _ = L n := by rw [Nat.prod_primeFactorsList hne]

/-- **Proposition 4**: `L(n) ≤ (3 / log 2) log n` for every
`n ≥ 2`, with `L` given by the defining equations of
Definition 1.

Source: Juan Arias de Reyna, *Complexity of Natural
Numbers*, INTEGERS 24 (2024), Article A19, Definition 1 and
Proposition 4 (`integers-2024-A19-prop-4`). -/
theorem lengthL_le_three_div_log_two_mul_log (L : ℕ → ℕ)
    (hL1 : L 1 = 1) (hLp : ∀ p : ℕ, p.Prime → L p = 1 + L (p - 1))
    (hLprod : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → 2 ≤ l.length →
      L l.prod = (l.map L).sum)
    (n : ℕ) (hn : 2 ≤ n) :
    (L n : ℝ) ≤ 3 / Real.log 2 * Real.log n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : L 2 = 2 := by rw [hLp 2 Nat.prime_two, hL1]
  have hL3 : L 3 = 3 := by rw [hLp 3 Nat.prime_three, show 3 - 1 = 2 by rfl, hL2]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h2 : n = 2
    · subst h2
      rw [hL2]
      have h : 3 / Real.log 2 * Real.log (2 : ℕ) = 3 := by
        push_cast; field_simp [hlog2.ne']
      linarith
    by_cases h3 : n = 3
    · subst h3
      rw [hL3]
      have hlog3 : Real.log 2 ≤ Real.log (3 : ℝ) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      push_cast
      linarith
    by_cases hp : n.Prime
    · have hodd : n % 2 = 1 := by
        have := hp.eq_two_or_odd
        omega
      let m := (n - 1) / 2
      have hm_eq : n - 1 = 2 * m := by dsimp [m]; omega
      have hm2 : 2 ≤ m := by dsimp [m]; omega
      have hmlt : m < n := by dsimp [m]; omega
      have hLm := ih m hmlt hm2
      have hLnm : L (n - 1) = 2 + L m := by
        rw [hm_eq, lengthL_mul L hLprod (by omega) hm2, hL2]
      have hLn : (L n : ℝ) = 3 + (L m : ℝ) := by
        rw [hLp n hp, hLnm]; push_cast; ring
      have hlogm : Real.log (2 * m : ℕ) = Real.log 2 + Real.log (m : ℕ) := by
        push_cast
        exact Real.log_mul (by norm_num) (by positivity)
      have hlog_le : Real.log (2 * m : ℕ) ≤ Real.log (n : ℕ) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast (by omega : 2 * m ≤ n)
      calc
        (L n : ℝ) = 3 + (L m : ℝ) := hLn
        _ ≤ 3 + 3 / Real.log 2 * Real.log (m : ℕ) := by linarith
        _ = 3 / Real.log 2 * (Real.log 2 + Real.log (m : ℕ)) := by field_simp [hlog2.ne']
        _ = 3 / Real.log 2 * Real.log (2 * m : ℕ) := by rw [← hlogm]
        _ ≤ 3 / Real.log 2 * Real.log (n : ℕ) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
    · obtain ⟨a, ha_dvd, ha2, haltn⟩ : ∃ a, a ∣ n ∧ 2 ≤ a ∧ a < n := by
        refine ⟨n.minFac, Nat.minFac_dvd n, ?_, ?_⟩
        · exact (Nat.minFac_prime (by omega)).two_le
        · exact lt_of_le_of_ne (Nat.minFac_le (by omega)) (by
            intro heq
            exact hp (heq ▸ Nat.minFac_prime (by omega)))
      let b := n / a
      have hab : a * b = n := Nat.mul_div_cancel' ha_dvd
      have hb2 : 2 ≤ b := by
        have hb0 : 0 < b := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) (by omega)
        by_contra hlt
        have hb1 : b = 1 := by omega
        rw [hb1, mul_one] at hab
        omega
      have hbltn : b < n := by
        calc
          b < 2 * b := by omega
          _ ≤ a * b := Nat.mul_le_mul_right b ha2
          _ = n := hab
      have hLa := ih a haltn ha2
      have hLb := ih b hbltn hb2
      have hLab : (L n : ℝ) = (L a : ℝ) + (L b : ℝ) := by
        rw [← hab, lengthL_mul L hLprod ha2 hb2]; push_cast; rfl
      have hlogab : Real.log (n : ℕ) = Real.log (a : ℕ) + Real.log (b : ℕ) := by
        rw [← hab]; push_cast
        exact Real.log_mul (by positivity) (by positivity)
      rw [hLab, hlogab]
      linarith

private theorem exists_expr_eval_count_aux (a b : ℕ) (ha : a ≤ 2) (hab : 1 ≤ 2 * a + 3 * b) :
    ∃ e : Expr, e.eval = 2 ^ a * 3 ^ b ∧ e.count = 2 * a + 3 * b := by
  induction b with
  | zero =>
    rcases a with _ | _ | _ | a
    · omega
    · exact ⟨.add .one .one, rfl, rfl⟩
    · exact ⟨.mul (.add .one .one) (.add .one .one), rfl, rfl⟩
    · omega
  | succ b ih =>
    by_cases h : 1 ≤ 2 * a + 3 * b
    · obtain ⟨e, he, hc⟩ := ih h
      refine ⟨.mul e (.add .one (.add .one .one)), ?_, ?_⟩
      · simp only [Expr.eval_mul, Expr.eval_add, Expr.eval_one, he, pow_succ, Nat.mul_assoc]
      · simp only [Expr.count_mul, Expr.count_add, Expr.count_one, hc]
        omega
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      exact ⟨.add .one (.add .one .one), rfl, rfl⟩

/-- **Proposition 5**: for `n > 1` the expressions
`Mₙ = M₃^k`, `M₃^(k-1) M₄`, `M₃^k M₂` (`n = 3k, 3k + 1, 3k + 2`)
are extremal: their value `3^k`, `4 * 3^(k-1)`, `2 * 3^k` is
the largest value of an expression with `n` ones.

Source: Juan Arias de Reyna, *Complexity of Natural
Numbers*, INTEGERS 24 (2024), Article A19, Proposition 5
(`integers-2024-A19-prop-5`). -/
theorem isGreatest_eval_of_count (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest {v | ∃ e : IntegerComplexity.Expr, e.count = n ∧ e.eval = v}
      (if n % 3 = 0 then 3 ^ (n / 3)
        else if n % 3 = 1 then 4 * 3 ^ (n / 3 - 1) else 2 * 3 ^ (n / 3)) := by
  have hrep : ∃ a b : ℕ, a ≤ 2 ∧ 2 * a + 3 * b = n ∧
      (if n % 3 = 0 then 3 ^ (n / 3)
        else if n % 3 = 1 then 4 * 3 ^ (n / 3 - 1) else 2 * 3 ^ (n / 3)) = 2 ^ a * 3 ^ b := by
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · refine ⟨0, n / 3, by omega, by omega, ?_⟩
      simp [h0]
    · refine ⟨2, n / 3 - 1, by omega, by omega, ?_⟩
      simp [h1]
    · refine ⟨1, n / 3, by omega, by omega, ?_⟩
      simp [h2]
  obtain ⟨a, b, ha, hab, heq⟩ := hrep
  rw [heq]
  constructor
  · obtain ⟨e, he, hc⟩ := exists_expr_eval_count_aux a b ha (by omega)
    exact ⟨e, hc.trans hab, he⟩
  · rintro v ⟨e, hcnt, rfl⟩
    by_contra hgt
    push Not at hgt
    have hlt := complexity_lt_of_gt_extremal a b e.eval ha (by omega) hgt
    have hcx : cx e.eval ≤ e.count := by
      have hpos : 0 < e.eval := Expr.eval_pos e
      rw [cx, dite_eq_left hpos]
      exact IntegerComplexity.complexity_le (n := ⟨e.eval, hpos⟩) (e := e) rfl
    omega

/-- **Corollary 3**: for every `n ≥ 2`,
`3 log n / log 3 ≤ ‖n‖ ≤ L(n) ≤ 3 log n / log 2`, with `L`
given by the defining equations of Definition 1.

Source: Juan Arias de Reyna, *Complexity of Natural
Numbers*, INTEGERS 24 (2024), Article A19, Corollary 3
(`integers-2024-A19-cor-3`). -/
theorem three_logb_three_le_complexity_le_lengthL (L : ℕ → ℕ)
    (hL1 : L 1 = 1) (hLp : ∀ p : ℕ, p.Prime → L p = 1 + L (p - 1))
    (hLprod : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → 2 ≤ l.length →
      L l.prod = (l.map L).sum)
    (n : ℕ) (hn : 2 ≤ n) :
    3 * Real.log n / Real.log 3 ≤ (cx n : ℝ) ∧ cx n ≤ L n ∧
      (L n : ℝ) ≤ 3 * Real.log n / Real.log 2 := by
  refine ⟨?_, complexity_le_lengthL L hL1 hLp hLprod n (by omega), ?_⟩
  · have hpos : 0 < n := by omega
    have hcx2 : 2 ≤ cx n := by
      by_contra hlt
      rw [cx, dite_eq_left hpos] at hlt
      obtain ⟨e, he, hc⟩ := IntegerComplexity.exists_optimal ⟨n, hpos⟩
      have he1 : e.count = 1 := by
        have := Expr.count_pos e
        omega
      have heval : e.eval = 1 := by
        cases e with
        | one => rfl
        | add e₁ e₂ =>
          have := Expr.count_pos e₁
          have := Expr.count_pos e₂
          simp [Expr.count_add] at he1; omega
        | mul e₁ e₂ =>
          have := Expr.count_pos e₁
          have := Expr.count_pos e₂
          simp [Expr.count_mul] at he1; omega
      have he' : e.eval = n := he
      omega
    obtain ⟨e, he, hc⟩ := IntegerComplexity.exists_optimal ⟨n, hpos⟩
    have hc_eq : e.count = cx n := by rw [cx, dite_eq_left hpos, hc]
    have hmax := (isGreatest_eval_of_count (cx n) hcx2).2 ⟨e, hc_eq, he⟩
    have hpow : n ^ 3 ≤ 3 ^ cx n := by
      have hmod : cx n % 3 = 0 ∨ cx n % 3 = 1 ∨ cx n % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · simp only [h0, ↓reduceIte] at hmax
        calc
          n ^ 3 ≤ (3 ^ (cx n / 3)) ^ 3 := Nat.pow_le_pow_left hmax 3
          _ = 3 ^ (cx n / 3 * 3) := (pow_mul 3 _ 3).symm
          _ = 3 ^ cx n := by congr 1; omega
      · simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hmax
        calc
          n ^ 3 ≤ (4 * 3 ^ (cx n / 3 - 1)) ^ 3 := Nat.pow_le_pow_left hmax 3
          _ = 64 * 3 ^ (3 * (cx n / 3 - 1)) := by
            rw [mul_pow, ← pow_mul, mul_comm (cx n / 3 - 1) 3]; norm_num
          _ ≤ 81 * 3 ^ (3 * (cx n / 3 - 1)) := Nat.mul_le_mul_right _ (by omega)
          _ = 3 ^ (3 * (cx n / 3 - 1) + 4) := by rw [pow_add]; ring
          _ = 3 ^ cx n := by congr 1; omega
      · simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          ↓reduceIte] at hmax
        calc
          n ^ 3 ≤ (2 * 3 ^ (cx n / 3)) ^ 3 := Nat.pow_le_pow_left hmax 3
          _ = 8 * 3 ^ (3 * (cx n / 3)) := by
            rw [mul_pow, ← pow_mul, mul_comm (cx n / 3) 3]; norm_num
          _ ≤ 9 * 3 ^ (3 * (cx n / 3)) := Nat.mul_le_mul_right _ (by omega)
          _ = 3 ^ (3 * (cx n / 3) + 2) := by rw [pow_add]; ring
          _ = 3 ^ cx n := by congr 1; omega
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    rw [div_le_iff₀ hlog3]
    have hpowR : ((n : ℝ) ^ 3) ≤ (3 : ℝ) ^ cx n := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity) hpowR
    rwa [Real.log_pow, Real.log_pow] at hlog
  · have h := lengthL_le_three_div_log_two_mul_log L hL1 hLp hLprod n hn
    linarith [div_mul_eq_mul_div (3 : ℝ) (Real.log 2) (Real.log (n : ℕ))]

end MathlibExt.NumberTheory.IntegerComplexityWanted
