/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Random 3-SAT with more than 5.2 clauses per variable is unsatisfiable with high probability

When do random formulas stop being satisfiable? In the random 3-SAT model of this library, a formula
on $n$ variables has $m$ clauses drawn independently and uniformly among the clauses on $3$ distinct
variables of $n$, each clause being a set of $3$ variables with a polarity for each, and $p(n, m)$
is the probability that the formula is satisfiable. A fixed assignment satisfies exactly
$7 \binom{n}{3}$ of the $8 \binom{n}{3}$ clauses, the number of formulas with $m$ clauses that it
satisfies is $(7/8)^m$ times the number of all such formulas, and $p(n, m) \le 2^n (7/8)^m$ for all
$n$ and $m$. Hence, for every $r > \log 2 / \log (8/7)$, and so for every $r > 5.2$, a formula with
$\lfloor r n \rfloor$ clauses is satisfiable with probability tending to $0$ as $n \to \infty$: it
is unsatisfiable with high probability.

**Setting.** The clauses, formulas, satisfiability, the probability $p(n, m)$ (taken to be $0$ when
there are no formulas, which happens exactly when $n < 3$ and $m > 0$), the upper threshold cutoffs
and the upper threshold are those of the random 3-SAT threshold model of this library. A real $\rho$
is an upper threshold cutoff when $p(n, \lfloor r n \rfloor) \to 0$ for every $r > \rho$, and the
upper threshold is the infimum of the cutoffs.

* `card_clauseSat`: for every $n$, an assignment of $n$ variables satisfies exactly $7 \binom{n}{3}$
  of the $8 \binom{n}{3}$ clauses, none when $n < 3$.
* `card_formula_sat`: for every $n$ and $m$, the number of formulas with $m$ clauses that an
  assignment satisfies is $(7/8)^m$ times the number of all such formulas; there are no such
  formulas when $n < 3$ and $m > 0$.
* `satProb_le`: $p(n, m) \le 2^n (7/8)^m$ for all $n$ and $m$.
* `isUpperCutoff_log`: for every $r > \log 2 / \log (8/7)$, $2^n (7/8)^{\lfloor r n \rfloor} \to 0$,
  and $\log 2 / \log (8/7)$ is an upper threshold cutoff.
* `upperThreshold_le`: the upper threshold is at most $\log 2 / \log (8/7)$.
* `lt_26_div_5`: $\log 2 / \log (8/7) < 5.2$, so $5.2$ is an upper threshold cutoff too.

## References

* J. Franco and M. Paull, *Probabilistic analysis of the Davis–Putnam procedure for solving the
  satisfiability problem*, Discrete Applied Mathematics 5 (1983).
-/

@[expose] public section

namespace CSLibExt.Combinatorics.RandomThreeSatFirstMoment

open CSLibExt.Combinatorics.RandomThreeSat

-- Satisfaction of a clause is decided by a search over its three variables.
private instance instDecidableClauseSat {n : ℕ} (a : Fin n → Bool) :
    DecidablePred (clauseSat a) :=
  fun c => inferInstanceAs (Decidable (∃ k ∈ c.1.1, a k = c.1.2 k))

-- Clauses have decidable equality, as pairs of a finite set and a function on a finite type.
private instance instDecidableEqClause {n : ℕ} : DecidableEq (Clause n) :=
  inferInstanceAs (DecidableEq {p : Finset (Fin n) × (Fin n → Bool) //
    p.1.card = 3 ∧ ∀ k : Fin n, k ∉ p.1 → p.2 k = false})

-- The clauses that an assignment falsifies correspond to their variable sets.
private def unsatEquiv {n : ℕ} (a : Fin n → Bool) :
    {x : Σ s : {s : Finset (Fin n) // s.card = 3}, (↥s.1 → Bool) // ¬ ∃ k, a k.1 = x.2 k} ≃
      {s : Finset (Fin n) // s.card = 3} where
  toFun x := x.1.1
  invFun s := ⟨⟨s, fun k => !a k.1⟩, fun ⟨k, hk⟩ => by simp at hk⟩
  left_inv := by
    rintro ⟨⟨s, q⟩, hq⟩
    have hq' : (fun k : ↥s.1 => !a k.1) = q := by
      funext k
      have := fun h => hq ⟨k, h⟩
      cases h : a k.1 <;> cases h' : q k <;> simp_all
    subst hq'
    rfl
  right_inv _ := rfl

/-- **For every $n$, an assignment of $n$ variables satisfies exactly $7 \binom{n}{3}$ of the
$8 \binom{n}{3}$ clauses on $3$ distinct variables.** For every $n$ and every assignment
$a : \{0, \dots, n - 1\} \to \{\mathrm{false}, \mathrm{true}\}$, the number of clauses on $3$
distinct variables of $n$, each variable with a polarity, that $a$ satisfies is $7 \binom{n}{3}$;
this is $0$ when $n < 3$.

Source: in substance, J. Franco and M. Paull, *Probabilistic analysis of the Davis–Putnam
procedure for solving the satisfiability problem*, Discrete Applied Mathematics 5 (1983). Derived
here: this statement. -/
theorem card_clauseSat {n : ℕ} (a : Fin n → Bool) :
    Nat.card {c : Clause n // clauseSat a c} = 7 * n.choose 3 := by
  rw [Nat.card_eq_fintype_card]
  have hu : Fintype.card {c : Clause n // ¬ clauseSat a c} = n.choose 3 := by
    rw [Fintype.card_congr ((clauseEquiv n).subtypeEquiv
      (q := fun x => ¬ ∃ k, a k.1 = x.2 k) fun c => ?_)]
    · rw [Fintype.card_congr (unsatEquiv a), Fintype.card_finset_len, Fintype.card_fin]
    · change ¬ (∃ k ∈ c.1.1, a k = c.1.2 k) ↔ ¬ ∃ k : ↥c.1.1, a k.1 = c.1.2 k.1
      simp only [Subtype.exists, exists_prop]
  have htot := Fintype.card_subtype_compl (fun c : Clause n => clauseSat a c)
  rw [card_clause, hu] at htot
  have hle := Fintype.card_subtype_le (fun c : Clause n => clauseSat a c)
  rw [card_clause] at hle
  omega

/-- **For every $n$ and $m$, the number of formulas with $m$ clauses drawn independently and
uniformly among the clauses on $3$ distinct variables of $n$ that an assignment satisfies is
$(7/8)^m$ times the number of all such formulas.** For every $n$, $m$ and every assignment $a$ of
$n$ variables, the number of formulas with $m$ clauses on $3$ distinct variables of $n$ that $a$
satisfies is $(7/8)^m$ times the number of all such formulas; both numbers are $0$ when $n < 3$ and
$m > 0$.

Source: in substance, J. Franco and M. Paull, *Probabilistic analysis of the Davis–Putnam
procedure for solving the satisfiability problem*, Discrete Applied Mathematics 5 (1983). Derived
here: this statement. -/
theorem card_formula_sat {n m : ℕ} (a : Fin n → Bool) :
    (Nat.card {F : Formula n m // ∀ j, clauseSat a (F j)} : ℝ) =
      (7 / 8) ^ m * Nat.card (Formula n m) := by
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (β := fun _ : Fin m => Clause n)
      (p := fun _ c => clauseSat a c)), Nat.card_pi, Nat.card_eq_fintype_card (α := Formula n m),
    Fintype.card_fun, card_clause, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_clauseSat]
  push_cast
  rw [← mul_pow]
  ring

/-- **A formula on $n$ variables with $m$ clauses drawn independently and uniformly among the
clauses on $3$ distinct variables of $n$ is satisfiable with probability at most $2^n (7/8)^m$.**
For all $n$ and $m$, the probability $p(n, m)$ that a uniformly random formula with $m$ clauses on
$3$ distinct variables of $n$ is satisfiable, taken to be $0$ when there is no such formula,
satisfies $p(n, m) \le 2^n (7/8)^m$.

Source: in substance, J. Franco and M. Paull, *Probabilistic analysis of the Davis–Putnam
procedure for solving the satisfiability problem*, Discrete Applied Mathematics 5 (1983). Derived
here: this statement. -/
theorem satProb_le (n m : ℕ) : satProb n m ≤ 2 ^ n * (7 / 8) ^ m := by
  have hsat : Nat.card {F : Formula n m // Satisfiable F} ≤
      ∑ a : Fin n → Bool, Nat.card {F : Formula n m // ∀ j, clauseSat a (F j)} := by
    have hsurj : Function.Surjective
        (fun x : (Σ a : Fin n → Bool, {F : Formula n m // ∀ j, clauseSat a (F j)}) =>
          (⟨x.2.1, x.1, x.2.2⟩ : {F : Formula n m // Satisfiable F})) := by
      rintro ⟨F, a, ha⟩
      exact ⟨⟨a, F, ha⟩, rfl⟩
    exact (Nat.card_le_card_of_surjective _ hsurj).trans_eq Nat.card_sigma
  rw [satProb, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  rcases Nat.eq_zero_or_pos (Nat.card (Formula n m)) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, div_zero]
    positivity
  have hpos' : (0 : ℝ) < Nat.card (Formula n m) := by exact_mod_cast hpos
  rw [div_le_iff₀ hpos']
  calc (Nat.card {F : Formula n m // Satisfiable F} : ℝ)
      ≤ ∑ a : Fin n → Bool, (Nat.card {F : Formula n m // ∀ j, clauseSat a (F j)} : ℝ) := by
        exact_mod_cast hsat
    _ = 2 ^ n * (7 / 8) ^ m * Nat.card (Formula n m) := by
        simp only [card_formula_sat, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

-- Probabilities of satisfiability are nonnegative.
private theorem satProb_nonneg (n m : ℕ) : 0 ≤ satProb n m :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **For every $r > \log 2 / \log (8/7)$, $2^n (7/8)^{\lfloor r n \rfloor} \to 0$, and a formula on
$n$ variables with $\lfloor r n \rfloor$ clauses drawn independently and uniformly among the clauses
on $3$ distinct variables is satisfiable with probability tending to $0$.** For every real
$r > \log 2 / \log (8/7)$, $2^n (7/8)^{\lfloor r n \rfloor} \to 0$ as $n \to \infty$; and the real
$\log 2 / \log (8/7)$ is an upper threshold cutoff: for every real $r > \log 2 / \log (8/7)$,
$p(n, \lfloor r n \rfloor) \to 0$ as $n \to \infty$.

Source: in substance, J. Franco and M. Paull, *Probabilistic analysis of the Davis–Putnam
procedure for solving the satisfiability problem*, Discrete Applied Mathematics 5 (1983). Derived
here: this statement. -/
theorem isUpperCutoff_log :
    (∀ r : ℝ, Real.log 2 / Real.log (8 / 7) < r →
      Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ n * (7 / 8) ^ ⌊r * (n : ℝ)⌋₊) Filter.atTop (nhds 0)) ∧
    IsUpperCutoff (Real.log 2 / Real.log (8 / 7)) := by
  have hmaj : ∀ r : ℝ, Real.log 2 / Real.log (8 / 7) < r →
      Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ n * (7 / 8) ^ ⌊r * (n : ℝ)⌋₊) Filter.atTop
        (nhds 0) := by
    intro r hr
    have hl : 0 < Real.log (8 / 7) := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ hl] at hr
    set q : ℝ := 2 * (7 / 8 : ℝ) ^ r with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by
      have h78 : Real.log (7 / 8) = - Real.log (8 / 7) := by
        rw [← Real.log_inv]
        norm_num
      rw [hq, Real.rpow_def_of_pos (by norm_num), h78,
        ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_add, ← Real.exp_zero,
        Real.exp_lt_exp]
      nlinarith
    have hbound : ∀ n : ℕ, (2 : ℝ) ^ n * (7 / 8) ^ ⌊r * (n : ℝ)⌋₊ ≤ 8 / 7 * q ^ n := by
      intro n
      have hk : r * n - 1 ≤ (⌊r * (n : ℝ)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (r * (n : ℝ))]
      have h1 : (7 / 8 : ℝ) ^ ⌊r * (n : ℝ)⌋₊ ≤ (7 / 8 : ℝ) ^ (r * n - 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk
      have h2 : (7 / 8 : ℝ) ^ (r * n - 1) = 8 / 7 * ((7 / 8 : ℝ) ^ r) ^ n := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
        field_simp
      calc (2 : ℝ) ^ n * (7 / 8) ^ ⌊r * (n : ℝ)⌋₊ ≤ 2 ^ n * (8 / 7 * ((7 / 8 : ℝ) ^ r) ^ n) := by
            rw [← h2]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 8 / 7 * q ^ n := by rw [hq, mul_pow]; ring
    have hlim : Filter.Tendsto (fun n : ℕ => 8 / 7 * q ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (8 / 7 : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => by positivity) hbound
  exact ⟨hmaj, fun r hr => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmaj r hr)
    (fun n => satProb_nonneg _ _) (fun n => satProb_le n _)⟩

/-- **The upper threshold of random 3-SAT, with clauses drawn independently and uniformly among the
clauses on $3$ distinct variables, is at most $\log 2 / \log (8/7)$.** The infimum of the upper
threshold cutoffs is at most $\log 2 / \log (8/7)$.

Source: in substance, J. Franco and M. Paull, *Probabilistic analysis of the Davis–Putnam
procedure for solving the satisfiability problem*, Discrete Applied Mathematics 5 (1983). Derived
here: this statement. -/
theorem upperThreshold_le : upperThreshold ≤ Real.log 2 / Real.log (8 / 7) := by
  refine csInf_le ⟨0, fun ρ hρ => ?_⟩ isUpperCutoff_log.2
  refine not_lt.1 fun h => ?_
  have := hρ 0 h
  simp only [zero_mul, Nat.floor_zero, satProb_zero] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

/-- **$\log 2 / \log (8/7) < 5.2$, so for every $r > 5.2$ a formula on $n$ variables with
$\lfloor r n \rfloor$ clauses drawn independently and uniformly among the clauses on $3$ distinct
variables is satisfiable with probability tending to $0$.** The real $\log 2 / \log (8/7)$ is less
than $26/5$, and $26/5$ is an upper threshold cutoff.

Source: in substance, J. Franco and M. Paull, *Probabilistic analysis of the Davis–Putnam
procedure for solving the satisfiability problem*, Discrete Applied Mathematics 5 (1983). Derived
here: this statement. -/
theorem lt_26_div_5 :
    Real.log 2 / Real.log (8 / 7) < 26 / 5 ∧ IsUpperCutoff (26 / 5) := by
  have hlt : Real.log 2 / Real.log (8 / 7) < 26 / 5 := by
    have hl : 0 < Real.log (8 / 7) := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ hl]
    have h : Real.log ((2 : ℝ) ^ 5) < Real.log ((8 / 7 : ℝ) ^ 26) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  exact ⟨hlt, isUpperCutoff_log.2.mono hlt.le⟩

end CSLibExt.Combinatorics.RandomThreeSatFirstMoment
