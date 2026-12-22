/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/393.lean` (width definitions, elementary lemmas on
factors and existence of the minimum, and statements of the asymptotic results).
Formal Conjectures, revision 052e41081fc7cd924311c33dbde51b56b2d6dd40.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.NumberTheory.AbcGap
public import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Minimum widths of factorial factorizations under abc

For Erdős #393 we consider products of distinct positive integers with both endpoints
present. Under abc, a fixed bound on the width gives an exponential bound in $n$ for
each endpoint by `MetaMathlibExt.abc_gap_bound`. The number of factors is bounded too,
so their product eventually falls short of $n!$.

Each conditional theorem assumes `MetaMathlibExt.AbcConjecture`, the signed form with a
constant whose statement is that of the target `MetaMathlibExt.abc_conjecture` in `WantedExt`.
Formal Conjectures assumes instead the form with finitely many exceptions (`ABC.abc`); the two
are equivalent by `MetaMathlibExt.abcConjecture_iff_finite`.

The definitions and elementary facts about the minimum follow Formal Conjectures
(`Erdos393.factor_dvd`, `Erdos393.factor_pos`, `Erdos393.hasWidth_exists` and
`Erdos393.f_hasWidth` in the revision cited below).
The endpoint estimate and the proof of divergence under abc are derived here.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosFactorialWidthFromAbc

open Filter UniqueFactorizationMonoid
open scoped Nat

open Nat in
/-- For every natural $n$, $\operatorname{rad}(n!) \le 4^n$ (derived here). -/
theorem radical_factorial_le (n : ℕ) : radical n.factorial ≤ 4 ^ n := by
  refine le_trans (le_of_eq ?_) (primorial_le_four_pow n)
  rw [Nat.radical_eq_prod_primeFactors, primorial]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  rw [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1, h.1⟩,
    fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1, Nat.factorial_ne_zero _⟩⟩

/-- **Endpoint bound under abc.** Assuming abc there is a real $K \ge 1$ such that for
all positive integers $a,m$ and all naturals $n$, if the radicals of $a$ and $a+m$ both
divide $\operatorname{rad}(n!)$, then $a+m \le (K 16^n m)^2$ (derived here). -/
lemma factorial_endpoints_bound (habc : MetaMathlibExt.AbcConjecture) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a m n : ℕ, 0 < a → 0 < m → radical a ∣ radical (n !) →
      radical (a + m) ∣ radical (n !) →
      (↑(a + m : ℕ) : ℝ) ≤ (K * 16 ^ n * m) ^ 2 := by
  obtain ⟨K, hK, h⟩ := MetaMathlibExt.abc_gap_bound habc (by norm_num : (0 : ℝ) < 1 / 2)
  have pk : 0 < K := by linarith
  refine ⟨K, hK, ?_⟩
  intro a m n ha hm da db
  have r : radical (a * (a + m)) ≤ 16 ^ n := by
    have aux {x : ℕ} (d : radical x ∣ radical (n !)) : radical x ≤ 4 ^ n :=
      (Nat.le_of_dvd (Nat.radical_pos _) d).trans
        (radical_factorial_le _)
    refine (Nat.le_of_dvd (mul_pos (Nat.radical_pos _) (Nat.radical_pos _))
      radical_mul_dvd).trans ?_
    rw [show 16 = 4 * 4 by rfl, mul_pow]
    exact Nat.mul_le_mul (aux da) (aux db)
  have pc : (0 : ℝ) < ↑(a + m : ℕ) := by positivity
  have u : (↑(a + m : ℕ) : ℝ) ≤ K * 16 ^ n * m * (↑(a + m : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    apply (h _ _ _ ha hm rfl).trans
    gcongr; exact_mod_cast r
  apply le_of_mul_le_mul_right _ pc
  calc
    _ = (↑(a + m : ℕ) : ℝ) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ pc.le u 2
    _ = _ := by rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt pc.le]

private lemma exp_lt_fact (A B : ℝ) : ∀ᶠ n : ℕ in atTop, A * B ^ n < n ! := by
  have lim := (FloorSemiring.tendsto_pow_div_factorial_atTop B).const_mul A
  filter_upwards [lim.eventually_lt_const (show A * 0 < 1 by simp)] with n h
  rwa [← mul_div_assoc, div_lt_one (by exact_mod_cast Nat.factorial_pos n)] at h

/-- **Exact width of a factorial factorization.** For naturals $n,m$, we require $m \ge 1$
and a set of distinct factors of $n!$ whose product is $n!$, with minimum $a$ and maximum
$a+m$. Both endpoints must occur. Interior values may be omitted. The factors are positive
because $n!$ is nonzero.

Source: The Formal Conjectures Authors, *Formal Conjectures* (2026),
`FormalConjectures/ErdosProblems/393.lean` (`Erdos393.HasWidth`,
revision `052e41081fc7cd924311c33dbde51b56b2d6dd40`). -/
def HasWidth (n m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ a : ℕ, ∃ s : Finset ℕ, s ⊆ Finset.Icc a (a + m) ∧
    a ∈ s ∧ a + m ∈ s ∧ s.prod id = n.factorial

/-- **Minimum factorial width.** For $n \ge 2$ this is the least positive difference
between the largest and smallest of at least two distinct positive integers with product
$n!$. For $n = 0,1$ the set is empty and its infimum in $\mathbb{N}$ is the sentinel $0$.

Source: The Formal Conjectures Authors, *Formal Conjectures* (2026),
`FormalConjectures/ErdosProblems/393.lean` (`Erdos393.f`,
revision `052e41081fc7cd924311c33dbde51b56b2d6dd40`). -/
noncomputable def factorialWidth (n : ℕ) : ℕ :=
  sInf {m : ℕ | HasWidth n m}

private theorem factor_dvd {n : ℕ} {s : Finset ℕ} (hp : s.prod id = n.factorial)
    {x : ℕ} (hx : x ∈ s) : x ∣ n.factorial := by
  rw [← hp]
  exact Finset.dvd_prod_of_mem id hx

private theorem factor_pos {n : ℕ} {s : Finset ℕ} (hp : s.prod id = n.factorial)
    {x : ℕ} (hx : x ∈ s) : 0 < x :=
  Nat.pos_of_dvd_of_pos (factor_dvd hp hx) (Nat.factorial_pos _)

private theorem hasWidth_exists (n : ℕ) (hn : 2 ≤ n) : ∃ m, HasWidth n m := by
  have hp : (Finset.Ico 1 (n + 1)).prod id = n.factorial :=
    Finset.prod_Ico_id_eq_factorial n
  refine ⟨n - 1, by omega, 1, Finset.Ico 1 (n + 1), ?_, ?_, ?_, hp⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩

/-- **Attainment of minimum width.** For $n \ge 2$ some factorization of $n!$ into
distinct positive integers has the positive width `factorialWidth n`.

Source: The Formal Conjectures Authors, *Formal Conjectures* (2026),
`FormalConjectures/ErdosProblems/393.lean` (`Erdos393.f_hasWidth`,
revision `052e41081fc7cd924311c33dbde51b56b2d6dd40`). -/
theorem factorialWidth_hasWidth (n : ℕ) (hn : 2 ≤ n) : HasWidth n (factorialWidth n) := by
  exact Nat.sInf_mem (s := {m | HasWidth n m}) (hasWidth_exists n hn)

/-- **Zero width.** The sentinel occurs exactly at $n = 0,1$ (derived here).
In both cases $n! = 1$, so distinct positive endpoints are impossible. -/
theorem factorialWidth_eq_zero_iff {n : ℕ} : factorialWidth n = 0 ↔ n ≤ 1 := by
  constructor
  · intro h
    by_contra! hn
    have := (factorialWidth_hasWidth n hn).1
    omega
  · intro hn
    refine Nat.sInf_eq_zero.mpr (Or.inr (Set.eq_empty_of_forall_notMem ?_))
    rintro m ⟨hm, a, s, _, ha, hb, hp⟩
    have da := factor_dvd hp ha
    have db := factor_dvd hp hb
    rw [Nat.factorial_eq_one.mpr hn, Nat.dvd_one] at da db
    omega

/-- **Erdős #393, Luca's variant.** Assuming abc, for every natural $M$ there is a
threshold $N(M)$ such that the minimum width of a factorization of $n!$ into at least
two distinct positive integers is at least $M$ for all $n \ge N(M)$. Formal Conjectures
credits Luca (Glas. Mat. Ser. III 37 (2002), 269–273) (not read; unverified) with showing
that abc implies, for each fixed $P \in \mathbb{Z}[x]$ of degree at least $2$, that
$P(x) = n!$ has only finitely many solutions. The degree restriction is needed, since
$P(x) = x$ has a solution for every $n$. Formal Conjectures adds that, as remarked on
erdosproblems.com, this implies the divergence of the minimum width under abc.
The Lean proof here does not use that route: it is derived here from the endpoint bound
`factorial_endpoints_bound`.

Source: The Formal Conjectures Authors, *Formal Conjectures* (2026),
`FormalConjectures/ErdosProblems/393.lean` (`Erdos393.erdos_393.variants.luca`,
revision `052e41081fc7cd924311c33dbde51b56b2d6dd40`). -/
theorem erdos_393.variants.luca (habc : MetaMathlibExt.AbcConjecture) :
    Tendsto factorialWidth atTop atTop := by
  obtain ⟨K, hK, h⟩ := factorial_endpoints_bound habc
  have pk : 0 < K := by linarith
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [eventually_ge_atTop 2,
    exp_lt_fact ((K * M) ^ (2 * (M + 1))) (16 ^ (2 * (M + 1)))] with n hn large
  by_contra! bad
  obtain ⟨hm, a, s, sub, ha, hb, hs⟩ := factorialWidth_hasWidth n hn
  have le := h a (factorialWidth n) n (factor_pos hs ha) hm
    (radical_dvd_radical (factor_dvd hs ha) (Nat.factorial_ne_zero n))
    (radical_dvd_radical (factor_dvd hs hb) (Nat.factorial_ne_zero n))
  have card : s.card ≤ M + 1 := by
    have u := Finset.card_le_card sub
    rw [Nat.card_Icc] at u; omega
  have bound : n ! ≤ (a + factorialWidth n) ^ (M + 1) := by
    rw [← hs]
    exact (Finset.prod_le_pow_card s id (a + factorialWidth n)
      fun _ hi => (Finset.mem_Icc.mp (sub hi)).2).trans
      (Nat.pow_le_pow_right (by omega) card)
  apply large.not_ge
  calc
    _ ≤ (↑(a + factorialWidth n : ℕ) : ℝ) ^ (M + 1) := by exact_mod_cast bound
    _ ≤ ((K * 16 ^ n * M) ^ 2) ^ (M + 1) := by
      apply pow_le_pow_left₀ (by positivity) (le.trans _) _
      gcongr
    _ = _ := by rw [← pow_mul, mul_right_comm, mul_pow, ← pow_mul, mul_comm n, pow_mul _ _ n]

/-- **Finite fibres of the minimum width.** Assuming abc, for each fixed natural $m$ only
finitely many indices $n$ have minimum factorial width equal to $m$. The fibre at $m=0$
consists of the sentinel indices $0,1$. The implication from abc is derived here.

Source: The Formal Conjectures Authors, *Formal Conjectures* (2026),
`FormalConjectures/ErdosProblems/393.lean` (`Erdos393.escapes_implies_finite_fibre`,
revision `052e41081fc7cd924311c33dbde51b56b2d6dd40`). -/
theorem finite_width_of_abc (habc : MetaMathlibExt.AbcConjecture) (m : ℕ) :
    {n : ℕ | factorialWidth n = m}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((erdos_393.variants.luca habc).eventually (eventually_gt_atTop m))
  exact (Set.finite_Iio N).subset fun n hn => lt_of_not_ge fun le => (hN n le).ne' hn

end MathlibExt.NumberTheory.ErdosFactorialWidthFromAbc
