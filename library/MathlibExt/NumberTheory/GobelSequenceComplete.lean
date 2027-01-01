/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GobelSequence
public import MathlibExt.NumberTheory.GobelSequenceAsymptoticExpansion
public import MathlibExt.NumberTheory.GobelSequenceError
public import MathlibExt.NumberTheory.GobelSequenceRootLimit
public import MathlibExt.NumberTheory.GobelSequenceRoots
public import MathlibExt.NumberTheory.GobelSequenceSomosBound
public import MathlibExt.NumberTheory.SomosLikeRoots
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import MathlibExt.NumberTheory.GobelSequenceGobelSequenceErrorEqTsumLe
public import MathlibExt.NumberTheory.GobelResidue
public import MathlibExt.NumberTheory.GobelSequenceGobelSequenceIntegralLeSixAndSevenIff
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Complete proofs for the $(k, l)$-Göbel sequence targets

This module proves the remaining three `theorem_wanted` statements from
`WantedExt.NumberTheory.GobelSequenceWanted` (Gima, Matsusaka, Miyazaki, and Yara,
*On Integrality and Asymptotic Behavior of the (k, l)-Göbel Sequences*,
Journal of Integer Sequences 27 (2024), Article 24.8.1):

* `MetaMathlibExt.gobelSequence_padic_key_properties` (Lemma 5)
* `MetaMathlibExt.somos_tsum_asymptotic_expansion` (Theorem 15 / Sondow–Hadjicostas)
* `MetaMathlibExt.gobelSequence_residues_singleton_or_injective` (Theorem 18)
-/

namespace MetaMathlibExt

open Filter Topology Asymptotics Finset Polynomial Set

@[expose] public section

/-! ### Part 1: $p$-adic key properties (`gobelSequence_padic_key_properties`) -/

section PadicKeyProperties

private def ValGe (p : ℕ) (s : ℤ) (x : ℚ) : Prop :=
  x = 0 ∨ s ≤ padicValRat p x

private lemma valGe_zero {p : ℕ} (s : ℤ) : ValGe p s 0 := Or.inl rfl

private lemma valGe_zero_iff {p : ℕ} (x : ℚ) : ValGe p 0 x ↔ 0 ≤ padicValRat p x := by
  constructor
  · rintro (rfl | h)
    · simp
    · exact h
  · intro h
    exact Or.inr h

private lemma valGe_mono {p : ℕ} {s t : ℤ} {x : ℚ} (hst : s ≤ t) (hx : ValGe p t x) :
    ValGe p s x :=
  hx.imp_right (le_trans hst)

private lemma valGe_neg {p : ℕ} {s : ℤ} {x : ℚ} (hx : ValGe p s x) : ValGe p s (-x) := by
  rcases hx with rfl | hx
  · exact Or.inl neg_zero
  · exact Or.inr (by simpa [padicValRat.neg] using hx)

private lemma valGe_natCast {p : ℕ} (m : ℕ) : ValGe p 0 (m : ℚ) :=
  Or.inr (zero_le_padicValRat_of_nat m)

variable {p : ℕ} [Fact p.Prime]

private lemma valGe_add {s : ℤ} {x y : ℚ} (hx : ValGe p s x) (hy : ValGe p s y) :
    ValGe p s (x + y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · rw [add_zero]; exact Or.inr hx
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add hxy))

private lemma valGe_sub {s : ℤ} {x y : ℚ} (hx : ValGe p s x) (hy : ValGe p s y) :
    ValGe p s (x - y) := by
  rw [sub_eq_add_neg]
  exact valGe_add hx (valGe_neg hy)

private lemma valGe_mul {s t : ℤ} {x y : ℚ} (hx : ValGe p s x) (hy : ValGe p t y) :
    ValGe p (s + t) (x * y) := by
  rcases hx with rfl | hx
  · exact Or.inl (zero_mul y)
  rcases hy with rfl | hy
  · exact Or.inl (mul_zero x)
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  by_cases hy0 : y = 0
  · exact Or.inl (by simp [hy0])
  exact Or.inr (by rw [padicValRat.mul hx0 hy0]; linarith)

/-- For a prime `p`, an integer lies in `p ^ r ℤ_(p)` if and only if `p ^ r` divides it. -/
private lemma valGe_intCast_iff {r : ℕ} {z : ℤ} : ValGe p r (z : ℚ) ↔ (p : ℤ) ^ r ∣ z := by
  rw [padicValInt_dvd_iff, ValGe, padicValRat.of_int]
  norm_cast

private lemma valGe_div_nat {s : ℤ} {x : ℚ} {m : ℕ} (hm : m ≠ 0) (hx : ValGe p s x) :
    ValGe p (s - padicValNat p m) (x / m) := by
  rcases hx with rfl | hx
  · exact Or.inl (zero_div _)
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  refine Or.inr ?_
  rw [padicValRat.div hx0 hm', padicValRat.of_nat, Nat.padicValNat_def]
  linarith

/-- For a prime `p`, if `x` lies in `p ^ s ℤ_(p)`, then `x ^ k` lies in `p ^ (k * s) ℤ_(p)`. -/
private lemma valGe_pow {k : ℕ} {s : ℤ} {x : ℚ} (hx : ValGe p s x) :
    ValGe p (k * s) (x ^ k) := by
  induction k with
  | zero => exact Or.inr (by simp)
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact valGe_mul ih hx

private lemma valGe_pow_zero {k : ℕ} {x : ℚ} (hx : ValGe p 0 x) : ValGe p 0 (x ^ k) := by
  simpa using valGe_pow (k := k) hx

private lemma valGe_sub_pow {k : ℕ} {s : ℤ} {x y : ℚ}
    (hx : ValGe p 0 x) (hy : ValGe p 0 y) (hxy : ValGe p s (x - y)) :
    ValGe p s (x ^ k - y ^ k) := by
  induction k with
  | zero => simp [valGe_zero]
  | succ k ih =>
    have hsp : x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) := by ring
    rw [hsp]
    have h1 : ValGe p s ((x - y) * x ^ k) := by
      simpa using valGe_mul hxy (valGe_pow_zero hx)
    have h2 : ValGe p s (y * (x ^ k - y ^ k)) := by
      simpa using valGe_mul hy ih
    exact valGe_add h1 h2

private lemma not_dvd_den_of_valGe_zero {x : ℚ} (hx : ValGe p 0 x) : ¬ p ∣ x.den := by
  intro hd
  have hvn : padicValInt p x.num = 0 := padicValInt.eq_zero_of_not_dvd fun hn =>
    (Fact.out : p.Prime).not_dvd_one (x.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hn) hd)
  have hvd := one_le_multiplicity_of_dvd x.den_nz hd
  have hge := (valGe_zero_iff x).mp hx
  rw [padicValRat_def] at hge
  omega

/-- For a prime `p`, dividing by a natural number `m` not divisible by `p` preserves membership
in `p ^ s ℤ_(p)`. -/
private lemma valGe_div_of_not_dvd {s : ℤ} {x : ℚ} {m : ℕ} (hm : ¬ p ∣ m) (hx : ValGe p s x) :
    ValGe p s (x / m) := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  simpa [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hm] using valGe_div_nat hm0 hx

/-- For a prime `p`, a natural number not divisible by `p` is a unit modulo `p ^ r`. -/
private lemma isUnit_natCast_of_not_dvd {r m : ℕ} (hm : ¬ p ∣ m) :
    IsUnit (m : ZMod (p ^ r)) :=
  (ZMod.isUnit_iff_coprime m (p ^ r)).mpr
    (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm).symm.pow_right r)

private lemma valGe_pow_sub_pow_of_modEq_totient {r k₁ k₂ : ℕ} {x : ℚ}
    (hx : ValGe p 0 x) (hk₁ : r ≤ k₁) (hk₂ : r ≤ k₂)
    (hk : k₁ ≡ k₂ [MOD (p ^ r).totient]) :
    ValGe p r (x ^ k₁ - x ^ k₂) := by
  by_cases hx1 : ValGe p 1 x
  · have hpow (k : ℕ) (hk' : r ≤ k) : ValGe p r (x ^ k) :=
      valGe_mono (by simpa using hk') (valGe_pow hx1)
    exact valGe_sub (hpow k₁ hk₁) (hpow k₂ hk₂)
  · have hden : ¬ p ∣ x.den := not_dvd_den_of_valGe_zero hx
    have hnum : ¬ p ∣ x.num.natAbs := fun h => hx1 (by
      rw [← Rat.num_div_den x]
      exact valGe_div_of_not_dvd hden (valGe_intCast_iff (r := 1).mpr
        (by simpa using Int.natCast_dvd.mpr h)))
    have hunit {a : ZMod (p ^ r)} (ha : IsUnit a) : a ^ k₁ = a ^ k₂ := by
      obtain ⟨u, rfl⟩ := ha
      exact_mod_cast congrArg Units.val (pow_eq_pow_of_modEq hk (ZMod.pow_totient u))
    have hnum_unit : IsUnit (x.num : ZMod (p ^ r)) := by
      have habs := isUnit_natCast_of_not_dvd (r := r) hnum
      rcases Int.natAbs_eq x.num with h | h
      · rw [h, Int.cast_natCast]; exact habs
      · rw [h, Int.cast_neg, Int.cast_natCast]; exact habs.neg
    have hxeq : x ^ k₁ - x ^ k₂ =
        ((x.num ^ k₁ * (x.den : ℤ) ^ k₂ - x.num ^ k₂ * (x.den : ℤ) ^ k₁ : ℤ) : ℚ) /
          ((x.den ^ (k₁ + k₂) : ℕ) : ℚ) := by
      have hden_q : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      conv_lhs => rw [← Rat.num_div_den x]
      push_cast
      rw [div_pow, div_pow, pow_add]
      field_simp [hden_q]
    rw [hxeq]
    refine valGe_div_of_not_dvd (fun h => hden ((Fact.out : p.Prime).dvd_of_dvd_pow h))
      (valGe_intCast_iff.mpr ?_)
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hunit hnum_unit, hunit (isUnit_natCast_of_not_dvd hden), sub_self]

/-- The Göbel recurrence solved for the next term, for an index `n ≥ 1`. -/
private lemma gobelSequence_succ_eq_div (k l : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    gobelSequence k l (n + 1) =
      gobelSequence k l n * ((n : ℚ) + gobelSequence k l n ^ (k - 1)) / ((n + 1 : ℕ) : ℚ) := by
  rw [eq_div_iff (by positivity), mul_comm, ← gobelSequence_succ k l n hn, Nat.cast_succ]

private lemma padicValRat_gobelSequence_nonneg_of_lt (k l n : ℕ)
    (hn : 1 ≤ n) (hnp : n < p) :
    0 ≤ padicValRat p (gobelSequence k l n) := by
  rw [← valGe_zero_iff]
  induction n, hn using Nat.le_induction with
  | base =>
    rw [gobelSequence_one]
    exact valGe_natCast l
  | succ n hn ih =>
    have hih : ValGe p 0 (gobelSequence k l n) := ih (by omega)
    rw [gobelSequence_succ_eq_div k l hn]
    exact valGe_div_of_not_dvd (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hnp)
      (by simpa using valGe_mul hih (valGe_add (valGe_natCast n) (valGe_pow_zero hih)))

/-- For a prime `p`, the valuation of `(n + 1)!` is that of `n!` plus that of `n + 1`. -/
private lemma padicValNat_factorial_succ (n : ℕ) :
    padicValNat p (n + 1).factorial = padicValNat p n.factorial + padicValNat p (n + 1) := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def, Nat.factorial_succ,
    Nat.multiplicity_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n), add_comm]

/-- For a prime `p`, the valuation of `n!` is monotone in `n`. -/
private lemma padicValNat_factorial_mono {n N : ℕ} (h : n ≤ N) :
    padicValNat p n.factorial ≤ padicValNat p N.factorial := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, ← multiplicity_dvd_iff_le (Nat.factorial_ne_zero N)]
  exact (pow_multiplicity_dvd p _).trans (Nat.factorial_dvd_factorial h)

private lemma padicValRat_gobelSequence_succ_neg {k l n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : 1 ≤ n) (hneg : padicValRat p (gobelSequence k l n) < 0) :
    padicValRat p (gobelSequence k l (n + 1)) < 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hiff := gobelResidueWithSeed_eq_none_iff k l p (padicValNat p (m + 2).factorial) hk hl
    Fact.out
  refine (hiff (m + 2) (by omega) le_rfl).mp ?_
  rw [gobelResidueWithSeed_succ, (hiff (m + 1) hn
    (padicValNat_factorial_mono (Nat.le_succ _))).mpr hneg]

/-- **Congruence of Göbel sequences modulo powers of `p`.** Let `p` be prime, `k₁, k₂, l₁, l₂, n`
positive and `ν_p(n!) ≤ r`. If the exponents are equal, or both at least `r` and congruent modulo
`φ(p ^ r)`, and the seeds are congruent modulo `p ^ r`, then the two sequences are `p`-integral
at `n` together, and in that case their difference at `n` lies in `p ^ (r - ν_p(n!)) ℤ_(p)`. -/
private lemma gobelSequence_padic_congr {r k₁ k₂ l₁ l₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hn : 1 ≤ n) (hnr : padicValNat p n.factorial ≤ r)
    (hk : k₁ = k₂ ∨ r ≤ k₁ ∧ r ≤ k₂ ∧ k₁ ≡ k₂ [MOD (p ^ r).totient])
    (hl : l₁ ≡ l₂ [MOD p ^ r]) :
    (0 ≤ padicValRat p (gobelSequence k₁ l₁ n) ↔ 0 ≤ padicValRat p (gobelSequence k₂ l₂ n)) ∧
    (0 ≤ padicValRat p (gobelSequence k₁ l₁ n) →
      ValGe p ((r : ℤ) - padicValNat p n.factorial)
        (gobelSequence k₁ l₁ n - gobelSequence k₂ l₂ n)) := by
  have hp : p.Prime := Fact.out
  have hiff (m : ℕ) (hm : 1 ≤ m) (hmr : padicValNat p m.factorial ≤ r) :
      0 ≤ padicValRat p (gobelSequence k₁ l₁ m) ↔
        0 ≤ padicValRat p (gobelSequence k₂ l₂ m) := by
    rw [← not_lt, ← not_lt, ← gobelResidueWithSeed_eq_none_iff k₁ l₁ p r hk₁ hl₁ hp m hm hmr,
      ← gobelResidueWithSeed_eq_none_iff k₂ l₂ p r hk₂ hl₂ hp m hm hmr,
      gobelResidueWithSeed_eq_of_modEq hp hk hl hm]
  refine ⟨hiff n hn hnr, ?_⟩
  induction n, hn using Nat.le_induction with
  | base =>
    intro _
    refine valGe_mono (t := r) (by omega) ?_
    rw [gobelSequence_one, gobelSequence_one]
    simpa using (valGe_intCast_iff (z := (l₁ : ℤ) - l₂)).mpr (by exact_mod_cast hl.symm.dvd)
  | succ n hn ih =>
    intro h
    have hfact := padicValNat_factorial_succ (p := p) n
    have hg₁ : 0 ≤ padicValRat p (gobelSequence k₁ l₁ n) :=
      not_lt.mp fun hneg => h.not_gt (padicValRat_gobelSequence_succ_neg hk₁ hl₁ hn hneg)
    have hv₁ := (valGe_zero_iff _).mpr hg₁
    have hv₂ := (valGe_zero_iff _).mpr ((hiff n hn (by omega)).mp hg₁)
    have hdiff := ih (by omega) hg₁
    have hpow : ValGe p ((r : ℤ) - padicValNat p n.factorial)
        (gobelSequence k₁ l₁ n ^ k₁ - gobelSequence k₁ l₁ n ^ k₂) := by
      rcases hk with rfl | ⟨hr₁, hr₂, hmod⟩
      · rw [sub_self]; exact valGe_zero _
      · exact valGe_mono (by omega) (valGe_pow_sub_pow_of_modEq_totient hv₁ hr₁ hr₂ hmod)
    have hsub : gobelSequence k₁ l₁ (n + 1) - gobelSequence k₂ l₂ (n + 1) =
        ((n : ℚ) * (gobelSequence k₁ l₁ n - gobelSequence k₂ l₂ n) +
          ((gobelSequence k₁ l₁ n ^ k₁ - gobelSequence k₁ l₁ n ^ k₂) +
            (gobelSequence k₁ l₁ n ^ k₂ - gobelSequence k₂ l₂ n ^ k₂))) / ((n + 1 : ℕ) : ℚ) := by
      rw [gobelSequence_succ_eq_div k₁ l₁ hn, gobelSequence_succ_eq_div k₂ l₂ hn, ← sub_div,
        mul_add, mul_add, mul_pow_sub_one (by omega), mul_pow_sub_one (by omega)]
      ring
    rw [hsub, hfact, Nat.cast_add, ← sub_sub]
    exact valGe_div_nat (Nat.succ_ne_zero n) (valGe_add
      (by simpa using valGe_mul (valGe_natCast n) hdiff)
      (valGe_add hpow (valGe_sub_pow hv₁ hv₂ hdiff)))

end PadicKeyProperties

/-- **Key $p$-adic properties of the $(k, l)$-Göbel sequences.** Let $p$ be a prime, let $N \ge 1$
be a natural number, let $r = \nu_p(N!)$, where $\nu_p$ is the $p$-adic valuation on $\mathbb{Q}$
(with $\nu_p(0) = 0$), and write $g_{k,l}$ for the $(k, l)$-Göbel sequence. Write
$\mathbb{Z}_{(p)}$ for the set of rational numbers $x$ with $\nu_p(x) \ge 0$, and for an integer
$s$ write $x \in p^s \mathbb{Z}_{(p)}$ when $x = 0$ or $\nu_p(x) \ge s$. Then:
(1) for all natural numbers $k, l \ge 1$, if $p > N$ then $g_{k,l}(N) \in \mathbb{Z}_{(p)}$;
(2) for all natural numbers $k, l \ge 1$ and $1 \le n \le N$, if
$g_{k,l}(n) \notin \mathbb{Z}_{(p)}$ then $g_{k,l}(n + 1) \notin \mathbb{Z}_{(p)}$;
(3) if $p \le N$, then for all natural numbers $k_1, k_2 \ge r$ with
$k_1 \equiv k_2 \pmod{\varphi(p^r)}$, where $\varphi$ is Euler's totient function, all $l \ge 1$
and all $1 \le n \le N$: $g_{k_1,l}(n) \in \mathbb{Z}_{(p)}$ if and only if
$g_{k_2,l}(n) \in \mathbb{Z}_{(p)}$, and in that case
$g_{k_1,l}(n) - g_{k_2,l}(n) \in p^{r - \nu_p(n!)} \mathbb{Z}_{(p)}$;
(4) if $p \le N$, then for all natural numbers $k, l_1, l_2 \ge 1$ with
$l_1 \equiv l_2 \pmod{p^r}$ and all $1 \le n \le N$: $g_{k,l_1}(n) \in \mathbb{Z}_{(p)}$ if and
only if $g_{k,l_2}(n) \in \mathbb{Z}_{(p)}$, and in that case
$g_{k,l_1}(n) - g_{k,l_2}(n) \in p^{r - \nu_p(n!)} \mathbb{Z}_{(p)}$.

Source: Gima, Matsusaka, Miyazaki, and Yara, *On Integrality and Asymptotic
Behavior of the (k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024),
Article 24.8.1, Lemma 5 (`jis-2024-24.8.1-lem-5`). -/
public theorem gobelSequence_padic_key_properties (p : ℕ) (hp : p.Prime)
    (N : ℕ) (hN : 1 ≤ N) :
    (∀ k l : ℕ, 1 ≤ k → 1 ≤ l → N < p → 0 ≤ padicValRat p (gobelSequence k l N)) ∧
    (∀ k l n : ℕ, 1 ≤ k → 1 ≤ l → 1 ≤ n → n ≤ N →
        padicValRat p (gobelSequence k l n) < 0 →
          padicValRat p (gobelSequence k l (n + 1)) < 0) ∧
    (∀ k₁ k₂ l n : ℕ, p ≤ N → 1 ≤ l → 1 ≤ n → n ≤ N →
        padicValNat p N.factorial ≤ k₁ → padicValNat p N.factorial ≤ k₂ →
        k₁ ≡ k₂ [MOD (p ^ padicValNat p N.factorial).totient] →
        ((0 ≤ padicValRat p (gobelSequence k₁ l n) ↔
            0 ≤ padicValRat p (gobelSequence k₂ l n)) ∧
          (0 ≤ padicValRat p (gobelSequence k₁ l n) →
            gobelSequence k₁ l n - gobelSequence k₂ l n = 0 ∨
              ((padicValNat p N.factorial : ℤ) - padicValNat p n.factorial
                ≤ padicValRat p (gobelSequence k₁ l n - gobelSequence k₂ l n))))) ∧
    (∀ k l₁ l₂ n : ℕ, p ≤ N → 1 ≤ k → 1 ≤ l₁ → 1 ≤ l₂ → 1 ≤ n → n ≤ N →
        l₁ ≡ l₂ [MOD p ^ padicValNat p N.factorial] →
        ((0 ≤ padicValRat p (gobelSequence k l₁ n) ↔
            0 ≤ padicValRat p (gobelSequence k l₂ n)) ∧
          (0 ≤ padicValRat p (gobelSequence k l₁ n) →
            gobelSequence k l₁ n - gobelSequence k l₂ n = 0 ∨
              ((padicValNat p N.factorial : ℤ) - padicValNat p n.factorial
                ≤ padicValRat p (gobelSequence k l₁ n - gobelSequence k l₂ n))))) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k l _ _ hNp
    exact padicValRat_gobelSequence_nonneg_of_lt k l N hN hNp
  · intro k l n hk hl hn _ hneg
    exact padicValRat_gobelSequence_succ_neg hk hl hn hneg
  · intro k₁ k₂ l n hpN hl hn hnN hk₁ hk₂ hkmod
    have hr : 1 ≤ padicValNat p N.factorial := by
      rw [Nat.padicValNat_def]
      exact one_le_multiplicity_of_dvd (Nat.factorial_ne_zero N) (hp.dvd_factorial.mpr hpN)
    exact gobelSequence_padic_congr (hr.trans hk₁) (hr.trans hk₂) hl hl hn
      (padicValNat_factorial_mono hnN) (Or.inr ⟨hk₁, hk₂, hkmod⟩) rfl
  · intro k l₁ l₂ n _ hk hl₁ hl₂ hn hnN hlmod
    exact gobelSequence_padic_congr hk hk hl₁ hl₂ hn (padicValNat_factorial_mono hnN)
      (Or.inl rfl) hlmod

/-! ### Part 2: Sondow–Hadjicostas asymptotic expansion (`somos_tsum_asymptotic_expansion`) -/

namespace GobelExpansionComplete

open GobelExpansion (moment logPoly expPoly coeff exp_log_sum_isBigO)

private lemma moment_eq_tsum_nat {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    moment k (j + 1) = ∑' i : ℕ, (i : ℝ) ^ (j + 1) / (k : ℝ) ^ i := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hr : ‖(k : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hk'
  have hs : Summable (fun i : ℕ => (i : ℝ) ^ (j + 1) / (k : ℝ) ^ i) := by
    simpa only [inv_pow, div_eq_mul_inv] using summable_pow_mul_geometric_of_norm_lt_one (j + 1) hr
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero j), zero_div, zero_add,
    Nat.cast_add, Nat.cast_one, moment]

private noncomputable def expTrunc (r : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ h ∈ range (r + 1), C (1 / (h.factorial : ℝ)) * p ^ h

private lemma expPoly_eq_expTrunc (k R : ℕ) : expPoly k R = expTrunc R (logPoly k R) :=
  rfl

private lemma expTrunc_add_dvd (r : ℕ) {p q : ℝ[X]}
    (hp : (X : ℝ[X]) ∣ p) (hq : (X : ℝ[X]) ∣ q) :
    (X : ℝ[X]) ^ (r + 1) ∣ expTrunc r (p + q) - expTrunc r p * expTrunc r q := by
  let π := Ideal.Quotient.mk (Ideal.span {(X : ℝ[X]) ^ (r + 1)})
  have hnil {f : ℝ[X]} (hf : X ∣ f) : π f ^ (r + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_dvd]
    exact pow_dvd_pow_of_dvd hf _
  have hexp {f : ℝ[X]} (hf : X ∣ f) : π (expTrunc r f) = IsNilpotent.exp (π f) := by
    rw [IsNilpotent.exp_eq_sum (hnil hf), expTrunc, map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← map_pow]
    change π _ = π ((h.factorial : ℚ)⁻¹ • f ^ h)
    congr 1
    ext
    simp [Rat.smul_def]
  rw [← Ideal.Quotient.eq_zero_iff_dvd]
  change π _ = 0
  rw [map_sub, map_mul, hexp (dvd_add hp hq), hexp hp, hexp hq, map_add,
    IsNilpotent.exp_add_of_commute (Commute.all _ _) ⟨_, hnil hp⟩ ⟨_, hnil hq⟩, sub_self]

private lemma expTrunc_sum_dvd {ι : Type*} (r : ℕ) (s : Finset ι)
    (f : ι → ℝ[X]) (hf : ∀ i ∈ s, (X : ℝ[X]) ∣ f i) :
    (X : ℝ[X]) ^ (r + 1) ∣ expTrunc r (∑ i ∈ s, f i) - ∏ i ∈ s, expTrunc r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    have h0 : expTrunc r 0 = 1 := by
      rw [expTrunc, Finset.sum_eq_single 0]
      · simp
      · intro h _ hh
        simp [zero_pow hh]
      · intro h; exact (h (mem_range.mpr (Nat.succ_pos r))).elim
    rw [h0, sub_self]
    exact dvd_zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : (X : ℝ[X]) ∣ f a := hf a (mem_insert_self a s)
    have hfs : (X : ℝ[X]) ∣ ∑ i ∈ s, f i :=
      Finset.dvd_sum fun i hi => hf i (mem_insert_of_mem hi)
    have h1 := expTrunc_add_dvd r hfa hfs
    have h2 := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have hsp : expTrunc r (f a + ∑ i ∈ s, f i) - expTrunc r (f a) * ∏ i ∈ s, expTrunc r (f i) =
        (expTrunc r (f a + ∑ i ∈ s, f i) - expTrunc r (f a) * expTrunc r (∑ i ∈ s, f i)) +
        expTrunc r (f a) * (expTrunc r (∑ i ∈ s, f i) - ∏ i ∈ s, expTrunc r (f i)) := by ring
    rw [hsp]
    exact dvd_add h1 (dvd_mul_of_dvd_right h2 _)

private lemma prod_monomial_eq {ι : Type*} (s : Finset ι) (d : ι → ℕ) (c : ι → ℝ) :
    ∏ i ∈ s, monomial (d i) (c i) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero_left]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Polynomial.monomial_mul_monomial,
      Finset.sum_insert ha, Finset.prod_insert ha]

private lemma coeff_eq_bell_sum {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    coeff k r =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin r => Finset.range (r + 1)).filter
          (fun m => ∑ j : Fin r, ((j : ℕ) + 1) * m j = r),
        ∏ j : Fin r, (1 / ((m j).factorial : ℝ)) *
          ((-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1) *
            ∑' i : ℕ, (i : ℝ) ^ ((j : ℕ) + 1) / (k : ℝ) ^ i) ^ (m j) := by
  let b : Fin r → ℝ := fun j => (-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1) * moment k ((j : ℕ) + 1)
  have hlp : logPoly k r = ∑ j : Fin r, monomial ((j : ℕ) + 1) (b j) := by
    rw [logPoly, ← Fin.sum_univ_eq_sum_range]
  have hX : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      (X : ℝ[X]) ∣ monomial ((j : ℕ) + 1) (b j) := by
    intro j _
    rw [X_dvd_iff, coeff_monomial_apply, ite_eq_right (Nat.succ_ne_zero _)]
  have hdvd : (X : ℝ[X]) ^ (r + 1) ∣
      expPoly k r - ∏ j : Fin r, expTrunc r (monomial ((j : ℕ) + 1) (b j)) := by
    rw [expPoly_eq_expTrunc, hlp]
    exact expTrunc_sum_dvd r (Finset.univ : Finset (Fin r))
      (fun j => monomial ((j : ℕ) + 1) (b j)) hX
  have hcoeff_eq : coeff k r =
      (∏ j : Fin r, expTrunc r (monomial ((j : ℕ) + 1) (b j))).coeff r := by
    have h0 := X_pow_dvd_iff.mp hdvd r (Nat.lt_succ_self r)
    rw [coeff_sub, sub_eq_zero] at h0
    exact h0
  have hexp_mono : ∀ j : Fin r, expTrunc r (monomial ((j : ℕ) + 1) (b j)) =
      ∑ m ∈ range (r + 1), monomial (((j : ℕ) + 1) * m) (1 / (m.factorial : ℝ) * b j ^ m) := by
    intro j
    simp only [expTrunc]
    apply Finset.sum_congr rfl
    intro m _
    rw [monomial_pow, C_mul_monomial]
  have hprod_sum : (∏ j : Fin r, ∑ m ∈ range (r + 1),
        monomial (((j : ℕ) + 1) * m) (1 / (m.factorial : ℝ) * b j ^ m)) =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (r + 1)),
        ∏ j : Fin r, monomial (((j : ℕ) + 1) * m j)
          (1 / ((m j).factorial : ℝ) * b j ^ m j) :=
    (Finset.sum_prod_piFinset (Finset.range (r + 1)) fun (j : Fin r) (m : ℕ) =>
      monomial (((j : ℕ) + 1) * m) (1 / (m.factorial : ℝ) * b j ^ m)).symm
  rw [hcoeff_eq]
  simp_rw [hexp_mono]
  rw [hprod_sum, finsetSum_coeff]
  simp_rw [prod_monomial_eq, coeff_monomial_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [b, moment_eq_tsum_nat hk]
  · rfl

end GobelExpansionComplete

/-- **Sondow–Hadjicostas asymptotic expansion.** Let $k \ge 2$ be a natural number. For $j \ge 1$
put $S_j = \sum_{i \ge 1} i^j / k^i$ and $b_j = (-1)^{j-1} S_j / j$, and for $r \ge 0$ let
$$a_r = \sum_{m_1 + 2 m_2 + \dots + r m_r = r} \ \prod_{j=1}^{r} \frac{b_j^{m_j}}{m_j!},$$
where the sum runs over the tuples $(m_1, \dots, m_r)$ of natural numbers satisfying the
constraint. For $n \in \mathbb{N}$ let $E(n) = \exp\bigl(\sum_{s \ge 1} \log(s + n) / k^s\bigr)$
and, for a natural number $R$, let $P_R(n) = 1 + \sum_{r=1}^{R} a_r / n^r$. Then for every
natural number $R$,
$$E(n) - n^{1/(k-1)} P_R(n) = O\bigl(n^{1/(k-1)} / n^{R+1}\bigr)$$
as $n \to \infty$ through the natural numbers.

In the paper $S_j$ appears as $A_j(k) / (k - 1)^{j+1}$, with $A_j$ the Eulerian polynomial.

Source: Gima, Matsusaka, Miyazaki, and Yara, *On Integrality and Asymptotic
Behavior of the (k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024),
Article 24.8.1, Theorem 15, quoting Sondow and Hadjicostas (2007), Theorem 9 and
Lemma 1 (`jis-2024-24.8.1-thm-15`). -/
public theorem somos_tsum_asymptotic_expansion (k : ℕ) (hk : 2 ≤ k) (a : ℕ → ℝ)
    (ha : ∀ r : ℕ, a r =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin r => Finset.range (r + 1)).filter
          (fun m => ∑ j : Fin r, ((j : ℕ) + 1) * m j = r),
        ∏ j : Fin r, (1 / ((m j).factorial : ℝ)) *
          ((-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1) *
            ∑' i : ℕ, (i : ℝ) ^ ((j : ℕ) + 1) / (k : ℝ) ^ i) ^ (m j))
    (R : ℕ) :
    (fun n : ℕ => Real.exp (∑' m : ℕ, Real.log ((m + 1 : ℝ) + n) / (k : ℝ) ^ (m + 1))
        - (n : ℝ) ^ ((1 : ℝ) / (k - 1)) * (1 + ∑ r ∈ Finset.Icc 1 R, a r / (n : ℝ) ^ r))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / (k - 1)) / (n : ℝ) ^ (R + 1)) := by
  have heq : ∀ r, a r = GobelExpansion.coeff k r := fun r =>
    (ha r).trans (GobelExpansionComplete.coeff_eq_bell_sum hk r).symm
  simpa only [heq] using GobelExpansion.exp_log_sum_isBigO hk R

/-! ### Part 3: Residues modulo $p^r$ (`gobelSequence_residues_singleton_or_injective`) -/

section ResiduesModPrimePow

variable {p : ℕ} [Fact p.Prime]

private lemma ratResidue_eq_zero_of_valGe {r : ℕ} {x : ℚ} (hx : ValGe p r x) :
    ratResidue (p ^ r) x = 0 := by
  have hnum : (p : ℤ) ^ r ∣ x.num := by
    rw [← valGe_intCast_iff, ← Rat.mul_den_eq_num x]
    simpa using valGe_mul hx (valGe_natCast x.den)
  rw [ratResidue, (ZMod.intCast_zmod_eq_zero_iff_dvd x.num (p ^ r)).mpr (mod_cast hnum), zero_mul]

private lemma ratResidue_natMul_eq_of_valGe {r n : ℕ} {x y : ℚ}
    (hx : ValGe p 0 x) (hy : ValGe p 0 y) (hxy : ValGe p r (n * x - y)) :
    (n : ZMod (p ^ r)) * ratResidue (p ^ r) x = ratResidue (p ^ r) y := by
  have hprod : ValGe p r (((n : ℤ) * x.num * (y.den : ℤ) - y.num * (x.den : ℤ) : ℤ) : ℚ) := by
    have heq : (((n : ℤ) * x.num * (y.den : ℤ) - y.num * (x.den : ℤ) : ℤ) : ℚ) =
        (x.den : ℚ) * (y.den : ℚ) * (n * x - y) := by
      have hx_eq : (x.den : ℚ) * x = (x.num : ℚ) := by
        rw [mul_comm]; exact Rat.mul_den_eq_num x
      have hy_eq : (y.den : ℚ) * y = (y.num : ℚ) := by
        rw [mul_comm]; exact Rat.mul_den_eq_num y
      push_cast
      linear_combination -(n : ℚ) * (y.den : ℚ) * hx_eq + (x.den : ℚ) * hy_eq
    rw [heq]
    simpa using valGe_mul (valGe_mul (valGe_natCast x.den) (valGe_natCast y.den)) hxy
  have hzero : (((n : ℤ) * x.num * (y.den : ℤ) - y.num * (x.den : ℤ) : ℤ) : ZMod (p ^ r)) = 0 := by
    have h := ratResidue_eq_zero_of_valGe hprod
    rwa [ratResidue_intCast] at h
  have hz : (n : ZMod (p ^ r)) * (x.num : ZMod (p ^ r)) * (y.den : ZMod (p ^ r)) =
      (y.num : ZMod (p ^ r)) * (x.den : ZMod (p ^ r)) := by
    push_cast at hzero
    exact sub_eq_zero.mp hzero
  have hxinv : (x.den : ZMod (p ^ r)) * (x.den : ZMod (p ^ r))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (isUnit_natCast_of_not_dvd (not_dvd_den_of_valGe_zero hx))
  have hyinv : (y.den : ZMod (p ^ r)) * (y.den : ZMod (p ^ r))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (isUnit_natCast_of_not_dvd (not_dvd_den_of_valGe_zero hy))
  dsimp only [ratResidue]
  linear_combination ((x.den : ZMod (p ^ r))⁻¹ * (y.den : ZMod (p ^ r))⁻¹) * hz -
    (n : ZMod (p ^ r)) * x.num * (x.den : ZMod (p ^ r))⁻¹ * hyinv +
    (y.num : ZMod (p ^ r)) * (y.den : ZMod (p ^ r))⁻¹ * hxinv

private lemma exists_digit_of_valGe {r : ℕ} {x : ℚ} (hr : 1 ≤ r) (hx : ValGe p (r - 1) x) :
    ∃ b : ℕ, b < p ∧ ValGe p r (x - b * (p : ℚ) ^ (r - 1)) := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let y : ℚ := x / (p : ℚ) ^ (r - 1)
  have hy0 : ValGe p 0 y := by
    have hpow_ne : p ^ (r - 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hdiv := valGe_div_nat hpow_ne hx
    have hvp : padicValNat p (p ^ (r - 1)) = r - 1 := by
      rw [Nat.padicValNat_def, Nat.multiplicity_pow p (r - 1),
        Nat.multiplicity_self hp.one_lt, mul_one]
    have hyeq : y = x / ((p ^ (r - 1) : ℕ) : ℚ) := by simp [y]
    rw [hyeq]
    have hexp : ((r : ℤ) - 1) - (r - 1 : ℕ) = 0 := by omega
    rw [hvp] at hdiv
    simpa [hexp] using hdiv
  let b : ℕ := (ratResidue p y).val
  have hbp : b < p := by
    have : NeZero p := ⟨hp.ne_zero⟩
    exact ZMod.val_lt _
  refine ⟨b, hbp, ?_⟩
  have hndvd_den : ¬ p ∣ y.den := not_dvd_den_of_valGe_zero hy0
  have hyden : IsUnit (y.den : ZMod p) :=
    (ZMod.isUnit_iff_coprime y.den p).mpr (hp.coprime_iff_not_dvd.mpr hndvd_den).symm
  have hb_cast : (b : ZMod p) = ratResidue p y := by
    have : NeZero p := ⟨hp.ne_zero⟩
    exact ZMod.natCast_zmod_val _
  have hzmod : ((y.num - (b : ℤ) * (y.den : ℤ) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hb_cast, ratResidue, mul_assoc, ZMod.inv_mul_of_unit _ hyden, mul_one, sub_self]
  have hdvd : (p : ℤ) ^ 1 ∣ (y.num - (b : ℤ) * (y.den : ℤ)) := by
    rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hzmod
  have hyb_eq : y - (b : ℚ) = ((y.num - (b : ℤ) * (y.den : ℤ) : ℤ) : ℚ) / (y.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den y]
    have hyn : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    push_cast
    field_simp [hyn]
  have hyb : ValGe p 1 (y - (b : ℚ)) := by
    rw [hyb_eq]
    exact valGe_div_of_not_dvd hndvd_den (valGe_intCast_iff.mpr hdvd)
  have hpow_val : ValGe p (r - 1) ((p : ℚ) ^ (r - 1)) := by
    refine Or.inr ?_
    rw [padicValRat.pow (p : ℚ), padicValRat.self hp.one_lt, mul_one]
    omega
  have hmul := valGe_mul hyb hpow_val
  have hsub_eq : (y - (b : ℚ)) * (p : ℚ) ^ (r - 1) = x - (b : ℚ) * (p : ℚ) ^ (r - 1) := by
    dsimp only [y]
    rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hp_ne)]
  rw [hsub_eq] at hmul
  have hexp : (1 : ℤ) + ((r : ℤ) - 1) = (r : ℤ) := by omega
  rwa [hexp] at hmul

end ResiduesModPrimePow

/-- **Residues of the $(k, l)$-Göbel sequence modulo $p^r$.** Let $p$ be a prime, let
$k, l, r \ge 2$ be natural numbers, and let $g_{k,l}$ be the $(k, l)$-Göbel sequence. Let $I$ be
the set of natural numbers $n$ with $1 \le n < p$ such that $g_{k,l}(n) = 0$ or
$\nu_p(g_{k,l}(n)) \ge r - 1$, where $\nu_p$ is the $p$-adic valuation on $\mathbb{Q}$; that is,
$g_{k,l}(n) \equiv 0 \pmod{p^{r-1}}$ in $\mathbb{Z}_{(p)}$. Let $G$ be the set of residues of the
numbers $g_{k,l}(n)$, $n \in I$, in $\mathbb{Z}/p^r\mathbb{Z}$, the residue of a rational number
being its numerator times the inverse of its denominator. Then $G = \{0\}$ or $G$ has exactly as
many elements as $I$.

Source: Gima, Matsusaka, Miyazaki, and Yara, *On Integrality and Asymptotic
Behavior of the (k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024),
Article 24.8.1, Theorem 18 (`jis-2024-24.8.1-thm-18`). -/
public theorem gobelSequence_residues_singleton_or_injective (p : ℕ) (hp : p.Prime)
    (k l r : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) (hr : 2 ≤ r) :
    ((Finset.Ico 1 p).filter (fun n => gobelSequence k l n = 0 ∨
          ((r : ℤ) - 1 ≤ padicValRat p (gobelSequence k l n)))).image
        (fun n => ratResidue (p ^ r) (gobelSequence k l n)) = {0} ∨
      (((Finset.Ico 1 p).filter (fun n => gobelSequence k l n = 0 ∨
          ((r : ℤ) - 1 ≤ padicValRat p (gobelSequence k l n)))).image
        (fun n => ratResidue (p ^ r) (gobelSequence k l n))).card =
      ((Finset.Ico 1 p).filter (fun n => gobelSequence k l n = 0 ∨
          ((r : ℤ) - 1 ≤ padicValRat p (gobelSequence k l n)))).card := by
  have : Fact p.Prime := ⟨hp⟩
  set I := (Finset.Ico 1 p).filter (fun n => gobelSequence k l n = 0 ∨
      ((r : ℤ) - 1 ≤ padicValRat p (gobelSequence k l n)))
  set f : ℕ → ZMod (p ^ r) := fun n => ratResidue (p ^ r) (gobelSequence k l n)
  by_cases hI : I.Nonempty
  · set a := I.min' hI
    have ha_mem : a ∈ I := I.min'_mem hI
    have ha_ico : a ∈ Finset.Ico 1 p := (Finset.mem_filter.mp ha_mem).1
    have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha_ico).1
    have hap : a < p := (Finset.mem_Ico.mp ha_ico).2
    have ha_val : ValGe p ((r : ℤ) - 1) (gobelSequence k l a) :=
      (Finset.mem_filter.mp ha_mem).2
    obtain ⟨b, hbp, hgb⟩ := exists_digit_of_valGe (p := p) (by omega) ha_val
    have hcongr : ∀ n ∈ I,
        (n : ZMod (p ^ r)) * f n = ((a * b * p ^ (r - 1) : ℕ) : ZMod (p ^ r)) := by
      intro n hn
      have hn_ico : n ∈ Finset.Ico 1 p := (Finset.mem_filter.mp hn).1
      have hnp : n < p := (Finset.mem_Ico.mp hn_ico).2
      have han : a ≤ n := I.min'_le n hn
      have hn_val : ValGe p 0 (gobelSequence k l n) :=
        valGe_mono (by omega) (Finset.mem_filter.mp hn).2
      have hprop := gobelSequence_mul_index_congr p hp k l r a b hk hl hr ha1 hap hbp hgb
        n han hnp
      have hy : ValGe p 0 ((a * b * p ^ (r - 1) : ℕ) : ℚ) := valGe_natCast _
      have hprop' : ValGe p r (n * gobelSequence k l n - ((a * b * p ^ (r - 1) : ℕ) : ℚ)) := by
        change n * gobelSequence k l n - ((a * b * p ^ (r - 1) : ℕ) : ℚ) = 0 ∨ _
        simpa [Nat.cast_mul, Nat.cast_pow] using hprop
      have hres := ratResidue_natMul_eq_of_valGe (p := p) hn_val hy hprop'
      have hcast : ratResidue (p ^ r) ((a * b * p ^ (r - 1) : ℕ) : ℚ) =
          ((a * b * p ^ (r - 1) : ℕ) : ZMod (p ^ r)) := by
        simpa using ratResidue_intCast (p ^ r) (a * b * p ^ (r - 1) : ℕ)
      rwa [hcast] at hres
    by_cases hb0 : b = 0
    · left
      have hfn0 : ∀ n ∈ I, f n = 0 := by
        intro n hn
        have hn_ico : n ∈ Finset.Ico 1 p := (Finset.mem_filter.mp hn).1
        have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn_ico).1
        have hnp : n < p := (Finset.mem_Ico.mp hn_ico).2
        have hc := hcongr n hn
        rw [hb0, mul_zero, zero_mul, Nat.cast_zero] at hc
        exact (isUnit_natCast_of_not_dvd
          (Nat.not_dvd_of_pos_of_lt (by omega) hnp)).mul_right_eq_zero.mp hc
      ext z
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact hfn0 n hn
      · rintro rfl
        exact ⟨a, ha_mem, hfn0 a ha_mem⟩
    · right
      refine Finset.card_image_of_injOn fun n₁ hn₁ n₂ hn₂ hfeq => ?_
      have hn₁_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hn₁).1
      have hn₂_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hn₂).1
      have hc1 := hcongr n₁ hn₁
      have hc2 := hcongr n₂ hn₂
      have hsub : ((n₁ : ZMod (p ^ r)) - (n₂ : ZMod (p ^ r))) * f n₁ = 0 := by
        rw [sub_mul, hc1, hfeq, hc2, sub_self]
      have hmul : ((n₁ : ZMod (p ^ r)) - (n₂ : ZMod (p ^ r))) *
          ((a * b * p ^ (r - 1) : ℕ) : ZMod (p ^ r)) = 0 := by
        rw [← hc1]
        calc ((n₁ : ZMod (p ^ r)) - (n₂ : ZMod (p ^ r))) * ((n₁ : ZMod (p ^ r)) * f n₁)
            = (n₁ : ZMod (p ^ r)) * (((n₁ : ZMod (p ^ r)) - (n₂ : ZMod (p ^ r))) * f n₁) := by
              ring
          _ = 0 := by rw [hsub, mul_zero]
      have hdvd_pr : ((p ^ r : ℕ) : ℤ) ∣
          (((n₁ : ℤ) - n₂) * (a : ℤ) * (b : ℤ) * (p : ℤ) ^ (r - 1)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simpa [mul_assoc] using hmul
      have hdvd_p : (p : ℤ) ∣ (((n₁ : ℤ) - n₂) * (a : ℤ) * (b : ℤ)) := by
        have hpr_eq : ((p ^ r : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) ^ (r - 1) := by
          push_cast
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ r by omega), pow_succ']
        rw [hpr_eq] at hdvd_pr
        exact (mul_dvd_mul_iff_right (pow_ne_zero (r - 1) (Int.natCast_ne_zero.mpr hp.ne_zero))).mp
          hdvd_pr
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hndvd_a : ¬ (p : ℤ) ∣ (a : ℤ) := by
        rw [Int.natCast_dvd_natCast]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hap
      have hndvd_b : ¬ (p : ℤ) ∣ (b : ℤ) := by
        rw [Int.natCast_dvd_natCast]
        exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb0) hbp
      have hdvd_diff : (p : ℤ) ∣ ((n₁ : ℤ) - n₂) := by
        rcases hp_int.dvd_or_dvd hdvd_p with h1 | hb'
        · rcases hp_int.dvd_or_dvd h1 with hdiff | ha'
          · exact hdiff
          · exact (hndvd_a ha').elim
        · exact (hndvd_b hb').elim
      exact ((Nat.modEq_iff_dvd.mpr hdvd_diff).eq_of_lt_of_lt hn₂_ico.2 hn₁_ico.2).symm
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
    right
    simp

end

end MetaMathlibExt
