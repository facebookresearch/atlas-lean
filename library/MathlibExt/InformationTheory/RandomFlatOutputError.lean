/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovMixing
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact expected error of a random table on a fixed flat source

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Proposition 6.12, p. 175. Vadhan bounds the probability of poor extraction for one fixed
flat source. This item computes a different quantity, the exact mean distance for finite K and M,
rather than claiming another high-probability guarantee.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.RandomFlatOutputError

open Finset MathlibExt.Probability.MarkovMixing
open scoped BigOperators

variable {X Y : Type*}

/-- **Binomial atom.** For $n$ independent trials at success probability $p\in[0,1]$, the
mass at $j$ is zero for $j>n$. The usual zeroth powers include the degenerate endpoints.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.12, p. 175, uses independent labels on the source support. This finite binomial
mass is used to evaluate, rather than bound, their mean error. -/
noncomputable def atom (p : ℝ) (n j : ℕ) : ℝ := n.choose j * p^j * (1-p)^(n-j)

/-- **Binomial mean of a statistic.** Sum the statistic over all possible counts using the
binomial masses. In this application the statistic depends on both the source and output sizes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.12, p. 175, bounds undesirable random tables. This finite expectation is used here
for an exact single-column calculation. -/
noncomputable def binMean (p : ℝ) (n : ℕ) (g : ℕ → ℝ) : ℝ := ∑ j ∈ range (n+1), atom p n j * g j

private lemma step (p : ℝ) (n : ℕ) (g : ℕ → ℝ) : binMean p (n+1) g =
    (1-p)*binMean p n g + p*binMean p n (fun j ↦ g (j+1)) := by
  let f (i j : ℕ) := p^i * (1-p)^j * g i
  have h := sum_choose_succ_mul f n
  unfold binMean atom; simp only [mul_sum]; dsimp [f] at h
  convert h using 1
  · exact sum_congr rfl fun j _ ↦ by ring
  · congr 1 <;> apply sum_congr rfl <;> intro j hj
    · rw [show n+1-j = (n-j)+1 by have := mem_range.mp hj; omega, pow_succ]; ring
    · rw [pow_succ]; ring

private lemma marked (p : ℝ) (n : ℕ) (g : ℕ → ℝ) :
    binMean p (n+1) (fun j ↦ j * g j) = (n+1 : ℕ) * p * binMean p n (fun j ↦ g (j+1)) := by
  unfold binMean; rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, mul_sum]
  apply sum_congr rfl; intro j _
  have hc : ((n+1).choose (j+1) : ℝ) * (j+1 : ℕ) = (n+1 : ℕ) * (n.choose j : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
  unfold atom; rw [Nat.succ_sub_succ, pow_succ]
  linear_combination hc * (p^j * p * (1-p)^(n-j) * g (j+1))

private lemma centered (p : ℝ) (n : ℕ) (g : ℕ → ℝ) :
    binMean p (n+1) (fun j ↦ (j-(n+1 : ℕ)*p) * g j) =
      (n+1 : ℕ)*p*(1-p)*binMean p n (fun j ↦ g (j+1) - g j) := by
  have h (a : ℝ) (n : ℕ) (f g : ℕ → ℝ) : binMean p n (fun i ↦ f i - a*g i) =
      binMean p n f - a*binMean p n g := by
    unfold binMean; simp only [mul_sub, sum_sub_distrib, mul_sum]; congr 1
    exact sum_congr rfl fun j _ ↦ by ring
  simp_rw [sub_mul]; rw [h, marked, step p n g]; unfold binMean
  simp only [mul_sub, sum_sub_distrib]; ring

private lemma point (p : ℝ) (n c : ℕ) : binMean p n (fun j ↦ if j = c then 2 else 0) =
    2 * atom p n c := by
  simp only [binMean, mul_ite, mul_zero, sum_ite_eq', mem_range]
  split_ifs with hc
  · ring
  · simp [atom, Nat.choose_eq_zero_of_lt (by omega : n < c)]

/-- **Absolute binomial deviation from one central atom.** For $K=n+1$ trials, let $c$ be the
integer part of $Kp$. The mean absolute deviation from $Kp$ is exactly
$2Kp(1-p)\Pr[\operatorname{Bin}(n,p)=c]$. At an integer mean the tie contributes zero, and
no half-weight convention is needed. The probability statement includes $p=0$ and $p=1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.12, p. 175, invokes concentration of independent labels. The closed form is
De Moivre's formula for the binomial mean absolute deviation, as given in D. Berend and
A. Kontorovich, *A sharp estimate of the binomial mean absolute deviation with applications*,
Statistics and Probability Letters 83 (2013), 1254–1259, §1, eq. (1) (not read; unverified),
rewritten with $(c+1)\binom{K}{c+1}=K\binom{K-1}{c}$. -/
theorem binomial_deviation (p : ℝ) (n c : ℕ)
    (hl : c ≤ (n + 1 : ℕ) * p) (hu : (n + 1 : ℕ) * p < c + 1) :
    binMean p (n+1) (fun j ↦ |j - (n+1 : ℕ)*p|) = 2*(n+1 : ℕ)*p*(1-p)*atom p n c := by
  let g (j : ℕ) : ℝ := if j ≤ c then -1 else 1
  have he (j : ℕ) : |(j : ℝ) - (n+1 : ℕ)*p| = (j - (n+1 : ℕ)*p) * g j := by
    dsimp only [g]; split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr ((Nat.cast_le.mpr h).trans hl))]; ring
    · have hc : (c : ℝ)+1 ≤ j := by exact_mod_cast (show c+1 ≤ j by omega)
      rw [abs_of_nonneg (sub_nonneg.mpr (hu.le.trans hc)), mul_one]
  have jump j : g (j+1) - g j = if j = c then 2 else 0 := by dsimp [g]; split_ifs <;> grind
  simp_rw [he, centered, jump, point]; ring

/-- **Output mass on one flat support.** Given a fixed table and uniform input on $K>0$
points, the atom at $y$ equals its bucket count divided by $K$. This does not average the
hash function into the output law before taking TV.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.12, p. 175, fixes a flat source. Here its support is indexed by $\mathrm{Fin}\,K$;
labels off this support do not enter this law. -/
noncomputable def mass {K : ℕ} [DecidableEq Y] (h : Fin K → Y) (y : Y) : ℝ :=
  (#{i | h i = y} : ℝ) / K

private lemma mean_eq [Fintype X] (g : X → ℝ) : 𝔼 x, g x = (∑ x, g x) / Fintype.card X :=
  Fintype.expect_eq_sum_div_card g

private lemma mean_equiv [Fintype X] [Fintype Y] (e : X ≃ Y)
    (g : Y → ℝ) : 𝔼 x, g (e x) = 𝔼 y, g y := by
  simp only [mean_eq, e.sum_comp, Fintype.card_congr e]

private lemma cons_mean [Fintype Y] {n : ℕ} (f : (Fin (n + 1) → Y) → ℝ) :
    𝔼 x, f x = 𝔼 x : Fin n → Y, 𝔼 b : Y, f (Fin.cons b x) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ Y)
  rw [← mean_equiv e f]; simp only [mean_eq, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← sum_div]; rw [sum_comm]
  change (∑ y, ∑ x, f (Fin.cons x y)) / _ = _; ring

private lemma one_mean [Fintype Y] [Nonempty Y] [DecidableEq Y] (y : Y) (a b : ℝ) :
    𝔼 z : Y, (if z = y then a else b) =
      (1 - (Fintype.card Y : ℝ)⁻¹)*b + (Fintype.card Y : ℝ)⁻¹*a := by
  have he (z : Y) : (if z = y then a else b) = (if z = y then a-b else 0) + b := by
    split_ifs <;> ring
  rw [mean_eq]; simp_rw [he]; simp [sum_add_distrib, sum_ite_eq']; field_simp; ring

private lemma counts_cons [DecidableEq Y] {n : ℕ} (x : Fin n → Y) (b y : Y) :
    #{i : Fin (n + 1) | Fin.cons (α := fun _ ↦ Y) b x i = y} =
      if b = y then #{i | x i = y}+1 else #{i | x i = y} := by
  simp only [card_eq_sum_ones, sum_filter, Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> omega

/-- **The load of one bucket really is binomial.** For a fixed output symbol in a nonempty
finite alphabet, average *any* real statistic of its bucket count over all tables on $K$
labeled points. The result is its binomial mean at parameter $1/M$. No independence among
different buckets is claimed or required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
proof of Proposition 6.12, p. 175, notes the independent membership indicators for one fixed
event. The bucket count of one symbol has the binomial law $\mathrm{Bin}(K,1/M)$, as for each
cell count $Y_j\sim\mathrm{Bin}(n,p_j)$ in D. Berend and A. Kontorovich, *A sharp estimate of the
binomial mean absolute deviation with applications*, Statistics and Probability Letters 83
(2013), 1254–1259, §2, eq. (4) (not read; unverified). -/
theorem bucket_mean [Fintype Y] [Nonempty Y] [DecidableEq Y] (K : ℕ) (y : Y) (g : ℕ → ℝ) :
    𝔼 x : Fin K → Y, g #{i | x i = y} = binMean (Fintype.card Y : ℝ)⁻¹ K g := by
  induction K generalizing g with
  | zero => simp [binMean, atom]
  | succ n ih =>
    rw [cons_mean, step]; simp_rw [counts_cons, apply_ite g, one_mean]
    simp only [mean_eq, sum_add_distrib, ← mul_sum, add_div, mul_div_assoc] at ih ⊢
    rw [ih g, ih (fun i ↦ g (i+1))]

/-- **Restriction to a fixed flat support.** Let $U$ be a fixed subset of a finite input
alphabet and a nonempty finite output alphabet. After indexing its elements by
$\mathrm{Fin}\,|U|$, averaging any statistic of the
restricted random table gives precisely its average on all functions from that index set.
Off-support entries remain unrestricted; no factor involving the ambient size survives.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.12, p. 175, fixes a flat input within a larger domain. This bijective averaging
identity supplies the reduction to just those input labels. -/
theorem restrict_mean [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] (U : Finset X)
    (g : (Fin U.card → Y) → ℝ) :
    𝔼 h : X → Y, g (fun i ↦ h (U.equivFin.symm i)) = 𝔼 h, g h := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun x ↦ x ∈ U) (fun _ ↦ Y)
  let a := U.equivFin.arrowCongr (Equiv.refl Y)
  let f := fun z : (U → Y) × ({x // x ∉ U} → Y) ↦ g (a z.1)
  change 𝔼 h, f (e h) = _; rw [mean_equiv e f, ← mean_equiv a g]
  simp [mean_eq, f, Fintype.sum_prod_type, Fintype.card_prod, ← mul_sum]; field_simp

/-- **Exact average TV for a random table on a flat source.** For $K>0$ equally likely source
points and $M>0$ output symbols, the expected TV equals $M/(2K)$ times the binomial mean
absolute deviation at $p=1/M$. Equivalently it is $(1-1/M)$ times the mass of
$\lfloor K/M\rfloor$ for $K-1$ such trials.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.12, p. 175, gives a high-probability bound on TV when output length is reduced.
The reduction of the mean $\ell_1$ error of an empirical law to binomial mean absolute
deviations is in D. Berend and A. Kontorovich, *A sharp estimate of the binomial mean absolute
deviation with applications*, Statistics and Probability Letters 83 (2013), 1254–1259, §2,
eq. (4) (not read; unverified); the closed form then follows from De Moivre's formula, eq. (1)
there (not read; unverified). -/
theorem expected_tv (Y : Type*) [Fintype Y] [Nonempty Y] [DecidableEq Y] (K : ℕ) (hK : 0 < K) :
    let M := Fintype.card Y
    let p := (M : ℝ)⁻¹
    let err := 𝔼 h : Fin K → Y, tvDist (mass h) (fun _ ↦ p)
    err = M/(2*(K : ℝ)) * binMean p K (fun j ↦ |j - K*p|) ∧
      err = (1-p) * atom p (K-1) (K/M) := by
  intro M p err
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let dev (h : Fin K → Y) y := |(#{i | h i = y} : ℝ) - K*p|
  have dist (h : Fin K → Y) : tvDist (mass h) (fun _ ↦ p) = (∑ y, dev h y) / (2*K) := by
    rw [tvDist_eq_sum_abs_sub_div_two]
    simp only [mass, div_sub' hk.ne', abs_div, abs_of_pos hk, ← sum_div, dev]; ring
  have he y : 𝔼 h, dev h y = binMean p K (fun j ↦ |j - K*p|) :=
    bucket_mean K y (fun j ↦ |j - K*p|)
  have first : err = M/(2*(K : ℝ)) * binMean p K (fun j ↦ |j - K*p|) := by
    simp only [mean_eq] at he; change 𝔼 h, tvDist (mass h) _ = _; rw [mean_eq]
    simp_rw [dist]; rw [← sum_div, sum_comm]; rw [div_right_comm, sum_div]
    simp_rw [he]; simp [M]; ring
  refine ⟨first, ?_⟩
  have lo : ((K/M : ℕ) : ℝ) ≤ K*p := by
    dsimp only [p]; rw [← div_eq_mul_inv, le_div_iff₀ hm]; exact_mod_cast Nat.div_mul_le_self K M
  have hi : (K : ℝ)*p < (K/M : ℕ)+1 := by
    dsimp only [p]; rw [← div_eq_mul_inv, div_lt_iff₀ hm, mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ K (by exact_mod_cast hm)
  have hk1 : K-1+1 = K := by omega
  have central := binomial_deviation p (K-1) (K/M) (hk1 ▸ lo) (hk1 ▸ hi)
  rw [hk1] at central; rw [first, central]; dsimp only [p]; field_simp

/-- **A fixed support inside any larger domain.** For a uniformly random function on a finite
ambient input alphabet, evaluate TV for the flat source on a specified nonempty subset $U$.
The exact mean depends only on $|U|$ and the positive output size, not the ambient size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Proposition 6.12, p. 175, gives high probability for a fixed flat support. Here its error
is averaged exactly over all tables on the original domain. -/
theorem ambient [Fintype X] [DecidableEq X] (Y : Type*) [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (U : Finset X) (hu : U.Nonempty) :
    let M := Fintype.card Y
    let p := (M : ℝ)⁻¹
    𝔼 f : X → Y, tvDist (mass (fun i ↦ f (U.equivFin.symm i))) (fun _ ↦ p) =
      (1-p) * atom p (U.card-1) (U.card/M) := by
  exact (restrict_mean U (fun h ↦ tvDist (mass h) (fun _ ↦ (Fintype.card Y : ℝ)⁻¹))).trans
    (expected_tv Y U.card hu.card_pos).2

private lemma bin_const (p : ℝ) (n : ℕ) : binMean p n (fun _ ↦ 1) = 1 := by
  induction n with
  | zero => simp [binMean, atom]
  | succ n ih => rw [step, ih]; ring

/-- **Quadratic deviation check.** For a uniform table on $K>0$ support points and $M>0$
outputs, the expected sum of squared deviations of the output atoms from $1/M$ is
$(1-1/M)/K$. No independence among the buckets is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.12, p. 175, uses a concentration argument. This exact quadratic check follows from
the marked binomial first moment used here. -/
theorem squared_error (Y : Type*) [Fintype Y] [Nonempty Y] [DecidableEq Y] (K : ℕ) (hk : 0 < K) :
    let p := (Fintype.card Y : ℝ)⁻¹
    𝔼 f : Fin K → Y, ∑ y, (mass f y - p)^2 = (1-p)/K := by
  intro p
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr hk
  have hM : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  let g (j : ℕ) := ((j : ℝ)-K*p)^2
  have hb : binMean p K g = K*p*(1-p) := by
    have h := centered p (K-1) (fun j ↦ (j : ℝ)-K*p)
    rw [show K-1+1 = K by omega] at h
    have he j : ((j+1 : ℕ) : ℝ)-K*p - (j-K*p) = 1 := by push_cast; ring
    simpa only [g, sq, he, bin_const, mul_one] using h
  have hy (f : Fin K → Y) y : (mass f y - p)^2 = g #{i | f i = y} / K^2 := by
    simp only [mass, g, div_sub' hK.ne', div_pow]
  have key (y : Y) := bucket_mean K y g
  simp only [mean_eq] at key ⊢; simp_rw [hy]; rw [sum_comm, sum_div]
  have scale y : (∑ f : Fin K → Y, g #{i | f i = y} / (K : ℝ)^2) / Fintype.card (Fin K → Y) =
      binMean p K g / (K : ℝ)^2 := by rw [← sum_div, div_right_comm, key]
  simp_rw [scale, hb]; simp only [sum_const, card_univ, nsmul_eq_mul]
  dsimp only [p]; field_simp

/-- **In the sparse regime TV is exactly the missing fraction.** For a nonempty flat input
support with $K\le M$, for each individual table, the difference from uniform is the fraction
of empty buckets. This is an
identity of realized distances, not merely an expectation or a concentration bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.12, p. 175, concerns random functions and fixed flat sources. This exact
deterministic missing-mass interpretation is additional. -/
theorem sparse {K : ℕ} (hk : 0 < K) [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (f : Fin K → Y) (hs : K ≤ Fintype.card Y) :
    tvDist (mass f) (fun _ ↦ (Fintype.card Y : ℝ)⁻¹) =
      (#{y | ∀ i, f i ≠ y} : ℝ) / Fintype.card Y := by
  classical
  let u := (Fintype.card Y : ℝ)⁻¹
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr hk
  have hM : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he y : |mass f y - u| = mass f y - u + 2*(if ∀ i, f i ≠ y then u else 0) := by
    split_ifs with h
    · have hz : mass f y = 0 := by simp [mass,h]
      rw [hz, zero_sub, abs_neg, abs_of_nonneg (inv_nonneg.mpr hM.le)]; ring
    · push Not at h; obtain ⟨i,hi⟩ := h
      have hc : 1 ≤ #{j | f j = y} := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      have hle : u ≤ mass f y := (inv_anti₀ hK (Nat.cast_le.mpr hs)).trans (by
        simpa [mass, one_div] using div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hc) hK.le)
      simp [abs_of_nonneg (sub_nonneg.mpr hle)]
  have hn : ∑ y, mass f y = 1 := by
    simp only [mass, ← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    simp [hK.ne']
  rw [tvDist_eq_sum_abs_sub_div_two]; change (∑ y, |mass f y - u|) / 2 = _
  simp_rw [he]; simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hn, ← sum_filter,
    sum_const, nsmul_eq_mul, card_univ, u, mul_inv_cancel₀ hM.ne', sub_self, zero_add]
  ring

end MathlibExt.InformationTheory.RandomFlatOutputError
