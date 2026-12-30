/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.PeriodFixedPoints
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic fitness model of periodical species

Two species `C₁` and `C₂` emerge every `c₁` and every `c₂` years. A fitness tuple
`ν = (ν₁, ν₂, ν₃, ν₄)` of integers gives the local fitness of an emergent species: `ν₁` for `C₁`
and `ν₂` for `C₂` when it emerges alone, `ν₃` for `C₁` and `ν₄` for `C₂` when both emerge. The
global fitness (`globalFitness`) of each species is the sum of its local fitness over the years
`1, …, c₁ c₂`, divided by its number of emergences in that window.

In that window `C₁` emerges `c₂` times, `C₂` emerges `c₁` times, and the two emerge together
`gcd(c₁, c₂)` times (`card_emergence_years`), which gives the global fitness in closed form
(`globalFitness_eq`). So a species' fitness depends on the period it moves to only through
`gcd(c₁, c₂)`, and the fixed points of the period mutations of
`Domains.Biology.Ecology.PeriodFixedPoints` depend only on the signs of `ν₃ - ν₁` and `ν₄ - ν₂`
(`isPFixedPoint_iff_of_sign_eq`). The results proved here are:

* the count of `45` fitness tuples with entries in `{-1, 0, 1}` up to exchanging the species
  (`card_tuples_up_to_exchange`);
* four coincidences of fixed-point sets between fitness tuples (`isPFixedPoint_iff_within_classes`);
* for mutual avoidance, `ν = (1, 1, -1, -1)`: coprime periods are global fixed points, and
  infinitely many pairs of periods that are not coprime are `1`-fixed points
  (`mutualAvoidance_fixedPoints`);
* for the dependence tuples, a sufficient condition on a pair of periods at least `2` to be a
  global fixed point: `c₂ ∣ c₁` for `(-1, 0, 1, 0)`, `c₁ ∣ c₂` for `(1, -1, 1, 0)`, and
  `c₁ = c₂` for `(0, -1, 1, 0)` (`dependence_fixedPoints`);
* for `(1, -1, -1, 0)`: no global fixed point, and a prime first period above the second one plus
  one gives a `1`-fixed point (`competition_fixedPoints`);
* for the predator-prey tuple `(-1, 1, 1, -1)`: no global fixed point, and a prime second period
  dividing none of `c₁ - 1`, `c₁`, `c₁ + 1` gives a `1`-fixed point at which the first species has
  negative fitness (`predatorPrey_fixedPoints`).

## References

* [E. Goles, I. Slapničar and M. A. Lardies, *Universal evolutionary model for periodical species*
  (Sections 2.1–2.4 and Appendix A)][goles2020universal]
-/

@[expose] public section

open Finset
open Domains.Biology.Ecology.PeriodFixedPoints

namespace Domains.Biology.Ecology.PeriodicalSpecies

/-- **Global fitness of two periodical species.** Let $\nu = (\nu_1, \nu_2, \nu_3, \nu_4)$ be a
tuple of integers, the local fitness of an emergent species: species $C_1$ scores $\nu_1$ in a year
in which it emerges alone and $\nu_3$ in a year in which both species emerge, species $C_2$ scores
$\nu_2$ alone and $\nu_4$ together, and a species that does not emerge scores $0$. For periods $c_1$
and $c_2$, species $C_i$ emerges in the years $t$ with $c_i \mid t$. The global fitness $(F_1, F_2)$
adds up these scores over the years $t = 1, \dots, c_1 c_2$ and divides the sum for $C_1$ by $c_2$
and that for $C_2$ by $c_1$:

$$
F_1 = \frac{1}{c_2} \sum_{t=1}^{c_1 c_2} f_1(t), \qquad
F_2 = \frac{1}{c_1} \sum_{t=1}^{c_1 c_2} f_2(t),
$$

where $f_1(t)$ is $\nu_3$ if $c_1 \mid t$ and $c_2 \mid t$, $\nu_1$ if $c_1 \mid t$ only, and $0$
otherwise, and $f_2(t)$ is $\nu_4$ if $c_1 \mid t$ and $c_2 \mid t$, $\nu_2$ if $c_2 \mid t$ only,
and $0$ otherwise.

For a zero period the window $1, \dots, c_1 c_2$ is empty and both values are $0$.

Source: [E. Goles, I. Slapničar and M. A. Lardies, *Universal evolutionary model for periodical
species* (Sections 2.1 and 2.2)][goles2020universal], where the periods are at least $2$ and the
entries of the tuple are $-1$, $0$ or $1$. -/
def globalFitness (ν : ℤ × ℤ × ℤ × ℤ) (c₁ c₂ : ℕ) : ℚ × ℚ :=
  ((∑ t ∈ Icc 1 (c₁ * c₂), if c₁ ∣ t then (if c₂ ∣ t then (ν.2.2.1 : ℚ) else ν.1) else 0) / c₂,
    (∑ t ∈ Icc 1 (c₁ * c₂), if c₂ ∣ t then (if c₁ ∣ t then (ν.2.2.2 : ℚ) else ν.2.1) else 0) /
      c₁)

/-- **Numbers of emergences.** For periods $c_1, c_2 \ge 1$, among the years $t = 1, \dots, c_1 c_2$
there are $c_2$ multiples of $c_1$ (the emergences of the first species), $c_1$ multiples of $c_2$
(those of the second species), and $\gcd(c_1, c_2)$ common multiples of $c_1$ and $c_2$ (the years
in which both emerge).

Source: derived here; the first two counts are in [E. Goles, I. Slapničar and M. A. Lardies,
*Universal evolutionary model for periodical species* (Section 2.1)][goles2020universal]. -/
theorem card_emergence_years {c₁ c₂ : ℕ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    ((Icc 1 (c₁ * c₂)).filter fun t => c₁ ∣ t).card = c₂ ∧
      ((Icc 1 (c₁ * c₂)).filter fun t => c₂ ∣ t).card = c₁ ∧
      ((Icc 1 (c₁ * c₂)).filter fun t => c₁ ∣ t ∧ c₂ ∣ t).card = Nat.gcd c₁ c₂ := by
  rw [show Icc 1 (c₁ * c₂) = Ioc 0 (c₁ * c₂) from Icc_add_one_left_eq_Ioc 0 _]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.mul_div_cancel_left _ h₁]
  · rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.mul_div_cancel _ h₂]
  · rw [Finset.filter_congr fun t _ => (Nat.lcm_dvd_iff (m := c₁) (n := c₂) (k := t)).symm,
      Nat.Ioc_filter_dvd_card_eq_div, ← Nat.gcd_mul_lcm c₁ c₂,
      Nat.mul_div_cancel _ (Nat.lcm_pos h₁ h₂)]

private theorem sum_emergence (a b : ℕ) (x y : ℚ) (s : Finset ℕ) :
    (∑ t ∈ s, if a ∣ t then (if b ∣ t then x else y) else 0) =
      ((s.filter fun t => a ∣ t ∧ b ∣ t).card : ℚ) * x +
        (((s.filter fun t => a ∣ t).card : ℚ) - (s.filter fun t => a ∣ t ∧ b ∣ t).card) * y := by
  rw [← Finset.sum_filter, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul, Finset.filter_filter, Finset.filter_filter]
  have h := Finset.card_filter_add_card_filter_not (s := s.filter fun t => a ∣ t)
    (fun t => b ∣ t)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have h' : ((s.filter fun t => a ∣ t ∧ ¬ b ∣ t).card : ℚ) =
      (s.filter fun t => a ∣ t).card - (s.filter fun t => a ∣ t ∧ b ∣ t).card := by
    rw [← h]
    push_cast
    ring
  rw [h']

/-- **Closed form of the global fitness.** For a tuple $(\nu_1, \nu_2, \nu_3, \nu_4)$ of integers
and periods $c_1, c_2 \ge 1$, write $g = \gcd(c_1, c_2)$. The global fitness of `globalFitness`,
the average local fitness per emergence of each species over the years $1, \dots, c_1 c_2$, is

$$
F_1 = \frac{\nu_1 (c_2 - g) + \nu_3\, g}{c_2}, \qquad
F_2 = \frac{\nu_2 (c_1 - g) + \nu_4\, g}{c_1}.
$$

Source: derived here. -/
theorem globalFitness_eq (ν₁ ν₂ ν₃ ν₄ : ℤ) {c₁ c₂ : ℕ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    globalFitness (ν₁, ν₂, ν₃, ν₄) c₁ c₂ =
      ((ν₁ * ((c₂ : ℚ) - Nat.gcd c₁ c₂) + ν₃ * Nat.gcd c₁ c₂) / c₂,
        (ν₂ * ((c₁ : ℚ) - Nat.gcd c₁ c₂) + ν₄ * Nat.gcd c₁ c₂) / c₁) := by
  obtain ⟨hA, hB, hC⟩ := card_emergence_years h₁ h₂
  have hC' : ((Icc 1 (c₁ * c₂)).filter fun t => c₂ ∣ t ∧ c₁ ∣ t).card = Nat.gcd c₁ c₂ := by
    rw [← hC, Finset.filter_congr fun t _ => and_comm]
  simp only [globalFitness, sum_emergence, hA, hB, hC, hC']
  congr 1 <;> ring

private theorem fst_globalFitness (ν : ℤ × ℤ × ℤ × ℤ) {c c₂ : ℕ} (hc : 0 < c) (h₂ : 0 < c₂) :
    (globalFitness ν c c₂).1 = ν.1 + ((ν.2.2.1 - ν.1 : ℤ) : ℚ) * Nat.gcd c c₂ / c₂ := by
  obtain ⟨ν₁, ν₂, ν₃, ν₄⟩ := ν
  rw [globalFitness_eq _ _ _ _ hc h₂]
  have : (c₂ : ℚ) ≠ 0 := by positivity
  dsimp only
  push_cast
  field_simp
  ring

private theorem snd_globalFitness (ν : ℤ × ℤ × ℤ × ℤ) {c₁ c : ℕ} (h₁ : 0 < c₁) (hc : 0 < c) :
    (globalFitness ν c₁ c).2 = ν.2.1 + ((ν.2.2.2 - ν.2.1 : ℤ) : ℚ) * Nat.gcd c₁ c / c₁ := by
  obtain ⟨ν₁, ν₂, ν₃, ν₄⟩ := ν
  rw [globalFitness_eq _ _ _ _ h₁ hc]
  have : (c₁ : ℚ) ≠ 0 := by positivity
  dsimp only
  push_cast
  field_simp
  ring

private theorem fst_le_iff (ν : ℤ × ℤ × ℤ × ℤ) {c c' c₂ : ℕ} (hc : 0 < c) (hc' : 0 < c')
    (h₂ : 0 < c₂) :
    (globalFitness ν c c₂).1 ≤ (globalFitness ν c' c₂).1 ↔
      (ν.2.2.1 - ν.1) * (Nat.gcd c c₂ : ℤ) ≤ (ν.2.2.1 - ν.1) * Nat.gcd c' c₂ := by
  rw [fst_globalFitness ν hc h₂, fst_globalFitness ν hc' h₂, add_le_add_iff_left,
    div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast Iff.rfl

private theorem snd_le_iff (ν : ℤ × ℤ × ℤ × ℤ) {c₁ c c' : ℕ} (h₁ : 0 < c₁) (hc : 0 < c)
    (hc' : 0 < c') :
    (globalFitness ν c₁ c).2 ≤ (globalFitness ν c₁ c').2 ↔
      (ν.2.2.2 - ν.2.1) * (Nat.gcd c₁ c : ℤ) ≤ (ν.2.2.2 - ν.2.1) * Nat.gcd c₁ c' := by
  rw [snd_globalFitness ν h₁ hc, snd_globalFitness ν h₁ hc', add_le_add_iff_left,
    div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast Iff.rfl

private theorem mul_le_mul_iff_of_sign_eq {d d' a b : ℤ} (h : d.sign = d'.sign) :
    d * a ≤ d * b ↔ d' * a ≤ d' * b := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · have hd' : d' < 0 := Int.sign_eq_neg_one_iff_neg.1 (h ▸ Int.sign_eq_neg_one_iff_neg.2 hd)
    rw [mul_le_mul_left_of_neg hd, mul_le_mul_left_of_neg hd']
  · subst hd
    have hd' : d' = 0 := Int.sign_eq_zero_iff_zero.1 (by rw [← h]; rfl)
    subst hd'
    simp
  · have hd' : 0 < d' := Int.sign_eq_one_iff_pos.1 (h ▸ Int.sign_eq_one_iff_pos.2 hd)
    rw [mul_le_mul_iff_of_pos_left hd, mul_le_mul_iff_of_pos_left hd']

/-- **Fixed points depend only on two signs.** Let $\nu = (\nu_1, \nu_2, \nu_3, \nu_4)$ and
$\nu' = (\nu_1', \nu_2', \nu_3', \nu_4')$ be tuples of integers such that $\nu_3 - \nu_1$ and
$\nu_3' - \nu_1'$ have the same sign, and $\nu_4 - \nu_2$ and $\nu_4' - \nu_2'$ have the same sign.
Then, for every $p \in \mathbb N$, the $p$-fixed points of the period mutations for the global
fitness of $\nu$ and for that of $\nu'$ (`globalFitness`) are the same: the pairs of periods
$c_1, c_2 \ge 2$ at which no change of one period by at most $p$, to a new period of at least $2$,
raises the fitness of the species that changes it.

Source: derived here. -/
theorem isPFixedPoint_iff_of_sign_eq {ν ν' : ℤ × ℤ × ℤ × ℤ}
    (h₁ : (ν.2.2.1 - ν.1).sign = (ν'.2.2.1 - ν'.1).sign)
    (h₂ : (ν.2.2.2 - ν.2.1).sign = (ν'.2.2.2 - ν'.2.1).sign) (p c₁ c₂ : ℕ) :
    IsPFixedPoint (globalFitness ν) p c₁ c₂ ↔ IsPFixedPoint (globalFitness ν') p c₁ c₂ := by
  unfold IsPFixedPoint
  refine and_congr_right fun hc₁ => and_congr_right fun hc₂ => and_congr ?_ ?_
  · refine forall_congr' fun c => imp_congr_right fun hc => ?_
    refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rw [fst_le_iff ν (by omega) (by omega) (by omega), fst_le_iff ν' (by omega) (by omega)
      (by omega)]
    exact mul_le_mul_iff_of_sign_eq h₁
  · refine forall_congr' fun c => imp_congr_right fun hc => ?_
    refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rw [snd_le_iff ν (by omega) (by omega) (by omega), snd_le_iff ν' (by omega) (by omega)
      (by omega)]
    exact mul_le_mul_iff_of_sign_eq h₂

/-- **Fixed-point sets that coincide.** For the global fitness of a tuple (`globalFitness`) and
every $p \in \mathbb N$, the pairs of periods that are $p$-fixed points of the period mutations (no
change of one period by at most $p$, to a new period of at least $2$, raises the fitness of the
species that changes it) are the same for $v_1 = (-1, 0, 1, 1)$, $v_4 = (0, 0, 1, 1)$ and
$v_5 = (-1, -1, 1, 1)$; for $v_2 = (-1, 1, 1, 1)$ and $v_3 = (0, 1, 1, 1)$; for
$v_9 = (-1, 1, 1, -1)$ and $v_{12} = (0, 1, 1, -1)$; and for $v_{10} = (-1, 1, 1, 0)$ and
$v_{13} = (0, 1, 1, 0)$.

Source: [E. Goles, I. Slapničar and M. A. Lardies, *Universal evolutionary model for periodical
species* (Table 1, Lemma 2 and Appendix A.2)][goles2020universal], which states these coincidences
for $p = 1$; derived here for every $p$. -/
theorem isPFixedPoint_iff_within_classes (p c₁ c₂ : ℕ) :
    (IsPFixedPoint (globalFitness (-1, 0, 1, 1)) p c₁ c₂ ↔
        IsPFixedPoint (globalFitness (0, 0, 1, 1)) p c₁ c₂) ∧
      (IsPFixedPoint (globalFitness (0, 0, 1, 1)) p c₁ c₂ ↔
        IsPFixedPoint (globalFitness (-1, -1, 1, 1)) p c₁ c₂) ∧
      (IsPFixedPoint (globalFitness (-1, 1, 1, 1)) p c₁ c₂ ↔
        IsPFixedPoint (globalFitness (0, 1, 1, 1)) p c₁ c₂) ∧
      (IsPFixedPoint (globalFitness (-1, 1, 1, -1)) p c₁ c₂ ↔
        IsPFixedPoint (globalFitness (0, 1, 1, -1)) p c₁ c₂) ∧
      (IsPFixedPoint (globalFitness (-1, 1, 1, 0)) p c₁ c₂ ↔
        IsPFixedPoint (globalFitness (0, 1, 1, 0)) p c₁ c₂) :=
  ⟨isPFixedPoint_iff_of_sign_eq (by decide) (by decide) p c₁ c₂,
    isPFixedPoint_iff_of_sign_eq (by decide) (by decide) p c₁ c₂,
    isPFixedPoint_iff_of_sign_eq (by decide) (by decide) p c₁ c₂,
    isPFixedPoint_iff_of_sign_eq (by decide) (by decide) p c₁ c₂,
    isPFixedPoint_iff_of_sign_eq (by decide) (by decide) p c₁ c₂⟩

/-- **Fitness tuples up to exchanging the species.** There are $3^4 = 81$ tuples
$(\nu_1, \nu_2, \nu_3, \nu_4)$ with entries in $\{-1, 0, 1\}$, and exchanging the two species,
which maps $(\nu_1, \nu_2, \nu_3, \nu_4)$ to $(\nu_2, \nu_1, \nu_4, \nu_3)$, pairs them into $45$
classes: the sets $\{v, v'\}$ of a tuple $v$ and its exchanged tuple $v'$ are $45$ different sets.

Source: derived here; the count is in [E. Goles, I. Slapničar and M. A. Lardies, *Universal
evolutionary model for periodical species* (Section 2.2)][goles2020universal]. -/
theorem card_tuples_up_to_exchange :
    (Icc (-1 : ℤ) 1 ×ˢ Icc (-1 : ℤ) 1 ×ˢ Icc (-1 : ℤ) 1 ×ˢ Icc (-1 : ℤ) 1).card = 81 ∧
      ((Icc (-1 : ℤ) 1 ×ˢ Icc (-1 : ℤ) 1 ×ˢ Icc (-1 : ℤ) 1 ×ˢ Icc (-1 : ℤ) 1).image
        fun v : ℤ × ℤ × ℤ × ℤ =>
          ({v, (v.2.1, v.1, v.2.2.2, v.2.2.1)} : Finset (ℤ × ℤ × ℤ × ℤ))).card = 45 := by
  decide +kernel

/-- **Mutual avoidance gives coprime periods.** For the fitness tuple $v_6 = (1, 1, -1, -1)$, in
which each species scores $1$ when it emerges alone and $-1$ when both emerge, consider the global
fitness of `globalFitness` (each species' average score per emergence over the years $1, \dots, c_1
c_2$) and the period mutations of `IsPFixedPoint`, in which one species changes its period to a new
period of at least $2$ and keeps it when this raises its own fitness. Every pair of coprime periods
$c_1, c_2 \ge 2$ is a global fixed point: no change of either period raises the fitness of the
species that changes it. Moreover, infinitely many pairs of periods that are not coprime are
$1$-fixed points: no change of one period by $1$ raises the fitness of the species that changes it.

Source: [E. Goles, I. Slapničar and M. A. Lardies, *Universal evolutionary model for periodical
species* (Table 1, Proposition 3 and Appendix A.5)][goles2020universal]. -/
theorem mutualAvoidance_fixedPoints :
    (∀ c₁ c₂, 2 ≤ c₁ → 2 ≤ c₂ → Nat.Coprime c₁ c₂ →
        IsGlobalFixedPoint (globalFitness (1, 1, -1, -1)) c₁ c₂) ∧
      {x : ℕ × ℕ | IsPFixedPoint (globalFitness (1, 1, -1, -1)) 1 x.1 x.2 ∧
        ¬ Nat.Coprime x.1 x.2}.Infinite := by
  refine ⟨fun c₁ c₂ h₁ h₂ hcop => ?_, ?_⟩
  · have hg : Nat.gcd c₁ c₂ = 1 := hcop
    rw [isGlobalFixedPoint_iff]
    refine ⟨h₁, h₂, fun c hc => ?_, fun c hc => ?_⟩
    · rw [fst_le_iff _ (by omega) (by omega) (by omega), hg]
      have := Nat.gcd_pos_of_pos_left c₂ (by omega : 0 < c)
      dsimp only
      omega
    · rw [snd_le_iff _ (by omega) (by omega) (by omega), hg]
      have := Nat.gcd_pos_of_pos_left c (by omega : 0 < c₁)
      dsimp only
      omega
  · have key : ∀ n : ℕ, IsPFixedPoint (globalFitness (1, 1, -1, -1)) 1 30 (3596 + 26970 * n) ∧
        ¬ Nat.Coprime 30 (3596 + 26970 * n) := by
      intro n
      have g30 : Nat.gcd 30 (3596 + 26970 * n) = 2 := by
        rw [Nat.gcd_rec, show (3596 + 26970 * n) % 30 = 26 by omega]
        norm_num
      have g29 : Nat.gcd 29 (3596 + 26970 * n) = 29 := by
        rw [Nat.gcd_rec, show (3596 + 26970 * n) % 29 = 0 by omega]
        norm_num
      have g31 : Nat.gcd 31 (3596 + 26970 * n) = 31 := by
        rw [Nat.gcd_rec, show (3596 + 26970 * n) % 31 = 0 by omega]
        norm_num
      have gm : Nat.gcd 30 (3596 + 26970 * n - 1) = 5 := by
        rw [Nat.gcd_rec, show (3596 + 26970 * n - 1) % 30 = 25 by omega]
        norm_num
      have gp : Nat.gcd 30 (3596 + 26970 * n + 1) = 3 := by
        rw [Nat.gcd_rec, show (3596 + 26970 * n + 1) % 30 = 27 by omega]
        norm_num
      refine ⟨⟨by norm_num, by omega, fun c hc hc' hc'' => ?_, fun c hc hc' hc'' => ?_⟩, ?_⟩
      · rw [fst_le_iff _ (by omega) (by omega) (by omega), g30]
        dsimp only
        have : c = 29 ∨ c = 30 ∨ c = 31 := by omega
        rcases this with rfl | rfl | rfl
        · rw [g29]; norm_num
        · rw [g30]
        · rw [g31]; norm_num
      · rw [snd_le_iff _ (by omega) (by omega) (by omega), g30]
        dsimp only
        have : c = 3596 + 26970 * n - 1 ∨ c = 3596 + 26970 * n ∨ c = 3596 + 26970 * n + 1 := by
          omega
        rcases this with rfl | rfl | rfl
        · rw [gm]; norm_num
        · rw [g30]
        · rw [gp]; norm_num
      · rw [Nat.Coprime, g30]
        norm_num
    exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((30, 3596 + 26970 * n) : ℕ × ℕ))
      (fun a b h => by simp only [Prod.mk.injEq] at h; omega) fun n => key n

/-- **Dependence gives multiple or equal periods.** Consider the global fitness of `globalFitness`
(each species' average score per emergence over the years $1, \dots, c_1 c_2$) and the period
mutations of `IsPFixedPoint`, in which one species changes its period to a new period of at least
$2$ and keeps it when this raises its own fitness; a global fixed point is a pair of periods $c_1,
c_2 \ge 2$ at which no change of either period raises the fitness of the species that changes it.
For the fitness tuple $v_{16} = (-1, 0, 1, 0)$, every pair with $c_2 \mid c_1$ is a global fixed
point; for $v_{18} = (1, -1, 1, 0)$, every pair with $c_1 \mid c_2$ is one; and for $v_{15} = (0,
-1, 1, 0)$, every pair with $c_1 = c_2$ is one.

Source: [E. Goles, I. Slapničar and M. A. Lardies, *Universal evolutionary model for periodical
species* (Table 1, Proposition 1 and Appendix A.3)][goles2020universal]. -/
theorem dependence_fixedPoints :
    (∀ c₁ c₂, 2 ≤ c₁ → 2 ≤ c₂ → c₂ ∣ c₁ →
        IsGlobalFixedPoint (globalFitness (-1, 0, 1, 0)) c₁ c₂) ∧
      (∀ c₁ c₂, 2 ≤ c₁ → 2 ≤ c₂ → c₁ ∣ c₂ →
        IsGlobalFixedPoint (globalFitness (1, -1, 1, 0)) c₁ c₂) ∧
      ∀ c, 2 ≤ c → IsGlobalFixedPoint (globalFitness (0, -1, 1, 0)) c c := by
  refine ⟨fun c₁ c₂ h₁ h₂ hd => ?_, fun c₁ c₂ h₁ h₂ hd => ?_, fun c hc => ?_⟩
  · rw [isGlobalFixedPoint_iff]
    refine ⟨h₁, h₂, fun c hc => ?_, fun c hc => ?_⟩
    · rw [fst_le_iff _ (by omega) (by omega) (by omega), Nat.gcd_eq_right hd]
      have := Nat.gcd_le_right (n := c₂) c (by omega)
      dsimp only
      omega
    · rw [snd_le_iff _ (by omega) (by omega) (by omega)]
      dsimp only
      omega
  · rw [isGlobalFixedPoint_iff]
    refine ⟨h₁, h₂, fun c hc => ?_, fun c hc => ?_⟩
    · rw [fst_le_iff _ (by omega) (by omega) (by omega)]
      dsimp only
      omega
    · rw [snd_le_iff _ (by omega) (by omega) (by omega), Nat.gcd_eq_left hd]
      have := Nat.gcd_le_left (m := c₁) c (by omega)
      dsimp only
      omega
  · rw [isGlobalFixedPoint_iff]
    refine ⟨hc, hc, fun c' hc' => ?_, fun c' hc' => ?_⟩
    · rw [fst_le_iff _ (by omega) (by omega) (by omega), Nat.gcd_self]
      have := Nat.gcd_le_right (n := c) c' (by omega)
      dsimp only
      omega
    · rw [snd_le_iff _ (by omega) (by omega) (by omega), Nat.gcd_self]
      have := Nat.gcd_le_left (m := c) c' (by omega)
      dsimp only
      omega

/-- **Prime periods under competition.** For the fitness tuple $v_{17} = (1, -1, -1, 0)$, consider
the global fitness of `globalFitness` (each species' average score per emergence over the years $1,
\dots, c_1 c_2$) and the period mutations of `IsPFixedPoint`, in which one species changes its
period to a new period of at least $2$ and keeps it when this raises its own fitness. No pair of
periods is a global fixed point: at every pair some change of one period raises the fitness of the
species that changes it. But every pair $(c_1, c_2)$ with $c_1$ prime and $2 \le c_2 < c_1 - 1$ is a
$1$-fixed point: no change of one period by $1$ raises the fitness of the species that changes it.

Source: [E. Goles, I. Slapničar and M. A. Lardies, *Universal evolutionary model for periodical
species* (Table 1, Proposition 1 and Appendix A.3)][goles2020universal]. -/
theorem competition_fixedPoints :
    (∀ c₁ c₂, ¬ IsGlobalFixedPoint (globalFitness (1, -1, -1, 0)) c₁ c₂) ∧
      ∀ c₁ c₂, c₁.Prime → 2 ≤ c₂ → c₂ < c₁ - 1 →
        IsPFixedPoint (globalFitness (1, -1, -1, 0)) 1 c₁ c₂ := by
  refine ⟨fun c₁ c₂ h => ?_, fun c₁ c₂ hp h₂ hlt => ?_⟩
  · obtain ⟨h₁, h₂, H₁, H₂⟩ := isGlobalFixedPoint_iff.1 h
    by_cases hg : Nat.gcd c₁ c₂ = 1
    · have := H₂ c₁ h₁
      rw [snd_le_iff _ (by omega) (by omega) (by omega), Nat.gcd_self, hg] at this
      dsimp only at this
      omega
    · have hdev := H₁ (c₂ + 1) (by omega)
      rw [fst_le_iff _ (by omega) (by omega) (by omega)] at hdev
      have hc : Nat.gcd (c₂ + 1) c₂ = 1 := by simp
      rw [hc] at hdev
      have hpos := Nat.gcd_pos_of_pos_left c₂ (by omega : 0 < c₁)
      dsimp only at hdev
      omega
  · have hcop : ∀ c, 0 < c → c < c₁ → Nat.gcd c₁ c = 1 := fun c hc hc' =>
      (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdvd => by
        have := Nat.le_of_dvd hc hdvd
        omega
    have h₁ := hp.two_le
    refine ⟨h₁, h₂, fun c hc _ _ => ?_, fun c hc hc' hc'' => ?_⟩
    · rw [fst_le_iff _ (by omega) (by omega) (by omega), hcop c₂ (by omega) (by omega)]
      have := Nat.gcd_pos_of_pos_left c₂ (by omega : 0 < c)
      dsimp only
      omega
    · rw [snd_le_iff _ (by omega) (by omega) (by omega), hcop c₂ (by omega) (by omega),
        hcop c (by omega) (by omega)]

/-- **Prime periods under predation.** For the predator-prey fitness tuple $v_9 = (-1, 1, 1, -1)$,
in which the first species gains from emerging with the second and the second loses, consider the
global fitness $(F_1, F_2)$ of `globalFitness` (each species' average score per emergence over the
years $1, \dots, c_1 c_2$) and the period mutations of `IsPFixedPoint`, in which one species changes
its period to a new period of at least $2$ and keeps it when this raises its own fitness. No pair of
periods is a global fixed point: at every pair some change of one period raises the fitness of the
species that changes it. But every pair $(c_1, c_2)$ with $c_1 \ge 2$ and $c_2$ a prime dividing
none of $c_1 - 1$, $c_1$ and $c_1 + 1$ is a $1$-fixed point, at which no change of one period by $1$
raises the fitness of the species that changes it, and at which the global fitness $F_1$ of the
first species is negative.

Source: derived here for the $1$-fixed points under the condition above; [E. Goles, I. Slapničar
and M. A. Lardies, *Universal evolutionary model for periodical species* (Table 1, Proposition 4
and Appendix A.6)][goles2020universal] states that $v_9$ has no global fixed point, states local
fixed points for $c_2$ prime with $c_2 \notin \{c_1 - 1, c_1 + 1\}$, and reads a negative global
fitness of the first species as its disappearance. -/
theorem predatorPrey_fixedPoints :
    (∀ c₁ c₂, ¬ IsGlobalFixedPoint (globalFitness (-1, 1, 1, -1)) c₁ c₂) ∧
      ∀ c₁ c₂, 2 ≤ c₁ → c₂.Prime → ¬ c₂ ∣ c₁ - 1 → ¬ c₂ ∣ c₁ → ¬ c₂ ∣ c₁ + 1 →
        IsPFixedPoint (globalFitness (-1, 1, 1, -1)) 1 c₁ c₂ ∧
          (globalFitness (-1, 1, 1, -1) c₁ c₂).1 < 0 := by
  refine ⟨fun c₁ c₂ h => ?_, fun c₁ c₂ h₁ hp hm h0 hp1 => ?_⟩
  · obtain ⟨h₁, h₂, H₁, H₂⟩ := isGlobalFixedPoint_iff.1 h
    by_cases hd : c₂ ∣ c₁
    · have := H₂ (c₁ + 1) (by omega)
      rw [snd_le_iff _ (by omega) (by omega) (by omega), Nat.gcd_eq_right hd] at this
      have hc : Nat.gcd c₁ (c₁ + 1) = 1 := by simp
      rw [hc] at this
      dsimp only at this
      omega
    · have := H₁ c₂ h₂
      rw [fst_le_iff _ (by omega) (by omega) (by omega), Nat.gcd_self] at this
      have hle := Nat.gcd_le_right (n := c₂) c₁ (by omega)
      have hne : Nat.gcd c₁ c₂ ≠ c₂ := fun he => hd (he ▸ Nat.gcd_dvd_left c₁ c₂)
      dsimp only at this
      omega
  · have h₂ := hp.two_le
    have hcop : ∀ c, ¬ c₂ ∣ c → Nat.gcd c c₂ = 1 := fun c hc =>
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hc)
    have hg : Nat.gcd c₁ c₂ = 1 := hcop c₁ h0
    have h₃ : 3 ≤ c₂ := by
      rcases Nat.lt_or_ge c₂ 3 with h | h
      · have : c₂ = 2 := by omega
        subst this
        exfalso
        rcases Nat.even_or_odd c₁ with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact h0 ⟨k, by omega⟩
        · exact hm ⟨k, by omega⟩
      · exact h
    refine ⟨⟨h₁, h₂, fun c hc hc' hc'' => ?_, fun c hc _ _ => ?_⟩, ?_⟩
    · rw [fst_le_iff _ (by omega) (by omega) (by omega), hg]
      have : c = c₁ - 1 ∨ c = c₁ ∨ c = c₁ + 1 := by omega
      rcases this with rfl | rfl | rfl
      · rw [hcop _ hm]
      · rw [hg]
      · rw [hcop _ hp1]
    · rw [snd_le_iff _ (by omega) (by omega) (by omega), hg]
      have := Nat.gcd_pos_of_pos_left c (by omega : 0 < c₁)
      dsimp only
      omega
    · rw [fst_globalFitness _ (by omega) (by omega), hg]
      have h3 : (3 : ℚ) ≤ c₂ := by exact_mod_cast h₃
      have h2 : (2 : ℚ) / c₂ < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      dsimp only
      push_cast
      linarith

end Domains.Biology.Ecology.PeriodicalSpecies
