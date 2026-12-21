/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovMixing
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import MathlibExt.Probability.FiniteTransport
import Mathlib.Data.Fintype.Order
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Distance to stationarity and the total-variation mixing time

For a real matrix `P` indexed by a finite set `S`, a function `π : S → ℝ` and a time `t : ℕ`,
this file defines

* `distToStationarity P π t`, the largest total variation distance `d(t)` between a row of the
  matrix power `P ^ t` and `π`;
* `distBetweenRows P t`, the largest total variation distance `d̄(t)` between two rows of `P ^ t`;
* `mixingTime P π ε`, the least `t` with `d(t) ≤ ε`, as an element of `ℕ∞` that is `⊤` when
  there is no such `t`.

The total variation distance is `MarkovMixing.tvDist`, half the `ℓ¹` distance of two functions.

## Main results

* `tvDist_eq_sum_filter_le_sub` and `tvDist_eq_iSup_abs_sum_sub`: for two functions `μ` and `ν`
  of equal total mass, the total variation distance is the gap `μ(B) - ν(B)` on the set `B` of
  points where `ν ≤ μ`, and the largest gap `|μ(A) - ν(A)|` over all sets `A` of points.
* `distToStationarity_eq_iSup_abs_sum_sub` and `distBetweenRows_eq_iSup_abs_sum_sub`: for a
  stochastic matrix `P` and a function `π` of total mass `1`, `d(t)` and `d̄(t)` are maxima of
  such gaps over states and sets of states.
* `isMixedAt_iff_distToStationarity_le`: `P` is `1/4`-mixed at time `t` with respect to `π`
  (`MarkovMixing.IsMixedAt`) exactly when `d(t) ≤ 1/4`.
* `mixingTime_le_iff`, `mixingTime_eq_natCast_iff` and `mixingTime_eq_top_iff`: the mixing time
  is at most `t` exactly when `d(s) ≤ ε` for some `s ≤ t`; it is the least time `t` with
  `d(t) ≤ ε`; and it is `⊤` exactly when `ε < d(t)` for every `t`.

## Implementation notes

The maxima over states are real suprema `⨆` over the finite set `S`, so they vanish when `S` is
empty. The definitions take no hypothesis: `P` is any real matrix, `π` any real function and `ε`
any real number, and for `ε < 0` the mixing time is `⊤` (`mixingTime_eq_top_of_neg`). Levin and
Peres define `d`, `d̄` and `t_mix(ε)` for the transition matrix of a finite Markov chain and its
stationary distribution, with the total variation distance of two probability distributions taken
as the largest gap over events; for a stochastic matrix and a probability vector the two readings
agree (`distToStationarity_eq_iSup_abs_sum_sub`, `distBetweenRows_eq_iSup_abs_sum_sub`).

## References

* [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times* (§§4.1, 4.4 and 4.5)][levin2017markov]
-/

@[expose] public section

open Finset Matrix
open MathlibExt.Probability.MarkovMixing (tvDist IsMixedAt)

namespace MathlibExt.Probability.TotalVariationMixing

section TotalVariation

variable {S : Type*} [Fintype S]

/-- **Total variation as the mass gap where one function is larger.** Let $S$ be a finite set and
$\mu, \nu : S \to \mathbb{R}$ with $\sum_{x \in S} \mu(x) = \sum_{x \in S} \nu(x)$. Then the total
variation distance $\frac{1}{2} \sum_{x \in S} |\mu(x) - \nu(x)|$ equals
$\sum_{x \in B} (\mu(x) - \nu(x))$, where $B = \{x \in S : \nu(x) \le \mu(x)\}$.

Source: [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times* (§4.1, Remark 4.3,
(4.5))][levin2017markov], stated there for probability distributions. -/
theorem tvDist_eq_sum_filter_le_sub {μ ν : S → ℝ} (h : ∑ x, μ x = ∑ x, ν x) :
    tvDist μ ν = ∑ x ∈ univ.filter (fun x => ν x ≤ μ x), (μ x - ν x) := by
  have hsum : ∑ x, (μ x - ν x) = 0 := by rw [sum_sub_distrib, h, sub_self]
  have hsplit := sum_filter_add_sum_filter_not univ (fun x => ν x ≤ μ x) (fun x => μ x - ν x)
  have habs := sum_filter_add_sum_filter_not univ (fun x => ν x ≤ μ x) (fun x => |μ x - ν x|)
  have hle : ∑ x ∈ univ.filter (fun x => ν x ≤ μ x), |μ x - ν x| =
      ∑ x ∈ univ.filter (fun x => ν x ≤ μ x), (μ x - ν x) :=
    sum_congr rfl fun x hx => abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hx).2)
  have hlt : ∑ x ∈ univ.filter (fun x => ¬ ν x ≤ μ x), |μ x - ν x| =
      -∑ x ∈ univ.filter (fun x => ¬ ν x ≤ μ x), (μ x - ν x) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x hx => abs_of_neg (sub_neg.mpr (not_le.mp (mem_filter.mp hx).2))
  rw [MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
  linarith

/-- **Total variation as the largest gap over events.** Let $S$ be a finite set and
$\mu, \nu : S \to \mathbb{R}$ with $\sum_{x \in S} \mu(x) = \sum_{x \in S} \nu(x)$. Then the total
variation distance $\frac{1}{2} \sum_{x \in S} |\mu(x) - \nu(x)|$ is the largest of the numbers
$|\mu(A) - \nu(A)|$ over all subsets $A \subseteq S$, where $\mu(A) = \sum_{x \in A} \mu(x)$ and
$\nu(A) = \sum_{x \in A} \nu(x)$.

Source: [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times* (§4.1, (4.1) and
Proposition 4.2)][levin2017markov], stated there for probability distributions. -/
theorem tvDist_eq_iSup_abs_sum_sub {μ ν : S → ℝ} (h : ∑ x, μ x = ∑ x, ν x) :
    tvDist μ ν = ⨆ A : Finset S, |∑ x ∈ A, μ x - ∑ x ∈ A, ν x| := by
  refine le_antisymm (Finite.le_ciSup_of_le (univ.filter fun x => ν x ≤ μ x) (le_of_eq ?_))
    (ciSup_le fun A => FiniteTransport.abs_event_sub_le_tvDist μ ν h A)
  rw [tvDist_eq_sum_filter_le_sub h, ← sum_sub_distrib, abs_of_nonneg]
  exact sum_nonneg fun x hx => sub_nonneg.mpr (mem_filter.mp hx).2

end TotalVariation

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Distance to stationarity.** Let $S$ be a finite set, $P$ a real $S \times S$ matrix and
$\pi : S \to \mathbb{R}$. For $t \in \mathbb{N}$ the distance to stationarity is

$$d(t) = \max_{x \in S} \frac{1}{2} \sum_{y \in S} \bigl|P^t(x, y) - \pi(y)\bigr|,$$

the largest total variation distance between a row $P^t(x, \cdot)$ of the matrix power $P^t$
(with $P^0$ the identity matrix) and $\pi$, with $d(t) = 0$ when $S$ is empty.

Source: introduced here, for the distance $d(t)$ of [D. A. Levin and Y. Peres, *Markov Chains and
Mixing Times* (§4.4, (4.22))][levin2017markov], which is defined there for a finite Markov chain
with transition matrix $P$ and stationary distribution $\pi$, with the total variation distance
(4.1) of §4.1. -/
noncomputable def distToStationarity (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) : ℝ :=
  ⨆ x, tvDist ((P ^ t) x) π

/-- **Largest total variation distance between two rows of a matrix power.** Let $S$ be a finite
set and $P$ a real $S \times S$ matrix. For $t \in \mathbb{N}$,

$$\bar d(t) = \max_{x, y \in S} \frac{1}{2} \sum_{z \in S} \bigl|P^t(x, z) - P^t(y, z)\bigr|,$$

the largest total variation distance between two rows of the matrix power $P^t$ (with $P^0$ the
identity matrix), with $\bar d(t) = 0$ when $S$ is empty.

Source: introduced here, for the distance $\bar d(t)$ of [D. A. Levin and Y. Peres, *Markov
Chains and Mixing Times* (§4.4, (4.23))][levin2017markov], which is defined there for a finite
Markov chain with transition matrix $P$, with the total variation distance (4.1) of §4.1. -/
noncomputable def distBetweenRows (P : Matrix S S ℝ) (t : ℕ) : ℝ :=
  ⨆ x, ⨆ y, tvDist ((P ^ t) x) ((P ^ t) y)

/-- **Total-variation mixing time.** Let $S$ be a finite set, $P$ a real $S \times S$ matrix,
$\pi : S \to \mathbb{R}$ and $\varepsilon \in \mathbb{R}$, and for $t \in \mathbb{N}$ let
$d(t) = \max_{x \in S} \frac{1}{2} \sum_{y \in S} |P^t(x, y) - \pi(y)|$ be the distance to
stationarity (with $P^0$ the identity matrix, and $d(t) = 0$ when $S$ is empty). The mixing time
is the element of $\mathbb{N} \cup \{\infty\}$

$$t_{\mathrm{mix}}(\varepsilon) = \min\{t \in \mathbb{N} : d(t) \le \varepsilon\},$$

with $t_{\mathrm{mix}}(\varepsilon) = \infty$ when $d(t) > \varepsilon$ for every $t$.

Source: introduced here, for the mixing time $t_{\mathrm{mix}}(\varepsilon)$ of [D. A. Levin and
Y. Peres, *Markov Chains and Mixing Times* (§4.5, (4.30))][levin2017markov], which is defined
there for a finite Markov chain with transition matrix $P$ and stationary distribution $\pi$. -/
noncomputable def mixingTime (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : distToStationarity P π t ≤ ε), (t : ℕ∞)

/-! ### Distance to stationarity -/

-- Each row of `P ^ t` is within `d(t)` of `π`.
theorem tvDist_le_distToStationarity (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) (x : S) :
    tvDist ((P ^ t) x) π ≤ distToStationarity P π t :=
  Finite.le_ciSup (fun x => tvDist ((P ^ t) x) π) x

theorem distToStationarity_nonneg (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) :
    0 ≤ distToStationarity P π t :=
  Real.iSup_nonneg fun _ => FiniteTransport.tvDist_nonneg _ _

-- For a nonnegative tolerance, `d(t) ≤ ε` says that every row of `P ^ t` is within `ε` of `π`.
theorem distToStationarity_le_iff {P : Matrix S S ℝ} {π : S → ℝ} {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    distToStationarity P π t ≤ ε ↔ ∀ x, tvDist ((P ^ t) x) π ≤ ε :=
  ⟨fun h x => (tvDist_le_distToStationarity P π t x).trans h, fun h => Real.iSup_le h hε⟩

-- On a nonempty state space the maximum is attained.
theorem exists_tvDist_eq_distToStationarity [Nonempty S] (P : Matrix S S ℝ) (π : S → ℝ)
    (t : ℕ) : ∃ x, tvDist ((P ^ t) x) π = distToStationarity P π t :=
  exists_eq_ciSup_of_finite

/-- **Distance to stationarity of a stochastic matrix as a maximum over events.** Let $S$ be a
finite set, $P$ a stochastic $S \times S$ matrix (nonnegative real entries, each row summing to
$1$) and $\pi : S \to \mathbb{R}$ with $\sum_{y \in S} \pi(y) = 1$. Then for every
$t \in \mathbb{N}$,

$$\max_{x \in S} \frac{1}{2} \sum_{y \in S} \bigl|P^t(x, y) - \pi(y)\bigr| =
\max_{x \in S} \max_{A \subseteq S} \bigl|P^t(x, A) - \pi(A)\bigr|,$$

where $P^t$ is the matrix power, $P^t(x, A) = \sum_{y \in A} P^t(x, y)$ and
$\pi(A) = \sum_{y \in A} \pi(y)$; the left side is the distance to stationarity $d(t)$.

Source: derived here from [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times* (§4.1,
Proposition 4.2)][levin2017markov]; the right side is the distance $d(t)$ of (4.22) in §4.4
there. -/
theorem distToStationarity_eq_iSup_abs_sum_sub {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {π : S → ℝ} (hπ : ∑ y, π y = 1) (t : ℕ) :
    distToStationarity P π t = ⨆ x, ⨆ A : Finset S, |∑ y ∈ A, (P ^ t) x y - ∑ y ∈ A, π y| :=
  iSup_congr fun x => tvDist_eq_iSup_abs_sum_sub
    ((sum_row_of_mem_rowStochastic (pow_mem hP t) x).trans hπ.symm)

/-- **Being $1/4$-mixed is having distance to stationarity at most $1/4$.** Let $S$ be a finite
set, $P$ a real $S \times S$ matrix, $\pi : S \to \mathbb{R}$ and $t \in \mathbb{N}$. Then
$\frac{1}{2} \sum_{y \in S} |P^t(x, y) - \pi(y)| \le 1/4$ for every $x \in S$ if and only if
$d(t) \le 1/4$, where $P^t$ is the matrix power and
$d(t) = \max_{x \in S} \frac{1}{2} \sum_{y \in S} |P^t(x, y) - \pi(y)|$, with $d(t) = 0$ when
$S$ is empty.

Source: derived here. -/
theorem isMixedAt_iff_distToStationarity_le {P : Matrix S S ℝ} {π : S → ℝ} {t : ℕ} :
    IsMixedAt P π t ↔ distToStationarity P π t ≤ 1 / 4 :=
  (distToStationarity_le_iff (by norm_num)).symm

/-! ### Distance between rows -/

-- Any two rows of `P ^ t` are within `d̄(t)` of each other.
theorem tvDist_le_distBetweenRows (P : Matrix S S ℝ) (t : ℕ) (x y : S) :
    tvDist ((P ^ t) x) ((P ^ t) y) ≤ distBetweenRows P t :=
  (Finite.le_ciSup (fun y => tvDist ((P ^ t) x) ((P ^ t) y)) y).trans
    (Finite.le_ciSup (fun x => ⨆ y, tvDist ((P ^ t) x) ((P ^ t) y)) x)

theorem distBetweenRows_nonneg (P : Matrix S S ℝ) (t : ℕ) : 0 ≤ distBetweenRows P t :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => FiniteTransport.tvDist_nonneg _ _

-- For a nonnegative tolerance, `d̄(t) ≤ ε` says that any two rows of `P ^ t` are within `ε`.
theorem distBetweenRows_le_iff {P : Matrix S S ℝ} {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    distBetweenRows P t ≤ ε ↔ ∀ x y, tvDist ((P ^ t) x) ((P ^ t) y) ≤ ε :=
  ⟨fun h x y => (tvDist_le_distBetweenRows P t x y).trans h,
    fun h => Real.iSup_le (fun x => Real.iSup_le (h x) hε) hε⟩

-- On a nonempty state space the maximum is attained.
theorem exists_tvDist_eq_distBetweenRows [Nonempty S] (P : Matrix S S ℝ) (t : ℕ) :
    ∃ x y, tvDist ((P ^ t) x) ((P ^ t) y) = distBetweenRows P t := by
  obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := fun x => ⨆ y, tvDist ((P ^ t) x) ((P ^ t) y))
  obtain ⟨y, hy⟩ := exists_eq_ciSup_of_finite (f := fun y => tvDist ((P ^ t) x) ((P ^ t) y))
  exact ⟨x, y, hy.trans hx⟩

/-- **Largest distance between rows of a stochastic matrix as a maximum over events.** Let $S$ be
a finite set and $P$ a stochastic $S \times S$ matrix (nonnegative real entries, each row summing
to $1$). Then for every $t \in \mathbb{N}$,

$$\max_{x, y \in S} \frac{1}{2} \sum_{z \in S} \bigl|P^t(x, z) - P^t(y, z)\bigr| =
\max_{x, y \in S} \max_{A \subseteq S} \bigl|P^t(x, A) - P^t(y, A)\bigr|,$$

where $P^t$ is the matrix power and $P^t(x, A) = \sum_{z \in A} P^t(x, z)$; the left side is the
largest distance $\bar d(t)$ between two rows of $P^t$.

Source: derived here from [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times* (§4.1,
Proposition 4.2)][levin2017markov]; the right side is the distance $\bar d(t)$ of (4.23) in §4.4
there. -/
theorem distBetweenRows_eq_iSup_abs_sum_sub {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    (t : ℕ) : distBetweenRows P t =
      ⨆ x, ⨆ y, ⨆ A : Finset S, |∑ z ∈ A, (P ^ t) x z - ∑ z ∈ A, (P ^ t) y z| :=
  iSup_congr fun x => iSup_congr fun y => tvDist_eq_iSup_abs_sum_sub
    ((sum_row_of_mem_rowStochastic (pow_mem hP t) x).trans
      (sum_row_of_mem_rowStochastic (pow_mem hP t) y).symm)

/-! ### Mixing time -/

-- A time within tolerance bounds the mixing time.
theorem mixingTime_le_of_distToStationarity_le {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ} {t : ℕ}
    (h : distToStationarity P π t ≤ ε) : mixingTime P π ε ≤ t :=
  iInf₂_le t h

-- Lower bounds on the mixing time are lower bounds on every time within tolerance.
theorem le_mixingTime_iff {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ} {n : ℕ∞} :
    n ≤ mixingTime P π ε ↔ ∀ t : ℕ, distToStationarity P π t ≤ ε → n ≤ t :=
  le_iInf₂_iff

/-- **When the mixing time is at most a given time.** Let $S$ be a finite set, $P$ a real
$S \times S$ matrix, $\pi : S \to \mathbb{R}$, $\varepsilon \in \mathbb{R}$ and
$t \in \mathbb{N}$. For $s \in \mathbb{N}$ let
$d(s) = \max_{x \in S} \frac{1}{2} \sum_{y \in S} |P^s(x, y) - \pi(y)|$, with $P^0$ the identity
matrix and $d(s) = 0$ when $S$ is empty, and let
$t_{\mathrm{mix}}(\varepsilon) = \min\{s \in \mathbb{N} : d(s) \le \varepsilon\}$, or $\infty$
when there is no such $s$. Then $t_{\mathrm{mix}}(\varepsilon) \le t$ if and only if
$d(s) \le \varepsilon$ for some $s \le t$.

Source: derived here. -/
theorem mixingTime_le_iff {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ} {t : ℕ} :
    mixingTime P π ε ≤ t ↔ ∃ s ≤ t, distToStationarity P π s ≤ ε := by
  refine ⟨fun h => ?_, fun ⟨s, hst, hs⟩ =>
    (mixingTime_le_of_distToStationarity_le hs).trans (Nat.cast_le.mpr hst)⟩
  by_contra! hne
  have hlow : ((t + 1 : ℕ) : ℕ∞) ≤ mixingTime P π ε := le_mixingTime_iff.mpr fun s hs =>
    Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun hst => (hne s hst).not_ge hs))
  exact Nat.not_succ_le_self t (Nat.cast_le.mp (hlow.trans h))

/-- **The mixing time is the least time within tolerance.** Let $S$ be a finite set, $P$ a real
$S \times S$ matrix, $\pi : S \to \mathbb{R}$, $\varepsilon \in \mathbb{R}$ and
$t \in \mathbb{N}$. For $s \in \mathbb{N}$ let
$d(s) = \max_{x \in S} \frac{1}{2} \sum_{y \in S} |P^s(x, y) - \pi(y)|$, with $P^0$ the identity
matrix and $d(s) = 0$ when $S$ is empty, and let
$t_{\mathrm{mix}}(\varepsilon) = \min\{s \in \mathbb{N} : d(s) \le \varepsilon\}$, or $\infty$
when there is no such $s$. Then $t_{\mathrm{mix}}(\varepsilon) = t$ if and only if
$d(t) \le \varepsilon$ and $d(s) > \varepsilon$ for every $s < t$.

Source: derived here. -/
theorem mixingTime_eq_natCast_iff {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ} {t : ℕ} :
    mixingTime P π ε = t ↔
      distToStationarity P π t ≤ ε ∧ ∀ s < t, ε < distToStationarity P π s := by
  constructor
  · intro h
    obtain ⟨s, hst, hs⟩ := mixingTime_le_iff.mp h.le
    have hlow := le_mixingTime_iff.mp h.ge
    obtain rfl : s = t := le_antisymm hst (Nat.cast_le.mp (hlow s hs))
    exact ⟨hs, fun r hr => lt_of_not_ge fun hr' => (Nat.cast_le.mp (hlow r hr')).not_gt hr⟩
  · rintro ⟨ht, hlt⟩
    exact le_antisymm (mixingTime_le_of_distToStationarity_le ht) (le_mixingTime_iff.mpr
      fun s hs => Nat.cast_le.mpr (not_lt.mp fun hst => (hlt s hst).not_ge hs))

/-- **When the mixing time is infinite.** Let $S$ be a finite set, $P$ a real $S \times S$
matrix, $\pi : S \to \mathbb{R}$ and $\varepsilon \in \mathbb{R}$. For $t \in \mathbb{N}$ let
$d(t) = \max_{x \in S} \frac{1}{2} \sum_{y \in S} |P^t(x, y) - \pi(y)|$, with $P^0$ the identity
matrix and $d(t) = 0$ when $S$ is empty, and let
$t_{\mathrm{mix}}(\varepsilon) = \min\{t \in \mathbb{N} : d(t) \le \varepsilon\}$, or $\infty$
when there is no such $t$. Then $t_{\mathrm{mix}}(\varepsilon) = \infty$ if and only if
$d(t) > \varepsilon$ for every $t \in \mathbb{N}$.

Source: derived here. -/
theorem mixingTime_eq_top_iff {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ} :
    mixingTime P π ε = ⊤ ↔ ∀ t, ε < distToStationarity P π t := by
  simp only [mixingTime, iInf₂_eq_top, ENat.natCast_ne_top, imp_false, not_le]

-- A larger tolerance gives a smaller mixing time.
theorem mixingTime_antitone (P : Matrix S S ℝ) (π : S → ℝ) : Antitone (mixingTime P π) :=
  fun _ _ hε => le_mixingTime_iff.mpr fun _ hs =>
    mixingTime_le_of_distToStationarity_le (hs.trans hε)

-- No time is within a negative tolerance, as the distance to stationarity is nonnegative.
theorem mixingTime_eq_top_of_neg {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ} (hε : ε < 0) :
    mixingTime P π ε = ⊤ :=
  mixingTime_eq_top_iff.mpr fun t => hε.trans_le (distToStationarity_nonneg P π t)

end MathlibExt.Probability.TotalVariationMixing
