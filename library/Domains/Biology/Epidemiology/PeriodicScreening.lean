/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Int.LeastGreatest

/-!
# Detection delay of periodic screening

The days on which a function on the integers exceeds a threshold, the days of a periodic test
schedule, and the first scheduled day above the threshold.

## Main results

* `detection_delay_bound`: if the days above the threshold have a least element `t_d` and include
  the `D` consecutive days from `t_d`, then every phase `φ ∈ {0, …, D - 1}` of a schedule with
  period `D` has a first scheduled day above the threshold, at most `t_d + D - 1`, and with period
  `1` it is `t_d`.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.PeriodicScreening

/-- **Days above a threshold.** For a function $V : \mathbb{Z} \to \mathbb{R}$ and a threshold
$L \in \mathbb{R}$, the days above the threshold form the set
$\Delta_L = \{t \in \mathbb{Z} : V(t) > L\}$; a test on day $t$ is positive exactly when $t$
belongs to it.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`burden-surveillance-and-intervention-effects/surveillance-testing-and-viral-load-kinetics/`
`detection-delay-bound-for-periodic-screening.md`, which credits [D. B. Larremore et al., *Test
sensitivity is secondary to frequency and turnaround time for COVID-19 screening* (Materials and
Methods, "Testing, isolation, and sample-to-answer turnaround times")][larremore2021test] (not
read; unverified). -/
def positiveDays (V : ℤ → ℝ) (L : ℝ) : Set ℤ := {t | L < V t}

/-- **Days of a periodic test schedule.** For a period $D \in \mathbb{N}$ and a phase
$\varphi \in \mathbb{Z}$, the scheduled days are the integers $t$ with
$t \equiv \varphi \pmod D$.

The page takes $D \ge 1$ and $\varphi \in \{0, \dots, D - 1\}$; the definition does not require
them.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`burden-surveillance-and-intervention-effects/surveillance-testing-and-viral-load-kinetics/`
`detection-delay-bound-for-periodic-screening.md`, which credits [D. B. Larremore et al., *Test
sensitivity is secondary to frequency and turnaround time for COVID-19 screening* (Materials and
Methods, "Testing, isolation, and sample-to-answer turnaround times")][larremore2021test] (not
read; unverified). -/
def testDays (D : ℕ) (φ : ℤ) : Set ℤ := {t | t ≡ φ [ZMOD D]}

/-- **First positive test.** For a function $V : \mathbb{Z} \to \mathbb{R}$, a threshold
$L \in \mathbb{R}$, a period $D \in \mathbb{N}$ and a phase $\varphi \in \mathbb{Z}$, an integer
$\tau$ is the first positive test of the phase when it is the least element of
$\{t \in \Delta_L : t \equiv \varphi \pmod D\}$, where $\Delta_L = \{t : V(t) > L\}$; this is
the page's $\tau_\varphi$ when it is finite. Stating $\tau_\varphi$ as a least element in this way
is introduced here.

The page takes $D \ge 1$ and $\varphi \in \{0, \dots, D - 1\}$; the definition does not require
them.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`burden-surveillance-and-intervention-effects/surveillance-testing-and-viral-load-kinetics/`
`detection-delay-bound-for-periodic-screening.md`, which credits [D. B. Larremore et al., *Test
sensitivity is secondary to frequency and turnaround time for COVID-19 screening* (Materials and
Methods, "Testing, isolation, and sample-to-answer turnaround times")][larremore2021test] (not
read; unverified). -/
def IsFirstPositiveTest (V : ℤ → ℝ) (L : ℝ) (D : ℕ) (φ τ : ℤ) : Prop :=
  IsLeast (positiveDays V L ∩ testDays D φ) τ

/-- **Detecting phase.** For a function $V : \mathbb{Z} \to \mathbb{R}$, a threshold
$L \in \mathbb{R}$, a period $D \in \mathbb{N}$ and a phase $\varphi \in \mathbb{Z}$, the phase
detects when it has a first positive test, that is, when
$\{t \in \Delta_L : t \equiv \varphi \pmod D\}$ has a least element, where
$\Delta_L = \{t : V(t) > L\}$. Reading the page's $\tau_\varphi < +\infty$ in this way is
introduced here; it agrees with the page's convention $\min \emptyset = +\infty$ whenever the set
is bounded below.

The page takes $D \ge 1$ and $\varphi \in \{0, \dots, D - 1\}$; the definition does not require
them.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`burden-surveillance-and-intervention-effects/surveillance-testing-and-viral-load-kinetics/`
`detection-delay-bound-for-periodic-screening.md`, which credits [D. B. Larremore et al., *Test
sensitivity is secondary to frequency and turnaround time for COVID-19 screening* (Materials and
Methods, "Testing, isolation, and sample-to-answer turnaround times")][larremore2021test] (not
read; unverified). -/
def Detects (V : ℤ → ℝ) (L : ℝ) (D : ℕ) (φ : ℤ) : Prop :=
  ∃ τ, IsFirstPositiveTest V L D φ τ

/-- **Detection-delay bound for periodic screening.** Let $V : \mathbb{Z} \to \mathbb{R}$,
$L \in \mathbb{R}$ and $D \ge 1$, and let $\Delta_L = \{t : V(t) > L\}$. If $\Delta_L$ has a least
element $t_d$ and contains the $D$ consecutive days $t_d, t_d + 1, \dots, t_d + D - 1$, then every
phase $\varphi \in \{0, \dots, D - 1\}$ detects, its first positive test $\tau_\varphi$ satisfies
$\tau_\varphi \le t_d + D - 1$, and for daily testing, $D = 1$, $\tau_\varphi = t_d$.

The range $\varphi \in \{0, \dots, D - 1\}$ is the page's; the proof does not need it, as the
conclusion holds for every integer phase $\varphi$.

Source: Derived here from the repository page `graph/roadmap/Biology/epidemiology/`
`burden-surveillance-and-intervention-effects/surveillance-testing-and-viral-load-kinetics/`
`detection-delay-bound-for-periodic-screening.md`, which credits [D. B. Larremore et al., *Test
sensitivity is secondary to frequency and turnaround time for COVID-19 screening* (Materials and
Methods, "Testing, isolation, and sample-to-answer turnaround times")][larremore2021test] (not
read; unverified). -/
theorem detection_delay_bound {V : ℤ → ℝ} {L : ℝ} {D : ℕ} (hD : 1 ≤ D) {td : ℤ}
    (hmin : IsLeast (positiveDays V L) td) (hrun : Set.Ico td (td + D) ⊆ positiveDays V L)
    (φ : ℤ) (_hφ : φ ∈ Set.Ico (0 : ℤ) D) :
    Detects V L D φ ∧ (∀ τ : ℤ, IsFirstPositiveTest V L D φ τ → τ ≤ td + D - 1) ∧
      (D = 1 → ∀ τ : ℤ, IsFirstPositiveTest V L D φ τ → τ = td) := by
  -- The day `td + (φ - td) % D` of the run is scheduled for the phase `φ`. Every day above the
  -- threshold is at least `td`, so the scheduled days above it have a least element, which is at
  -- most that day.
  have hDpos : (0 : ℤ) < D := by exact_mod_cast hD
  have hwit : td + (φ - td) % D ∈ positiveDays V L ∩ testDays D φ := by
    have h0 := Int.emod_nonneg (φ - td) hDpos.ne'
    have h1 := Int.emod_lt_of_pos (φ - td) hDpos
    refine ⟨hrun ⟨by omega, by omega⟩, ?_⟩
    calc td + (φ - td) % D ≡ td + (φ - td) [ZMOD D] := (Int.mod_modEq (φ - td) D).add_left td
      _ = φ := by omega
  have hle (τ : ℤ) (h : IsFirstPositiveTest V L D φ τ) : τ ≤ td + D - 1 := by
    have h1 := h.2 hwit
    have h2 := Int.emod_lt_of_pos (φ - td) hDpos
    omega
  refine ⟨?_, hle, fun h1 τ h => ?_⟩
  · obtain ⟨τ, hτ, hleast⟩ :=
      Int.exists_least_of_bdd (P := fun t => t ∈ positiveDays V L ∩ testDays D φ)
        ⟨td, fun z hz => hmin.2 hz.1⟩ ⟨_, hwit⟩
    exact ⟨τ, hτ, fun z hz => hleast z hz⟩
  · have h2 := hle τ h
    have h3 := hmin.2 h.1.1
    subst h1
    omega

end Domains.Biology.Epidemiology.PeriodicScreening
