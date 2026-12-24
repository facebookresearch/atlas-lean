/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.ChemicalMasterMomentBoundsRationalMomentVecMemSpectrahedron
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear-programming bounds from truncations of a chemical master equation

For a stochastic reaction network `crn` on a state space `S ⊆ ℕ^n`, a weight `w ≥ 0` on the
states and a constant `c`, `Domains.Biology.Dynamics.ChemicalMasterLinearProgrammingBounds`
defines the states of the truncation `{x ∈ S | w x < r}` that cannot be entered from outside it
(`unenteredStates`), the polytope `lpPolytope` of truncated distributions that satisfy the
stationary equations at those states, the mass and moment constraints, and the lower and upper
linear-programming bounds `lpLowerBound` and `lpUpperBound` of an average over that polytope.

## Main results

* `lp_bounds_of_moment_bound`: if every stationary solution `π` of the chemical master equation
  has `⟨w⟩_π ≤ c`, then for `r > 0` the mass of a stationary solution outside the truncation is at
  most `c / r`; its restriction to the truncation lies in the polytope; the bounds bracket the
  truncated average of every `f`; and for `π`-integrable `f` they bound `⟨f⟩_π` itself when `f`
  has a sign outside the truncation, and up to the tail term `c M` when `|f| ≤ M w` outside it.
-/

-- Reuse of main's chemical master equation modules: stationary solutions are main's
-- `IsStationarySolution`, the chemical master equation `πQ = 0` of a `StochasticCRN`. Main's
-- `stationaryAvg` is the average `⟨f/s⟩_π` of a ratio of polynomials, while the averages here are
-- of arbitrary functions `f` (for example the indicator of one state, which is not a polynomial
-- on `ℕ^n`), so they are written as the sums `∑' x, f x * π x`. Main's `lowerBound` and
-- `upperBound` are the semidefinite-programming bounds over its spectrahedra and `dotTrunc` is a
-- truncated moment-vector pairing; the linear programs here are over truncated distributions, so
-- they get their own definitions. Main's `IsStableConservativeRateMatrix` (in
-- `WantedExt.Biology.ExitTimeFiniteStateProjectionWanted`) is a general rate matrix; the rate
-- matrix here is that of a reaction network, whose stationary solutions `IsStationarySolution`
-- already describes.

public section

namespace Domains.Biology.Dynamics.ChemicalMasterLinearProgrammingBounds

open WantedExt.Biology.ChemicalMasterMomentBoundsWanted (IsStationarySolution)
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion (StochasticCRN)
open scoped NNReal

variable {n m : ℕ}

/-- **States of a truncated chemical master equation that cannot be entered from outside.** For a
stochastic reaction network with propensities $a_j$ on a state space $\mathcal S \subseteq
\mathbb N^n$, a weight $w : \mathcal S \to [0, \infty)$ and a level $r$, let
$\mathcal S_r = \{x \in \mathcal S : w(x) < r\}$. This is the set $\mathcal N_r$ of the states
$x \in \mathcal S_r$ with $q(z, x) = 0$ for every state $z \in \mathcal S \setminus \mathcal S_r$,
where $q(z, x) = \sum_j a_j(z)$ over the reactions $j$ that lead from $z$ to $x$: every reaction
$j$ whose firing from a state $z \in \mathcal S$ with $w(z) \ge r$ would lead to $x$ has
$a_j(z) = 0$. Reading the rate $q(z, x)$ of the rate matrix of the network this way, through its
reactions, is introduced here.

Source: as defined on the repository page
[Linear-programming bounds on stationary averages of the chemical master equation](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/mathematical-programming-bounds-for-the-cme/lp-bounds-on-stationary-averages-of-the-cme.md),
which credits J. Kuntz, P. Thomas, G.-B. Stan and M. Barahona, *Bounding the stationary
distributions of the chemical master equation via mathematical programming*, The Journal of
Chemical Physics 151 (2019), 034109, with locators from its [preprint version, arXiv:1702.05468
(Lemma 14)][kuntzBoundingStationaryDistributions] (not read; unverified). -/
def unenteredStates (crn : StochasticCRN (Fin n) (Fin m)) (S : Set (Fin n → ℕ))
    (w : (Fin n → ℕ) → ℝ≥0) (r : ℝ) : Set (Fin n → ℕ) :=
  {x | x ∈ S ∧ (w x : ℝ) < r ∧ ∀ j, crn.network.prod j ≤ x →
    crn.network.unfire j x ∈ S → r ≤ w (crn.network.unfire j x) →
    crn.propensity j (crn.network.unfire j x) = 0}

/-- **Linear-programming polytope of a truncated chemical master equation.** For a stochastic
reaction network with propensities $a_j$ on a state space $\mathcal S \subseteq \mathbb N^n$, a
weight $w : \mathcal S \to [0, \infty)$, a constant $c$ and a level $r$, let
$\mathcal S_r = \{x \in \mathcal S : w(x) < r\}$ and $\varepsilon_r = c / r$. This is the set
$\mathcal P^r$ of the functions $\pi^r$ on the states that satisfy the stationary equations of the
chemical master equation at the states $x \in \mathcal N_r$ that cannot be entered from outside
$\mathcal S_r$,
$\pi^r(x) \sum_j a_j(x) = \sum_j \pi^r(x - \mathrm{prod}_j + \mathrm{src}_j)\,
a_j(x - \mathrm{prod}_j + \mathrm{src}_j)$ over the reactions $j$ with $\mathrm{prod}_j \le x$,
vanish off $\mathcal S_r$, are nonnegative, and satisfy
$1 - \varepsilon_r \le \sum_x \pi^r(x) \le 1$ and $\sum_x w(x) \pi^r(x) \le c$.

Source: as defined on the repository page
[Linear-programming bounds on stationary averages of the chemical master equation](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/mathematical-programming-bounds-for-the-cme/lp-bounds-on-stationary-averages-of-the-cme.md),
which credits J. Kuntz, P. Thomas, G.-B. Stan and M. Barahona, *Bounding the stationary
distributions of the chemical master equation via mathematical programming*, The Journal of
Chemical Physics 151 (2019), 034109, with locators from its [preprint version, arXiv:1702.05468
(Lemma 14)][kuntzBoundingStationaryDistributions] (not read; unverified). -/
def lpPolytope (crn : StochasticCRN (Fin n) (Fin m)) (S : Set (Fin n → ℕ))
    (w : (Fin n → ℕ) → ℝ≥0) (c r : ℝ) : Set ((Fin n → ℕ) → ℝ) :=
  {p | (∀ x ∈ unenteredStates crn S w r, p x * ∑ j, crn.propensity j x =
      ∑ j ∈ Finset.univ.filter (fun j => crn.network.prod j ≤ x),
        p (crn.network.unfire j x) * crn.propensity j (crn.network.unfire j x)) ∧
    (∀ x, ¬ (x ∈ S ∧ (w x : ℝ) < r) → p x = 0) ∧ (∀ x, 0 ≤ p x) ∧
    1 - c / r ≤ ∑' x, p x ∧ ∑' x, p x ≤ 1 ∧ ∑' x, (w x : ℝ) * p x ≤ c}

/-- **Linear-programming lower bound on a stationary average of a chemical master equation.** For
a stochastic reaction network on a state space $\mathcal S \subseteq \mathbb N^n$, a weight
$w : \mathcal S \to [0, \infty)$, a constant $c$, a function $f$ on the states and a level $r$,
this is $l_f^r = \inf\{\langle f\rangle_{\pi^r} : \pi^r \in \mathcal P^r\}$, the infimum of the
averages $\langle f\rangle_{\pi^r} = \sum_x f(x) \pi^r(x)$ over the polytope $\mathcal P^r$, as an
extended real number.

Source: as defined on the repository page
[Linear-programming bounds on stationary averages of the chemical master equation](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/mathematical-programming-bounds-for-the-cme/lp-bounds-on-stationary-averages-of-the-cme.md),
which credits J. Kuntz, P. Thomas, G.-B. Stan and M. Barahona, *Bounding the stationary
distributions of the chemical master equation via mathematical programming*, The Journal of
Chemical Physics 151 (2019), 034109, with locators from its [preprint version, arXiv:1702.05468
(Theorem 15)][kuntzBoundingStationaryDistributions] (not read; unverified). -/
noncomputable def lpLowerBound (crn : StochasticCRN (Fin n) (Fin m)) (S : Set (Fin n → ℕ))
    (w : (Fin n → ℕ) → ℝ≥0) (c : ℝ) (f : (Fin n → ℕ) → ℝ) (r : ℝ) : EReal :=
  sInf {v : EReal | ∃ p ∈ lpPolytope crn S w c r, v = ((∑' x, f x * p x : ℝ) : EReal)}

/-- **Linear-programming upper bound on a stationary average of a chemical master equation.** For
a stochastic reaction network on a state space $\mathcal S \subseteq \mathbb N^n$, a weight
$w : \mathcal S \to [0, \infty)$, a constant $c$, a function $f$ on the states and a level $r$,
this is $u_f^r = \sup\{\langle f\rangle_{\pi^r} : \pi^r \in \mathcal P^r\}$, the supremum of the
averages $\langle f\rangle_{\pi^r} = \sum_x f(x) \pi^r(x)$ over the polytope $\mathcal P^r$, as an
extended real number.

Source: as defined on the repository page
[Linear-programming bounds on stationary averages of the chemical master equation](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/mathematical-programming-bounds-for-the-cme/lp-bounds-on-stationary-averages-of-the-cme.md),
which credits J. Kuntz, P. Thomas, G.-B. Stan and M. Barahona, *Bounding the stationary
distributions of the chemical master equation via mathematical programming*, The Journal of
Chemical Physics 151 (2019), 034109, with locators from its [preprint version, arXiv:1702.05468
(Theorem 15)][kuntzBoundingStationaryDistributions] (not read; unverified). -/
noncomputable def lpUpperBound (crn : StochasticCRN (Fin n) (Fin m)) (S : Set (Fin n → ℕ))
    (w : (Fin n → ℕ) → ℝ≥0) (c : ℝ) (f : (Fin n → ℕ) → ℝ) (r : ℝ) : EReal :=
  sSup {v : EReal | ∃ p ∈ lpPolytope crn S w c r, v = ((∑' x, f x * p x : ℝ) : EReal)}

variable (crn : StochasticCRN (Fin n) (Fin m)) (S : Set (Fin n → ℕ)) (w : (Fin n → ℕ) → ℝ≥0)

theorem mem_unenteredStates (r : ℝ) (x : Fin n → ℕ) :
    x ∈ unenteredStates crn S w r ↔ x ∈ S ∧ (w x : ℝ) < r ∧ ∀ j, crn.network.prod j ≤ x →
      crn.network.unfire j x ∈ S → r ≤ w (crn.network.unfire j x) →
      crn.propensity j (crn.network.unfire j x) = 0 := by
  rw [unenteredStates, Set.mem_ofPred_eq]

theorem mem_lpPolytope (c r : ℝ) (p : (Fin n → ℕ) → ℝ) :
    p ∈ lpPolytope crn S w c r ↔
      (∀ x ∈ unenteredStates crn S w r, p x * ∑ j, crn.propensity j x =
        ∑ j ∈ Finset.univ.filter (fun j => crn.network.prod j ≤ x),
          p (crn.network.unfire j x) * crn.propensity j (crn.network.unfire j x)) ∧
      (∀ x, ¬ (x ∈ S ∧ (w x : ℝ) < r) → p x = 0) ∧ (∀ x, 0 ≤ p x) ∧
      1 - c / r ≤ ∑' x, p x ∧ ∑' x, p x ≤ 1 ∧ ∑' x, (w x : ℝ) * p x ≤ c := by
  rw [lpPolytope, Set.mem_ofPred_eq]

theorem lpLowerBound_eq (c : ℝ) (f : (Fin n → ℕ) → ℝ) (r : ℝ) :
    lpLowerBound crn S w c f r =
      sInf {v : EReal | ∃ p ∈ lpPolytope crn S w c r, v = ((∑' x, f x * p x : ℝ) : EReal)} := by
  rw [lpLowerBound]

theorem lpUpperBound_eq (c : ℝ) (f : (Fin n → ℕ) → ℝ) (r : ℝ) :
    lpUpperBound crn S w c f r =
      sSup {v : EReal | ∃ p ∈ lpPolytope crn S w c r, v = ((∑' x, f x * p x : ℝ) : EReal)} := by
  rw [lpUpperBound]

/-! ### Bounds from one truncation -/

-- Markov's inequality: a nonnegative function vanishing off `S` puts mass at most
-- `⟨w⟩ / r` on the states of `S` with `w ≥ r`.
theorem tsum_indicator_compl_le {q : (Fin n → ℕ) → ℝ} (hq0 : ∀ x, 0 ≤ q x)
    (hqS : ∀ x ∉ S, q x = 0) (hwq : Summable fun x => (w x : ℝ) * q x) {r : ℝ} (hr : 0 < r) :
    Summable ({x | x ∈ S ∧ (w x : ℝ) < r}ᶜ.indicator q) ∧
      ∑' x, {x | x ∈ S ∧ (w x : ℝ) < r}ᶜ.indicator q x ≤ (∑' x, (w x : ℝ) * q x) / r := by
  set A := {x | x ∈ S ∧ (w x : ℝ) < r}
  have hle : ∀ x, Aᶜ.indicator q x ≤ r⁻¹ * ((w x : ℝ) * q x) := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx)]
      exact mul_nonneg (inv_nonneg.2 hr.le) (mul_nonneg (w x).2 (hq0 x))
    · rw [Set.indicator_of_mem hx]
      by_cases hS : x ∈ S
      · have hrw : r ≤ w x := not_lt.1 fun h => hx ⟨hS, h⟩
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (hq0 x) (by rw [inv_mul_eq_div, one_le_div hr]; exact hrw)
      · rw [hqS x hS, mul_zero, mul_zero]
  have hsum : Summable (Aᶜ.indicator q) :=
    Summable.of_nonneg_of_le (fun x => Set.indicator_nonneg (fun y _ => hq0 y) x) hle
      (hwq.mul_left r⁻¹)
  refine ⟨hsum, ?_⟩
  calc ∑' x, Aᶜ.indicator q x ≤ ∑' x, r⁻¹ * ((w x : ℝ) * q x) :=
        hsum.tsum_le_tsum hle (hwq.mul_left r⁻¹)
    _ = (∑' x, (w x : ℝ) * q x) / r := by rw [tsum_mul_left, inv_mul_eq_div]

/-- **Linear-programming bounds on stationary averages of a stochastic reaction network.** For a
stochastic reaction network on a state space $\mathcal S \subseteq \mathbb N^n$, a weight
$w : \mathcal S \to [0, \infty)$ and a constant $c$, assume that every stationary solution $\pi$
of the chemical master equation satisfies $\langle w\rangle_\pi = \sum_x w(x) \pi(x) \le c$. Let
$\pi$ be a stationary solution, $r > 0$, $\mathcal S_r = \{x \in \mathcal S : w(x) < r\}$,
$\pi_{|r}$ the restriction of $\pi$ to $\mathcal S_r$ (equal to $\pi$ on $\mathcal S_r$ and to $0$
elsewhere), $\mathcal P^r$ the linear-programming polytope and $l_f^r$, $u_f^r$ the lower and upper
linear-programming bounds of the average of a function $f$ on the states. Then:

* $\pi(\mathcal S_r^c) \le c / r$;
* $\pi_{|r} \in \mathcal P^r$;
* $l_f^r \le \langle f\rangle_{\pi_{|r}} \le u_f^r$ for every $f$;
* for every $\pi$-integrable $f$: if $f \ge 0$ on $\mathcal S \setminus \mathcal S_r$, then
  $l_f^r \le \langle f\rangle_\pi$; if $f \le 0$ on $\mathcal S \setminus \mathcal S_r$, then
  $\langle f\rangle_\pi \le u_f^r$; and if $M \ge 0$ and $|f(x)| \le M w(x)$ for every
  $x \in \mathcal S \setminus \mathcal S_r$, then
  $l_f^r - c M \le \langle f\rangle_\pi \le u_f^r + c M$.

Here $\langle f\rangle_\pi = \sum_x f(x) \pi(x)$. Reading the averages of the last item as the
sums of $\pi$-integrable functions, and reading the tail term
$c \sup_{x \notin \mathcal S_r} |f(x)| / w(x)$ as $c M$ for any such bound $M$, is introduced
here.

Source: as stated on the repository page
[Linear-programming bounds on stationary averages of the chemical master equation](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/mathematical-programming-bounds-for-the-cme/lp-bounds-on-stationary-averages-of-the-cme.md),
which credits J. Kuntz, P. Thomas, G.-B. Stan and M. Barahona, *Bounding the stationary
distributions of the chemical master equation via mathematical programming*, The Journal of
Chemical Physics 151 (2019), 034109, with locators from its [preprint version, arXiv:1702.05468
(Lemma 14, Theorem 15)][kuntzBoundingStationaryDistributions] (not read; unverified). -/
theorem lp_bounds_of_moment_bound (c : ℝ)
    (hc : ∀ π', IsStationarySolution crn S π' →
      Summable (fun x => (w x : ℝ) * π' x) ∧ ∑' x, (w x : ℝ) * π' x ≤ c)
    {π : (Fin n → ℕ) → ℝ} (hπ : IsStationarySolution crn S π) {r : ℝ} (hr : 0 < r) :
    ∑' x, {x | x ∈ S ∧ (w x : ℝ) < r}ᶜ.indicator π x ≤ c / r ∧
    {x | x ∈ S ∧ (w x : ℝ) < r}.indicator π ∈ lpPolytope crn S w c r ∧
    ∀ f : (Fin n → ℕ) → ℝ,
      (lpLowerBound crn S w c f r ≤
          ((∑' x, f x * {x | x ∈ S ∧ (w x : ℝ) < r}.indicator π x : ℝ) : EReal) ∧
        ((∑' x, f x * {x | x ∈ S ∧ (w x : ℝ) < r}.indicator π x : ℝ) : EReal) ≤
          lpUpperBound crn S w c f r) ∧
      (Summable (fun x => f x * π x) →
        ((∀ x ∈ S, r ≤ w x → 0 ≤ f x) →
          lpLowerBound crn S w c f r ≤ ((∑' x, f x * π x : ℝ) : EReal)) ∧
        ((∀ x ∈ S, r ≤ w x → f x ≤ 0) →
          ((∑' x, f x * π x : ℝ) : EReal) ≤ lpUpperBound crn S w c f r) ∧
        ∀ M : ℝ, 0 ≤ M → (∀ x ∈ S, r ≤ w x → |f x| ≤ M * w x) →
          lpLowerBound crn S w c f r ≤ ((∑' x, f x * π x + c * M : ℝ) : EReal) ∧
          ((∑' x, f x * π x - c * M : ℝ) : EReal) ≤ lpUpperBound crn S w c f r) := by
  obtain ⟨hπ0, hπS, hπ1, hbal⟩ := hπ
  obtain ⟨hwπ, hcπ⟩ := hc π ⟨hπ0, hπS, hπ1, hbal⟩
  set A := {x | x ∈ S ∧ (w x : ℝ) < r}
  have hsπ : Summable π := hπ1.summable
  obtain ⟨hsc, hmarkov⟩ := tsum_indicator_compl_le S w hπ0 hπS hwπ hr
  have hsr : Summable (A.indicator π) := hsπ.indicator A
  have hsplit : ∑' x, A.indicator π x + ∑' x, Aᶜ.indicator π x = 1 := by
    rw [← hsr.tsum_add hsc, ← hπ1.tsum_eq]
    exact tsum_congr fun x => Set.indicator_self_add_compl_apply A π x
  have hc0 : 0 ≤ ∑' x, Aᶜ.indicator π x :=
    tsum_nonneg fun x => Set.indicator_nonneg (fun y _ => hπ0 y) x
  have hmarkov' : ∑' x, Aᶜ.indicator π x ≤ c / r :=
    hmarkov.trans (div_le_div_of_nonneg_right hcπ hr.le)
  -- the restriction lies in the polytope
  have hmem : A.indicator π ∈ lpPolytope crn S w c r := by
    refine ⟨fun x hx => ?_, fun x hx => Set.indicator_of_notMem hx π,
      fun x => Set.indicator_nonneg (fun y _ => hπ0 y) x, by linarith, by linarith, ?_⟩
    · obtain ⟨hxS, hxr, hxN⟩ := hx
      rw [Set.indicator_of_mem (show x ∈ A from ⟨hxS, hxr⟩), hbal x hxS]
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hu : crn.network.unfire j x ∈ A
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, zero_mul]
        by_cases huS : crn.network.unfire j x ∈ S
        · rw [hxN j (Finset.mem_filter.1 hj).2 huS (not_lt.1 fun h => hu ⟨huS, h⟩), mul_zero]
        · rw [hπS _ huS, zero_mul]
    · have hle : ∀ x, (w x : ℝ) * A.indicator π x ≤ (w x : ℝ) * π x := fun x =>
        mul_le_mul_of_nonneg_left (Set.indicator_le_self' (fun y _ => hπ0 y) x) (w x).2
      have hnn : ∀ x, 0 ≤ (w x : ℝ) * A.indicator π x := fun x =>
        mul_nonneg (w x).2 (Set.indicator_nonneg (fun y _ => hπ0 y) x)
      exact ((Summable.of_nonneg_of_le hnn hle hwπ).tsum_le_tsum hle hwπ).trans hcπ
  refine ⟨hmarkov', hmem, fun f => ⟨⟨sInf_le ⟨_, hmem, rfl⟩, le_sSup ⟨_, hmem, rfl⟩⟩, ?_⟩⟩
  intro hfπ
  -- split the average into the truncated part and the tail
  have hfr : Summable fun x => f x * A.indicator π x := by
    simpa only [← Set.indicator_mul_right] using hfπ.indicator A
  have hfc : Summable fun x => f x * Aᶜ.indicator π x := by
    simpa only [← Set.indicator_mul_right] using hfπ.indicator Aᶜ
  have hfsplit : ∑' x, f x * π x = ∑' x, f x * A.indicator π x + ∑' x, f x * Aᶜ.indicator π x := by
    rw [← hfr.tsum_add hfc]
    exact tsum_congr fun x => by rw [← mul_add, Set.indicator_self_add_compl_apply]
  have hlow : lpLowerBound crn S w c f r ≤ ((∑' x, f x * A.indicator π x : ℝ) : EReal) :=
    sInf_le ⟨_, hmem, rfl⟩
  have hup : ((∑' x, f x * A.indicator π x : ℝ) : EReal) ≤ lpUpperBound crn S w c f r :=
    le_sSup ⟨_, hmem, rfl⟩
  -- the tail lives on the states of `S` with `w ≥ r`
  have htail : ∀ x, Aᶜ.indicator π x ≠ 0 → x ∈ S ∧ r ≤ w x := by
    intro x hx
    have hxA : x ∉ A := fun h => hx (Set.indicator_of_notMem (Set.notMem_compl_iff.2 h) π)
    have hxS : x ∈ S := by
      by_contra hxS
      exact hx (by rw [Set.indicator_of_mem hxA, hπS x hxS])
    exact ⟨hxS, not_lt.1 fun h => hxA ⟨hxS, h⟩⟩
  refine ⟨fun hf => hlow.trans (EReal.coe_le_coe_iff.2 ?_),
    fun hf => (EReal.coe_le_coe_iff.2 ?_).trans hup, fun M hM hfM => ⟨hlow.trans
      (EReal.coe_le_coe_iff.2 ?_), (EReal.coe_le_coe_iff.2 ?_).trans hup⟩⟩
  · rw [hfsplit, le_add_iff_nonneg_right]
    refine tsum_nonneg fun x => ?_
    by_cases hx : Aᶜ.indicator π x = 0
    · rw [hx, mul_zero]
    · obtain ⟨hxS, hxr⟩ := htail x hx
      exact mul_nonneg (hf x hxS hxr) (Set.indicator_nonneg (fun y _ => hπ0 y) x)
  · rw [hfsplit, add_le_iff_nonpos_right]
    refine tsum_nonpos fun x => ?_
    by_cases hx : Aᶜ.indicator π x = 0
    · rw [hx, mul_zero]
    · obtain ⟨hxS, hxr⟩ := htail x hx
      exact mul_nonpos_of_nonpos_of_nonneg (hf x hxS hxr)
        (Set.indicator_nonneg (fun y _ => hπ0 y) x)
  all_goals
    have hbound : ∀ x, ‖f x * Aᶜ.indicator π x‖ ≤ M * ((w x : ℝ) * π x) := by
      intro x
      by_cases hx : Aᶜ.indicator π x = 0
      · rw [hx, mul_zero, norm_zero]
        exact mul_nonneg hM (mul_nonneg (w x).2 (hπ0 x))
      · obtain ⟨hxS, hxr⟩ := htail x hx
        rw [Set.indicator_of_mem (fun h => hx (Set.indicator_of_notMem
          (Set.notMem_compl_iff.2 h) π)), Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ0 x),
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hfM x hxS hxr) (hπ0 x)
    have hnorm : Summable fun x => ‖f x * Aᶜ.indicator π x‖ :=
      Summable.of_nonneg_of_le (fun x => norm_nonneg _) hbound (hwπ.mul_left M)
    have habs : |∑' x, f x * Aᶜ.indicator π x| ≤ c * M := by
      calc |∑' x, f x * Aᶜ.indicator π x| = ‖∑' x, f x * Aᶜ.indicator π x‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∑' x, ‖f x * Aᶜ.indicator π x‖ := norm_tsum_le_tsum_norm hnorm
        _ ≤ ∑' x, M * ((w x : ℝ) * π x) := hnorm.tsum_le_tsum hbound (hwπ.mul_left M)
        _ = M * ∑' x, (w x : ℝ) * π x := tsum_mul_left
        _ ≤ M * c := mul_le_mul_of_nonneg_left hcπ hM
        _ = c * M := mul_comm M c
    rw [hfsplit]
    have := abs_le.1 habs
    linarith

end Domains.Biology.Dynamics.ChemicalMasterLinearProgrammingBounds
