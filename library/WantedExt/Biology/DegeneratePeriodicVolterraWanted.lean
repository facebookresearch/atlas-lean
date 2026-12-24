/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.DegeneratePeriodicVolterra
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Totient

/-!
# Subharmonic coexistence states and symbolic dynamics

The bifurcation statements concern disjoint seasons. The horseshoe statement is a
separate result: the two weights overlap in the first part of the period. Its threshold
for the second part is uniform over extensions of the first part's predator weight.
-/

@[expose] public section

open Set

namespace DegeneratePeriodicVolterra

/-- **Multiplicity at twice the forcing period.**

* `T > 0`.
* `α` and `β` are continuous, nonnegative, and `T`-periodic.
* Both weights have positive integral over `[0,T]`; their closed supports intersect in a null set.
* A prey season of mass `A > 0` precedes a predator season of mass `B > 0` on `[0,T]`.
* `r > 0` and `r > 2 / √(A B)`.

Exactly two non-equilibrium positive initial pairs give `2T`-periodic solutions.
This counts initial data, not time-translation classes.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Theorem 2.1. -/
theorem_wanted exactly_two_double_period {T A B r : ℝ} {α β : ℝ → ℝ}
    (hw : DegenerateWeights T α β) (hs : HasSeasons α β 0 T [(true, A), (false, B)])
    (hr : 0 < r) (hcrit : 2 / Real.sqrt (A * B) < r) :
    Nonempty (Fin 2 ≃ ↥(periodicData r α β (2 * T)))

/-- **Diagonal multiplicity.**

* `T > 0`.
* `α` and `β` are continuous, nonnegative, and `T`-periodic.
* Both weights have positive integral over `[0,T]`; their closed supports intersect in a null set.
* One prey season then one predator season fill `[0,T]`; each has mass `A > 0`.
* `r > 0` and `r > 2/A`.
* `n ≥ 2` is an integer.

At least `n` (even `n`) or `n-1` (odd `n`) distinct non-equilibrium positive `nT`-periodic
initial data lie on the diagonal `u(0) = v(0)`. This need not be their least period.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Theorem 2.1. -/
theorem_wanted diagonal_periodic_multiplicity {T A r : ℝ} {α β : ℝ → ℝ} {n : ℕ}
    (hw : DegenerateWeights T α β) (hs : HasSeasons α β 0 T [(true, A), (false, A)])
    (hr : 0 < r) (hcrit : 2 / A < r) (hn : 2 ≤ n) :
    Nonempty (Fin (if Even n then n else n - 1) ↪
      {p : ℝ × ℝ // p ∈ periodicData r α β (n * T) ∧ p.1 = p.2})

/-- **Multiplicity at a given subharmonic order.**

* `T > 0`.
* `α` and `β` are continuous, nonnegative, and `T`-periodic.
* Both weights have positive integral over `[0,T]`; their closed supports intersect in a null set.
* There are `m ≥ 1` alternating pairs, starting with either type; all masses equal `A > 0`.
* `r > 0` and `r > 2/A`.
* The natural numbers `n,m` satisfy `n m > 2`.

At least `φ(n m)` positive non-equilibrium solutions with distinct diagonal initial data have
period `nT` and no period `jT` for positive integers `j < n`. This is minimality among integer
multiples of `T`. When `m = 1` and `n m` is odd, the solutions can be chosen in distinct classes
modulo shifts by integer multiples of `T`.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, (2.22)–(2.24),
Theorem 2.4 and Proposition 2.3; the period convention is on p. 27 before (2.28). -/
theorem_wanted totient_minimal_period {T A r : ℝ} {α β : ℝ → ℝ} {n m : ℕ} (prey : Bool)
    (hw : DegenerateWeights T α β)
    (hm : 1 ≤ m) (hnm : 2 < n * m)
    (hs : HasSeasons α β 0 T (List.replicate m [(prey, A), (!prey, A)]).flatten)
    (hr : 0 < r) (hcrit : 2 / A < r) :
    ∃ z : Fin (n * m).totient → ℝ → ℝ × ℝ, Function.Injective (fun i => z i 0) ∧
      (∀ i, IsPositiveSolution r α β (z i) ∧ z i 0 ≠ (1, 1) ∧ (z i 0).1 = (z i 0).2 ∧
        HasForcingOrder (z i) T n) ∧
      (m = 1 → Odd (n * m) → ∀ i j, i ≠ j → ∀ k : ℤ, z i (k * T) ≠ z j 0)

/-- **Existence of harmonics by season count.**

* `T > 0`.
* `α` and `β` are continuous, nonnegative, and `T`-periodic.
* Both weights have positive integral over `[0,T]`; their closed supports intersect in a null set.
* The ordered list `w` partitions `[0,T]` into alternating prey and predator seasons.
* Each season has positive mass, and the opposite weight vanishes throughout it.

For all sufficiently large positive `r`, a non-equilibrium positive `T`-periodic solution exists
if and only if `w` has at least four seasons, counted before identifying the ends of `[0,T]`.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Theorem 2.6. -/
theorem_wanted harmonic_iff_four_seasons {T : ℝ} {α β : ℝ → ℝ} {w : List (Bool × ℝ)}
    (hw : DegenerateWeights T α β) (hs : HasSeasons α β 0 T w)
    (ha : w.IsChain (fun s t => s.1 ≠ t.1)) :
    ∃ R ≥ (0 : ℝ), ∀ r > R, (periodicData r α β T).Nonempty ↔ 4 ≤ w.length

/-- **Subharmonic orders and season count.**

* `T > 0`.
* `α` and `β` are continuous, nonnegative, and `T`-periodic.
* The closed supports intersect in a Lebesgue-null set. Either weight may vanish identically.
* The seasons in `w` alternate on `[0,T]` and each has positive mass.
* After joining the first and last seasons if of the same type, all masses equal `A > 0`.
* `r > 0` and `r > 2/A`.

Solutions of every subharmonic order `n ≥ 2` exist exactly when `w` has at least two seasons.
An order-`n` solution repeats after `nT` but not after `jT` for `1 ≤ j < n`. A single prey
or predator season is admissible in the hypotheses; it does not support all orders.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Lemma 2.2(i) and
Theorem 2.6. -/
theorem_wanted all_orders_iff_two_seasons {T A r : ℝ} {α β : ℝ → ℝ}
    {w : List (Bool × ℝ)} (hw : SeasonalWeights T α β) (hs : HasSeasons α β 0 T w)
    (ha : w.IsChain (fun s t => s.1 ≠ t.1)) (hm : HasCyclicMass w A)
    (hr : 0 < r) (hcrit : 2 / A < r) :
    (∀ n : ℕ, 2 ≤ n → ∃ z, IsPositiveSolution r α β z ∧ z 0 ≠ (1, 1) ∧
      HasForcingOrder z T n) ↔
      2 ≤ w.length

/-- **Harmonics for two seasons of each type.**

* `T > 0`.
* `α` and `β` are continuous, nonnegative, and `T`-periodic.
* Both weights have positive integral over `[0,T]`; their closed supports intersect in a null set.
* Two prey seasons of masses `A₁,A₂ > 0` alternate with two predator seasons of masses
  `B₁,B₂ > 0`, with either type first and indices chronological within each type.
* `r > 0` and `r > √((A₁+A₂)(B₁+B₂)/(A₁A₂B₁B₂))`.

At least two distinct non-equilibrium positive initial states give `T`-periodic solutions.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Theorem 2.7, (2.42). -/
theorem_wanted two_pair_harmonics {T A₁ A₂ B₁ B₂ r : ℝ} {α β : ℝ → ℝ}
    (hw : DegenerateWeights T α β)
    (hs : HasSeasons α β 0 T [(true, A₁), (false, B₁), (true, A₂), (false, B₂)] ∨
      HasSeasons α β 0 T [(false, B₁), (true, A₁), (false, B₂), (true, A₂)])
    (hr : 0 < r) (hcrit : Real.sqrt (((A₁ + A₂) * (B₁ + B₂)) / (A₁ * A₂ * B₁ * B₂)) < r) :
    Nonempty (Fin 2 ↪ ↥(periodicData r α β T))

/-- **A horseshoe for the planar time map.**

* `0 < T₀ < T`; `L ≥ 2` is the number of symbols.
* The real functions `f,g` are `C¹` and `f(0) = g(0) = 0`.
* Their derivatives at the origin are strictly positive.
* `s f(s) > 0` and `s g(s) > 0` for every nonzero real `s`.
* `f` is bounded on `(-∞,0]`.
* `α` is continuous, nonnegative, `T`-periodic, and zero on `[T₀,T]`.
* The first-season predator profile `b` is continuous and nonnegative on `[0,T₀]`.
* `α(t)b(t) > 0` at some point of `[0,T₀]`.

There is `R ≥ 0` such that for each `r > R` there is `K ≥ 0`, uniform over continuous,
nonnegative, `T`-periodic extensions `β` of `b` from `[0,T₀]`. If `∫_[T₀,T] β > K`, the
return homeomorphism `P` of `x′ = -r α f(y)`, `y′ = r β g(x)` has a horseshoe on a compact
set in the closed first quadrant. Integer iterates of that same `P` realize all two-sided
`L`-symbol codes, with periodic realizations for periodic codes.

Sources: López-Gómez, Muñoz-Hernández and Zanolin, arXiv:2212.11280, Theorem 3.1,
conditions (c1), (c2), and the choice of the threshold in (3.19). -/
theorem_wanted chaotic_time_map {T T₀ : ℝ} {f g α b : ℝ → ℝ} {L : ℕ}
    (hT₀ : 0 < T₀) (hT : T₀ < T) (hL : 2 ≤ L)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (hdf : 0 < deriv f 0) (hdg : 0 < deriv g 0)
    (hsgn : ∀ s : ℝ, s ≠ 0 → 0 < s * f s ∧ 0 < s * g s)
    (hbdd : ∃ M : ℝ, ∀ s ≤ 0, |f s| ≤ M)
    (hα : Continuous α) (hper : Function.Periodic α T) (hα₀ : ∀ t, 0 ≤ α t)
    (hstop : EqOn α 0 (Icc T₀ T)) (hb : ContinuousOn b (Icc 0 T₀))
    (hb₀ : ∀ t ∈ Icc 0 T₀, 0 ≤ b t) (hov : ∃ t ∈ Icc 0 T₀, 0 < α t * b t) :
    ∃ R ≥ (0 : ℝ), ∀ r > R, ∃ K ≥ (0 : ℝ), ∀ β : ℝ → ℝ,
      Continuous β → Function.Periodic β T → (∀ t, 0 ≤ β t) → EqOn β b (Icc 0 T₀) →
      K < (∫ t in T₀..T, β t) → ∃ P : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPoincareMap r T α β f g P ∧
        ∃ Q : Set (ℝ × ℝ), IsCompact Q ∧ Q ⊆ Ici 0 ×ˢ Ici 0 ∧ HasSymbolicDynamics P L Q

end DegeneratePeriodicVolterra
