/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Data.Fintype.Order
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Asymmetric tropical Fermat–Weber sets

Comăneci and Joswig study the points of the tropical projective torus `ℝ^ι/ℝ𝟙` that minimize the
sum of the asymmetric tropical distances `d△(vₛ, x)` from finitely many sites `vₛ`. Points of the
torus are represented by their representatives in the hyperplane `H` of coordinate sum zero, as in
the source.

## Main definitions

* `tropDist`: the asymmetric tropical distance `d△`.
* `zeroSumHyperplane`, `fwObjective`, `fermatWeberSet`: the hyperplane `H`, the sum of distances
  from the sites and its set of minimizers in `H`, the Fermat–Weber set `FW(V)`.
* `sectorUnion`, `EvenlySplits`: the union `S_J(u)` of closed sectors with apex `u` indexed by
  `J`, and points `u` whose sectors split the sites evenly.
* `tconvMax`, `IsBoundedPolytrope`: the max-tropical convex hull of the sites, and bounded
  polytropes in `H`.
* `fwSpread`, `tropicalVertex`: for at least one site, the largest coordinate differences over
  `FW(V)` and the tropical vertices of `FW(V)`.

## Main results

* `tropDist_nonneg`, `tropDist_eq_zero_iff`: `d△` is nonnegative and vanishes exactly on pairs
  representing the same point of `ℝ^ι/ℝ𝟙`.
* `fermatWeberSet_nonempty`, `convex_fermatWeberSet`, `isBounded_fermatWeberSet`: `FW(V)` is
  nonempty and convex, and bounded when there is at least one site.
* `fermatWeberSet_const`: with at least one coordinate, for at least one copy of a single site,
  `FW(V)` is that site.
* `evenlySplits_of_mem_fermatWeberSet`: every point of `FW(V)` evenly splits the sites.
* `fermatWeberSet_subset_tconvMax`: with at least one site, `FW(V)` lies in the max-tropical
  convex hull of the sites.
* `sum_mul_le_of_transportPlan`: weak duality between the Fermat–Weber linear program and the
  transportation problem.

## Implementation notes

* The sites form a family `v : Fin m → ι → ℝ`, as the rows of the source's matrix `V`; repeated
  sites count with multiplicity.
* `sectorUnion J u` is defined on all of `ℝ^ι`; on `H` it is the source's set `S_J(u)`.
* Mathlib's `MinTropical` and `MaxTropical` provide the tropical semirings of numbers, but no
  distances, convex hulls, Fermat–Weber sets or polytropes; the definitions here work with `max`
  and `⨆` on real coordinates.

## References

* A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2 (2023):
  §2 (tropical convex hulls and polytropes, pp. 3–4), §3 (the distance `d△`, Definition 2,
  Theorem 4 and the linear program (4), pp. 5–6), §4 (the linear programs (5) and (9),
  Definition 13, Theorem 15, pp. 9–12) and §5.2 (unanimity, pp. 14–15).
-/

public section

namespace MathlibExt.Combinatorics.Optimization.AsymmetricTropicalFermatWeber

open Finset

variable {ι : Type*} [Fintype ι]

/-- The asymmetric tropical distance `d△(a, b) = ∑ᵢ (bᵢ - aᵢ) + n · maxᵢ (aᵢ - bᵢ)` on `ℝ^ι`,
where `n` is the number of coordinates.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), equation (2) (p. 5). -/
noncomputable def tropDist (a b : ι → ℝ) : ℝ :=
  ∑ i, (b i - a i) + Fintype.card ι * ⨆ i, (a i - b i)

/-- The hyperplane `H = {x : ∑ᵢ xᵢ = 0}` of `ℝ^ι`, which contains exactly one representative of
each point of the tropical projective torus `ℝ^ι/ℝ𝟙`.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), §2 (p. 3). -/
def zeroSumHyperplane (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | ∑ i, x i = 0}

/-- The sum `∑ₛ d△(vₛ, x)` of the asymmetric tropical distances from the sites `vₛ` to `x`.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Definition 2 (p. 5). -/
noncomputable def fwObjective {m : ℕ} (v : Fin m → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ s, tropDist (v s) x

/-- The asymmetric tropical Fermat–Weber set `FW(V)` of the sites `v₀, …, v_{m-1}`: the points of
the hyperplane `H` of coordinate sum zero that minimize `∑ₛ d△(vₛ, x)` over `H`.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Definition 2 (p. 5). -/
def fermatWeberSet {m : ℕ} (v : Fin m → ι → ℝ) : Set (ι → ℝ) :=
  {x | x ∈ zeroSumHyperplane ι ∧ ∀ y ∈ zeroSumHyperplane ι, fwObjective v x ≤ fwObjective v y}

omit [Fintype ι] in
/-- The union `S_J(u)` of the closed sectors with apex `u` indexed by `J`: the points `x` for which
some coordinate in `J` attains `maxₖ (xₖ - uₖ)`.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), §4 (p. 10). -/
def sectorUnion (J : Finset ι) (u : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∃ j ∈ J, ∀ k, x k - u k ≤ x j - u j}

/-- The point `u` evenly splits the sites `v₀, …, v_{m-1}` when, for every set `J` of coordinates,
`m · |J| ≤ n · #{s : vₛ ∈ S_J(u)}`, where `n` is the number of coordinates and `S_J(u)` is the
union of the closed sectors with apex `u` indexed by `J` (`sectorUnion J u`).

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Definition 13 (p. 11). -/
def EvenlySplits {m : ℕ} (v : Fin m → ι → ℝ) (u : ι → ℝ) : Prop :=
  ∀ J : Finset ι, m * #J ≤ Fintype.card ι * Nat.card {s : Fin m // v s ∈ sectorUnion J u}

omit [Fintype ι] in
/-- The max-tropical convex hull of the sites: the points `x` with `xⱼ = maxₛ (cₛ + vₛⱼ)` for all
coordinates `j`, for some real coefficients `cₛ`.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), §2 (p. 3). -/
def tconvMax {m : ℕ} (v : Fin m → ι → ℝ) : Set (ι → ℝ) :=
  {x | ∃ c : Fin m → ℝ, ∀ j, IsGreatest (Set.range fun s => c s + v s j) (x j)}

/-- `S` is a bounded polytrope in the hyperplane `H` of coordinate sum zero: `S` is nonempty and
`S = {x ∈ H : xⱼ - xₖ ≤ cⱼₖ for all j, k}` for some real numbers `cⱼₖ`. Polytropes are the
polyhedra whose facet normals are among the vectors `eⱼ - eₖ`.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), §2 (p. 4). -/
def IsBoundedPolytrope (S : Set (ι → ℝ)) : Prop :=
  S.Nonempty ∧ ∃ c : ι → ι → ℝ, S = {x | x ∈ zeroSumHyperplane ι ∧ ∀ j k, x j - x k ≤ c j k}

/-- The supremum `a_{kℓ}` of `x_k - x_ℓ` over the Fermat–Weber set `FW(V)`. With at least one site
`FW(V)` is nonempty and bounded, and this is the optimal value of the source's linear program (9).
With no sites `FW(V)` is the whole hyperplane `H` of coordinate sum zero, and the supremum of a
set of reals that is unbounded above is `0` by convention.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), §4, linear program (9) (p. 12). -/
noncomputable def fwSpread {m : ℕ} (v : Fin m → ι → ℝ) (k l : ι) : ℝ :=
  sSup ((fun x => x k - x l) '' fermatWeberSet v)

/-- The point `(-a_{k1}, …, -a_{kn})` represented in the hyperplane `H` of coordinate sum zero,
where `a_{kℓ}` is `fwSpread v k ℓ`. With at least one site, this is the tropical vertex `A_k` of
the Fermat–Weber set `FW(V)`; with no sites it is built from the conventional values of
`fwSpread`.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), §4 (p. 12). -/
noncomputable def tropicalVertex {m : ℕ} (v : Fin m → ι → ℝ) (k : ι) : ι → ℝ :=
  fun l => -fwSpread v k l + (∑ l', fwSpread v k l') / Fintype.card ι

/-! ### Unfolding lemmas -/

-- Unfolds `tropDist`.
theorem tropDist_def (a b : ι → ℝ) :
    tropDist a b = ∑ i, (b i - a i) + Fintype.card ι * ⨆ i, (a i - b i) := by
  rw [tropDist]

-- Unfolds membership in `zeroSumHyperplane`.
theorem mem_zeroSumHyperplane {x : ι → ℝ} : x ∈ zeroSumHyperplane ι ↔ ∑ i, x i = 0 := Iff.rfl

-- Unfolds `fwObjective`.
theorem fwObjective_def {m : ℕ} (v : Fin m → ι → ℝ) (x : ι → ℝ) :
    fwObjective v x = ∑ s, tropDist (v s) x := by
  rw [fwObjective]

-- Unfolds membership in `fermatWeberSet`.
theorem mem_fermatWeberSet {m : ℕ} {v : Fin m → ι → ℝ} {x : ι → ℝ} :
    x ∈ fermatWeberSet v ↔
      x ∈ zeroSumHyperplane ι ∧ ∀ y ∈ zeroSumHyperplane ι, fwObjective v x ≤ fwObjective v y :=
  Iff.rfl

omit [Fintype ι] in
-- Unfolds membership in `sectorUnion`.
theorem mem_sectorUnion {J : Finset ι} {u x : ι → ℝ} :
    x ∈ sectorUnion J u ↔ ∃ j ∈ J, ∀ k, x k - u k ≤ x j - u j := Iff.rfl

-- Unfolds `EvenlySplits`.
theorem evenlySplits_iff {m : ℕ} {v : Fin m → ι → ℝ} {u : ι → ℝ} :
    EvenlySplits v u ↔
      ∀ J : Finset ι, m * #J ≤ Fintype.card ι * Nat.card {s : Fin m // v s ∈ sectorUnion J u} :=
  Iff.rfl

omit [Fintype ι] in
-- Unfolds membership in `tconvMax`.
theorem mem_tconvMax {m : ℕ} {v : Fin m → ι → ℝ} {x : ι → ℝ} :
    x ∈ tconvMax v ↔ ∃ c : Fin m → ℝ, ∀ j, IsGreatest (Set.range fun s => c s + v s j) (x j) :=
  Iff.rfl

-- Unfolds `IsBoundedPolytrope`.
theorem isBoundedPolytrope_iff {S : Set (ι → ℝ)} :
    IsBoundedPolytrope S ↔ S.Nonempty ∧
      ∃ c : ι → ι → ℝ, S = {x | x ∈ zeroSumHyperplane ι ∧ ∀ j k, x j - x k ≤ c j k} :=
  Iff.rfl

-- Unfolds `fwSpread`.
theorem fwSpread_def {m : ℕ} (v : Fin m → ι → ℝ) (k l : ι) :
    fwSpread v k l = sSup ((fun x => x k - x l) '' fermatWeberSet v) := by
  rw [fwSpread]

-- Unfolds `tropicalVertex`.
theorem tropicalVertex_apply {m : ℕ} (v : Fin m → ι → ℝ) (k l : ι) :
    tropicalVertex v k l = -fwSpread v k l + (∑ l', fwSpread v k l') / Fintype.card ι := by
  rw [tropicalVertex]


/-! ### The distance and the objective -/

private theorem tropDist_eq_sum (a b : ι → ℝ) :
    tropDist a b = ∑ i, ((⨆ k, (a k - b k)) - (a i - b i)) := by
  simp only [tropDist, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The asymmetric tropical distance is nonnegative.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), §3 (p. 5). -/
theorem tropDist_nonneg (a b : ι → ℝ) : 0 ≤ tropDist a b := by
  rw [tropDist_eq_sum]
  exact Finset.sum_nonneg fun i _ =>
    sub_nonneg.2 (le_ciSup (Finite.bddAbove_range fun k => a k - b k) i)

/-- The asymmetric tropical distance vanishes exactly when `b - a` is constant, that is, when `a`
and `b` represent the same point of `ℝ^ι/ℝ𝟙`.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), §3 (p. 5) and §5.2 (p. 15). -/
theorem tropDist_eq_zero_iff {a b : ι → ℝ} : tropDist a b = 0 ↔ ∃ c : ℝ, ∀ i, b i = a i + c := by
  constructor
  · intro h
    rw [tropDist_eq_sum] at h
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      sub_nonneg.2 (le_ciSup (Finite.bddAbove_range fun k => a k - b k) i)).1 h
    exact ⟨-⨆ k, (a k - b k), fun i => by linarith [h' i (Finset.mem_univ i)]⟩
  · rintro ⟨c, hc⟩
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [tropDist_eq_sum]
    rw [tropDist_eq_sum]
    have h : ∀ i, a i - b i = -c := fun i => by rw [hc i]; ring
    simp only [h, ciSup_const, sub_self, Finset.sum_const_zero]

private theorem sub_le_tropDist (a b : ι → ℝ) (j k : ι) :
    (a k - b k) - (a j - b j) ≤ tropDist a b := by
  rw [tropDist_eq_sum]
  calc (a k - b k) - (a j - b j) ≤ (⨆ i, (a i - b i)) - (a j - b j) := by
        gcongr; exact le_ciSup (Finite.bddAbove_range fun i => a i - b i) k
    _ ≤ ∑ i, ((⨆ k, (a k - b k)) - (a i - b i)) :=
        Finset.single_le_sum (f := fun i => (⨆ k, (a k - b k)) - (a i - b i))
          (fun i _ => sub_nonneg.2 (le_ciSup (Finite.bddAbove_range fun k => a k - b k) i))
          (Finset.mem_univ j)

private theorem tropDist_of_mem {a x : ι → ℝ} (hx : x ∈ zeroSumHyperplane ι) :
    tropDist a x = Fintype.card ι * (⨆ i, (a i - x i)) - ∑ i, a i := by
  rw [tropDist, Finset.sum_sub_distrib, show ∑ i, x i = 0 from hx]
  ring

private theorem fwObjective_nonneg {m : ℕ} (v : Fin m → ι → ℝ) (x : ι → ℝ) :
    0 ≤ fwObjective v x :=
  Finset.sum_nonneg fun _ _ => tropDist_nonneg _ _

private theorem zero_mem_zeroSumHyperplane : (0 : ι → ℝ) ∈ zeroSumHyperplane ι := by
  simp [zeroSumHyperplane]

/-- A point of `H` whose coordinate differences are at most `C` has coordinates of absolute
value at most `C`. -/
private theorem abs_le_of_forall_sub_le {x : ι → ℝ} (hx : x ∈ zeroSumHyperplane ι) {C : ℝ}
    (h : ∀ j k, x j - x k ≤ C) (j : ι) : |x j| ≤ C := by
  have hn : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨j⟩
    exact_mod_cast Fintype.card_pos
  have hsum (j' : ι) : ∑ k, (x j' - x k) = Fintype.card ι * x j' := by
    rw [Finset.sum_sub_distrib, show ∑ k, x k = 0 from hx]
    simp
  have h1 : (Fintype.card ι : ℝ) * x j ≤ Fintype.card ι * C := by
    rw [← hsum j]
    calc ∑ k, (x j - x k) ≤ ∑ _k : ι, C := Finset.sum_le_sum fun k _ => h j k
      _ = Fintype.card ι * C := by simp
  have h2 : ∑ k, (x k - x j) ≤ Fintype.card ι * C := by
    calc ∑ k, (x k - x j) ≤ ∑ _k : ι, C := Finset.sum_le_sum fun k _ => h k j
      _ = Fintype.card ι * C := by simp
  have h3 : ∑ k, (x k - x j) = -(Fintype.card ι * x j) := by
    rw [Finset.sum_sub_distrib, show ∑ k, x k = 0 from hx]
    simp
  rw [h3] at h2
  have h4 : (Fintype.card ι : ℝ) * (-x j) ≤ Fintype.card ι * C := by linarith
  rw [abs_le]
  exact ⟨by linarith [le_of_mul_le_mul_left h4 hn], le_of_mul_le_mul_left h1 hn⟩

private theorem abs_le_of_fwObjective_le {m : ℕ} (v : Fin m → ι → ℝ) (s₀ : Fin m)
    {x : ι → ℝ} (hx : x ∈ zeroSumHyperplane ι) {B : ℝ} (hB : fwObjective v x ≤ B) (j : ι) :
    |x j| ≤ B + 2 * ‖v s₀‖ := by
  refine abs_le_of_forall_sub_le hx (fun j k => ?_) j
  have h1 : tropDist (v s₀) x ≤ fwObjective v x :=
    Finset.single_le_sum (f := fun s => tropDist (v s) x) (fun s _ => tropDist_nonneg _ _)
      (Finset.mem_univ s₀)
  have h2 := sub_le_tropDist (v s₀) x j k
  have h3 : |v s₀ j| ≤ ‖v s₀‖ := by simpa using norm_le_pi_norm (v s₀) j
  have h4 : |v s₀ k| ≤ ‖v s₀‖ := by simpa using norm_le_pi_norm (v s₀) k
  linarith [le_abs_self (v s₀ j), neg_abs_le (v s₀ k)]

/-! ### Basic properties of the Fermat–Weber set -/

/-- With at least one site, the Fermat–Weber set `FW(V)` is bounded. (With no sites every point
of the hyperplane `H` of coordinate sum zero is a minimizer.)

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Theorem 4 (p. 6). -/
theorem isBounded_fermatWeberSet {m : ℕ} (hm : 0 < m) (v : Fin m → ι → ℝ) :
    Bornology.IsBounded (fermatWeberSet v) := by
  have hC : 0 ≤ fwObjective v 0 + 2 * ‖v ⟨0, hm⟩‖ := by
    have := fwObjective_nonneg v 0
    positivity
  rw [isBounded_iff_forall_norm_le]
  refine ⟨_, fun x hx => (pi_norm_le_iff_of_nonneg hC).2 fun j => ?_⟩
  simpa using abs_le_of_fwObjective_le v ⟨0, hm⟩ hx.1 (hx.2 0 zero_mem_zeroSumHyperplane) j

/-- The Fermat–Weber set `FW(V)` is nonempty.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Theorem 4 and its proof (p. 6). -/
theorem fermatWeberSet_nonempty {m : ℕ} (v : Fin m → ι → ℝ) : (fermatWeberSet v).Nonempty := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, zero_mem_zeroSumHyperplane, fun y _ => (congrArg _ (Subsingleton.elim _ _)).le⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, zero_mem_zeroSumHyperplane, fun y _ => by simp [fwObjective]⟩
  set C := fwObjective v 0 + 2 * ‖v ⟨0, hm⟩‖
  have hC : 0 ≤ C := by
    have := fwObjective_nonneg v 0
    positivity
  set K : Set (ι → ℝ) := {x | ∑ i, x i = 0} ∩ ⋂ j, {x | |x j| ≤ C}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_iInter fun j => isClosed_le (continuous_apply j).abs continuous_const)
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨C, fun x hx => (pi_norm_le_iff_of_nonneg hC).2 fun j => ?_⟩
      simpa using Set.mem_iInter.1 hx.2 j
  have h0K : (0 : ι → ℝ) ∈ K :=
    ⟨by simp, Set.mem_iInter.2 fun j => by simpa using hC⟩
  have hcont : Continuous (fwObjective v) := by
    have : fwObjective v = fun x => ∑ s, (∑ i, (x i - v s i) + Fintype.card ι *
        Finset.univ.sup' Finset.univ_nonempty (fun i => v s i - x i)) := by
      funext x
      simp only [fwObjective, tropDist, Finset.sup'_univ_eq_ciSup]
    rw [this]
    fun_prop
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn ⟨0, h0K⟩ hcont.continuousOn
  rw [isMinOn_iff] at hmin
  refine ⟨x₀, hx₀.1, fun y hy => ?_⟩
  by_cases hyB : fwObjective v y ≤ fwObjective v 0
  · exact hmin y ⟨hy, Set.mem_iInter.2 fun j =>
      abs_le_of_fwObjective_le v ⟨0, hm⟩ hy hyB j⟩
  · exact (hmin 0 h0K).trans (le_of_not_ge hyB)

/-- The Fermat–Weber set `FW(V)` is convex.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Theorem 4 (p. 6), with polytropes convex in the ordinary sense (p. 4). -/
theorem convex_fermatWeberSet {m : ℕ} (v : Fin m → ι → ℝ) : Convex ℝ (fermatWeberSet v) := by
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ zeroSumHyperplane ι := by
    rw [mem_zeroSumHyperplane]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ i, x i = 0 from hx.1, show ∑ i, y i = 0 from hy.1]
    ring
  refine ⟨hz, fun w hw => ?_⟩
  have key : fwObjective v (a • x + b • y) ≤ a * fwObjective v x + b * fwObjective v y := by
    simp only [fwObjective, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [tropDist_of_mem hz, tropDist_of_mem hx.1, tropDist_of_mem hy.1]
    have hsup : (⨆ i, (v s i - (a • x + b • y) i)) ≤
        a * (⨆ i, (v s i - x i)) + b * (⨆ i, (v s i - y i)) := by
      rcases isEmpty_or_nonempty ι with hι | hι
      · simp
      refine ciSup_le fun i => ?_
      have h1 := mul_le_mul_of_nonneg_left
        (le_ciSup (Finite.bddAbove_range fun i => v s i - x i) i) ha
      have h2 := mul_le_mul_of_nonneg_left
        (le_ciSup (Finite.bddAbove_range fun i => v s i - y i) i) hb
      have h3 : v s i = a * v s i + b * v s i := by rw [← add_mul, hab, one_mul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have h4 : ∑ i, v s i = a * ∑ i, v s i + b * ∑ i, v s i := by rw [← add_mul, hab, one_mul]
    have h5 := mul_le_mul_of_nonneg_left hsup (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    linarith
  calc fwObjective v (a • x + b • y) ≤ a * fwObjective v x + b * fwObjective v y := key
    _ ≤ a * fwObjective v w + b * fwObjective v w := by
        gcongr
        exacts [hx.2 w hw, hy.2 w hw]
    _ = fwObjective v w := by rw [← add_mul, hab, one_mul]

/-- With at least one coordinate and `m ≥ 1` copies of one site `a`, the Fermat–Weber set `FW(V)`
is the single point of the hyperplane `H` of coordinate sum zero that represents `a`. (With no
sites every point of `H` is a minimizer.) The source states the unanimity of its consensus method
for equidistant trees and attributes it to the definiteness of `d△`; this statement about `FW(V)`
for arbitrary sites is derived here.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), §5.2, property (U) (pp. 14–15). -/
theorem fermatWeberSet_const [Nonempty ι] {m : ℕ} (hm : 0 < m) (a : ι → ℝ) :
    fermatWeberSet (fun _ : Fin m => a) = {fun i => a i - (∑ j, a j) / Fintype.card ι} := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set w : ι → ℝ := fun i => a i - (∑ j, a j) / Fintype.card ι with hw_def
  have hobj (x : ι → ℝ) : fwObjective (fun _ : Fin m => a) x = m * tropDist a x := by
    simp [fwObjective]
  have hw : w ∈ zeroSumHyperplane ι := by
    rw [mem_zeroSumHyperplane]
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hw0 : tropDist a w = 0 :=
    tropDist_eq_zero_iff.2 ⟨-(∑ j, a j) / Fintype.card ι, fun i => by simp only [w]; ring⟩
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · intro hx
    have h0 : tropDist a x = 0 := by
      have h1 := hx.2 w hw
      rw [hobj, hobj, hw0, mul_zero] at h1
      exact le_antisymm (by nlinarith [tropDist_nonneg a x]) (tropDist_nonneg _ _)
    obtain ⟨c, hc⟩ := tropDist_eq_zero_iff.1 h0
    have hsum := mem_zeroSumHyperplane.1 hx.1
    simp only [hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      at hsum
    have hc' : c = -(∑ j, a j) / Fintype.card ι := by
      field_simp
      linarith
    funext i
    rw [hc i, hc']
    simp only [w]
    ring
  · rintro rfl
    refine ⟨hw, fun y _ => ?_⟩
    rw [hobj, hobj, hw0, mul_zero]
    exact mul_nonneg hm'.le (tropDist_nonneg _ _)

/-! ### Even splitting and the tropical convex hull -/

/-- Every point of the Fermat–Weber set `FW(V)` evenly splits the sites.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Theorem 15 (p. 11). -/
theorem evenlySplits_of_mem_fermatWeberSet {m : ℕ} (v : Fin m → ι → ℝ) {u : ι → ℝ}
    (hu : u ∈ fermatWeberSet v) : EvenlySplits v u := by
  classical
  intro J
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Finset.eq_empty_of_isEmpty J]
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set M : Fin m → ℝ := fun s => ⨆ k, (v s k - u k) with hM
  have hMle (s : Fin m) (k : ι) : v s k - u k ≤ M s :=
    le_ciSup (Finite.bddAbove_range fun k => v s k - u k) k
  have hJn : (#J : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast Finset.card_le_univ J
  -- the direction of the perturbation
  set f : ι → ℝ := fun j => if j ∈ J then n - #J else -(#J : ℝ) with hf
  have hf_le (k : ι) : f k ≤ n - #J := by
    simp only [hf]; split_ifs <;> linarith [(Nat.cast_nonneg (#J) : (0 : ℝ) ≤ #J)]
  have hf_sum : ∑ k, f k = 0 := by
    simp only [hf]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : (univ.filter fun k => k ∈ J) = J := by ext; simp
    have h2 : (univ.filter fun k => k ∉ J) = Jᶜ := by ext; simp
    rw [h1, h2, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ J), ← hn_def]
    ring
  -- a step size small enough for the sites outside `S_J(u)`
  have hev : ∀ᶠ δ in nhds (0 : ℝ), ∀ s, v s ∉ sectorUnion J u →
      ∀ j ∈ J, (v s j - u j) + δ * n ≤ M s := by
    refine Filter.eventually_all.2 fun s => ?_
    by_cases hs : v s ∈ sectorUnion J u
    · exact Filter.Eventually.of_forall fun δ h => absurd hs h
    · refine ((Filter.eventually_all_finset J).2 fun j hj => ?_).mono fun δ h _ => h
      have hlt : v s j - u j < M s := by
        rw [mem_sectorUnion] at hs
        push Not at hs
        obtain ⟨k, hk⟩ := hs j hj
        exact hk.trans_le (hMle s k)
      have hc : Continuous fun δ : ℝ => (v s j - u j) + δ * n := by fun_prop
      have h0 : (v s j - u j) + 0 * n < M s := by simpa using hlt
      have := (hc.tendsto 0).eventually (gt_mem_nhds h0)
      exact this.mono fun δ h => h.le
  obtain ⟨δ, hδ, hδpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hδpos : 0 < δ := hδpos
  -- the perturbed point
  set u' : ι → ℝ := u - δ • f
  have hu' : u' ∈ zeroSumHyperplane ι := by
    rw [mem_zeroSumHyperplane]
    simp only [u', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hf_sum, mul_zero, sub_zero]
    exact hu.1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ, #(univ.filter fun s => v s ∈ sectorUnion J u) = σ := ⟨_, rfl⟩
  have hcard := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (fun s => v s ∈ sectorUnion J u)
  rw [Finset.card_univ, Fintype.card_fin, hσ] at hcard
  have hneg : #(univ.filter fun s => ¬ v s ∈ sectorUnion J u) = m - σ := by omega
  have hle : σ ≤ m := by omega
  have hsite (s : Fin m) : (⨆ k, (v s k - u' k)) ≤
      M s + if v s ∈ sectorUnion J u then δ * (n - #J) else -(δ * #J) := by
    refine ciSup_le fun k => ?_
    have hk : v s k - u' k = (v s k - u k) + δ * f k := by
      simp only [u', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hk]
    split_ifs with hs
    · nlinarith [hMle s k, hf_le k]
    · by_cases hkJ : k ∈ J
      · have h1 := hδ s hs k hkJ
        have h2 : f k = n - #J := by simp [hf, hkJ]
        rw [h2]; linarith
      · have h2 : f k = -(#J : ℝ) := by simp [hf, hkJ]
        rw [h2]; linarith [hMle s k]
  have hsum : ∑ s : Fin m, (if v s ∈ sectorUnion J u then δ * (n - #J) else -(δ * #J)) =
      δ * (n * σ - m * #J) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hσ,
      hneg, Nat.cast_sub hle]
    ring
  have hmin := hu.2 u' hu'
  simp only [fwObjective, tropDist_of_mem hu.1, tropDist_of_mem hu'] at hmin
  have hstep : ∑ s, (n * (⨆ k, (v s k - u' k)) - ∑ i, v s i) ≤
      ∑ s, (n * (M s + if v s ∈ sectorUnion J u then δ * (n - #J) else -(δ * #J)) -
        ∑ i, v s i) := by
    refine Finset.sum_le_sum fun s _ => ?_
    have := mul_le_mul_of_nonneg_left (hsite s) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    linarith
  have hexpand : ∑ s, (n * (M s + if v s ∈ sectorUnion J u then δ * (n - #J) else -(δ * #J)) -
      ∑ i, v s i) = ∑ s, (n * M s - ∑ i, v s i) + n * (δ * (n * σ - m * #J)) := by
    rw [← hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have hpos : 0 < n * δ := mul_pos (by simpa [hn_def] using Fintype.card_pos) hδpos
  have hfinal : (m : ℝ) * #J ≤ n * σ := by
    have : 0 ≤ n * (δ * (n * σ - m * #J)) := by linarith
    nlinarith
  have hcardσ : Nat.card {s : Fin m // v s ∈ sectorUnion J u} = σ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hσ]
  rw [hcardσ]
  rw [hn_def] at hfinal
  exact_mod_cast hfinal

/-- With at least one site, the Fermat–Weber set `FW(V)` lies in the max-tropical convex hull of
the sites. (With no sites and at least one coordinate the hull is empty.)

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Theorem 4 (p. 6). -/
theorem fermatWeberSet_subset_tconvMax {m : ℕ} (hm : 0 < m) (v : Fin m → ι → ℝ) :
    fermatWeberSet v ⊆ tconvMax v := by
  intro u hu
  refine ⟨fun s => -⨆ k, (v s k - u k), fun j => ⟨?_, ?_⟩⟩
  · have h := evenlySplits_of_mem_fermatWeberSet v hu {j}
    have hpos : 0 < Nat.card {s : Fin m // v s ∈ sectorUnion {j} u} := by
      rw [Finset.card_singleton, mul_one] at h
      rcases Nat.eq_zero_or_pos (Nat.card {s : Fin m // v s ∈ sectorUnion {j} u}) with h0 | h0
      · rw [h0, mul_zero] at h; omega
      · exact h0
    obtain ⟨⟨⟨s, j', hj', hmax⟩⟩, -⟩ := Nat.card_pos_iff.1 hpos
    rw [Finset.mem_singleton] at hj'
    subst hj'
    have : Nonempty ι := ⟨j'⟩
    have : (⨆ k, (v s k - u k)) = v s j' - u j' :=
      le_antisymm (ciSup_le hmax) (le_ciSup (Finite.bddAbove_range fun k => v s k - u k) j')
    exact ⟨s, by simp only [this]; ring⟩
  · rintro _ ⟨s, rfl⟩
    have := le_ciSup (Finite.bddAbove_range fun k => v s k - u k) j
    simp only
    linarith

/-- Weak duality between the Fermat–Weber linear program and the transportation problem: for
`y ≥ 0` with row sums `n` (one row per site) and column sums `m` (one column per coordinate) and
every `x` in the hyperplane `H` of coordinate sum zero,
`∑ₛⱼ yₛⱼ vₛⱼ ≤ n ∑ₛ maxⱼ (vₛⱼ - xⱼ)`. The source's transportation problem (5) is
the linear-programming dual of its linear program (4); this inequality is derived here.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), linear programs (4) (p. 6) and (5) (p. 9). -/
theorem sum_mul_le_of_transportPlan {m : ℕ} (v y : Fin m → ι → ℝ) (hy : ∀ s j, 0 ≤ y s j)
    (hrow : ∀ s, ∑ j, y s j = Fintype.card ι) (hcol : ∀ j, ∑ s, y s j = m) {x : ι → ℝ}
    (hx : x ∈ zeroSumHyperplane ι) :
    ∑ s, ∑ j, y s j * v s j ≤ Fintype.card ι * ∑ s, ⨆ j, (v s j - x j) := by
  have key (s : Fin m) : ∑ j, y s j * (v s j - x j) ≤ Fintype.card ι * ⨆ j, (v s j - x j) := by
    rw [← hrow s, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range fun j => v s j - x j) j) (hy s j)
  have hx0 : ∑ s, ∑ j, y s j * x j = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol]
    rw [← Finset.mul_sum, show ∑ j, x j = 0 from hx, mul_zero]
  calc ∑ s, ∑ j, y s j * v s j =
        (∑ s, ∑ j, y s j * (v s j - x j)) + ∑ s, ∑ j, y s j * x j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ (∑ s, Fintype.card ι * (⨆ j, (v s j - x j))) + 0 := by
        rw [hx0]
        exact add_le_add (Finset.sum_le_sum fun s _ => key s) le_rfl
    _ = Fintype.card ι * ∑ s, ⨆ j, (v s j - x j) := by rw [add_zero, Finset.mul_sum]


end MathlibExt.Combinatorics.Optimization.AsymmetricTropicalFermatWeber
