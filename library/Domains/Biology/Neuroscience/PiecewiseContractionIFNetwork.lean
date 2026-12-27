/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Piecewise contraction of a time-discretized integrate-and-fire network

One Boolean firing vector is recorded per unit step. Histories are stored most recent first:
`b :: h` includes the spikes of the step being integrated. Integration time is measured from
that step's left endpoint. A branch is defined on the whole voltage space as an affine map;
it describes the actual flow only on its raster atom. In particular its derivative is not a
derivative of the global flow across a firing threshold.

Sources: B. Cessac and T. Viéville, *On dynamics of integrate-and-fire neural networks with
conductance based synapses* (2008), §§2–3, <https://doi.org/10.3389/neuro.10.002.2008>.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.RasterDynamics

open Set Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

/-- A network of `N` neurons has threshold `θ`, positive leak time `τ`, and conductance `g`
and current `i` depending on the firing history through the current step, neuron, and elapsed
time. On each unit interval `g` is integrable and at least `1/τ`; the weighted input is
integrable. The step length is one and the reset potential is zero.

Sources: Cessac and Viéville (2008), §§2–3, Eqs. (7)–(20), doi:10.3389/neuro.10.002.2008. -/
structure Network (N : ℕ) where
  /-- Firing threshold, inclusive on the spiking side.

Sources: Cessac and Viéville (2008), Eqs. (10)–(11), doi:10.3389/neuro.10.002.2008. -/
  θ : ℝ
  /-- Leak time constant.

Sources: Cessac and Viéville (2008), Eq. (7), doi:10.3389/neuro.10.002.2008. -/
  τ : ℝ
  /-- The leak time constant is strictly positive.

Sources: Cessac and Viéville (2008), Eqs. (7), (23), doi:10.3389/neuro.10.002.2008. -/
  τ_pos : 0 < τ
  /-- Conductance at elapsed time `s`, given the full raster prefix of the step.

Sources: Cessac and Viéville (2008), Eqs. (12)–(15), doi:10.3389/neuro.10.002.2008. -/
  g : List (Fin N → Bool) → Fin N → ℝ → ℝ
  /-- Current at elapsed time `s`, given the same raster prefix.

Sources: Cessac and Viéville (2008), Eqs. (13), (16), doi:10.3389/neuro.10.002.2008. -/
  i : List (Fin N → Bool) → Fin N → ℝ → ℝ
  /-- Conductance can be integrated on each unit step.

Sources: Cessac and Viéville (2008), Eq. (15), doi:10.3389/neuro.10.002.2008. -/
  integrable_g : ∀ h k, IntervalIntegrable (g h k) volume 0 1
  /-- The leak gives a lower bound on the full conductance during each step.

Sources: Cessac and Viéville (2008), Eq. (7), doi:10.3389/neuro.10.002.2008. -/
  leak_le : ∀ h k s, s ∈ Icc (0 : ℝ) 1 → τ⁻¹ ≤ g h k s
  /-- The current weighted by the remaining step's attenuation is integrable.

Sources: Cessac and Viéville (2008), Eqs. (16)–(17), doi:10.3389/neuro.10.002.2008. -/
  integrable_input : ∀ h k, IntervalIntegrable
    (fun s => i h k s * Real.exp (-(∫ u in s..1, g h k u))) volume 0 1

variable {N : ℕ} (D : Network N)

/-- For a history `h` and neuron `k`, the one-step attenuation is `exp(-∫₀¹ g(h,k,s) ds)`.

Sources: Cessac and Viéville (2008), Eq. (15), doi:10.3389/neuro.10.002.2008. -/
def Network.gamma (h : List (Fin N → Bool)) (k : Fin N) : ℝ :=
  Real.exp (-(∫ s in (0 : ℝ)..1, D.g h k s))

/-- The integrated input for history `h` and neuron `k` is the step integral of the current
weighted by `exp(-∫ₛ¹ g(h,k,u) du)`, also on a step on which `k` fires.

Sources: Cessac and Viéville (2008), Eqs. (16)–(19), doi:10.3389/neuro.10.002.2008. -/
def Network.input (h : List (Fin N → Bool)) (k : Fin N) : ℝ :=
  ∫ s in (0 : ℝ)..1, D.i h k s * Real.exp (-(∫ u in s..1, D.g h k u))

/-- With integrable conductance bounded below by `1/τ` on the unit interval and `τ > 0`,
every one-step attenuation lies in `(0, exp(-1/τ)]`, and that upper bound is less than one.

Sources: Cessac and Viéville (2008), Eqs. (7), (15), (18), (23), doi:10.3389/neuro.10.002.2008. -/
theorem Network.gamma_bounds (h : List (Fin N → Bool)) (k : Fin N) :
    0 < D.gamma h k ∧ D.gamma h k ≤ Real.exp (-D.τ⁻¹) ∧ Real.exp (-D.τ⁻¹) < 1 := by
  have hi := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
    (intervalIntegrable_const (c := D.τ⁻¹)) (D.integrable_g h k) (D.leak_le h k)
  refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr (neg_le_neg ?_), Real.exp_lt_one_iff.mpr ?_⟩
  · simpa using hi
  · exact neg_lt_zero.mpr (inv_pos.mpr D.τ_pos)

/-- The firing pattern at voltage `x` has bit `true` precisely when `θ ≤ xₖ`, including equality.

Sources: Cessac and Viéville (2008), Eqs. (9)–(11), doi:10.3389/neuro.10.002.2008. -/
def firing (θ : ℝ) (x : Fin N → ℝ) (k : Fin N) : Bool := decide (θ ≤ x k)

/-- On a step with current firing pattern `b` and preceding history `h`, the multiplier is
zero when neuron `k` fires and `γ(b :: h,k)` otherwise.

Sources: Cessac and Viéville (2008), Eq. (20), doi:10.3389/neuro.10.002.2008. -/
def Network.factor (h : List (Fin N → Bool)) (b : Fin N → Bool) (k : Fin N) : ℝ :=
  if b k then 0 else D.gamma (b :: h) k

/-- For preceding history `h`, current firing pattern `b`, and voltage `x`, the next voltage
is `factor(h,b,k) xₖ + J(b :: h,k)`: a firing neuron receives just the integrated current.

Sources: Cessac and Viéville (2008), Eqs. (19)–(20), doi:10.3389/neuro.10.002.2008. -/
def Network.step (h : List (Fin N → Bool)) (b : Fin N → Bool) (x : Fin N → ℝ) (k : Fin N) : ℝ :=
  D.factor h b k * x k + D.input (b :: h) k

/-- The fixed-raster branch starts at the identity and applies the affine voltage update once
for each prescribed pattern, in chronological order (the most recent bit vector is the head).

Sources: Cessac and Viéville (2008), Eqs. (25)–(26), doi:10.3389/neuro.10.002.2008. -/
def Network.branch (D : Network N) : List (Fin N → Bool) → (Fin N → ℝ) → Fin N → ℝ
  | [], x => x
  | b :: h, x => D.step h b (D.branch h x)

/-- Starting at `x` with no past spikes, record the inclusive-threshold pattern at each step,
then update with that actual pattern. The pair after `n` steps is the realized raster (most
recent first) and the voltage at time `n`.

Sources: Cessac and Viéville (2008), Eqs. (10), (20), (27), doi:10.3389/neuro.10.002.2008. -/
def Network.run (D : Network N) (x : Fin N → ℝ) : ℕ → List (Fin N → Bool) × (Fin N → ℝ)
  | 0 => ([], x)
  | n + 1 =>
    let r := D.run x n
    let b := firing D.θ r.2
    (b :: r.1, D.step r.1 b r.2)

/-- The voltage reached in `n` steps from any initial state equals its branch evaluated at
that state for the raster actually generated during those `n` steps.

Sources: Cessac and Viéville (2008), Eqs. (26)–(27), doi:10.3389/neuro.10.002.2008. -/
theorem Network.run_eq_branch (x : Fin N → ℝ) (n : ℕ) :
    (D.run x n).2 = D.branch (D.run x n).1 x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (D.step _ _) ih

/-- The empty raster atom is the voltage box `[lo,hi]ᴺ`. Appending a firing pattern restricts
the old atom to points whose branch voltage realizes exactly that pattern at the threshold.

Sources: Cessac and Viéville (2008), Eqs. (9), (28), doi:10.3389/neuro.10.002.2008. -/
def Network.atom (D : Network N) (lo hi : ℝ) : List (Fin N → Bool) → Set (Fin N → ℝ)
  | [] => Icc (fun _ => lo) (fun _ => hi)
  | b :: h => D.atom lo hi h ∩ {x | firing D.θ (D.branch h x) = b}

/-- A voltage belongs to the atom of `h` exactly if it starts in `[lo,hi]ᴺ` and generates
`h` during its first `length h` unit steps. Thus atoms of the same length partition the box.

Sources: Cessac and Viéville (2008), Eqs. (26)–(28), doi:10.3389/neuro.10.002.2008. -/
theorem Network.mem_atom_iff (lo hi : ℝ) (h : List (Fin N → Bool)) (x : Fin N → ℝ) :
    x ∈ D.atom lo hi h ↔ x ∈ Icc (fun _ => lo) (fun _ => hi) ∧ (D.run x h.length).1 = h := by
  induction h with
  | nil => simp [Network.atom, Network.run]
  | cons b h ih =>
    change (x ∈ D.atom lo hi h ∧ firing D.θ (D.branch h x) = b) ↔ _
    rw [ih]
    simp only [List.length_cons, Network.run, List.cons.injEq]
    constructor
    · rintro ⟨⟨hx, hh⟩, hb⟩
      exact ⟨hx, (by rw [D.run_eq_branch, hh]; exact hb), hh⟩
    · rintro ⟨hx, hb, hh⟩
      rw [D.run_eq_branch, hh] at hb
      exact ⟨⟨hx, hh⟩, hb⟩

/-- For each initial state in `[lo,hi]ᴺ` and each `n`, exactly one length-`n` firing history
has an atom containing that state. Threshold equality is assigned to the firing side.

Sources: Cessac and Viéville (2008), Eqs. (9), (27)–(28), doi:10.3389/neuro.10.002.2008. -/
theorem Network.existsUnique_atom (lo hi : ℝ) (n : ℕ) (x : Fin N → ℝ)
    (hx : x ∈ Icc (fun _ => lo) (fun _ => hi)) :
    ∃! h : List (Fin N → Bool), h.length = n ∧ x ∈ D.atom lo hi h := by
  have hn (t : ℕ) : (D.run x t).1.length = t := by
    induction t with
    | zero => rfl
    | succ t ih => exact congrArg Nat.succ ih
  refine ⟨(D.run x n).1, ⟨hn n, (D.mem_atom_iff _ _ _ _).2 ⟨hx, by rw [hn]⟩⟩, ?_⟩
  rintro h ⟨ht, hm⟩
  simpa only [ht] using ((D.mem_atom_iff _ _ _ _).mp hm).2.symm

/-- Suppose the threshold-selected step keeps a voltage in `[lo,hi]ᴺ` whenever its pair of
past history and present voltage is reached from that box and the present voltage is in the
box. Then the box is compact and every finite-time flow preserves it. No condition is imposed
on a voltage paired with a history it cannot have at that time.

Sources: Cessac and Viéville (2008), §2 (phase space) and Eqs. (26)–(27),
doi:10.3389/neuro.10.002.2008; the reachable-step criterion is derived here. -/
theorem Network.compact_invariant_box_of_reachable_steps (lo hi : ℝ)
    (hstep : ∀ h v, (∃ x ∈ Icc (fun _ => lo) (fun _ => hi), ∃ n, D.run x n = (h, v)) →
      v ∈ Icc (fun _ => lo) (fun _ => hi) →
      D.step h (firing D.θ v) v ∈ Icc (fun _ => lo) (fun _ => hi)) :
    IsCompact (Icc (fun _ : Fin N => lo) (fun _ => hi)) ∧
      ∀ n, MapsTo (fun x => (D.run x n).2) (Icc (fun _ => lo) (fun _ => hi))
        (Icc (fun _ => lo) (fun _ => hi)) := by
  refine ⟨isCompact_Icc, fun n x hx => ?_⟩
  induction n with
  | zero => exact hx
  | succ n ih => exact hstep _ _ ⟨x, hx, n, rfl⟩ ih

/-- If each threshold-selected step preserves the voltage box for every past history, then
the box is compact and every finite-time flow takes the box into itself.

Sources: Cessac and Viéville (2008), §2 (phase space) and Eq. (27),
doi:10.3389/neuro.10.002.2008. -/
theorem Network.compact_invariant_box (lo hi : ℝ)
    (hstep : ∀ h, MapsTo (fun x => D.step h (firing D.θ x) x)
      (Icc (fun _ => lo) (fun _ => hi)) (Icc (fun _ => lo) (fun _ => hi))) :
    IsCompact (Icc (fun _ : Fin N => lo) (fun _ => hi)) ∧
      ∀ n, MapsTo (fun x => (D.run x n).2) (Icc (fun _ => lo) (fun _ => hi))
        (Icc (fun _ => lo) (fun _ => hi)) :=
  D.compact_invariant_box_of_reachable_steps lo hi fun h _ _ hv => hstep h hv

/-- The branch multiplier in direction `k` is the product of the successive one-step factors,
starting with one for the empty prefix. Any spike of `k` contributes a zero factor.

Sources: Cessac and Viéville (2008), Eq. (25), Proposition 1, doi:10.3389/neuro.10.002.2008. -/
def Network.gain (D : Network N) : List (Fin N → Bool) → Fin N → ℝ
  | [], _ => 1
  | b :: h, k => D.factor h b k * D.gain h k

/-- For any prescribed firing history and initial voltage, each component of the branch is
affine in its own initial voltage, with slope `gain(h,k)` and intercept the branch at zero.

Sources: Cessac and Viéville (2008), Eq. (25), Proposition 1, doi:10.3389/neuro.10.002.2008. -/
theorem Network.branch_affine (h : List (Fin N → Bool)) (x : Fin N → ℝ) (k : Fin N) :
    D.branch h x k = D.gain h k * x k + D.branch h 0 k := by
  induction h with
  | nil => simp [Network.branch, Network.gain]
  | cons b h ih =>
    simp only [Network.branch, Network.step, Network.gain]
    rw [ih]
    ring

/-- The raster prefix of length `n` records `ω(0), …, ω(n-1)` in reverse chronological order.

Sources: Cessac and Viéville (2008), §2 (raster plot), doi:10.3389/neuro.10.002.2008. -/
def rasterPrefix (ω : ℕ → Fin N → Bool) : ℕ → List (Fin N → Bool)
  | 0 => []
  | n + 1 => ω n :: rasterPrefix ω n

/-- For any raster `ω`, the eigenvalue of its `n`-step diagonal branch in direction `k` is
the product over `s < n` of the leak attenuation on the prefix through `s`, or zero if `k`
fires at any of these times. The empty product is one.

Sources: Cessac and Viéville (2008), Proposition 1, doi:10.3389/neuro.10.002.2008. -/
theorem Network.gain_eq_prod (ω : ℕ → Fin N → Bool) (n : ℕ) (k : Fin N) :
    D.gain (rasterPrefix ω n) k = ∏ s ∈ Finset.range n, D.factor (rasterPrefix ω s) (ω s) k := by
  induction n with
  | zero => simp [rasterPrefix, Network.gain]
  | succ n ih => simp [rasterPrefix, Network.gain, Finset.prod_range_succ, ih, mul_comm]

/-- For any raster `ω`, the intercept in coordinate `k` after `n` steps sums each earlier
integrated input multiplied by the factors of all strictly later steps before `n`.

Sources: Cessac and Viéville (2008), Eq. (25), doi:10.3389/neuro.10.002.2008. -/
theorem Network.branch_zero_eq_sum (ω : ℕ → Fin N → Bool) (n : ℕ) (k : Fin N) :
    D.branch (rasterPrefix ω n) 0 k = ∑ m ∈ Finset.range n, D.input (rasterPrefix ω (m + 1)) k *
      ∏ s ∈ Finset.Ico (m + 1) n, D.factor (rasterPrefix ω s) (ω s) k := by
  induction n with
  | zero => simp [rasterPrefix, Network.branch]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
    change D.factor (rasterPrefix ω n) (ω n) k * D.branch (rasterPrefix ω n) 0 k + _ = _
    rw [ih, Finset.mul_sum]
    apply congrArg (· + D.input (rasterPrefix ω (n + 1)) k)
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.prod_Ico_succ_top (Finset.mem_range.mp hm)]
    ring

/-- The Jacobian of a fixed branch acts by multiplying each coordinate by its accumulated
factor. This is the diagonal linear map on the entire ambient voltage space.

Sources: Cessac and Viéville (2008), Proposition 1, doi:10.3389/neuro.10.002.2008. -/
def Network.jacobian (h : List (Fin N → Bool)) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun k => D.gain h k • ContinuousLinearMap.proj (R := ℝ) k

/-- At every point the affine extension of a fixed-raster branch has the diagonal Fréchet
derivative with entries `gain(h,k)`. This does not assert global differentiability at a spike.

Sources: Cessac and Viéville (2008), Proposition 1, doi:10.3389/neuro.10.002.2008. -/
theorem Network.hasFDerivAt_branch (h : List (Fin N → Bool)) (x : Fin N → ℝ) :
    HasFDerivAt (D.branch h) (D.jacobian h) x := by
  have he : D.branch h = fun y => D.jacobian h y + D.branch h 0 := by
    funext y k
    exact D.branch_affine h y k
  rw [he]
  exact (D.jacobian h).hasFDerivAt.add_const _

/-- For any firing history, each coordinate unit vector is an eigenvector of the branch
Jacobian with eigenvalue the product of that coordinate's masked attenuations.

Sources: Cessac and Viéville (2008), Proposition 1, doi:10.3389/neuro.10.002.2008. -/
theorem Network.hasEigenvector_jacobian (h : List (Fin N → Bool)) (k : Fin N) :
    Module.End.HasEigenvector (D.jacobian h).toLinearMap (D.gain h k) (Pi.single k 1) := by
  constructor
  · apply Module.End.mem_eigenspace_iff.mpr
    ext j
    let e : Fin N → ℝ := Pi.single k 1
    change D.gain h j * e j = D.gain h k * e j
    by_cases hj : j = k
    · rw [hj]
    · simp [e, Pi.single_eq_of_ne hj]
  · intro hz
    have he := congrFun hz k
    simp at he

private theorem factor_bounds (h : List (Fin N → Bool)) (b : Fin N → Bool) (k : Fin N) :
    0 ≤ D.factor h b k ∧ D.factor h b k ≤ Real.exp (-D.τ⁻¹) := by
  unfold Network.factor
  split
  · exact ⟨le_rfl, (Real.exp_pos _).le⟩
  · exact ⟨(D.gamma_bounds _ _).1.le, (D.gamma_bounds _ _).2.1⟩

private theorem gain_bounds (h : List (Fin N → Bool)) (k : Fin N) :
    0 ≤ D.gain h k ∧ D.gain h k ≤ Real.exp (-D.τ⁻¹) ^ h.length := by
  induction h with
  | nil => simp [Network.gain]
  | cons b h ih =>
    rw [Network.gain, List.length_cons, pow_succ']
    exact ⟨mul_nonneg (factor_bounds D h b k).1 ih.1,
      mul_le_mul (factor_bounds D h b k).2 ih.2 ih.1 (Real.exp_pos _).le⟩

/-- On a nonempty prefix `h`, every diagonal multiplier is between zero and `K^(length h)`,
and this bound is strictly less than one, with `K = exp(-1/τ)` and positive leak time `τ`.

Sources: Cessac and Viéville (2008), Eqs. (18), (23), Proposition 1,
doi:10.3389/neuro.10.002.2008. -/
theorem Network.gain_lt_one (h : List (Fin N → Bool)) (hh : h ≠ []) (k : Fin N) :
    0 ≤ D.gain h k ∧ D.gain h k ≤ Real.exp (-D.τ⁻¹) ^ h.length ∧
      Real.exp (-D.τ⁻¹) ^ h.length < 1 := by
  exact ⟨(gain_bounds D h k).1, (gain_bounds D h k).2,
    pow_lt_one₀ (Real.exp_pos _).le (D.gamma_bounds h k).2.2 (by simpa using hh)⟩

/-- On the atom of any prefix `h` of length `n`, the actual time-`n` voltage map is Lipschitz
in the sup metric with constant `exp(-1/τ)^n`. The bound is uniform over the prefix, not
across different atoms; the empty prefix gives the identity bound.

Sources: Cessac and Viéville (2008), Proposition 1 and Corollary 2,
doi:10.3389/neuro.10.002.2008. -/
theorem Network.dist_run_le_on_atom (lo hi : ℝ) (h : List (Fin N → Bool))
    {x y : Fin N → ℝ} (hx : x ∈ D.atom lo hi h) (hy : y ∈ D.atom lo hi h) :
    dist (D.run x h.length).2 (D.run y h.length).2 ≤ Real.exp (-D.τ⁻¹) ^ h.length * dist x y := by
  rw [D.run_eq_branch x, D.run_eq_branch y, ((D.mem_atom_iff _ _ _ _).mp hx).2,
    ((D.mem_atom_iff _ _ _ _).mp hy).2]
  apply (dist_pi_le_iff (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) dist_nonneg)).2
  intro k
  rw [Real.dist_eq, D.branch_affine h x k, D.branch_affine h y k,
    add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (gain_bounds D h k).1]
  exact mul_le_mul (gain_bounds D h k).2 (dist_le_pi_dist x y k) (abs_nonneg _) (by positivity)

private theorem firing_fiber_convex (θ : ℝ) (b : Fin N → Bool) :
    Convex ℝ {x : Fin N → ℝ | firing θ x = b} := by
  intro x hx y hy a c ha hc hac
  funext k
  have hxk := congrFun hx k
  have hyk := congrFun hy k
  cases hb : b k with
  | false =>
    have hx' : x k < θ := by simpa [firing, hb] using hxk
    have hy' : y k < θ := by simpa [firing, hb] using hyk
    have hz := convex_Iio (𝕜 := ℝ) θ hx' hy' ha hc hac
    simpa [firing, hb] using hz
  | true =>
    have hx' : θ ≤ x k := by simpa [firing, hb] using hxk
    have hy' : θ ≤ y k := by simpa [firing, hb] using hyk
    have hz := convex_Ici (𝕜 := ℝ) θ hx' hy' ha hc hac
    simpa [firing, hb] using hz

/-- Every finite raster atom in `[lo,hi]ᴺ`, including unrealizable (empty) ones, is convex:
it is obtained by intersecting the box with affine preimages of threshold half-spaces.

Sources: Cessac and Viéville (2008), Eq. (28), Corollary 1, doi:10.3389/neuro.10.002.2008. -/
theorem Network.convex_atom (lo hi : ℝ) (h : List (Fin N → Bool)) : Convex ℝ (D.atom lo hi h) := by
  induction h with
  | nil => exact convex_Icc _ _
  | cons b h ih =>
    rw [Network.atom]
    apply ih.inter
    intro x hx y hy a c ha hc hac
    have hm : D.branch h (a • x + c • y) = a • D.branch h x + c • D.branch h y := by
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [D.branch_affine h (_ + _) k, D.branch_affine h x k, D.branch_affine h y k]
      change _ * (a * x k + c * y k) + _ = _
      linear_combination -(D.branch h 0 k) * hac
    change firing _ (D.branch h _) = b
    rw [hm]
    exact firing_fiber_convex D.θ b hx hy ha hc hac

/-- At most `2^(N*n)` length-`n` Boolean raster prefixes have a nonempty atom in `[lo,hi]ᴺ`;
`w` here indexes steps chronologically, hence the reversal for the stored history.

Sources: Cessac and Viéville (2008), §3 (piecewise affine map), doi:10.3389/neuro.10.002.2008. -/
theorem Network.branch_count_le (lo hi : ℝ) (n : ℕ) :
    {w : Fin n → Fin N → Bool | (D.atom lo hi (List.ofFn w).reverse).Nonempty}.ncard ≤
      2 ^ (N * n) := by
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, pow_mul] using
    (Set.ncard_le_card {w : Fin n → Fin N → Bool | (D.atom lo hi (List.ofFn w).reverse).Nonempty})

private theorem gain_zero (h : List (Fin N → Bool)) (k : Fin N)
    (hf : ∃ b ∈ h, b k = true) : D.gain h k = 0 := by
  induction h with
  | nil => simp at hf
  | cons b h ih =>
    rw [Network.gain]
    obtain ⟨u, hu, hu'⟩ := hf
    rcases List.mem_cons.mp hu with rfl | hu
    · simp [Network.factor, hu']
    · rw [ih ⟨u, hu, hu'⟩, mul_zero]

/-- If `h` is realized in the box and every neuron fires in `h` at least once (not necessarily
simultaneously), the actual flow maps that whole atom to the singleton `branch h 0`.

Sources: Cessac and Viéville (2008), Proposition 2(1), doi:10.3389/neuro.10.002.2008. -/
theorem Network.image_atom_of_all_fire (lo hi : ℝ) (h : List (Fin N → Bool))
    (hne : (D.atom lo hi h).Nonempty) (hf : ∀ k, ∃ b ∈ h, b k = true) :
    (fun x => (D.run x h.length).2) '' D.atom lo hi h = {D.branch h 0} := by
  have he (x) (hx : x ∈ D.atom lo hi h) : (D.run x h.length).2 = D.branch h 0 := by
    rw [D.run_eq_branch, ((D.mem_atom_iff _ _ _ _).mp hx).2]
    funext k
    rw [D.branch_affine h x k, gain_zero D h k (hf k), zero_mul, zero_add]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact he x hx
  · rintro rfl
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, he x hx⟩

/-- The finite-time mean attenuation log of neuron `k` is the arithmetic mean of `log γ` over
steps `0,…,t` along the indicated raster, each coefficient using only its own prefix.

Sources: Cessac and Viéville (2008), Proposition 2(2), doi:10.3389/neuro.10.002.2008. -/
def Network.meanLog (ω : ℕ → Fin N → Bool) (k : Fin N) (t : ℕ) : ℝ :=
  (∑ s ∈ Finset.range (t + 1), Real.log (D.gamma (rasterPrefix ω (s + 1)) k)) / (t + 1 : ℝ)

/-- If `k` never fires along `ω`, its finite-time normalized log Jacobian multiplier is exactly
the mean of the one-step log attenuations. Silence includes step zero: a spike then makes the
first factor zero and hence every subsequent product from the initial state zero.

Sources: Cessac and Viéville (2008), Eq. (25) and Proposition 2(2), doi:10.3389/neuro.10.002.2008.
The zero-inclusive finite-time identity is derived here from the product. -/
theorem Network.log_gain_of_silent (ω : ℕ → Fin N → Bool) (k : Fin N)
    (hs : ∀ s, ω s k = false) (t : ℕ) :
    Real.log (D.gain (rasterPrefix ω (t + 1)) k) / (t + 1 : ℝ) = D.meanLog ω k t := by
  simp only [Network.gain_eq_prod, Network.factor, hs, Bool.false_eq_true, ite_false]
  rw [Real.log_prod fun s _ => (D.gamma_bounds _ k).1.ne']
  rfl

/-- If a neuron is silent from step zero and `λ` is any accumulation value of its normalized
log Jacobian multipliers, then `liminf meanLog ≤ λ ≤ limsup meanLog ≤ log K = -1/τ < 0`.
A spike at step zero would erase that neuron's initial voltage in every nonempty prefix of its
raster. Extended reals allow divergence to negative infinity; no ordinary limit is assumed.
In particular the bound holds for the directional Lyapunov exponent when it exists.

Sources: Cessac and Viéville (2008), Eqs. (15), (23), Proposition 2(2),
doi:10.3389/neuro.10.002.2008; the extended-real accumulation-value formulation is derived here. -/
theorem Network.silent_exponent_bounds (ω : ℕ → Fin N → Bool) (k : Fin N)
    (hs : ∀ s, ω s k = false) {l : EReal}
    (hl : MapClusterPt l atTop (fun t : ℕ =>
      ((Real.log (D.gain (rasterPrefix ω (t + 1)) k) / (t + 1 : ℝ) : ℝ) : EReal))) :
    liminf (fun t => (D.meanLog ω k t : EReal)) atTop ≤ l ∧
      l ≤ limsup (fun t => (D.meanLog ω k t : EReal)) atTop ∧
      limsup (fun t => (D.meanLog ω k t : EReal)) atTop ≤ (Real.log (Real.exp (-D.τ⁻¹)) : EReal) ∧
      Real.log (Real.exp (-D.τ⁻¹)) = -D.τ⁻¹ ∧ -D.τ⁻¹ < 0 := by
  simp only [D.log_gain_of_silent ω k hs] at hl
  refine ⟨hl.liminf_le, hl.le_limsup, limsup_le_of_le ?_ (Eventually.of_forall fun t => ?_),
    Real.log_exp _, neg_lt_zero.mpr (inv_pos.mpr D.τ_pos)⟩
  · isBoundedDefault
  · apply EReal.coe_le_coe
    apply (div_le_iff₀ (by positivity : 0 < (t + 1 : ℝ))).2
    have hsum := Finset.sum_le_sum (s := Finset.range (t + 1)) fun s _ =>
      Real.log_le_log (D.gamma_bounds (rasterPrefix ω (s + 1)) k).1 (D.gamma_bounds _ _).2.1
    simpa [mul_comm] using hsum

end

end Domains.Biology.Neuroscience.RasterDynamics
