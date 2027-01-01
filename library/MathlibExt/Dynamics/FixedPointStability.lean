/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Stability of a fixed point of a map

For a map `f : X → X` of a pseudometric space and a set `S` of admissible initial states (the
state space of a model, such as a nonnegative orthant), this file fixes the discrete-time
stability notions of a point `x` relative to `S`:

* `IsLyapunovStableOn f S x`: for every `ε > 0` there is `δ > 0` such that every `y ∈ S` with
  `dist y x < δ` has `dist (f^[n] y) x < ε` for all `n`. The point is *unstable* when this fails.
* `IsLocallyAttractingOn f S x`: there is `δ > 0` such that `f^[n] y → x` for every `y ∈ S` with
  `dist y x < δ`.
* `IsLocallyAsymptoticallyStableOn f S x`: both.

For a fixed point `x` of a continuous map of a metric space and `S` the whole space, these are
the notions stable, attracting and asymptotically stable (stable and attracting) of Teschl's
§10.2. Here `X` is any pseudometric space, `f` any map and `x` any point, and only initial
states in `S` count; the orbits themselves may leave `S`.

For differentiable real maps, `IsAttractingPeriodicPt f p` uses the derivative test at the
fixed point `p` of the first return map, rather than convergence of the full sequence of iterates.

## Main results

* `IsLyapunovStableOn.mono`, `IsLocallyAttractingOn.mono`, `IsLocallyAsymptoticallyStableOn.mono`:
  each notion passes to a smaller set of initial states.
* `IsLyapunovStableOn.isFixedPt`: in a metric space, a Lyapunov stable point that lies in `S` is a
  fixed point.
* `not_isLyapunovStableOn_of_escape`: orbits starting in `S` arbitrarily close to `x` that leave
  a fixed ball around `x` make `x` unstable.
* `isLocallyAsymptoticallyStableOn_of_dist_le_mul`: a map that sends `S` into itself and moves
  every point of `S` near `x` closer to `x` by a factor `k < 1` makes `x` locally asymptotically
  stable relative to `S`.
* `isLocallyAsymptoticallyStableOn_of_hasDerivAt`: a fixed point `c` of a real function `g` with
  `|g'(c)| < 1` is locally asymptotically stable relative to every set that `g` maps into itself.
* Maps of `[0, 1]`, with local attraction relative to `[0, 1]`:
  `isLocallyAttractingOn_one_and_not_zero_of_lt` (if `g` is continuous on `[0, 1]`, maps `(0, 1)`
  into itself, fixes `1` and raises every point of `(0, 1)`, then `1` is locally attracting and
  `0` is not), `isLocallyAttractingOn_reflect_iff` (for every `g`, the reflection
  `φ ↦ 1 - g (1 - φ)` preserves local attraction) and
  `exists_isFixedPt_of_isLocallyAttractingOn_iff` (if `g` is continuous on `[0, 1]`, maps `(0, 1)`
  into itself and fixes `0` and `1`, and these are both locally attracting or both not, then `g`
  has a fixed point in `(0, 1)`).

Related notions: equilibria of differential equations in
`MathlibExt.Analysis.ODE.LocalExponentialStability` and `MathlibExt.Dynamics.EquilibriumStability`,
solutions of delay difference equations, with a whole initial history, in
`MathlibExt.Dynamics.DelayedDifferenceEquation`, and the rate of convergence of the iteration of a
twice continuously differentiable real function at a fixed point with `|g'| < 1` in
`MathlibExt.Analysis.Numerical.LocalFixedPointIteration.local_fixedPoint_iteration`.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, American Mathematical
  Society, read in the author's preliminary version (preface dated April 2012), numbering as
  there: §6.5, p. 198 ("unstable"), and §10.2, pp. 282–284, with Theorem 10.1.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace MathlibExt.Dynamics.FixedPointStability

variable {X : Type*}

section PseudoMetric

variable [PseudoMetricSpace X]

/-- **Lyapunov stability of a point of a map, relative to a set.** For every `ε > 0` there is
`δ > 0` such that every `y ∈ S` with `dist y x < δ` satisfies `dist (f^[n] y) x < ε` for every
`n : ℕ`. A point is *unstable* (relative to `S`) when this fails.

Teschl's version: a fixed point `p` of a continuous map `f` of a metric space `M` is stable when
every neighborhood `U` of `p` contains a neighborhood `V` of `p` with `f^m(V) ⊆ U` for every `m`,
and unstable otherwise; for such `p` and `S = M` this is the condition here.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, American Mathematical
Society, read in the author's preliminary version (preface dated April 2012), numbering as there:
§10.2, p. 284, and, for "unstable", §6.5, p. 198, whose definitions §10.2 adopts. -/
def IsLyapunovStableOn (f : X → X) (S : Set X) (x : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y ∈ S, dist y x < δ → ∀ n : ℕ, dist (f^[n] y) x < ε

/-- **Local attraction to a point of a map, relative to a set.** There is `δ > 0` such that the
orbit `f^[n] y` tends to `x` as `n → ∞` for every `y ∈ S` with `dist y x < δ`.

Teschl's version: a fixed point `p` of a continuous map `f` of a metric space `M` is attracting
when some open neighborhood of `p` lies in its stable set `{y | f^n(y) → p}`; for such `p` and
`S = M` this is the condition here.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, American Mathematical
Society, read in the author's preliminary version (preface dated April 2012), numbering as there:
§10.2, p. 283. -/
def IsLocallyAttractingOn (f : X → X) (S : Set X) (x : X) : Prop :=
  ∃ δ > 0, ∀ y ∈ S, dist y x < δ → Tendsto (fun n : ℕ => f^[n] y) atTop (𝓝 x)

/-- **Local asymptotic stability of a point of a map, relative to a set.** The point `x` is
Lyapunov stable and locally attracting for `f`, both relative to `S`.

Teschl's version: a fixed point of a continuous map of a metric space is asymptotically stable
when it is stable and attracting; for `S` the whole space this is the condition here.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, American Mathematical
Society, read in the author's preliminary version (preface dated April 2012), numbering as there:
§10.2, p. 284. -/
def IsLocallyAsymptoticallyStableOn (f : X → X) (S : Set X) (x : X) : Prop :=
  IsLyapunovStableOn f S x ∧ IsLocallyAttractingOn f S x

/-- **Asymptotic stability implies Lyapunov stability.** A point that is locally asymptotically
stable for `f` relative to `S` is Lyapunov stable for `f` relative to `S`.

Source: derived here, immediate from the definition. -/
theorem IsLocallyAsymptoticallyStableOn.isLyapunovStableOn {f : X → X} {S : Set X} {x : X}
    (h : IsLocallyAsymptoticallyStableOn f S x) : IsLyapunovStableOn f S x :=
  h.1

/-- **Lyapunov stability for fewer initial states.** If `x` is Lyapunov stable for `f` relative to
`S` and `T ⊆ S`, then `x` is Lyapunov stable for `f` relative to `T`.

Source: derived here, immediate from the definition. -/
theorem IsLyapunovStableOn.mono {f : X → X} {S T : Set X} {x : X} (h : IsLyapunovStableOn f S x)
    (hT : T ⊆ S) : IsLyapunovStableOn f T x := fun ε hε => by
  obtain ⟨δ, hδ, hstab⟩ := h ε hε
  exact ⟨δ, hδ, fun y hy => hstab y (hT hy)⟩

/-- **Local attraction for fewer initial states.** If `x` is locally attracting for `f` relative
to `S` and `T ⊆ S`, then `x` is locally attracting for `f` relative to `T`.

Source: derived here, immediate from the definition. -/
theorem IsLocallyAttractingOn.mono {f : X → X} {S T : Set X} {x : X}
    (h : IsLocallyAttractingOn f S x) (hT : T ⊆ S) : IsLocallyAttractingOn f T x := by
  obtain ⟨δ, hδ, hattr⟩ := h
  exact ⟨δ, hδ, fun y hy => hattr y (hT hy)⟩

/-- **Local asymptotic stability for fewer initial states.** If `x` is locally asymptotically
stable for `f` relative to `S` and `T ⊆ S`, then `x` is locally asymptotically stable for `f`
relative to `T`.

Source: derived here, immediate from the definition. -/
theorem IsLocallyAsymptoticallyStableOn.mono {f : X → X} {S T : Set X} {x : X}
    (h : IsLocallyAsymptoticallyStableOn f S x) (hT : T ⊆ S) :
    IsLocallyAsymptoticallyStableOn f T x :=
  ⟨h.1.mono hT, h.2.mono hT⟩

/-- **Escaping orbits make a point unstable.** Let `ε > 0`. If for every `δ > 0` some `y ∈ S`
with `dist y x < δ` has an iterate `f^[n] y` with `ε ≤ dist (f^[n] y) x`, then `x` is not
Lyapunov stable for `f` relative to `S`.

Source: derived here, by negating `IsLyapunovStableOn`. -/
theorem not_isLyapunovStableOn_of_escape {f : X → X} {S : Set X} {x : X} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ δ > 0, ∃ y ∈ S, dist y x < δ ∧ ∃ n : ℕ, ε ≤ dist (f^[n] y) x) :
    ¬ IsLyapunovStableOn f S x := by
  intro hs
  obtain ⟨δ, hδ, hstab⟩ := hs ε hε
  obtain ⟨y, hyS, hy, n, hn⟩ := h δ hδ
  exact absurd (hstab y hyS hy n) (not_lt.2 hn)

private theorem iterate_contraction {f : X → X} {S : Set X} {x : X} {k η : ℝ} (hk0 : 0 ≤ k)
    (hk : k < 1) (hS : MapsTo f S S) (h : ∀ y ∈ S, dist y x < η → dist (f y) x ≤ k * dist y x)
    {y : X} (hyS : y ∈ S) (hy : dist y x < η) :
    ∀ n : ℕ, f^[n] y ∈ S ∧ dist (f^[n] y) x ≤ k ^ n * dist y x := by
  intro n
  induction n with
  | zero => simp [hyS]
  | succ n ih =>
    obtain ⟨hnS, hnd⟩ := ih
    have hpow : k ^ n ≤ 1 := pow_le_one₀ hk0 hk.le
    have hlt : dist (f^[n] y) x < η :=
      lt_of_le_of_lt (hnd.trans (mul_le_of_le_one_left dist_nonneg hpow)) hy
    rw [iterate_succ_apply']
    refine ⟨hS hnS, (h _ hnS hlt).trans ?_⟩
    calc k * dist (f^[n] y) x ≤ k * (k ^ n * dist y x) := mul_le_mul_of_nonneg_left hnd hk0
      _ = k ^ (n + 1) * dist y x := by ring

/-- **A local contraction towards a point gives local asymptotic stability.** Let `f` map `S`
into itself, and let `0 ≤ k < 1` and `η > 0` be such that `dist (f y) x ≤ k * dist y x` for every
`y ∈ S` with `dist y x < η`. Then `x` is locally asymptotically stable for `f` relative to `S`.

Source: derived here; the proof of Theorem 10.1 of G. Teschl, *Ordinary Differential Equations
and Dynamical Systems*, American Mathematical Society, read in the author's preliminary version
(preface dated April 2012), numbering as there, uses the same contraction to show attraction. -/
theorem isLocallyAsymptoticallyStableOn_of_dist_le_mul {f : X → X} {S : Set X} {x : X}
    {k η : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hη : 0 < η) (hS : MapsTo f S S)
    (h : ∀ y ∈ S, dist y x < η → dist (f y) x ≤ k * dist y x) :
    IsLocallyAsymptoticallyStableOn f S x := by
  refine ⟨fun ε hε => ⟨min η ε, lt_min hη hε, fun y hyS hy n => ?_⟩,
    ⟨η, hη, fun y hyS hy => ?_⟩⟩
  · have hyη : dist y x < η := lt_of_lt_of_le hy (min_le_left _ _)
    have hyε : dist y x < ε := lt_of_lt_of_le hy (min_le_right _ _)
    have hn := (iterate_contraction hk0 hk hS h hyS hyη n).2
    have hpow : k ^ n ≤ 1 := pow_le_one₀ hk0 hk.le
    exact lt_of_le_of_lt (hn.trans (mul_le_of_le_one_left dist_nonneg hpow)) hyε
  · rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => k ^ n * dist y x) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk).mul_const (dist y x)
    exact squeeze_zero (fun n => dist_nonneg)
      (fun n => (iterate_contraction hk0 hk hS h hyS hy n).2) hlim

end PseudoMetric

/-- **A Lyapunov stable point of `S` is a fixed point.** Let `X` be a metric space. If `x ∈ S` is
Lyapunov stable for `f` relative to `S`, then `f x = x`.

Source: derived here, from the orbit of `x` itself at `n = 1`. -/
theorem IsLyapunovStableOn.isFixedPt [MetricSpace X] {f : X → X} {S : Set X} {x : X}
    (h : IsLyapunovStableOn f S x) (hx : x ∈ S) : IsFixedPt f x := by
  by_contra hne
  obtain ⟨δ, hδ, hstab⟩ := h (dist (f x) x) (dist_pos.2 hne)
  have := hstab x hx (by simpa using hδ) 1
  simp at this

/-- **Derivative test for a fixed point of a real function.** Let `g : ℝ → ℝ` map `S` into
itself, fix `c` and have derivative `g'` at `c` with `|g'| < 1`. Then `c` is locally
asymptotically stable for `g` relative to `S`.

Teschl's version: if `f ∈ C¹(U, U)` with `U ⊆ ℝⁿ` and every eigenvalue of the derivative of `f` at
a fixed point `p` lies inside the unit circle, then `p` is attracting; his proof bounds
`|f(x) - p| ≤ θ |x - p|`, `θ < 1`, on a ball around `p`.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, American Mathematical
Society, read in the author's preliminary version (preface dated April 2012), numbering as there:
§10.2, Theorem 10.1. Here the map is real, `g` is differentiable only at `c`, the initial states
are those of `S`, and the contraction `|g y - c| ≤ ((1 + |g'|)/2) |y - c|` near `c` gives
Lyapunov stability as well as attraction. -/
theorem isLocallyAsymptoticallyStableOn_of_hasDerivAt {g : ℝ → ℝ} {S : Set ℝ} {c g' : ℝ}
    (hg : HasDerivAt g g' c) (hc : g c = c) (hg' : |g'| < 1) (hS : MapsTo g S S) :
    IsLocallyAsymptoticallyStableOn g S c := by
  have hε : 0 < (1 - |g'|) / 2 := by linarith
  have hlo := (hasDerivAt_iff_isLittleO.1 hg).def hε
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hlo
  refine isLocallyAsymptoticallyStableOn_of_dist_le_mul (k := (1 + |g'|) / 2) (η := η)
    (by positivity) (by linarith) hη hS fun y _ hy => ?_
  have hy' := hball hy
  rw [hc, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hy'
  rw [Real.dist_eq, Real.dist_eq]
  have habs : |(y - c) * g'| = |y - c| * |g'| := abs_mul _ _
  calc |g y - c| = |(g y - c - (y - c) * g') + (y - c) * g'| := by ring_nf
    _ ≤ |g y - c - (y - c) * g'| + |(y - c) * g'| := abs_add_le _ _
    _ ≤ (1 - |g'|) / 2 * |y - c| + |y - c| * |g'| := by rw [habs]; linarith
    _ = (1 + |g'|) / 2 * |y - c| := by ring

/-- **Attracting periodic points of real maps.** A real number $p$ is an attracting periodic
point of $f : \mathbb R \to \mathbb R$ if $f$ is differentiable everywhere, some positive
iterate of $f$ fixes $p$, and $|(f^n)'(p)| < 1$ for the least positive $n$ with $f^n(p) = p$.
Here $f^n$ is the $n$-fold iterate, and the orbit of such a point is called an attracting cycle.

Source: [A. Arbieto and C. Matheus, *Decidability of chaos for some families of dynamical
systems* (Foundations of Computational Mathematics 4 (2004), no. 3,
doi:10.1007/s10208-003-0085-y; arXiv:math/0212101v2, Section 2(d), definition preceding
Theorem 2.4 (p. 4)) (not read; unverified)][arbieto2004chaos]. -/
def IsAttractingPeriodicPt (f : ℝ → ℝ) (p : ℝ) : Prop :=
  Differentiable ℝ f ∧ p ∈ periodicPts f ∧ |deriv (f^[minimalPeriod f p]) p| < 1

/-! ### Maps of `[0, 1]` -/

section UnitInterval

variable {g : ℝ → ℝ}

/-- **A map of the closed unit interval that raises every interior point attracts to `1`.**
Let `g : ℝ → ℝ` be continuous on `[0, 1]`, with `g 1 = 1`, mapping `(0, 1)` into itself and with
`φ < g φ` for every `φ ∈ (0, 1)`. Then `1` is locally attracting for `g` relative to `[0, 1]`, and
`0` is not.

Source: derived here. -/
theorem isLocallyAttractingOn_one_and_not_zero_of_lt (hg : ContinuousOn g (Icc 0 1)) (h1 : g 1 = 1)
    (hmaps : ∀ φ ∈ Ioo (0 : ℝ) 1, g φ ∈ Ioo (0 : ℝ) 1) (hlt : ∀ φ ∈ Ioo (0 : ℝ) 1, φ < g φ) :
    IsLocallyAttractingOn g (Icc 0 1) 1 ∧ ¬ IsLocallyAttractingOn g (Icc 0 1) 0 := by
  have horb : ∀ φ ∈ Ioo (0 : ℝ) 1, ∀ n, g^[n] φ ∈ Ioo (0 : ℝ) 1 := by
    intro φ hφ n
    induction n with
    | zero => simpa using hφ
    | succ n ih => rw [Function.iterate_succ_apply']; exact hmaps _ ih
  have hmono : ∀ φ ∈ Ioo (0 : ℝ) 1, Monotone (fun n => g^[n] φ) := by
    intro φ hφ
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Function.iterate_succ_apply']
    exact (hlt _ (horb φ hφ n)).le
  refine ⟨⟨1, one_pos, fun φ hφ hφ1 => ?_⟩, ?_⟩
  · have hφ0 : 0 < φ := by
      rw [Real.dist_eq] at hφ1
      have := (abs_sub_lt_iff.1 hφ1).2
      linarith
    rcases hφ.2.eq_or_lt with h | h
    · subst h
      simp only [Function.iterate_fixed h1]
      exact tendsto_const_nhds
    · have hφ' : φ ∈ Ioo (0 : ℝ) 1 := ⟨hφ0, h⟩
      have hbdd : BddAbove (Set.range fun n => g^[n] φ) :=
        ⟨1, by rintro _ ⟨n, rfl⟩; exact (horb φ hφ' n).2.le⟩
      have hlim := tendsto_atTop_ciSup (hmono φ hφ') hbdd
      set L := ⨆ n, g^[n] φ with hLdef
      have hL1 : L ≤ 1 := ciSup_le fun n => (horb φ hφ' n).2.le
      have hLφ : φ ≤ L := le_ciSup hbdd 0
      have hL0 : 0 < L := lt_of_lt_of_le hφ0 hLφ
      have hgL : g L = L := by
        have hin : Tendsto (fun n => g^[n] φ) atTop (𝓝[Icc 0 1] L) :=
          tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n =>
            Ioo_subset_Icc_self (horb φ hφ' n)⟩
        have h1' : Tendsto (fun n => g (g^[n] φ)) atTop (𝓝 (g L)) :=
          (hg L ⟨hL0.le, hL1⟩).tendsto.comp hin
        have h2' : Tendsto (fun n => g (g^[n] φ)) atTop (𝓝 L) := by
          have e : (fun n => g (g^[n] φ)) = fun n => g^[n + 1] φ :=
            funext fun n => (Function.iterate_succ_apply' g n φ).symm
          rw [e]
          exact hlim.comp (tendsto_add_atTop_nat 1)
        exact tendsto_nhds_unique h1' h2'
      have hL : L = 1 := by
        by_contra hne
        have := hlt L ⟨hL0, lt_of_le_of_ne hL1 hne⟩
        linarith
      rw [← hL]
      exact hlim
  · rintro ⟨ε, hε, hconv⟩
    set φ := min (ε / 2) (1 / 2) with hφdef
    have hφ0 : 0 < φ := lt_min (half_pos hε) one_half_pos
    have hφ1 : φ < 1 := lt_of_le_of_lt (min_le_right _ _) one_half_lt_one
    have hφ' : φ ∈ Ioo (0 : ℝ) 1 := ⟨hφ0, hφ1⟩
    have hlim := hconv φ (Ioo_subset_Icc_self hφ')
      (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hφ0]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
    have hge : ∀ n, φ ≤ g^[n] φ := fun n => hmono φ hφ' (Nat.zero_le n)
    have := ge_of_tendsto hlim (Eventually.of_forall hge)
    linarith

private theorem iterate_reflect (g : ℝ → ℝ) (n : ℕ) (φ : ℝ) :
    (fun φ => 1 - g (1 - φ))^[n] φ = 1 - g^[n] (1 - φ) := by
  induction n generalizing φ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, sub_sub_cancel, ← Function.iterate_succ_apply]

/-- **Reflecting the closed unit interval preserves local attraction.** For `g : ℝ → ℝ` and
`p : ℝ`, the point `1 - p` is locally attracting relative to `[0, 1]` for the reflected map
`φ ↦ 1 - g (1 - φ)` exactly when `p` is locally attracting relative to `[0, 1]` for `g`.

Source: derived here. -/
theorem isLocallyAttractingOn_reflect_iff (g : ℝ → ℝ) (p : ℝ) :
    IsLocallyAttractingOn (fun φ => 1 - g (1 - φ)) (Icc 0 1) (1 - p) ↔
      IsLocallyAttractingOn g (Icc 0 1) p := by
  unfold IsLocallyAttractingOn
  simp only [Real.dist_eq, iterate_reflect]
  refine exists_congr fun ε => and_congr_right fun _ => ?_
  constructor
  · intro h ψ hψ hψp
    have hmem : 1 - ψ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
    have h' := h (1 - ψ) hmem (by rw [show 1 - ψ - (1 - p) = -(ψ - p) by ring, abs_neg]; exact hψp)
    simp only [sub_sub_cancel] at h'
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h'
    simpa using this
  · intro h φ hφ hφp
    have hmem : 1 - φ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    have h' := h (1 - φ) hmem (by rw [show 1 - φ - p = -(φ - (1 - p)) by ring, abs_neg]; exact hφp)
    exact (tendsto_const_nhds (x := (1 : ℝ))).sub h'

/-- **Endpoints of equal stability force an interior fixed point.** Let `g : ℝ → ℝ` be
continuous on `[0, 1]`, fix `0` and `1`, and map `(0, 1)` into itself. If `0` and `1` are both
locally attracting for `g` relative to `[0, 1]`, or both not, then `g` has a fixed point in
`(0, 1)`.

Source: derived here. -/
theorem exists_isFixedPt_of_isLocallyAttractingOn_iff (hg : ContinuousOn g (Icc 0 1))
    (h0 : g 0 = 0) (h1 : g 1 = 1) (hmaps : ∀ φ ∈ Ioo (0 : ℝ) 1, g φ ∈ Ioo (0 : ℝ) 1)
    (hsame : IsLocallyAttractingOn g (Icc 0 1) 0 ↔ IsLocallyAttractingOn g (Icc 0 1) 1) :
    ∃ φ ∈ Ioo (0 : ℝ) 1, IsFixedPt g φ := by
  by_contra hno
  push Not at hno
  have hsign : (∀ φ ∈ Ioo (0 : ℝ) 1, φ < g φ) ∨ (∀ φ ∈ Ioo (0 : ℝ) 1, g φ < φ) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha, hga⟩, ⟨b, hb, hgb⟩⟩ := hcon
    have hd : ContinuousOn (fun φ => g φ - φ) (Ioo 0 1) :=
      (hg.mono Ioo_subset_Icc_self).sub continuousOn_id
    obtain ⟨c, hc, hdc⟩ := isPreconnected_Ioo.intermediate_value ha hb hd
      (show (0 : ℝ) ∈ Icc (g a - a) (g b - b) from ⟨by linarith, by linarith⟩)
    exact hno c hc (sub_eq_zero.1 hdc)
  rcases hsign with hlt | hgt
  · obtain ⟨hs1, hns0⟩ := isLocallyAttractingOn_one_and_not_zero_of_lt hg h1 hmaps hlt
    exact hns0 (hsame.2 hs1)
  · set m : ℝ → ℝ := fun φ => 1 - g (1 - φ) with hm
    have hmc : ContinuousOn m (Icc 0 1) := by
      refine continuousOn_const.sub (hg.comp (continuousOn_const.sub continuousOn_id) ?_)
      intro φ hφ
      exact ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    have hm1 : m 1 = 1 := by simp [hm, h0]
    have hmmaps : ∀ φ ∈ Ioo (0 : ℝ) 1, m φ ∈ Ioo (0 : ℝ) 1 := by
      intro φ hφ
      have := hmaps (1 - φ) ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
      exact ⟨by simp only [hm]; linarith [this.2], by simp only [hm]; linarith [this.1]⟩
    have hmlt : ∀ φ ∈ Ioo (0 : ℝ) 1, φ < m φ := by
      intro φ hφ
      have := hgt (1 - φ) ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
      simp only [hm]
      linarith
    obtain ⟨hs1, hns0⟩ := isLocallyAttractingOn_one_and_not_zero_of_lt hmc hm1 hmmaps hmlt
    have e1 := isLocallyAttractingOn_reflect_iff g 0
    have e0 := isLocallyAttractingOn_reflect_iff g 1
    rw [sub_zero] at e1
    rw [sub_self] at e0
    exact hns0 (e0.2 (hsame.1 (e1.1 hs1)))

end UnitInterval

end MathlibExt.Dynamics.FixedPointStability
