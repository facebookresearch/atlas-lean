/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Harmonics and combination tones of a quadratic response

For real `a`, `b`, `A₁`, `A₂`, `ω₁`, `ω₂`, the memoryless response `y = a * x + b * x ^ 2` to the
two-tone input `x t = A₁ * cos (ω₁ * t) + A₂ * cos (ω₂ * t)` expands into a constant term, the two
input tones, the second harmonics `2 * ω₁`, `2 * ω₂` and the combination tones `ω₁ + ω₂`,
`ω₁ - ω₂`. When `0 < ω₁`, `0 < ω₂` and the seven listed frequencies are distinct, the nonzero terms
form the unique finite cosine expansion of `y` at distinct nonnegative frequencies. For a
continuous odd function `f`, a real `A` and `0 < ω`, the response `t ↦ f (A * cos (ω * t))` has
vanishing constant, even cosine and sine Fourier coefficients over a period.

## Main definitions

* `WantedExt.Physics.quadraticResponseLines`: the listed frequency–coefficient pairs.
* `WantedExt.Physics.quadraticResponseSpectrum`: the pairs with a nonzero coefficient.

## Main results

* `WantedExt.Physics.quadraticResponse_harmonics`: the expansion, its uniqueness, the cubic
  single-tone identity and the Fourier coefficients of an odd response.
-/

public section

namespace WantedExt.Physics

open scoped BigOperators

/-- For real $a,b,A_1,A_2,\omega_1,\omega_2$, the ordered list of (frequency, signed coefficient)
pairs is $(0,b(A_1^2+A_2^2)/2)$, $(\omega_1,aA_1)$, $(\omega_2,aA_2)$, $(2\omega_1,bA_1^2/2)$,
$(2\omega_2,bA_2^2/2)$, $(\omega_1+\omega_2,bA_1A_2)$, $(|\omega_1-\omega_2|,bA_1A_2)$. Zero
coefficients and repeated frequencies are retained. -/
@[expose] public noncomputable def quadraticResponseLines (a b A₁ A₂ ω₁ ω₂ : ℝ) : List (ℝ × ℝ) :=
  [(0, b * (A₁ ^ 2 + A₂ ^ 2) / 2), (ω₁, a * A₁), (ω₂, a * A₂),
    (2 * ω₁, b * A₁ ^ 2 / 2), (2 * ω₂, b * A₂ ^ 2 / 2),
    (ω₁ + ω₂, b * A₁ * A₂), (|ω₁ - ω₂|, b * A₁ * A₂)]

/-- The listed spectral lines after zero signed coefficients are removed. -/
@[expose] public noncomputable def quadraticResponseSpectrum (a b A₁ A₂ ω₁ ω₂ : ℝ) :
    Finset (ℝ × ℝ) := by
  classical
  exact (quadraticResponseLines a b A₁ A₂ ω₁ ω₂).toFinset.filter (fun p => p.2 ≠ 0)

-- The square of the two-tone input expands by the double-angle and product formulas.
private theorem quadratic_expand (a b A₁ A₂ ω₁ ω₂ t : ℝ) :
    a * (A₁ * Real.cos (ω₁ * t) + A₂ * Real.cos (ω₂ * t)) +
        b * (A₁ * Real.cos (ω₁ * t) + A₂ * Real.cos (ω₂ * t)) ^ 2 =
      b * (A₁ ^ 2 + A₂ ^ 2) / 2 +
        a * A₁ * Real.cos (ω₁ * t) + a * A₂ * Real.cos (ω₂ * t) +
        b * A₁ ^ 2 / 2 * Real.cos ((2 * ω₁) * t) +
        b * A₂ ^ 2 / 2 * Real.cos ((2 * ω₂) * t) +
        b * A₁ * A₂ * (Real.cos ((ω₁ + ω₂) * t) + Real.cos ((ω₁ - ω₂) * t)) := by
  rw [show (2 * ω₁) * t = 2 * (ω₁ * t) by ring, show (2 * ω₂) * t = 2 * (ω₂ * t) by ring,
    Real.cos_two_mul, Real.cos_two_mul, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
  ring

-- Cosines at distinct nonnegative frequencies are linearly independent: for finitely many such
-- frequencies `ν` and a small `d > 0`, they are eigenvectors of `f ↦ f (· + d) + f (· - d)` with
-- the distinct eigenvalues `2 * cos (ν * d)`.
private theorem linearIndepOn_cos :
    LinearIndepOn ℝ (fun ν t : ℝ => Real.cos (ν * t)) (Set.Ici 0) := by
  refine linearIndepOn_of_finite _ fun F hF hfin => ?_
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨d, hd, hmem⟩ : ∃ d > 0, ∀ ν ∈ F, ν * d ∈ Set.Icc 0 Real.pi := by
    refine ⟨Real.pi / (|M| + 1), by positivity, fun ν hν => ⟨?_, ?_⟩⟩
    · exact mul_nonneg (hF hν) (by positivity)
    · rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [hM hν, le_abs_self M]) Real.pi_pos.le
  refine Module.End.eigenvectors_linearIndependent'
    (LinearMap.funLeft ℝ ℝ (· + d) + LinearMap.funLeft ℝ ℝ (· - d))
    (fun ν : F => 2 * Real.cos (ν * d)) (fun ν μ h => Subtype.ext ?_) _ fun ν =>
      ⟨Module.End.mem_eigenspace_iff.mpr (funext fun t => ?_), fun h => ?_⟩
  · exact mul_right_cancel₀ hd.ne' <| Real.injOn_cos (hmem ν ν.2) (hmem μ μ.2) <|
      mul_left_cancel₀ two_ne_zero h
  · change Real.cos (ν * (t + d)) + Real.cos (ν * (t - d)) = 2 * Real.cos (ν * d) * Real.cos (ν * t)
    rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
    ring
  · simpa using congrFun h 0

-- Two finite cosine expansions with distinct nonnegative frequencies and nonzero coefficients
-- that agree everywhere have the same pairs.
private theorem cos_expansion_unique (s S : Finset (ℝ × ℝ))
    (hs : ∀ p ∈ s, 0 ≤ p.1 ∧ p.2 ≠ 0) (hsi : Set.InjOn Prod.fst (s : Set (ℝ × ℝ)))
    (hS : ∀ p ∈ S, 0 ≤ p.1 ∧ p.2 ≠ 0) (hSi : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)))
    (h : ∀ t, ∑ p ∈ s, p.2 * Real.cos (p.1 * t) = ∑ p ∈ S, p.2 * Real.cos (p.1 * t)) :
    s = S := by
  -- the pairs of each expansion form the graph of a finitely supported coefficient function
  have key : ∀ u : Finset (ℝ × ℝ), (∀ p ∈ u, 0 ≤ p.1 ∧ p.2 ≠ 0) →
      Set.InjOn Prod.fst (u : Set (ℝ × ℝ)) → ∃ f ∈ Finsupp.supported ℝ ℝ (Set.Ici 0),
        f.graph = u ∧ Finsupp.linearCombination ℝ (fun ν t : ℝ => Real.cos (ν * t)) f =
          fun t => ∑ p ∈ u, p.2 * Real.cos (p.1 * t) := by
    intro u h0 hi
    have hval : ∀ p ∈ u, (∑ q ∈ u, Finsupp.single q.1 q.2) p.1 = p.2 := fun p hp => by
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem p hp fun q hq hqp =>
        Finsupp.single_eq_of_ne fun e => hqp (hi hq hp e.symm), Finsupp.single_eq_same]
    refine ⟨∑ p ∈ u, Finsupp.single p.1 p.2, Submodule.sum_mem _ fun p hp =>
      Finsupp.single_mem_supported ℝ p.2 (h0 p hp).1, ?_, ?_⟩
    · ext p
      refine Finsupp.mem_graph_iff.trans ⟨fun ⟨h1, h2⟩ => ?_, fun hp => ⟨hval p hp, (h0 p hp).2⟩⟩
      obtain ⟨q, hq, hqp⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        ((Finsupp.finsetSum_apply _ _ _).symm.trans_ne (h1.trans_ne h2))
      have e : q.1 = p.1 := (Finsupp.single_apply_ne_zero.mp hqp).1.symm
      rwa [← Prod.ext e ((hval q hq).symm.trans (e ▸ h1))]
    · ext t
      simp
  obtain ⟨f, hf, rfl, hfs⟩ := key s hs hsi
  obtain ⟨g, hg, rfl, hgS⟩ := key S hS hSi
  rw [linearIndepOn_iffₛ.mp linearIndepOn_cos f hf g hg (hfs.trans ((funext h).trans hgS.symm))]

/-- A memoryless response `y = a * x + b * x ^ 2` to a two-tone cosine input has the
explicit constant, fundamental, second-harmonic, sum-frequency and difference-frequency
coefficients below, without restrictions on its real parameters. For positive input frequencies
with all seven listed frequencies distinct, its nonzero frequency–coefficient pairs form the
unique finite cosine expansion at distinct nonnegative frequencies. In each pair the signed
coefficient is the amplitude, and its absolute value is the magnitude.

The cubic single-tone identity gives the first and third harmonics. For the general odd-response
refinement we assume a continuous real nonlinearity and a positive single-tone frequency:
continuity ensures that the Fourier coefficient integrals exist. The response is periodic and
changes sign after half a period; its DC and even cosine Fourier coefficients, and all sine
Fourier coefficients, vanish. Thus only odd cosine harmonics can have nonzero coefficients.

Feynman, Leighton and Sands use linear gain $K$ and quadratic coefficient $K\epsilon$, with
$\epsilon$ small. Their two-tone calculation gives the constant, fundamental, doubled, sum and
difference terms. The uniqueness statement for arbitrary distinct nonnegative frequencies and the
Fourier coefficient statement for every continuous odd response are further targets, not results
proved in the cited chapter.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume I, New Millennium Edition, Sections 50-2, 50-5 and 50-6,
https://www.feynmanlectures.caltech.edu/I_50.html. -/
public theorem quadraticResponse_harmonics (a b A₁ A₂ ω₁ ω₂ : ℝ) :
    let x : ℝ → ℝ := fun t => A₁ * Real.cos (ω₁ * t) + A₂ * Real.cos (ω₂ * t)
    let y : ℝ → ℝ := fun t => a * x t + b * (x t) ^ 2
    let S := quadraticResponseSpectrum a b A₁ A₂ ω₁ ω₂
    (∀ t : ℝ,
      y t = b * (A₁ ^ 2 + A₂ ^ 2) / 2 +
        a * A₁ * Real.cos (ω₁ * t) + a * A₂ * Real.cos (ω₂ * t) +
        b * A₁ ^ 2 / 2 * Real.cos ((2 * ω₁) * t) +
        b * A₂ ^ 2 / 2 * Real.cos ((2 * ω₂) * t) +
        b * A₁ * A₂ * (Real.cos ((ω₁ + ω₂) * t) + Real.cos ((ω₁ - ω₂) * t))) ∧
    (0 < ω₁ → 0 < ω₂ → ((quadraticResponseLines a b A₁ A₂ ω₁ ω₂).map Prod.fst).Nodup →
      (∀ p ∈ S, 0 ≤ p.1 ∧ p.2 ≠ 0) ∧
      Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) ∧
      (∀ t : ℝ, y t = ∑ p ∈ S, p.2 * Real.cos (p.1 * t)) ∧
      (∀ s : Finset (ℝ × ℝ),
        (∀ p ∈ s, 0 ≤ p.1 ∧ p.2 ≠ 0) →
        Set.InjOn Prod.fst (s : Set (ℝ × ℝ)) →
        (∀ t : ℝ, y t = ∑ p ∈ s, p.2 * Real.cos (p.1 * t)) → s = S)) ∧
    (∀ A ω t : ℝ,
      (A * Real.cos (ω * t)) ^ 3 =
        A ^ 3 / 4 * (3 * Real.cos (ω * t) + Real.cos ((3 * ω) * t))) ∧
    (∀ (f : ℝ → ℝ) (A ω : ℝ), Continuous f → (∀ u : ℝ, f (-u) = -f u) → 0 < ω →
      let z : ℝ → ℝ := fun t => f (A * Real.cos (ω * t))
      let T := 2 * Real.pi / ω
      Function.Periodic z T ∧
      (∀ t : ℝ, z (t + Real.pi / ω) = -z t) ∧
      (∀ n : ℕ,
        IntervalIntegrable (fun t => z t * Real.cos ((n : ℝ) * ω * t))
          MeasureTheory.volume 0 T ∧
        IntervalIntegrable (fun t => z t * Real.sin ((n : ℝ) * ω * t))
          MeasureTheory.volume 0 T) ∧
      (∀ n : ℕ, (∫ t in 0..T, z t * Real.cos ((2 * (n : ℝ)) * ω * t)) = 0) ∧
      (∀ n : ℕ, (∫ t in 0..T, z t * Real.sin ((n : ℝ) * ω * t)) = 0)) := by
  intro x y S
  refine ⟨fun t => quadratic_expand a b A₁ A₂ ω₁ ω₂ t, ?_, ?_, ?_⟩
  · intro hω₁ hω₂ hnd
    have hlines : (quadraticResponseLines a b A₁ A₂ ω₁ ω₂).Nodup := hnd.of_map Prod.fst
    have hmemS : ∀ p ∈ S, p ∈ quadraticResponseLines a b A₁ A₂ ω₁ ω₂ ∧ p.2 ≠ 0 := by
      intro p hp
      simpa only [S, quadraticResponseSpectrum, Finset.mem_filter, List.mem_toFinset] using hp
    -- the seven listed frequencies are nonnegative
    have hfreq : ∀ p ∈ quadraticResponseLines a b A₁ A₂ ω₁ ω₂, 0 ≤ p.1 := by
      intro p hp
      simp only [quadraticResponseLines, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
        first | exact abs_nonneg _ | linarith
    have hpos : ∀ p ∈ S, 0 ≤ p.1 ∧ p.2 ≠ 0 := fun p hp => ⟨hfreq p (hmemS p hp).1, (hmemS p hp).2⟩
    -- distinct listed frequencies make `Prod.fst` injective on the lines
    have hinj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) := fun p hp q hq hpq =>
      List.inj_on_of_nodup_map hnd (hmemS p hp).1 (hmemS q hq).1 hpq
    have hexp : ∀ t, y t = ∑ p ∈ S, p.2 * Real.cos (p.1 * t) := by
      intro t
      have hfilter : ∑ p ∈ S, p.2 * Real.cos (p.1 * t) =
          ∑ p ∈ (quadraticResponseLines a b A₁ A₂ ω₁ ω₂).toFinset, p.2 * Real.cos (p.1 * t) := by
        simp only [S, quadraticResponseSpectrum]
        exact Finset.sum_filter_of_ne fun p _ hp => left_ne_zero_of_mul hp
      have habs : Real.cos (|ω₁ - ω₂| * t) = Real.cos ((ω₁ - ω₂) * t) := by
        rcases le_total 0 (ω₁ - ω₂) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]
      rw [hfilter, List.sum_toFinset _ hlines]
      simp only [quadraticResponseLines, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        habs, zero_mul, Real.cos_zero, mul_one]
      rw [show y t = _ from quadratic_expand a b A₁ A₂ ω₁ ω₂ t]
      ring
    refine ⟨hpos, hinj, hexp, fun s hs hsi hsy => ?_⟩
    -- the cosines at distinct nonnegative frequencies are linearly independent
    exact cos_expansion_unique s S hs hsi hpos hinj fun t => (hsy t).symm.trans (hexp t)
  · intro A ω t
    rw [show (3 * ω) * t = 3 * (ω * t) by ring, Real.cos_three_mul]
    ring
  · intro f A ω hf hodd hω z T
    have hωT : ω * T = 2 * Real.pi := by
      simp only [T]
      field_simp
    have hzc : Continuous z := by
      simp only [z]
      fun_prop
    have hT : 2 * (Real.pi / ω) = T := (mul_div_assoc ..).symm
    -- half a period later the argument of `f` changes sign, and `f` is odd
    have hhalf : Function.Antiperiodic z (Real.pi / ω) := by
      intro t
      simp only [z]
      rw [mul_add, mul_div_cancel₀ _ hω.ne', Real.cos_add_pi, mul_neg, hodd]
    have hper : Function.Periodic z T := hT ▸ hhalf.periodic_two_mul
    have heven : ∀ t, z (-t) = z t := by
      intro t
      simp only [z]
      rw [mul_neg, Real.cos_neg]
    refine ⟨hper, hhalf, fun n => ⟨?_, ?_⟩, fun n => ?_, fun n => ?_⟩
    · exact (by fun_prop : Continuous fun t => z t * Real.cos ((n : ℝ) * ω * t)).intervalIntegrable
        _ _
    · exact (by fun_prop : Continuous fun t => z t * Real.sin ((n : ℝ) * ω * t)).intervalIntegrable
        _ _
    · -- a half-period shift negates the integrand; the integral over a period is shift-invariant
      set g : ℝ → ℝ := fun t => z t * Real.cos ((2 * (n : ℝ)) * ω * t) with hg
      have hgshift : Function.Antiperiodic g (Real.pi / ω) := by
        intro t
        simp only [g]
        have harg : (2 * (n : ℝ)) * ω * (t + Real.pi / ω) =
            (2 * (n : ℝ)) * ω * t + (n : ℝ) * (2 * Real.pi) := by
          field_simp
        rw [hhalf t, harg, Real.cos_add_nat_mul_two_pi]
        ring
      have hgper : Function.Periodic g T := hT ▸ hgshift.periodic_two_mul
      have h1 : ∫ t in 0..T, g (t + Real.pi / ω) = ∫ t in 0..T, g t := by
        rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm T,
          hgper.intervalIntegral_add_eq (Real.pi / ω) 0, zero_add]
      have h2 : ∫ t in 0..T, g (t + Real.pi / ω) = -∫ t in 0..T, g t := by
        simp only [hgshift _, intervalIntegral.integral_neg]
      change ∫ t in 0..T, g t = 0
      linarith
    · -- reflecting `t ↦ T - t` negates the integrand, since `z` is even and `T`-periodic
      set g : ℝ → ℝ := fun t => z t * Real.sin ((n : ℝ) * ω * t) with hg
      have h1 : ∫ t in 0..T, g (T - t) = ∫ t in 0..T, g t := by
        rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
      have hrefl : ∀ t, g (T - t) = -g t := by
        intro t
        simp only [g]
        rw [show T - t = -t + T by ring, hper (-t), heven,
          show (n : ℝ) * ω * (-t + T) = -((n : ℝ) * ω * t) + (n : ℝ) * (2 * Real.pi) by
            rw [← hωT]; ring, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
        ring
      have h2 : ∫ t in 0..T, g (T - t) = -∫ t in 0..T, g t := by
        simp only [hrefl, intervalIntegral.integral_neg]
      change ∫ t in 0..T, g t = 0
      linarith

end WantedExt.Physics
