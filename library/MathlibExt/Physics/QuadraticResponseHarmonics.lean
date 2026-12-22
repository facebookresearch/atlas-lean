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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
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

-- Differentiating twice, a cosine sum that vanishes identically stays zero with each coefficient
-- multiplied by the square of its frequency.
private theorem cos_sum_second_deriv (s : Finset ℝ) (c : ℝ → ℝ)
    (h : ∀ t, ∑ ν ∈ s, c ν * Real.cos (ν * t) = 0) :
    ∀ t, ∑ ν ∈ s, c ν * ν ^ 2 * Real.cos (ν * t) = 0 := by
  have hcos : ∀ ν t : ℝ, HasDerivAt (fun t => Real.cos (ν * t)) (-Real.sin (ν * t) * ν) t := by
    intro ν t
    simpa using ((hasDerivAt_id t).const_mul ν).cos
  have hsin : ∀ ν t : ℝ, HasDerivAt (fun t => Real.sin (ν * t)) (Real.cos (ν * t) * ν) t := by
    intro ν t
    simpa using ((hasDerivAt_id t).const_mul ν).sin
  have h1 : ∀ t, ∑ ν ∈ s, c ν * (-Real.sin (ν * t) * ν) = 0 := by
    intro t
    have hd : HasDerivAt (fun t => ∑ ν ∈ s, c ν * Real.cos (ν * t))
        (∑ ν ∈ s, c ν * (-Real.sin (ν * t) * ν)) t :=
      HasDerivAt.fun_sum (A := fun ν t => c ν * Real.cos (ν * t)) fun ν _ =>
        (hcos ν t).const_mul (c ν)
    rw [show (fun t => ∑ ν ∈ s, c ν * Real.cos (ν * t)) = fun _ => 0 from funext h] at hd
    exact hd.unique (hasDerivAt_const t 0)
  intro t
  have hd : HasDerivAt (fun t => ∑ ν ∈ s, c ν * (-Real.sin (ν * t) * ν))
      (∑ ν ∈ s, c ν * (-(Real.cos (ν * t) * ν) * ν)) t :=
    HasDerivAt.fun_sum (A := fun ν t => c ν * (-Real.sin (ν * t) * ν)) fun ν _ =>
      (((hsin ν t).neg).mul_const ν).const_mul (c ν)
  rw [show (fun t => ∑ ν ∈ s, c ν * (-Real.sin (ν * t) * ν)) = fun _ => 0 from funext h1] at hd
  have h2 := hd.unique (hasDerivAt_const t 0)
  rw [← neg_eq_zero, ← h2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ν _ => by ring

-- Cosines at distinct nonnegative frequencies are linearly independent: they are eigenvectors of
-- the second derivative with the distinct eigenvalues `-ν ^ 2`.
private theorem cos_sum_coeff_eq_zero (F : Finset ℝ) (hF : ∀ ν ∈ F, 0 ≤ ν) (c : ℝ → ℝ)
    (h : ∀ t, ∑ ν ∈ F, c ν * Real.cos (ν * t) = 0) : ∀ ν ∈ F, c ν = 0 := by
  classical
  induction F using Finset.induction_on generalizing c with
  | empty => simp
  | @insert μ F hμ ih =>
    have hF' : ∀ ν ∈ F, 0 ≤ ν := fun ν hν => hF ν (Finset.mem_insert_of_mem hν)
    have hμ0 : 0 ≤ μ := hF μ (Finset.mem_insert_self μ F)
    have h2 := cos_sum_second_deriv _ c h
    have hc : ∀ t, ∑ ν ∈ F, c ν * (μ ^ 2 - ν ^ 2) * Real.cos (ν * t) = 0 := by
      intro t
      have e1 := h t
      have e2 := h2 t
      rw [Finset.sum_insert hμ] at e1 e2
      have hsplit : ∑ ν ∈ F, c ν * (μ ^ 2 - ν ^ 2) * Real.cos (ν * t) =
          μ ^ 2 * ∑ ν ∈ F, c ν * Real.cos (ν * t) - ∑ ν ∈ F, c ν * ν ^ 2 * Real.cos (ν * t) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ν _ => by ring
      rw [hsplit]
      linear_combination μ ^ 2 * e1 - e2
    have hzero := ih hF' (fun ν => c ν * (μ ^ 2 - ν ^ 2)) hc
    have hF0 : ∀ ν ∈ F, c ν = 0 := by
      intro ν hν
      have hne : μ ^ 2 - ν ^ 2 ≠ 0 := by
        intro h0
        have : ν = μ := (pow_left_inj₀ (hF' ν hν) hμ0 two_ne_zero).mp (by linarith)
        exact hμ (this ▸ hν)
      exact (mul_eq_zero.mp (hzero ν hν)).resolve_right hne
    have hμc : c μ = 0 := by
      have e := h 0
      rw [Finset.sum_insert hμ, Finset.sum_eq_zero fun ν hν => by rw [hF0 ν hν, zero_mul]] at e
      simpa using e
    intro ν hν
    rcases Finset.mem_insert.mp hν with rfl | hν
    · exact hμc
    · exact hF0 ν hν

-- A sum over frequency–coefficient pairs, regrouped by frequency.
private theorem sum_eq_sum_fiber (s : Finset (ℝ × ℝ)) (F : Finset ℝ) (hF : ∀ p ∈ s, p.1 ∈ F)
    (t : ℝ) :
    ∑ p ∈ s, p.2 * Real.cos (p.1 * t) =
      ∑ ν ∈ F, (∑ p ∈ s with p.1 = ν, p.2) * Real.cos (ν * t) := by
  rw [← Finset.sum_fiberwise_of_maps_to hF (fun p => p.2 * Real.cos (p.1 * t))]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]

-- With distinct frequencies, the coefficients at the frequency of a pair `p` add up to `p.2`.
private theorem fiber_sum_eq (s : Finset (ℝ × ℝ)) (hs : Set.InjOn Prod.fst (s : Set (ℝ × ℝ)))
    {p : ℝ × ℝ} (hp : p ∈ s) {ν : ℝ} (hν : p.1 = ν) : ∑ q ∈ s with q.1 = ν, q.2 = p.2 := by
  subst hν
  have hmem : p ∈ s.filter (fun q => q.1 = p.1) := Finset.mem_filter.mpr ⟨hp, rfl⟩
  rw [Finset.sum_eq_single_of_mem p hmem]
  intro q hq hqp
  exact absurd (hs (Finset.mem_coe.mpr (Finset.mem_filter.mp hq).1) (Finset.mem_coe.mpr hp)
    (Finset.mem_filter.mp hq).2) hqp

-- Two finite cosine expansions with distinct nonnegative frequencies and nonzero coefficients
-- that agree everywhere have the same pairs.
private theorem cos_expansion_unique (s S : Finset (ℝ × ℝ))
    (hs : ∀ p ∈ s, 0 ≤ p.1 ∧ p.2 ≠ 0) (hsi : Set.InjOn Prod.fst (s : Set (ℝ × ℝ)))
    (hS : ∀ p ∈ S, 0 ≤ p.1 ∧ p.2 ≠ 0) (hSi : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)))
    (h : ∀ t, ∑ p ∈ s, p.2 * Real.cos (p.1 * t) = ∑ p ∈ S, p.2 * Real.cos (p.1 * t)) :
    s = S := by
  classical
  set F := s.image Prod.fst ∪ S.image Prod.fst with hFdef
  have hsF : ∀ p ∈ s, p.1 ∈ F := fun p hp =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
  have hSF : ∀ p ∈ S, p.1 ∈ F := fun p hp =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
  have hF0 : ∀ ν ∈ F, 0 ≤ ν := by
    intro ν hν
    rcases Finset.mem_union.mp hν with h1 | h1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
      exact (hs p hp).1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
      exact (hS p hp).1
  have hzero := cos_sum_coeff_eq_zero F hF0
    (fun ν => (∑ p ∈ s with p.1 = ν, p.2) - ∑ p ∈ S with p.1 = ν, p.2) fun t => by
      have e := h t
      rw [sum_eq_sum_fiber s F hsF t, sum_eq_sum_fiber S F hSF t] at e
      simp only [sub_mul, Finset.sum_sub_distrib]
      linarith
  -- each pair of one expansion is a pair of the other
  have key : ∀ s₁ s₂ : Finset (ℝ × ℝ), (∀ p ∈ s₁, 0 ≤ p.1 ∧ p.2 ≠ 0) →
      Set.InjOn Prod.fst (s₁ : Set (ℝ × ℝ)) → Set.InjOn Prod.fst (s₂ : Set (ℝ × ℝ)) →
      (∀ p ∈ s₁, (∑ q ∈ s₁ with q.1 = p.1, q.2) = ∑ q ∈ s₂ with q.1 = p.1, q.2) → s₁ ⊆ s₂ := by
    intro s₁ s₂ h1 hi1 hi2 heq p hp
    have e := heq p hp
    rw [fiber_sum_eq s₁ hi1 hp rfl] at e
    have hne : (∑ q ∈ s₂ with q.1 = p.1, q.2) ≠ 0 := e ▸ (h1 p hp).2
    obtain ⟨q, hq, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hq' := Finset.mem_filter.mp hq
    rw [fiber_sum_eq s₂ hi2 hq'.1 hq'.2] at e
    have hqp : q = p := Prod.ext hq'.2 e.symm
    exact hqp ▸ hq'.1
  exact Finset.Subset.antisymm
    (key s S hs hsi hSi fun p hp => sub_eq_zero.mp (hzero p.1 (hsF p hp)))
    (key S s hS hSi hsi fun p hp => (sub_eq_zero.mp (hzero p.1 (hSF p hp))).symm)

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
    have hper : Function.Periodic z T := by
      intro t
      simp only [z]
      rw [mul_add, hωT, Real.cos_add_two_pi]
    -- half a period later the argument of `f` changes sign, and `f` is odd
    have hhalf : ∀ t, z (t + Real.pi / ω) = -z t := by
      intro t
      simp only [z]
      rw [mul_add, mul_div_cancel₀ _ hω.ne', Real.cos_add_pi, mul_neg, hodd]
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
      have hgper : Function.Periodic g T := by
        intro t
        simp only [g]
        have harg : (2 * (n : ℝ)) * ω * (t + T) =
            (2 * (n : ℝ)) * ω * t + ((2 * n : ℕ) : ℝ) * (2 * Real.pi) := by
          rw [← hωT]
          push_cast
          ring
        rw [hper t, harg, Real.cos_add_nat_mul_two_pi]
      have hgshift : ∀ t, g (t + Real.pi / ω) = -g t := by
        intro t
        simp only [g]
        have harg : (2 * (n : ℝ)) * ω * (t + Real.pi / ω) =
            (2 * (n : ℝ)) * ω * t + (n : ℝ) * (2 * Real.pi) := by
          field_simp
        rw [hhalf t, harg, Real.cos_add_nat_mul_two_pi]
        ring
      have h1 : ∫ t in 0..T, g (t + Real.pi / ω) = ∫ t in 0..T, g t := by
        rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm T,
          hgper.intervalIntegral_add_eq (Real.pi / ω) 0, zero_add]
      have h2 : ∫ t in 0..T, g (t + Real.pi / ω) = -∫ t in 0..T, g t := by
        simp only [hgshift, intervalIntegral.integral_neg]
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
