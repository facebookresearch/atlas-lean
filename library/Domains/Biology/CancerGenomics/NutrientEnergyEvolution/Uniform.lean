/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Step
public import Domains.Biology.CancerGenomics.NutrientEnergyEvolution.SixthPower
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds for the discrete nutrient evolution

The initial state belongs to the graph, but its graph norm need not be uniformly
bounded. Only the product of the step size with its squared graph norm enters the
estimates. The cutoff need not stay bounded as the step size goes to zero.
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Uniform

open MeasureTheory Set Topology Filter Neumann Kernel Step
open scoped RealInnerProductSpace ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient

variable {p : Params} {m : Model p} {q T : ℝ}

/-- A uniform grid of `N` steps of size `τ` on `[0,T]`, with a nonnegative reaction
cutoff. State `u n` precedes potential `y n` and the new state `u (n+1)`. The same
recurrence defines the sequences beyond the last grid point. -/
structure Flow (m : Model p) (T : ℝ) where
  /-- Number of steps up to `T`. -/
  N : ℕ
  /-- Step size. -/
  τ : ℝ
  /-- Strict positivity of the step size. -/
  pos : 0 < τ
  /-- The last grid point is `T`. -/
  grid : (N : ℝ) * τ = T
  /-- Reaction cutoff. -/
  R : ℝ
  /-- Nonnegativity of the cutoff. -/
  cut : 0 ≤ R
  /-- The states in the pair graph. -/
  u : ℕ → Fields p.Ω
  /-- The potentials in the pair graph. -/
  y : ℕ → Fields p.Ω
  /-- Integrability of the local energy at the initial state. -/
  initial : m.Finite (inclusion p.Ω (u 0))
  /-- Discrete equation with the preceding state frozen. -/
  step : ∀ n, Balance m R τ (inclusion p.Ω (u n)) (inclusion p.Ω (u (n + 1))) (y n)

/-- The state in the pair `L²` space at grid index `n`. -/
def Flow.x (s : Flow m T) (n : ℕ) := inclusion p.Ω (s.u n)

/-- Dissipation of the potential at the step from index `n` to `n+1`, including the
positive regularizing mass term. -/
def Flow.cost (s : Flow m T) (n : ℕ) := frozen p s.R s.τ (s.x n) (s.y n) (s.y n)

/-- The clipped reaction term of the frozen form at step `n`. -/
def Flow.exchange (s : Flow m T) (n : ℕ) :=
  weighted (clip p s.R (s.x n)) (gap p.Ω (s.y n)) (gap p.Ω (s.y n))

/-- At every grid index, including index zero, the local density is integrable. -/
theorem Flow.finite (s : Flow m T) (n : ℕ) : m.Finite (s.x n) := by
  cases n with
  | zero => exact s.initial
  | succ n => exact (s.step n).finite

/-- Under the existence hypotheses, every finite-energy graph state and nonnegative cutoff give
a discrete trajectory of the prescribed positive step size on any compatible uniform grid. -/
theorem iterations (m : Model p) (hq : p.ExistenceHypotheses q) (N : ℕ) {τ R : ℝ}
    (hτ : 0 < τ) (hN : (N : ℝ) * τ = T) (hr : 0 ≤ R) (v : Fields p.Ω)
    (hv : m.Finite (inclusion p.Ω v)) :
    ∃ s : Flow m T, s.N = N ∧ s.τ = τ ∧ s.R = R ∧ s.u 0 = v := by
  let U := {u : Fields p.Ω // m.Finite (inclusion p.Ω u)}
  obtain ⟨_, -, hreg⟩ := regular m
  have next (u : U) :
      ∃ w : U, ∃ y, Balance m R τ (inclusion p.Ω u.val) (inclusion p.Ω w.val) y := by
    obtain ⟨z, y, h⟩ := implicit m hq hr hτ _ u.property
    obtain ⟨w, rfl, -⟩ := hreg h
    exact ⟨⟨w, h.finite⟩, y, h⟩
  choose w y h using next
  let u (n : ℕ) : U := Nat.rec (motive := fun _ => U) ⟨v, hv⟩ (fun _ t => w t) n
  exact ⟨⟨N, τ, hτ, hN, R, hr, fun n => (u n).val, fun n => y (u n), hv, fun n => h (u n)⟩,
    rfl, rfl, rfl, rfl⟩

private theorem cost_bound (m : Model p) (hq : p.ExistenceHypotheses q) :
    ∃ d > (0 : ℝ), ∀ (s : Flow m T) (n : ℕ), 0 ≤ s.exchange n ∧
      d * dissGrad (s.y n) + s.exchange n ≤ s.cost n := by
  obtain ⟨d, hd, h⟩ := diss_bound hq
  refine ⟨d, hd, fun s n => ?_⟩
  obtain ⟨hn, he⟩ := h s.R s.cut s.τ (s.x n) (s.y n)
  exact ⟨hn, (le_add_of_nonneg_right (mul_nonneg s.pos.le (sq_nonneg _))).trans he⟩

/-- Energy plus the full accumulated step dissipation and the squared increments with
coefficient `(δ + ‖L‖) / 2` is bounded by the initial energy for every grid index. -/
theorem Flow.decrease (s : Flow m T) (k : ℕ) : m.energy (s.x k) +
    s.τ * ∑ n ∈ Finset.range k, s.cost n +
    (m.D.δ + ‖m.L‖) / 2 * ∑ n ∈ Finset.range k, ‖s.x (n+1) - s.x n‖ ^ 2 ≤ m.energy (s.x 0) := by
  let A := (m.D.δ + ‖m.L‖) / 2
  have h (n : ℕ) : s.τ * s.cost n + A * ‖s.x (n+1) - s.x n‖ ^ 2 ≤
      m.energy (s.x n) - m.energy (s.x (n+1)) := by
    have he : m.energy (s.x (n+1)) + s.τ * s.cost n + A * ‖s.x (n+1) - s.x n‖ ^ 2 ≤
        m.energy (s.x n) := (s.step n).decrease
    linarith only [he]
  have he := Finset.sum_le_sum (s := Finset.range k) fun n _ => h n
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun n => m.energy (s.x n))] at he
  unfold A at he
  linarith only [he]

private theorem state_bound (m : Model p) (hq : p.ExistenceHypotheses q) (E₀ : ℝ) :
    ∃ A > (0 : ℝ), ∀ s : Flow m T, m.energy (s.x 0) ≤ E₀ →
      (∀ n, m.energy (s.x n) ≤ E₀ ∧ ‖s.x n‖ ^ 2 ≤ A) ∧
      (∑ n ∈ Finset.range s.N, ‖s.x (n+1) - s.x n‖ ^ 2) ≤ A ∧
      s.τ * ∑ n ∈ Finset.range s.N, s.cost n ≤ A ∧
      s.τ * ∑ n ∈ Finset.range s.N, dissGrad (s.y n) ≤ A := by
  obtain ⟨δ, hd, b, hlow⟩ := m.coercive hq
  obtain ⟨d, hp, he⟩ := cost_bound (T := T) m hq
  let a := (m.D.δ + ‖m.L‖) / 2
  have ha : 0 < a := half_pos (add_pos_of_pos_of_nonneg m.D.pos (norm_nonneg _))
  let B := |E₀ + b| + 1
  have hb : 0 < B := by unfold B; positivity
  have hB : E₀ + b ≤ B := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨B + B / δ + B / a + B / d, by positivity, fun s h => ?_⟩
  have hg (n) : 0 ≤ dissGrad (s.y n) := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcost (n) : d * dissGrad (s.y n) ≤ s.cost n :=
    (le_add_of_nonneg_right (he s n).1).trans (he s n).2
  have hc (n) : 0 ≤ s.cost n := (mul_nonneg hp.le (hg n)).trans (hcost n)
  have bound (n) : 0 ≤ s.τ * ∑ j ∈ Finset.range n, s.cost j :=
    mul_nonneg s.pos.le (Finset.sum_nonneg fun j _ => hc j)
  have inc (n) : 0 ≤ a * ∑ j ∈ Finset.range n, ‖s.x (j+1) - s.x j‖ ^ 2 :=
    mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hE (n) : m.energy (s.x n) ≤ E₀ := by
    have hi := inc n
    unfold a at hi
    linarith only [s.decrease n, h, bound n, hi]
  have hl (n) := hlow _ (s.finite n)
  have b₁ : 0 < B / δ := div_pos hb hd
  have b₂ : 0 < B / a := div_pos hb ha
  have b₃ : 0 < B / d := div_pos hb hp
  have haux : s.τ * ∑ j ∈ Finset.range s.N, s.cost j +
      a * ∑ j ∈ Finset.range s.N, ‖s.x (j+1) - s.x j‖ ^ 2 ≤ B := by
    unfold a
    linarith only [s.decrease s.N, h, hB, hl s.N, mul_nonneg hd.le (sq_nonneg ‖s.x s.N‖)]
  have hτ : s.τ * ∑ j ∈ Finset.range s.N, s.cost j ≤ B := by
    linarith only [haux, inc s.N]
  refine ⟨fun n => ⟨hE n, ?_⟩, ?_, ?_, ?_⟩
  · apply le_trans (b := B / δ)
    · rw [le_div_iff₀ hd]; linarith only [hl n, hE n, hB]
    linarith only [hb, b₂, b₃]
  · apply le_trans (b := B / a)
    · rw [le_div_iff₀ ha]; linarith only [haux, bound s.N]
    linarith only [hb, b₁, b₃]
  · linarith only [hτ, b₁, b₂, b₃]
  · apply le_trans (b := B / d)
    · have hs := Finset.sum_le_sum (s := Finset.range s.N) fun n _ => hcost n
      rw [← Finset.mul_sum] at hs
      rw [le_div_iff₀ hp]
      linarith only [hτ, mul_le_mul_of_nonneg_left hs s.pos.le]
    linarith only [hb, b₁, b₂]

private theorem potential_point (m : Model p) (hq : p.ExistenceHypotheses q) :
    ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᵐ x ∂volume.restrict p.Ω, ∀ z : Split.Pair,
      ‖m.D.g (coeff p x) z‖ ≤ A * (1 + ‖z‖ ^ 2) + B * m.D.F (coeff p x) z := by
  obtain ⟨r, c, d, hr, -, hc, hd, h⟩ := hq.derivative_growth
  have hp := m.posA
  have hq' := m.posB
  have hk := (mass m.dom m.ker).1
  let M := p.B * p.kernelAbsSup
  have hm : 0 ≤ M := mul_nonneg hq'.le hk
  refine ⟨p.A * (1 + d) + 2 * c * |p.χ| + M + 1 + 3 * |p.χ|, by positivity, c, hc, ?_⟩
  filter_upwards [m.local_eq, m.ker.kernelMass_nonneg,
    ae_restrict_mem (domain m.dom).1.measurableSet] with x he hx hxΩ z
  let b := coeff p x
  have hb : 0 ≤ b := mul_nonneg hq'.le hx
  have hle : b ≤ M := by
    have ha := (mass m.dom m.ker).2 x hxΩ
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ha.2.1.trans ha.2.2)) hq'.le
  let R := 1 + ‖z‖ ^ 2
  have hr' : 1 ≤ R := le_add_of_nonneg_right (sq_nonneg _)
  have hnorm : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hz (j : Fin 2) : |z j| ≤ R := by
    have hu : |z j| ≤ ‖z‖ := PiLp.norm_apply_le z j
    unfold R; nlinarith [sq_nonneg (‖z‖ - 1)]
  have h1 : |1 - z 0| ≤ 2 * R := by
    have h' := abs_sub 1 (z 0)
    rw [abs_one] at h'; linarith [hz 0]
  have h2 : |z 1| * |1 - z 0| ≤ 2 * R := by
    have hh := abs_sub 1 (z 0)
    rw [abs_one] at hh
    refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
    unfold R
    nlinarith only [sq_nonneg (|z 1| - |z 0|), sq_abs (z 1), sq_abs (z 0), hnorm,
      sq_nonneg ‖z‖, show |z 1| ≤ 1 + ‖z‖ ^ 2 from hz 1]
  have ht : |deriv p.Ψ (z 0)| ≤ 1 + (c * p.Ψ (z 0) + d) := by
    rcases le_total 1 |deriv p.Ψ (z 0)| with hl | hl
    · have hw := Real.rpow_le_rpow_of_exponent_le hl hr.le
      rw [Real.rpow_one] at hw
      linarith only [hw, h (z 0)]
    · linarith only [hl, h (z 0), Real.rpow_nonneg (abs_nonneg (deriv p.Ψ (z 0))) r]
  have h3 : -(2 * |p.χ| * R) ≤ p.χ * z 1 * (1 - z 0) := by
    apply (abs_le.1 (show |p.χ * z 1 * (1 - z 0)| ≤ 2 * |p.χ| * R from ?_)).1
    rw [abs_mul, abs_mul, mul_assoc, mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have h4 : p.A * |deriv p.Ψ (z 0)| ≤ (p.A * (1 + d) + 2 * c * |p.χ|) * R +
      c * Split.density p b z := by
    unfold Split.density
    linarith only [mul_le_mul_of_nonneg_left ht hp.le,
      mul_le_mul_of_nonneg_left h3 hc.le,
      mul_le_mul_of_nonneg_left hr' (mul_nonneg hp.le (show 0 ≤ 1 + d by linarith)),
      mul_nonneg (mul_nonneg hc.le hb) (sq_nonneg (z 0)), mul_nonneg hc.le (sq_nonneg (z 1))]
  have h5 (v : Split.Pair) : ‖v‖ ≤ |v 0| + |v 1| := by
    have hh := EuclideanSpace.real_norm_sq_eq v
    rw [Fin.sum_univ_two] at hh
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), sq_abs (v 0), sq_abs (v 1),
      mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]
  rw [coeff, (he z).1, (he z).2]
  refine (h5 _).trans ?_
  change |p.A * deriv p.Ψ (z 0) + b * z 0 - p.χ * z 1| + |z 1 + p.χ * (1 - z 0)| ≤
    _ * R + c * Split.density p b z
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
  refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
  simp only [abs_mul, abs_of_pos hp, abs_of_nonneg hb]
  linarith only [h4, mul_le_mul hle (hz 0) (abs_nonneg _) hm, hz 1,
    mul_le_mul_of_nonneg_left (hz 1) (abs_nonneg p.χ),
    mul_le_mul_of_nonneg_left h1 (abs_nonneg p.χ)]

private theorem mean_bound (m : Model p) (hq : p.ExistenceHypotheses q) (E₀ : ℝ) :
    ∃ A > (0 : ℝ), ∀ s : Flow m T, m.energy (s.x 0) ≤ E₀ → ∀ n j,
      (∫ x in p.Ω, |value p.Ω (s.y n j) x|) ≤ A := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  obtain ⟨A, ha, h⟩ := state_bound (T := T) m hq E₀
  obtain ⟨C, hc, B, hb, he⟩ := potential_point m hq
  let S := ‖m.L‖
  have hs : 0 ≤ S := norm_nonneg _
  let V₀ := ∫ _ : E 3 in p.Ω, (1 : ℝ)
  have hv : 0 ≤ V₀ := integral_nonneg fun _ => zero_le_one
  refine ⟨C * (V₀ + A) + B * (|E₀| + S * A / 2) + (V₀ + 9 * S ^ 2 * A), by positivity, ?_⟩
  intro s h0 n j
  have hstate := (h s h0).1
  let z := s.x (n+1)
  let o := s.x n
  let y := inclusion p.Ω (s.y n)
  let w := m.L o - S • (z - o)
  have hz : ‖z‖ ^ 2 ≤ A := (hstate (n+1)).2
  have ho : ‖o‖ ^ 2 ≤ A := (hstate n).2
  have hw : ‖w‖ ^ 2 ≤ 9 * S ^ 2 * A := by
    have hle : ‖w‖ ≤ S * (‖z‖ + 2 * ‖o‖) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hs]
      exact (add_le_add (m.L.le_opNorm o) (mul_le_mul_of_nonneg_left (norm_sub_le z o) hs)).trans
        (le_of_eq (by unfold S; ring))
    have hu : (‖z‖ + 2 * ‖o‖) ^ 2 ≤ 9 * A := by
      nlinarith only [hz, ho, sq_nonneg (‖z‖ - ‖o‖)]
    refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
    rw [mul_pow]; linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg S)]
  have hf : Split.localEnergy m.D (coeff p) z ≤ |E₀| + S * A / 2 := by
    have hh : Split.localEnergy m.D (coeff p) z - ⟪z, m.L z⟫ / 2 ≤ E₀ := (hstate (n+1)).1
    have hu := (le_abs_self _).trans (abs_real_inner_le_norm z (m.L z))
    have hle := hu.trans (mul_le_mul_of_nonneg_left (m.L.le_opNorm z) (norm_nonneg _))
    unfold S
    linarith only [hh, hle, le_abs_self E₀, mul_le_mul_of_nonneg_left hz (norm_nonneg m.L)]
  have hF : IntegrableOn (fun x => m.D.F (coeff p x) (z x)) p.Ω := s.finite _
  have hcz : IntegrableOn (fun x => 1 + ‖z x‖ ^ 2) p.Ω :=
    (integrable_const _).add (Lp.memLp z).norm.integrable_sq
  have hcw : IntegrableOn (fun x => 1 + ‖w x‖ ^ 2) p.Ω :=
    (integrable_const _).add (Lp.memLp w).norm.integrable_sq
  have hint (u : X p.Ω) : (∫ x in p.Ω, 1 + ‖u x‖ ^ 2) = V₀ + ‖u‖ ^ 2 := by
    rw [integral_add (integrable_const _) (Lp.memLp u).norm.integrable_sq,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, V₀]
  have hyp : ∀ᵐ x ∂volume.restrict p.Ω, m.D.g (coeff p x) (z x) = (w + y) x :=
    (s.step n).potential
  calc
    _ ≤ ∫ x in p.Ω, C * (1 + ‖z x‖ ^ 2) + B * m.D.F (coeff p x) (z x) + (1 + ‖w x‖ ^ 2) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (((hcz.const_mul C).add (hF.const_mul B)).add hcw) ?_
      filter_upwards [inclusion_ae (s.y n), hyp, Lp.coeFn_add w y, he] with x h₁ h₂ h₃ h₄
      have hj : |value p.Ω (s.y n j) x| ≤ ‖y x‖ := by
        rw [← h₁ j]; exact PiLp.norm_apply_le (y x) j
      have hy : y x = m.D.g (coeff p x) (z x) - w x := by
        rw [h₂, h₃, Pi.add_apply, add_sub_cancel_left]
      refine hj.trans ?_
      rw [hy]
      exact (norm_sub_le _ _).trans (add_le_add (h₄ (z x)) (by nlinarith [sq_nonneg (‖w x‖ - 1)]))
    _ ≤ _ := by
      have hh : IntegrableOn (fun x => C * (1 + ‖z x‖ ^ 2) + B * m.D.F (coeff p x) (z x)) p.Ω :=
        (hcz.const_mul C).add (hF.const_mul B)
      rw [integral_add hh hcw,
        integral_add (hcz.const_mul C) (hF.const_mul B), integral_const_mul, integral_const_mul,
        hint z, hint w]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hz) hc.le)
        (mul_le_mul_of_nonneg_left hf hb.le)) (add_le_add le_rfl hw)

private theorem grad_bound (m : Model p) (hq : p.ExistenceHypotheses q) (E₀ : ℝ) :
    ∃ A > (0 : ℝ), ∀ s : Flow m T, m.energy (s.x 0) ≤ E₀ → s.τ * ‖s.u 0‖ ^ 2 ≤ 1 →
      s.τ * ∑ n ∈ Finset.range s.N, dissGrad (s.u (n+1)) ≤ A := by
  obtain ⟨A, ha, h⟩ := state_bound (T := T) m hq E₀
  obtain ⟨C, hc, hr⟩ := regular m
  have hd := m.D.pos
  refine ⟨(‖m.L‖ + C * (A + 2 * |T| * A)) / m.D.δ, by positivity, fun s he hi => ?_⟩
  obtain ⟨hb, -, -, hy⟩ := h s he
  let G (n) := dissGrad (s.u n)
  have hn (n) : 0 ≤ G n := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have inj : Function.Injective (inclusion p.Ω) := by
    intro u v huv
    apply PiLp.ext
    intro j
    apply value_injective (domain m.dom).1
    apply Lp.ext
    filter_upwards [inclusion_ae u, inclusion_ae v] with x h1 h2
    rw [← h1 j, ← h2 j, huv]
  have hstep (n) : (m.D.δ + ‖m.L‖) * G (n+1) ≤ ‖m.L‖ * G n +
      C * (dissGrad (s.y n) + (A + A)) := by
    obtain ⟨v, hv, hh⟩ := hr (s.step n)
    rw [inj hv] at hh
    refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hc.le))
    rw [add_assoc]
    exact add_le_add le_rfl (add_le_add (hb n).2 (hb (n+1)).2)
  have hsum := Finset.sum_le_sum (s := Finset.range s.N) fun n _ => hstep n
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  have hs := mul_le_mul_of_nonneg_left hsum s.pos.le
  have eq := Finset.sum_range_sub' G s.N
  rw [Finset.sum_sub_distrib] at eq
  rw [norm_fields] at hi
  have h0 : s.τ * G 0 ≤ 1 := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sq_nonneg _)) s.pos.le).trans hi
  have h1 := mul_nonneg s.pos.le (hn s.N)
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self T) (mul_nonneg hc.le ha.le)
  have h3 := congrArg (fun t => C * t * A) s.grid
  change s.τ * ∑ n ∈ Finset.range s.N, G (n+1) ≤ _
  rw [le_div_iff₀ hd]
  linarith only [hs, congrArg (fun z => ‖m.L‖ * s.τ * z) eq,
    mul_le_mul_of_nonneg_left h0 (norm_nonneg m.L), mul_nonneg (norm_nonneg m.L) h1,
    mul_le_mul_of_nonneg_left hy hc.le, h2, h3]

/-- Under the existence hypotheses, fix the model, final time and initial energy bound. If the
step times the initial squared graph norm is at most one, a common positive constant bounds the
squared state norms at all indices and, up to the final time, the sum of squared increments,
the accumulated dissipation and the time-weighted sums of squared graph norms of old states,
new states and potentials. -/
theorem estimates (m : Model p) (hq : p.ExistenceHypotheses q) (T E₀ : ℝ) :
    ∃ A > (0 : ℝ), ∀ s : Flow m T, m.energy (s.x 0) ≤ E₀ → s.τ * ‖s.u 0‖ ^ 2 ≤ 1 →
      (∀ n, ‖s.x n‖ ^ 2 ≤ A) ∧
      (∑ n ∈ Finset.range s.N, ‖s.x (n+1) - s.x n‖ ^ 2) ≤ A ∧
      s.τ * ∑ n ∈ Finset.range s.N, s.cost n ≤ A ∧
      s.τ * ∑ n ∈ Finset.range s.N,
        (‖s.u n‖ ^ 2 + ‖s.u (n+1)‖ ^ 2 + ‖s.y n‖ ^ 2) ≤ A := by
  obtain ⟨A, ha, hb⟩ := state_bound (T := T) m hq E₀
  obtain ⟨B, hB, hg⟩ := grad_bound (T := T) m hq E₀
  obtain ⟨M, hM, hm⟩ := mean_bound (T := T) m hq E₀
  obtain ⟨C, hc, hn⟩ := nash m.dom
  let D := 1 + B + 2 * |T| * A + B + (C + 1) * A + 2 * C * M ^ 2 * |T|
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨A + D, by positivity, fun s he hi => ?_⟩
  obtain ⟨h, h₁, h₂, h₃⟩ := hb s he
  have hle := le_add_of_nonneg_right (a := A) hd
  refine ⟨fun n => (h n).2.trans hle, h₁.trans hle, h₂.trans hle, ?_⟩
  have hgrid : s.τ * (s.N : ℝ) ≤ |T| := by rw [mul_comm, s.grid]; exact le_abs_self _
  have hτ := s.pos
  have hnew : s.τ * ∑ n ∈ Finset.range s.N, ‖s.u (n+1)‖ ^ 2 ≤ |T| * A + B := by
    have hstep (n) : ‖s.u (n+1)‖ ^ 2 ≤ A + dissGrad (s.u (n+1)) := by
      rw [norm_fields]; exact add_le_add (h (n+1)).2 le_rfl
    have hl := Finset.sum_le_sum (s := Finset.range s.N) fun n _ => hstep n
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hl
    refine (mul_le_mul_of_nonneg_left hl hτ.le).trans ?_
    rw [mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hgrid ha.le) (hg s he hi)
  have het := Finset.sum_range_sub' (fun n => ‖s.u n‖ ^ 2) s.N
  rw [Finset.sum_sub_distrib] at het
  have hold : s.τ * ∑ n ∈ Finset.range s.N, ‖s.u n‖ ^ 2 ≤ |T| * A + B + 1 := by
    have hsub := mul_le_mul_of_nonneg_left (het.trans_le
      (sub_le_self _ (sq_nonneg _))) hτ.le
    rw [mul_sub] at hsub
    linarith only [hnew, hi, hsub]
  have hpoint (n) : ‖s.y n‖ ^ 2 ≤ (C + 1) * dissGrad (s.y n) + 2 * C * M ^ 2 := by
    have b (j) : ‖s.y n j‖ ^ 2 ≤ (C + 1) * dirichlet (s.y n j) + C * M ^ 2 := by
      have hh := hn 1 ⟨one_pos, le_rfl⟩ (s.y n j)
      rw [one_pow, one_mul, one_pow, div_one] at hh
      have hh' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (integral_nonneg fun _ => abs_nonneg _) (hm s he n j) 2) hc.le
      rw [norm_sq (s.y n j)]
      unfold dirichlet at hh ⊢
      linarith only [hh, hh']
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    unfold dissGrad
    linarith only [b 0, b 1]
  have hs := Finset.sum_le_sum (s := Finset.range s.N) fun n _ => hpoint n
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hs
  have hy := mul_le_mul_of_nonneg_left hs hτ.le
  have hv := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ C + 1 by positivity)
  have ht := mul_le_mul_of_nonneg_right hgrid (show 0 ≤ 2 * C * M ^ 2 by positivity)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  unfold D
  linarith only [hold, hnew, hy, hv, ht, ha]

/-! ## Passage from grid sums to time integrals -/

/-- Lebesgue measure on the spatial cylinder, written as a product. The choice of the
right endpoint for the half-open time interval reduces grid counting to finite sums. -/
abbrev cylinder (Ω : Set (E 3)) (T : ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict Ω)

/-- The product used for time sums equals the measure of the model's open cylinder. -/
theorem cylinder_eq (Ω : Set (E 3)) (T : ℝ) : cylinder Ω T = volume.restrict (Ioo 0 T ×ˢ Ω) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, restrict_Ioo_eq_restrict_Ioc]

namespace Flow

variable (s : Flow m T)

/-- Index of the right endpoint of the cell containing `t`, with index zero at `t = 0`. -/
def index (t : ℝ) := ⌈t / s.τ⌉₊

/-- Rounded-up time on the step grid. -/
def right (t : ℝ) := (s.index t : ℝ) * s.τ

/-- Left endpoint index of the time cell, with the first cell used at time zero. -/
def slot (t : ℝ) := s.index t - 1

/-- Evaluation of a sequence of spatial functions at the left endpoint index. -/
def sample {F : Type} (f : ℕ → E 3 → F) (w : ℝ × E 3) := f (s.slot w.1) w.2

/-- At every positive time the new state in the cell has the rounded-up index. -/
theorem next_index {t : ℝ} (ht : 0 < t) : s.slot t + 1 = s.index t :=
  Nat.sub_add_cancel (Nat.ceil_pos.2 (div_pos ht s.pos))

/-- Rounding a time in the closed interval moves it by less than one step and remains
on the grid within the interval. -/
theorem rounds {t : ℝ} (ht : t ∈ Icc 0 T) :
    t ≤ s.right t ∧ s.right t < t + s.τ ∧ s.right t ≤ T ∧ s.index t ≤ s.N := by
  have hn : s.index t ≤ s.N := Nat.ceil_le.2 ((div_le_iff₀ s.pos).2 (ht.2.trans_eq s.grid.symm))
  have h := (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ht.1 s.pos.le)) s.pos)
  rw [add_mul, div_mul_cancel₀ _ s.pos.ne', one_mul] at h
  exact ⟨(div_le_iff₀ s.pos).1 (Nat.le_ceil _), h,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) s.pos.le).trans_eq s.grid, hn⟩

/-- The left endpoint index is constant on each left-open, right-closed grid cell. -/
theorem slot_on (n : ℕ) {t : ℝ} (ht : t ∈ Ioc (n * s.τ) ((n + 1 : ℕ) * s.τ)) :
    s.slot t = n := by
  have h : s.index t = n+1 := (Nat.ceil_eq_iff n.succ_ne_zero).2
    ⟨by simpa using (lt_div_iff₀ s.pos).2 ht.1, (div_le_iff₀ s.pos).2 ht.2⟩
  simp [slot, h]

/-- Sampling a countable family of measurable functions is measurable on time-space. -/
theorem sample_measurable {F : Type} [MeasurableSpace F] {f : ℕ → E 3 → F}
    (hf : ∀ i, Measurable (f i)) : Measurable (s.sample f) := by
  have h : Measurable s.index := (measurable_id.div_const s.τ).nat_ceil
  have hs : Measurable s.slot := (measurable_of_countable (fun n : ℕ => n - 1)).comp h
  have hu : Measurable (Function.uncurry f) := measurable_from_prod_countable_right hf
  exact hu.comp ((hs.comp measurable_fst).prodMk measurable_snd)

/-- An integrable spatial observable in each cell integrates up to any grid endpoint
as the sum of the cell integrals times the step size. -/
theorem sample_sum {f : ℕ → E 3 → ℝ} (hf : ∀ i, IntegrableOn (f i) p.Ω) (k : ℕ) :
    Integrable (s.sample f) (cylinder p.Ω (k * s.τ)) ∧
      (∫ w, s.sample f w ∂cylinder p.Ω (k * s.τ)) =
        s.τ * ∑ i ∈ Finset.range k, ∫ x in p.Ω, f i x := by
  induction k with
  | zero => simp [cylinder]
  | succ k ih =>
    let a := (k : ℝ) * s.τ
    let b := ((k+1 : ℕ) : ℝ) * s.τ
    let μ := volume.restrict (Ioc a b)
    let ν := volume.restrict p.Ω
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) s.pos.le
    have he : b - a = s.τ := by simp [a, b, add_mul]
    have hab : a ≤ b := sub_nonneg.1 (he.symm ▸ s.pos.le)
    have eq : cylinder p.Ω b = cylinder p.Ω a + μ.prod ν := by
      unfold cylinder
      rw [← Ioc_union_Ioc_eq_Ioc ha hab, Measure.restrict_union
        (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, Measure.add_prod]
    have hyp : s.sample f =ᵐ[μ.prod ν] fun w => f k w.2 := by
      unfold μ ν
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (domain m.dom).1.measurableSet)]
        with w hw
      rw [sample, s.slot_on k hw.1]
    have hi : Integrable (fun w : ℝ × E 3 => f k w.2) (μ.prod ν) :=
      (show Integrable _ ν from hf k).comp_snd μ
    have hi' := hi.congr hyp.symm
    change Integrable _ (cylinder p.Ω b) ∧ (∫ w, s.sample f w ∂cylinder p.Ω b) = _
    rw [eq, integrable_add_measure, integral_add_measure ih.1 hi', integral_congr_ae hyp,
      integral_prod _ hi, Finset.sum_range_succ, mul_add]
    refine ⟨⟨ih.1, hi'⟩, congrArg₂ (· + ·) ih.2 ?_⟩
    change (∫ _ : ℝ, (∫ x, f k x ∂ν) ∂μ) = _
    rw [integral_const, smul_eq_mul]
    simp only [μ, ν, measureReal_restrict_apply_univ, Real.volume_real_Ioc, he,
      max_eq_left s.pos.le]

end Flow

/-- A sequence of time grids tending to zero, initialized in the norm and energy topology,
with diverging cutoff and a uniform bound on the spatial and dissipation estimates. -/
structure Family (m : Model p) (T : ℝ) (z : X p.Ω) where
  /-- Discrete trajectories. -/
  s : ℕ → Flow m T
  /-- Vanishing step size. -/
  mesh : Tendsto (fun n => (s n).τ) atTop (𝓝 0)
  /-- Diverging reaction cutoff. -/
  level : Tendsto (fun n => (s n).R) atTop atTop
  /-- Strong convergence of the initial states. -/
  initial : Tendsto (fun n => (s n).x 0) atTop (𝓝 z)
  /-- Convergence of their energies. -/
  initial_energy : Tendsto (fun n => m.energy ((s n).x 0)) atTop (𝓝 (m.energy z))
  /-- A common positive constant for the estimates. -/
  A : ℝ
  /-- Positivity of the constant. -/
  pos : 0 < A
  /-- Pointwise state, increment, dissipation and space-time graph estimates. -/
  bounds : ∀ n, (∀ i, ‖(s n).x i‖ ^ 2 ≤ A) ∧
    (∑ i ∈ Finset.range (s n).N, ‖(s n).x (i+1) - (s n).x i‖ ^ 2) ≤ A ∧
    (s n).τ * ∑ i ∈ Finset.range (s n).N, (s n).cost i ≤ A ∧
    (s n).τ * ∑ i ∈ Finset.range (s n).N,
      (‖(s n).u i‖ ^ 2 + ‖(s n).u (i+1)‖ ^ 2 + ‖(s n).y i‖ ^ 2) ≤ A

/-- For positive final time, the existence assumptions and finite initial local energy
suffice for a family of vanishing-step trajectories. -/
theorem family (m : Model p) (hq : p.ExistenceHypotheses q) (hT : 0 < T)
    (z : X p.Ω) (hz : m.Finite z) : Nonempty (Family m T z) := by
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hp (n) : 0 < ε n := by unfold ε; positivity
  have hε (n) : ε n ≤ 1 := (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).2 (by simp)
  have hl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨A, ha, h⟩ := estimates m hq T (m.energy z + 1)
  have aux (n : ℕ) : ∃ s : Flow m T, s.τ ≤ ε n ∧ s.R = n ∧ ‖s.x 0 - z‖ < ε n ∧
      |m.energy (s.x 0) - m.energy z| < ε n ∧ s.τ * ‖s.u 0‖ ^ 2 ≤ 1 := by
    obtain ⟨u, hu, hx, he⟩ := m.approximate z hz (hp n)
    have lim := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop T
    have lim' : Tendsto (fun k : ℕ => T / k * ‖u‖ ^ 2) atTop (𝓝 0) := by
      simpa using lim.mul_const (‖u‖ ^ 2)
    obtain ⟨k, hk, ht, hu'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((lim.eventually (gt_mem_nhds (hp n))).and (lim'.eventually (gt_mem_nhds one_pos)))).exists
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    obtain ⟨s, -, hτ, hr, h₀⟩ := iterations m hq k (div_pos hT hk')
      (mul_div_cancel₀ T hk'.ne') (Nat.cast_nonneg n) u hu
    refine ⟨s, hτ.trans_le ht.le, hr, ?_, ?_, ?_⟩
    · rw [Flow.x, h₀]; exact hx
    · rw [Flow.x, h₀]; exact he
    · rw [hτ, h₀]; exact hu'.le
  choose s hτ hr hx he hu using aux
  refine ⟨⟨s, squeeze_zero (fun n => (s n).pos.le) hτ hl, ?_, ?_, ?_, A, ha, ?_⟩⟩
  · simpa only [hr] using (tendsto_natCast_atTop_atTop (R := ℝ))
  · exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hx n).le) hl)
  · exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (he n).le) hl)
  · exact fun n => h _ (by linarith [(abs_lt.1 (he n)).2, hε n]) (hu n)

/-! ## Uniform absolute continuity of the reaction weights -/

/-- The old first component used to evaluate the mobilities and proliferation coefficient. -/
def Flow.phase (s : Flow m T) := s.sample fun i x => s.x i x 0

/-- Clipped reaction weight on each time cell. -/
def Flow.rate (s : Flow m T) := s.sample fun i => clip p s.R (s.x i)

private theorem power_bound (a : ℝ) {b : ℝ} (hb : 0 < b) :
    |a| ^ (10 / 3 : ℝ) ≤ b * a ^ 2 + b⁻¹ ^ 2 * a ^ 6 := by
  let r := |a| ^ (4 / 3 : ℝ)
  have h₂ : |a| ^ (10 / 3 : ℝ) = r * a ^ 2 := by
    rw [show (10 / 3 : ℝ) = 4 / 3 + 2 by norm_num, Real.rpow_add_of_nonneg (abs_nonneg _)
      (by norm_num) (by norm_num), Real.rpow_two, sq_abs]
  have h₆ : |a| ^ (10 / 3 : ℝ) * r ^ 2 = a ^ 6 := by
    unfold r
    rw [← Real.rpow_mul_natCast (abs_nonneg a), ← Real.rpow_add_of_nonneg (abs_nonneg a)
      (by norm_num) (by norm_num),
      show (10 / 3 : ℝ) + 4 / 3 * (↑(2 : ℕ) : ℝ) = ↑(6 : ℕ) by norm_num,
      Real.rpow_natCast, (show Even 6 by decide).pow_abs]
  rcases le_total r b with h | h
  · rw [h₂]
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [inv_pow, le_inv_mul_iff₀ (by positivity), mul_comm, ← h₆]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le h 2) (by positivity)

private theorem space_moment {Ω : Set (E 3)} (hΩ : IsBoundedC2Domain Ω) :
    ∃ C > (0 : ℝ), ∀ (v : V Ω) (f : E 3 → ℝ), ⇑(value Ω v) =ᵐ[volume.restrict Ω] f →
      IntegrableOn (fun x => |f x| ^ (10 / 3 : ℝ)) Ω ∧
      (∫ x in Ω, |f x| ^ (10 / 3 : ℝ)) ≤ (1 + ‖v‖ ^ 2) * (‖value Ω v‖ ^ 2 + C) := by
  obtain ⟨C, hc, h⟩ := sixth hΩ
  refine ⟨C, hc, fun v f hf => ?_⟩
  let b := 1 + ‖v‖ ^ 2
  have hb : 0 < b := by unfold b; positivity
  have hi := ((Lp.memLp _).ae_eq hf).integrable_sq
  have hj : IntegrableOn (fun x => f x ^ 6) Ω := (h v).1.congr (hf.pow_const 6)
  have hg : IntegrableOn (fun x => b * f x ^ 2 + b⁻¹ ^ 2 * f x ^ 6) Ω :=
    (hi.const_mul b).add (hj.const_mul _)
  have hl (x) := power_bound (f x) hb
  have hm : AEStronglyMeasurable (fun x => |f x| ^ (10 / 3 : ℝ)) (volume.restrict Ω) :=
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 10 / 3)).comp continuous_abs
      ).comp_aestronglyMeasurable ((Lp.memLp _).ae_eq hf).aestronglyMeasurable
  have hu := hg.mono' hm (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hl x)
  refine ⟨hu, (integral_mono hu hg hl).trans ?_⟩
  have h₂ : (∫ x in Ω, f x ^ 2) = ‖value Ω v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, pairing hf hf]; simp only [sq]
  have h₆ : (∫ x in Ω, f x ^ 6) ≤ C * b ^ 3 := by
    have e : (fun x => f x ^ 6) =ᵐ[volume.restrict Ω] fun x => value Ω v x ^ 6 :=
      (hf.pow_const 6).symm
    rw [integral_congr_ae e]
    refine (h v).2.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    rw [show 6 = 2 * 3 by decide, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) _
  rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul,
    h₂, mul_add]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left h₆ (sq_nonneg b⁻¹)).trans_eq ?_)
  change _ = b * C
  field_simp

private theorem subcritical (hq : p.ExistenceHypotheses q) {ε : ℝ} (he : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ a, p.P a ≤ C + ε * |a| ^ (10 / 3 : ℝ) := by
  obtain ⟨c, hc, h⟩ := hq.source_growth
  have hq' := hq.exponent
  obtain ⟨M, hm, hl⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_rpow_neg_atTop (sub_pos.2 hq'.2)).eventually (gt_mem_nhds (div_pos he hc)))).exists
  refine ⟨c * (1 + M ^ q), by positivity, fun a => (h a).2.trans ?_⟩
  rcases le_total |a| M with ha | ha
  · exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (Real.rpow_le_rpow (abs_nonneg _) ha (zero_le_one.trans hq'.1))) hc.le).trans
      (le_add_of_nonneg_right (by positivity))
  · have hlo : |a| ^ (q - 10 / 3) ≤ ε / c := by
      rw [← neg_sub]
      exact (Real.rpow_le_rpow_of_nonpos hm ha (neg_nonpos.2 (sub_nonneg.2 hq'.2.le))).trans hl.le
    have hp := hm.trans_le ha
    rw [Real.rpow_sub hp, div_le_div_iff₀ (Real.rpow_pos_of_pos hp _) hc] at hlo
    linarith only [hlo, mul_nonneg hc.le (Real.rpow_nonneg hm.le q)]

namespace Family

variable {z : X p.Ω} (F : Family m T z)

/-- The old phase is bounded uniformly in `L^(10/3)` on the space-time cylinder. -/
theorem moment : ∃ C > (0 : ℝ), ∀ n,
    Integrable (fun w => |(F.s n).phase w| ^ (10 / 3 : ℝ)) (cylinder p.Ω T) ∧
    (∫ w, |(F.s n).phase w| ^ (10 / 3 : ℝ) ∂cylinder p.Ω T) ≤ C := by
  obtain ⟨C, hc, h⟩ := space_moment m.dom
  have ha := F.pos
  refine ⟨(|T| + F.A) * (F.A + C), by positivity, fun n => ?_⟩
  let s := F.s n
  let f (i : ℕ) (x : E 3) := |s.x i x 0| ^ (10 / 3 : ℝ)
  have rep (i) : ⇑(value p.Ω (s.u i 0)) =ᵐ[volume.restrict p.Ω] fun x => s.x i x 0 :=
    (inclusion_ae (s.u i)).mono fun _ hx => (hx 0).symm
  have hi (i) : IntegrableOn (f i) p.Ω := (h _ _ (rep i)).1
  obtain ⟨hint, he⟩ := s.sample_sum hi s.N
  rw [s.grid] at hint he
  refine ⟨hint, he.trans_le ?_⟩
  let G (i : ℕ) := ‖s.u i‖ ^ 2 + ‖s.u (i+1)‖ ^ 2 + ‖s.y i‖ ^ 2
  have hu (i) : (∫ x in p.Ω, f i x) ≤ (1 + G i) * (F.A + C) := by
    have hl : ‖value p.Ω (s.u i 0)‖ ^ 2 ≤ F.A := by
      have e : coord p.Ω 0 (s.x i) = value p.Ω (s.u i 0) :=
        Lp.ext ((coord_ae 0 (s.x i)).trans (rep i).symm)
      have hb : ‖s.x i‖ ^ 2 ≤ F.A := (F.bounds n).1 i
      rw [norm_pair, e] at hb
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans hb
    have hg : ‖s.u i 0‖ ^ 2 ≤ G i := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (s.u i) 0) 2).trans ?_
      unfold G; linarith only [sq_nonneg ‖s.u (i+1)‖, sq_nonneg ‖s.y i‖]
    exact (h _ _ (rep i)).2.trans (mul_le_mul (add_le_add le_rfl hg) (add_le_add hl le_rfl)
      (by positivity) (by unfold G; positivity))
  have hb : s.τ * ∑ i ∈ Finset.range s.N, G i ≤ F.A := (F.bounds n).2.2.2
  have hl := Finset.sum_le_sum (s := Finset.range s.N) fun i _ => hu i
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hl
  refine (mul_le_mul_of_nonneg_left hl s.pos.le).trans ?_
  rw [← mul_assoc, mul_add s.τ, mul_comm s.τ (s.N : ℝ), s.grid]
  exact mul_le_mul_of_nonneg_right (add_le_add (le_abs_self _) hb) (by positivity)

/-- Under the existence hypotheses every clipped rate is nonnegative and integrable.
For every positive `ε` there is `C > 0` bounding its integral on any set by `C` times
the cylinder measure of that set plus `ε`, uniformly in the grid. -/
theorem rates (hq : p.ExistenceHypotheses q) :
    (∀ n, (∀ w, 0 ≤ (F.s n).rate w) ∧ Integrable (F.s n).rate (cylinder p.Ω T)) ∧
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n (D : Set (ℝ × E 3)),
      (∫ w in D, (F.s n).rate w ∂cylinder p.Ω T) ≤ C * (cylinder p.Ω T).real D + ε := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  obtain ⟨c, -, hc⟩ := hq.source_growth
  have hp (s : Flow m T) (w) : 0 ≤ s.rate w := le_min (hc _).1 s.cut
  have hi (s : Flow m T) : Integrable s.rate (cylinder p.Ω T) := by
    have hm : Measurable s.phase := s.sample_measurable fun i =>
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable.comp
        (Lp.stronglyMeasurable (s.x i)).measurable
    have hmeas : Measurable s.rate := (hq.source_continuous.measurable.comp hm).min measurable_const
    refine (integrable_const s.R).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (hp s w)]
    exact min_le_right _ _
  refine ⟨fun n => ⟨hp _, hi _⟩, fun ε he => ?_⟩
  obtain ⟨A, ha, h⟩ := F.moment
  obtain ⟨C, hC, hc'⟩ := subcritical hq (div_pos he ha)
  refine ⟨C, hC, fun n D => ?_⟩
  let g (w) := |(F.s n).phase w| ^ (10 / 3 : ℝ)
  have hg : Integrable g (cylinder p.Ω T) := (h n).1
  calc
    _ ≤ ∫ w in D, C + ε / A * g w ∂cylinder p.Ω T := integral_mono (hi _ |>.restrict)
      ((integrable_const _).add (hg.restrict.const_mul _)) fun w =>
        (min_le_left _ _).trans (hc' ((F.s n).phase w))
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (hg.restrict.const_mul _), integral_const_mul,
        setIntegral_const, smul_eq_mul, mul_comm _ C]
      have hle : (∫ w in D, g w ∂cylinder p.Ω T) ≤ A :=
        (setIntegral_le_integral hg (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)).trans
          (h n).2
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hle (div_pos he ha).le).trans_eq
        (div_mul_cancel₀ _ ha.ne'))

end Family

end Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Uniform
