/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Minimal model of heart period and vagal tone

The solution predicate of the minimal model of heart period and integrated cardiac vagal tone of
Ben-Tal, Shamailov and Paton, with the respiratory gate, the sigmoidal baroreflex and its
linearization at normal mean arterial pressure.
-/

@[expose] public section

namespace WantedExt.Biology.HeartPeriodVagalToneWanted

/-- A prescribed two-level square wave with positive period and nonzero durations of both
levels. The phase, duty cycle and levels remain unspecified by the model. -/
def IsSquareWave (A : ℝ → ℝ) : Prop :=
  ∃ period duration phase low high : ℝ,
    0 < period ∧ 0 < duration ∧ duration < period ∧ low ≠ high ∧
      ∀ t : ℝ, A t =
        if Int.fract ((t - phase) / period) < duration / period then high else low

/-- **Mean arterial pressure in the minimal heart-period model.**
Mean arterial pressure `V_c * R_s / T_L` for stroke volume `V_c`, systemic resistance `R_s` and
heart-beat period `T_L` (a quotient with zero denominator is taken as 0). Ben-Tal, Shamailov and
Paton (2014), Section 3, take MAP = V_c R_s / T_L. -/
noncomputable def meanArterialPressure (V_c R_s T_L : ℝ) : ℝ :=
  V_c * R_s / T_L

/-- Respiratory gating function `1 / (1 + exp (a * qA))` of the airflow–respiratory-signal product
`qA`, with slope constant `a` (Ben-Tal, Shamailov and Paton 2014, Eq. (3)). -/
noncomputable def respiratoryGate (a qA : ℝ) : ℝ :=
  Real.sigmoid (-(a * qA))

/-- Sigmoidal baroreflex `1 / (1 + exp (γ * (V_c * R_s / T_L - δ))) - 1 / 2`, where
`V_c * R_s / T_L` is the mean arterial pressure (taken as 0 when `T_L = 0`): Eq. (4) of Ben-Tal,
Shamailov and Paton (2014) with `k₃ = 1/2`, the value of their Table 3. -/
noncomputable def sigmoidBaroreflex (γ δ V_c R_s T_L : ℝ) : ℝ :=
  Real.sigmoid (-(γ * (meanArterialPressure V_c R_s T_L - δ))) - 1 / 2

/-- Linear baroreflex `γ * δ ^ 2 / 4 * (T_L / (V_c * R_s) - 1 / δ)` (a quotient with zero
denominator is taken as 0): Eq. (5) of Ben-Tal, Shamailov and Paton (2014), their linearization of
the sigmoidal baroreflex about `T_L = V_c * R_s / δ`. -/
noncomputable def linearBaroreflex (γ δ V_c R_s T_L : ℝ) : ℝ :=
  γ * δ ^ 2 / 4 * (T_L / (V_c * R_s) - 1 / δ)

/-- Select the linearized baroreflex when `linearized` is true, otherwise the sigmoid. -/
noncomputable def baroreflex (linearized : Bool) (γ δ V_c R_s T_L : ℝ) : ℝ :=
  if linearized then linearBaroreflex γ δ V_c R_s T_L
  else sigmoidBaroreflex γ δ V_c R_s T_L

/-- **Minimal model of heart period and integrated cardiac vagal tone.** The requested data
are a solution predicate with the displayed characterization, for either baroreflex choice.
The rate of change of the heart period `T_L` is `-S₁ * (T_L - T_L0) + c₀ * C_VN - S_M`, with
intrinsic period `T_L0`, vagal input `c₀ * C_VN` and constant sympathetic drive `S_M`. The rate of
change of the integrated vagal signal `C_VN` is
`-S₂ * (C_VN - C_VN0) - c₁ * A + c₂ * (k₂ - V_A) + c₃ * G(q * A) * B_R(T_L)`, with baseline central
activity `C_VN0` and respiratory, lung-volume and gated baroreflex inputs. All scalar parameters
are constant in time.

The prescribed square wave `A`, lung volume `V_A`, and airflow `q` are external inputs;
`V_A` and `q` are arbitrary given functions; in the source they come from an earlier open-loop lung
and gas-exchange model with breathing prescribed. The phase, duty cycle
and two levels of `A` are left free. State trajectories are continuous on the time domain
`I`, and the two ODEs hold at its interior points where `A` is continuous, so no derivative
through a square-wave switch is required. This is the piecewise classical interpretation
of the displayed equations.

The restrictions `V_c > 0`, `R_s > 0`, `δ > 0`, and `T_L > 0` belong to the page, rather than
being additional claims of the source. No sign restriction is imposed on the other
constants. The sigmoid subtracts `k₃ = 1/2`, giving zero baroreflex at normal mean arterial
pressure `δ`. Its derivative at `T_L = V_c * R_s / δ` is `γ * δ² / (4 * V_c * R_s)`;
the displayed linear alternative is its first-order approximation at that point.

Source: A. Ben-Tal, S. S. Shamailov and J. F. Paton, "Central regulation of heart rate and
the appearance of respiratory sinus arrhythmia: New insights from mathematical modeling",
Mathematical Biosciences 255 (2014), 71–82, https://doi.org/10.1016/j.mbs.2014.06.015;
accepted manuscript https://pmc.ncbi.nlm.nih.gov/articles/PMC4146737/, Section 3,
Equations (1)–(5), and Table 3 (`k₃ = 0.5`). -/
public def minimalModel
    (S₁ S₂ c₀ c₁ c₂ c₃ k₂ a γ δ V_c R_s T_L0 C_VN0 S_M : ℝ)
    (hV_c : 0 < V_c) (hR_s : 0 < R_s) (hδ : 0 < δ)
    (linearized : Bool) (A V_A q : ℝ → ℝ) (I : Set ℝ) :
    { isSolution : (ℝ → ℝ) → (ℝ → ℝ) → Prop //
      (∀ T_L C_VN : ℝ → ℝ, isSolution T_L C_VN ↔
        IsSquareWave A ∧
        (∀ t ∈ I, 0 < T_L t) ∧
        ContinuousOn T_L I ∧ ContinuousOn C_VN I ∧
        ∀ t ∈ interior I, ContinuousAt A t →
          HasDerivAt T_L
            (-S₁ * (T_L t - T_L0) + c₀ * C_VN t - S_M) t ∧
          HasDerivAt C_VN
            (-S₂ * (C_VN t - C_VN0) - c₁ * A t + c₂ * (k₂ - V_A t) +
              c₃ * respiratoryGate a (q t * A t) *
                baroreflex linearized γ δ V_c R_s (T_L t)) t) ∧
      (∀ x : ℝ, respiratoryGate a x = 1 / (1 + Real.exp (a * x))) ∧
      (∀ T : ℝ, 0 < T →
        sigmoidBaroreflex γ δ V_c R_s T =
          1 / (1 + Real.exp (γ * (V_c * R_s / T - δ))) - 1 / 2) ∧
      meanArterialPressure V_c R_s (V_c * R_s / δ) = δ ∧
      sigmoidBaroreflex γ δ V_c R_s (V_c * R_s / δ) = 0 ∧
      HasDerivAt (sigmoidBaroreflex γ δ V_c R_s)
        (γ * δ ^ 2 / (4 * (V_c * R_s))) (V_c * R_s / δ) ∧
      (∀ T : ℝ, linearBaroreflex γ δ V_c R_s T =
        sigmoidBaroreflex γ δ V_c R_s (V_c * R_s / δ) +
          (γ * δ ^ 2 / (4 * (V_c * R_s))) * (T - V_c * R_s / δ)) } :=
  have hmap : meanArterialPressure V_c R_s (V_c * R_s / δ) = δ := by
    rw [meanArterialPressure]
    field_simp
  have hzero : sigmoidBaroreflex γ δ V_c R_s (V_c * R_s / δ) = 0 := by
    rw [sigmoidBaroreflex, hmap, sub_self, mul_zero, neg_zero, Real.sigmoid_zero]
    norm_num
  ⟨fun T_L C_VN =>
      IsSquareWave A ∧
        (∀ t ∈ I, 0 < T_L t) ∧
        ContinuousOn T_L I ∧ ContinuousOn C_VN I ∧
        ∀ t ∈ interior I, ContinuousAt A t →
          HasDerivAt T_L
            (-S₁ * (T_L t - T_L0) + c₀ * C_VN t - S_M) t ∧
          HasDerivAt C_VN
            (-S₂ * (C_VN t - C_VN0) - c₁ * A t + c₂ * (k₂ - V_A t) +
              c₃ * respiratoryGate a (q t * A t) *
                baroreflex linearized γ δ V_c R_s (T_L t)) t,
    fun _ _ => Iff.rfl,
    fun x => by rw [respiratoryGate, Real.sigmoid_def, neg_neg, one_div],
    fun T _ => by
      simp only [sigmoidBaroreflex, Real.sigmoid_def, neg_neg, one_div, meanArterialPressure],
    hmap,
    hzero,
    by
      have hc : 0 < V_c * R_s := mul_pos hV_c hR_s
      set c := V_c * R_s with hc_def
      have hT : c / δ ≠ 0 := (div_pos hc hδ).ne'
      have hu : HasDerivAt (fun T => -(γ * (c / T - δ))) (γ * c / (c / δ) ^ 2) (c / δ) := by
        have h1 : HasDerivAt (fun T => c / T) (-(c / (c / δ) ^ 2)) (c / δ) := by
          have := (hasDerivAt_inv hT).const_mul c
          simpa [div_eq_mul_inv, neg_div, mul_neg] using this
        have h2 := ((h1.sub_const δ).const_mul γ).neg
        convert h2 using 1
        ring
      have hval : -(γ * (c / (c / δ) - δ)) = 0 := by
        field_simp
        ring
      have hs := (Real.hasDerivAt_sigmoid (-(γ * (c / (c / δ) - δ)))).comp (c / δ) hu
      rw [hval, Real.sigmoid_zero] at hs
      have hs2 := hs.sub_const (1 / 2 : ℝ)
      convert hs2 using 1
      · funext T
        simp [sigmoidBaroreflex, meanArterialPressure, Function.comp, hc_def]
      · field_simp
        ring,
    fun T => by
      rw [hzero, zero_add, linearBaroreflex]
      have hc : V_c * R_s ≠ 0 := (mul_pos hV_c hR_s).ne'
      field_simp⟩

/-- **Linear sinusoidally modulated reduction of the heart-period model.** At time $t$ the
rates of heart period $x=T_L$ and vagal tone $y=C_{VN}$ are $-S_1(x-x_0)+b_1 y$ and
$-S_2(y-y_0)-b_2 x-d\sin(\omega t)$, respectively. Here $x_0=T_{L0}-S_M/S_1$, $b_1=c_0$,
$y_0=C_{VN0}+c_2 k_2/S_2-c_3\gamma\delta/(4S_2)$ and $b_2=-c_3\gamma\delta^2/(4V_c R_s)$.
The pair agrees with the rates using the ungated linear baroreflex and a sinusoid in place of
the respiratory inputs. The real constants satisfy $S_1,S_2\ne 0$ and $V_c,R_s,\delta>0$;
$d$ and $\gamma$ have no sign restriction. The model requires a positive frequency $\omega$
even though the rate formulas make sense at any frequency.

Source: A. Ben-Tal, S. S. Shamailov and J. F. Paton, "Central regulation of heart rate and the
appearance of respiratory sinus arrhythmia: New insights from mathematical modeling",
*Mathematical Biosciences* 255 (2014), 71–82, <https://doi.org/10.1016/j.mbs.2014.06.015>;
accepted author manuscript in PubMed Central (PMC4146737); section and equation numbers are
those of that manuscript: Section 4.1.4, Equations (6)–(7) (the simplified linear system, the
definitions of $x$, $y$, $x_0$, $b_1$, $y_0$ and $b_2$, "Note that $\gamma < 0$ and $b_2 > 0$",
and the description of the sinusoidal term). -/
noncomputable def sinusoidalReduction
    (S₁ S₂ c₀ c₂ c₃ k₂ γ δ V_c R_s T_L0 C_VN0 S_M d ω : ℝ)
    (hS₁ : S₁ ≠ 0) (hS₂ : S₂ ≠ 0) (hV_c : 0 < V_c) (hR_s : 0 < R_s) (hδ : 0 < δ)
    (_hω : 0 < ω) (t x y : ℝ) :
    { rates : ℝ × ℝ // rates = (-S₁ * (x - T_L0) + c₀ * y - S_M,
      -S₂ * (y - C_VN0) + c₂ * k₂ + c₃ * linearBaroreflex γ δ V_c R_s x - d * Real.sin (ω * t)) } :=
  -- The baroreflex identities in the minimal model are independent of its external inputs.
  let model := minimalModel S₁ S₂ c₀ 0 c₂ c₃ k₂ 0 γ δ V_c R_s T_L0 C_VN0 S_M
    hV_c hR_s hδ true 0 0 0 Set.univ
  let x₀ := T_L0 - S_M / S₁
  let b₁ := c₀
  let y₀ := C_VN0 + c₂ * k₂ / S₂ - c₃ * γ * δ / (4 * S₂)
  let b₂ := -c₃ * γ * δ ^ 2 / (4 * V_c * R_s)
  ⟨(-S₁ * (x - x₀) + b₁ * y, -S₂ * (y - y₀) - b₂ * x - d * Real.sin (ω * t)), by
    apply Prod.ext
    · dsimp [x₀, b₁]
      field_simp
      ring
    · obtain ⟨_, _, _, _, hzero, _, hlinear⟩ := model.property
      dsimp [y₀, b₂]
      rw [hlinear, hzero]
      field_simp
      ring⟩

end WantedExt.Biology.HeartPeriodVagalToneWanted
