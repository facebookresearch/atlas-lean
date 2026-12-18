/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.Karma.Field
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Karma model with a positive applied current

The space-clamped Karma model (3.1) of Gonzalez Herrero, Kuehn and Tsaneva-Atanasova is
`E' = fastField M I n E`, `n' = ε (θ(E - 1) / n_B - n)`, with the rectifier `θ(x) = max x 0`,
`E* = 3/2` and `δ = 1/4`. For an applied current `I`, this file states the parts of the
source's Theorem 6 that are exact statements about the critical manifold and the equilibria on
the voltage axis:

* the critical manifold (3.9) on the strip `0 < E < 4`, in power form
  (`positiveCurrent_eq_zero_iff`);
* the layer Jacobian on it, (3.11), and the quadratic (3.12) whose roots (3.13) are the
  non-hyperbolic points (`deriv_fastField_of_eq_zero`, `nonhyperbolicQuadratic_eq`);
* the sign of the layer Jacobian for `I ≤ 4/9`, positive exactly between the two non-hyperbolic
  voltages (three branches when `0 < I < 4/9`; `deriv_fastField_signs`), and an attracting
  critical manifold for `4/9 < I < 4` (`deriv_fastField_neg`);
* the equilibria of (3.1) on the axis `n = 0`: two for `0 ≤ I < I₀`, one at `I = I₀`, none for
  `I > I₀`, where `I₀ = (12 √3 - 20) / 9` is the exact value of the source's `I₀ ≈ 0.08718`
  (`axisEquilibria`).

The source's qualitative global claims (candidate orbits, bistability, relaxation oscillations,
global stability on the strip), the equilibrium off the axis and its threshold `I₂`, and the
persistence of candidate orbits for `ε > 0` (its Theorem 7) are not stated here.

## References

* M. E. Gonzalez Herrero, C. Kuehn and K. Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes
  Excitability: Comparing Karma and FitzHugh–Nagumo", Bulletin of Mathematical Biology 83
  (2021) 88, equation (3.1), Theorem 6 with equations (3.9)–(3.13) and Remark 3,
  <https://doi.org/10.1007/s11538-021-00898-0>.
-/

namespace Domains.Biology.Biophysics.Karma

/-- **Slow field of the Karma model**: `slowField ε nB E n = ε (θ(E - 1) / n_B - n)`, the
right-hand side of the gate equation in (3.1) of Gonzalez Herrero et al. (2021), with the
rectifier `θ(x) = max x 0` that the source uses.

Source: M. E. Gonzalez Herrero, C. Kuehn and K. Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes
Excitability: Comparing Karma and FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
equation (3.1), https://doi.org/10.1007/s11538-021-00898-0. -/
@[expose] public noncomputable def slowField (ε nB E n : ℝ) : ℝ :=
  ε * (max (E - 1) 0 / nB - n)

/-- **The quadratic of the non-hyperbolic points**: `2 E² - (4 + 3 I) E + 8 I`, the source's
`2 E² - (1/δ + 3 I) E + 2 I / δ` (3.12) at `δ = 1/4`.

Source: M. E. Gonzalez Herrero, C. Kuehn and K. Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes
Excitability: Comparing Karma and FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
equation (3.12), https://doi.org/10.1007/s11538-021-00898-0. -/
@[expose] public noncomputable def nonhyperbolicQuadratic (I E : ℝ) : ℝ :=
  2 * E ^ 2 - (4 + 3 * I) * E + 8 * I

/-- **Lower non-hyperbolic voltage** `E₋(I) = ((4 + 3 I) - √((4 + 3 I)² - 64 I)) / 4` (3.13).
It is meaningful when `(4 + 3 I)² ≥ 64 I`; otherwise `√` gives `0`.

Source: M. E. Gonzalez Herrero, C. Kuehn and K. Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes
Excitability: Comparing Karma and FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
equation (3.13), https://doi.org/10.1007/s11538-021-00898-0. -/
@[expose] public noncomputable def lowerFoldVoltage (I : ℝ) : ℝ :=
  ((4 + 3 * I) - √((4 + 3 * I) ^ 2 - 64 * I)) / 4

/-- **Upper non-hyperbolic voltage** `E₊(I) = ((4 + 3 I) + √((4 + 3 I)² - 64 I)) / 4` (3.13).
It is meaningful when `(4 + 3 I)² ≥ 64 I`; otherwise `√` gives `0`.

Source: M. E. Gonzalez Herrero, C. Kuehn and K. Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes
Excitability: Comparing Karma and FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
equation (3.13), https://doi.org/10.1007/s11538-021-00898-0. -/
@[expose] public noncomputable def upperFoldVoltage (I : ℝ) : ℝ :=
  ((4 + 3 * I) + √((4 + 3 * I) ^ 2 - 64 * I)) / 4

/-- **The current that holds a voltage-axis point at rest**: `E - 3 E² + 3 E³ / 4`. On the axis
`n = 0` the fast field is `fastField M I 0 E = I - axisCurrent E` for `M > 0`.

Source: introduced here, for the voltage equation (3.1) of M. E. Gonzalez Herrero, C. Kuehn and K.
Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes Excitability: Comparing Karma and
FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
https://doi.org/10.1007/s11538-021-00898-0. -/
@[expose] public noncomputable def axisCurrent (E : ℝ) : ℝ :=
  E - 3 * E ^ 2 + 3 / 4 * E ^ 3

/-- **Voltage of the fold on the axis**: `(4 - 2 √3) / 3`, the critical point of
`axisCurrent` in `[0, 1]`, where the two equilibria on the voltage axis collide.

Source: introduced here, for the saddle-node bifurcation of Remark 3 of M. E. Gonzalez Herrero, C.
Kuehn and K. Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes Excitability: Comparing Karma and
FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
https://doi.org/10.1007/s11538-021-00898-0. -/
@[expose] public noncomputable def axisFoldVoltage : ℝ :=
  (4 - 2 * √3) / 3

/-- **The threshold current** `I₀ = (12 √3 - 20) / 9`, the source's `I₀ ≈ 0.08718`, at which the
two equilibria on the voltage axis collide and disappear.

Source: M. E. Gonzalez Herrero, C. Kuehn and K. Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes
Excitability: Comparing Karma and FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
Theorem 6 and Remark 3, which give `I₀ ≈ 0.08718`; the exact value is derived here,
https://doi.org/10.1007/s11538-021-00898-0. -/
@[expose] public noncomputable def axisFoldCurrent : ℝ :=
  (12 * √3 - 20) / 9

/-- **Equilibrium of (3.1) on the voltage axis** in the strip: `0 ≤ E < 4`, `n = 0`, and both
fields vanish at `(E, 0)`.

Source: introduced here, for the equilibria on the `E`-axis in Theorem 6 of M. E. Gonzalez Herrero,
C. Kuehn and K. Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes Excitability: Comparing Karma
and FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
https://doi.org/10.1007/s11538-021-00898-0. -/
@[expose] public def IsAxisEquilibrium (M : ℕ) (I ε nB E : ℝ) : Prop :=
  0 ≤ E ∧ E < 4 ∧ fastField M I 0 E = 0 ∧ slowField ε nB E 0 = 0

/-! ### The critical manifold and its branches -/

/-- **The ends of the strip are not on the critical manifold for `0 < I < 4`**: at `E = 0` the
fast field is `I`, and at `E = 4` it is `I - 4`.

Source: derived here, for the voltage equation (3.1) of M. E. Gonzalez Herrero, C. Kuehn and K.
Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes Excitability: Comparing Karma and
FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
https://doi.org/10.1007/s11538-021-00898-0. -/
public theorem fastField_zero_four (M : ℕ) (I n : ℝ) :
    fastField M I n 0 = I ∧ fastField M I n 4 = I - 4 := by
  constructor <;> simp [fastField]; ring

/-- **Critical manifold for a positive current** (3.9): for `0 < E < 4`, the fast field vanishes
if and only if `n ^ M = 3/2 - (E - I) / (2 E² (1 - E/4))`. The source writes `n` as the `M`-th
root of the right-hand side; the power form needs neither `n ≥ 0` nor `M > 0`.

Source: M. E. Gonzalez Herrero, C. Kuehn and K. Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes
Excitability: Comparing Karma and FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
Theorem 6, equation (3.9), https://doi.org/10.1007/s11538-021-00898-0. -/
public theorem positiveCurrent_eq_zero_iff {M : ℕ} {I n E : ℝ} (hE : 0 < E) (h4 : E < 4) :
    fastField M I n E = 0 ↔ n ^ M = 3 / 2 - (E - I) / (2 * E ^ 2 * (1 - E / 4)) := by
  have hA : 0 < 2 * E ^ 2 * (1 - E / 4) := by
    have : 0 < 1 - E / 4 := by linarith
    positivity
  have key : n ^ M = 3 / 2 - (E - I) / (2 * E ^ 2 * (1 - E / 4)) ↔
      (E - I) / (2 * E ^ 2 * (1 - E / 4)) = 3 / 2 - n ^ M :=
    ⟨fun h => by linarith, fun h => by linarith⟩
  rw [key, div_eq_iff hA.ne']
  unfold fastField
  constructor <;> intro h <;> linear_combination -h

/-- **Layer Jacobian on the critical manifold** (3.11)–(3.12): at a point `0 < E < 4` of the
critical manifold, the voltage derivative of the fast field is
`-1 + (E - I) (2 - 3E/4) / (E (1 - E/4))`, which equals
`-(2 E² - (4 + 3 I) E + 8 I) / (E (4 - E))`.

Source: M. E. Gonzalez Herrero, C. Kuehn and K. Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes
Excitability: Comparing Karma and FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
Theorem 6, equations (3.11) and (3.12), https://doi.org/10.1007/s11538-021-00898-0. -/
public theorem deriv_fastField_of_eq_zero {M : ℕ} {I n E : ℝ} (hE : 0 < E) (h4 : E < 4)
    (h : fastField M I n E = 0) :
    deriv (fastField M I n) E = -1 + (E - I) * (2 - 3 * E / 4) / (E * (1 - E / 4)) ∧
      deriv (fastField M I n) E = -nonhyperbolicQuadratic I E / (E * (4 - E)) := by
  have hroot := (positiveCurrent_eq_zero_iff hE h4).mp h
  rw [(hasDerivAt_fastField_voltage M I n E).deriv, hroot]
  have h1 : 1 - E / 4 ≠ 0 := by linarith
  have h2 : 4 - E ≠ 0 := by linarith
  have h3 : E ≠ 0 := hE.ne'
  unfold nonhyperbolicQuadratic
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **The radicand of the non-hyperbolic voltages**: for every real `I`,
`(4 + 3 I)² - 64 I ≥ 0` exactly when `I ≤ 4/9` or `I ≥ 4`. The left side is the expression under
the square root in (3.13).

Source: derived here, for the voltages (3.13) of M. E. Gonzalez Herrero, C. Kuehn and K.
Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes Excitability: Comparing Karma and
FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
https://doi.org/10.1007/s11538-021-00898-0. -/
public theorem nonhyperbolic_discriminant_nonneg_iff (I : ℝ) :
    0 ≤ (4 + 3 * I) ^ 2 - 64 * I ↔ I ≤ 4 / 9 ∨ 4 ≤ I := by
  have hd : (4 + 3 * I) ^ 2 - 64 * I = (9 * I - 4) * (I - 4) := by ring
  rw [hd]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [hc.1, hc.2]
  · rintro (h | h) <;> nlinarith

/-- **The non-hyperbolic points** (3.13): when `(4 + 3 I)² - 64 I ≥ 0`, the quadratic factors as
`2 (E - E₋(I)) (E - E₊(I))`, with `E₋(I) ≤ E₊(I)`.

Source: M. E. Gonzalez Herrero, C. Kuehn and K. Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes
Excitability: Comparing Karma and FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
Theorem 6, equation (3.13), https://doi.org/10.1007/s11538-021-00898-0. -/
public theorem nonhyperbolicQuadratic_eq {I : ℝ} (hI : 0 ≤ (4 + 3 * I) ^ 2 - 64 * I) (E : ℝ) :
    nonhyperbolicQuadratic I E = 2 * (E - lowerFoldVoltage I) * (E - upperFoldVoltage I) ∧
      lowerFoldVoltage I ≤ upperFoldVoltage I := by
  have hs := Real.sq_sqrt hI
  have hpos := Real.sqrt_nonneg ((4 + 3 * I) ^ 2 - 64 * I)
  refine ⟨?_, ?_⟩
  · unfold nonhyperbolicQuadratic lowerFoldVoltage upperFoldVoltage
    linear_combination (1 / 8) * hs
  · unfold lowerFoldVoltage upperFoldVoltage
    linarith

/-- **Sign of the layer Jacobian on the critical manifold for `I ≤ 4/9`**: at a point
`0 < E < 4` of the critical manifold, the voltage derivative of the fast field is positive (a
repelling point) exactly when `E₋(I) < E < E₊(I)`, zero exactly at `E₋(I)` and `E₊(I)`, and
negative (attracting) exactly when `E < E₋(I)` or `E₊(I) < E`.

Source: M. E. Gonzalez Herrero, C. Kuehn and K. Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes
Excitability: Comparing Karma and FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
Theorem 6 and the sketch of its proof (three branches for `0 < I < I₁ = 4/9`),
https://doi.org/10.1007/s11538-021-00898-0; the cases `I ≤ 0` and `I = 4/9` are derived here. -/
public theorem deriv_fastField_signs {M : ℕ} {I n E : ℝ} (hI : I ≤ 4 / 9) (hE : 0 < E)
    (h4 : E < 4) (h : fastField M I n E = 0) :
    (0 < deriv (fastField M I n) E ↔ lowerFoldVoltage I < E ∧ E < upperFoldVoltage I) ∧
      (deriv (fastField M I n) E = 0 ↔ E = lowerFoldVoltage I ∨ E = upperFoldVoltage I) ∧
      (deriv (fastField M I n) E < 0 ↔ E < lowerFoldVoltage I ∨ upperFoldVoltage I < E) := by
  have hdisc : 0 ≤ (4 + 3 * I) ^ 2 - 64 * I :=
    (nonhyperbolic_discriminant_nonneg_iff I).2 (Or.inl hI)
  obtain ⟨hq, hle⟩ := nonhyperbolicQuadratic_eq hdisc E
  have hD : 0 < E * (4 - E) := mul_pos hE (by linarith)
  rw [(deriv_fastField_of_eq_zero hE h4 h).2, hq]
  set l := lowerFoldVoltage I
  set u := upperFoldVoltage I
  have hX : -(2 * (E - l) * (E - u)) / (E * (4 - E)) =
      -2 * ((E - l) * (E - u)) / (E * (4 - E)) := by ring
  rw [hX]
  set X := (E - l) * (E - u) with hXdef
  have hpos : 0 < -2 * X / (E * (4 - E)) ↔ X < 0 := by
    rw [lt_div_iff₀ hD]
    constructor <;> intro h0 <;> linarith
  have hneg : -2 * X / (E * (4 - E)) < 0 ↔ 0 < X := by
    rw [div_lt_iff₀ hD]
    constructor <;> intro h0 <;> linarith
  have hzero : -2 * X / (E * (4 - E)) = 0 ↔ X = 0 := by
    rw [div_eq_zero_iff]
    constructor
    · rintro (h0 | h0)
      · linarith
      · exact absurd h0 hD.ne'
    · intro h0
      left
      rw [h0]
      ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hpos, hXdef, mul_neg_iff]
    constructor
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact ⟨by linarith, by linarith⟩
      · exact absurd hle (by linarith)
    · rintro ⟨ha, hb⟩
      exact Or.inl ⟨by linarith, by linarith⟩
  · rw [hzero, hXdef, mul_eq_zero]
    constructor
    · rintro (h0 | h0)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (h0 | h0)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  · rw [hneg, hXdef, mul_pos_iff]
    constructor
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h0 | h0)
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩

/-- **The middle branch disappears for `4/9 < I < 4`**: the voltage derivative of the fast field
is negative at every point `0 < E < 4` of the critical manifold, so the critical manifold is
attracting on the whole open strip.

Source: M. E. Gonzalez Herrero, C. Kuehn and K. Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes
Excitability: Comparing Karma and FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
Theorem 6 (the case `I₁ < I`, with `I₁ = 4/9`), https://doi.org/10.1007/s11538-021-00898-0. -/
public theorem deriv_fastField_neg {M : ℕ} {I n E : ℝ} (hI : 4 / 9 < I) (hI4 : I < 4)
    (hE : 0 < E) (h4 : E < 4) (h : fastField M I n E = 0) :
    deriv (fastField M I n) E < 0 := by
  have hD : 0 < E * (4 - E) := mul_pos hE (by linarith)
  rw [(deriv_fastField_of_eq_zero hE h4 h).2]
  have hq : 0 < nonhyperbolicQuadratic I E := by
    unfold nonhyperbolicQuadratic
    nlinarith [sq_nonneg (E - (4 + 3 * I) / 4), mul_pos (by linarith : (0 : ℝ) < 9 * I - 4)
      (by linarith : (0 : ℝ) < 4 - I)]
  exact div_neg_of_neg_of_pos (by linarith) hD

/-! ### Equilibria on the voltage axis -/

private theorem sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem sqrt3_bounds : 3 / 2 < √3 ∧ √3 < 2 := by
  have h := sqrt3_sq
  have h0 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

/-- **The axis fold**: `axisCurrent` takes the value `I₀ = (12 √3 - 20) / 9` at
`E_c = (4 - 2 √3) / 3`, with `0 < E_c < 1` and `0 < I₀`, and
`axisCurrent E - I₀ = 3/4 (E - E_c)² (E - (4 + 4 √3) / 3)`.

Source: derived here, for the Karma model (3.1) of M. E. Gonzalez Herrero, C. Kuehn and K.
Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes Excitability: Comparing Karma and
FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
https://doi.org/10.1007/s11538-021-00898-0. -/
public theorem axisFold_spec :
    axisCurrent axisFoldVoltage = axisFoldCurrent ∧ 0 < axisFoldVoltage ∧ axisFoldVoltage < 1 ∧
      0 < axisFoldCurrent ∧
      ∀ E, axisCurrent E - axisFoldCurrent =
        3 / 4 * (E - axisFoldVoltage) ^ 2 * (E - (4 + 4 * √3) / 3) := by
  have hs := sqrt3_sq
  obtain ⟨hlo, hhi⟩ := sqrt3_bounds
  refine ⟨?_, ?_, ?_, ?_, fun E => ?_⟩
  · unfold axisCurrent axisFoldVoltage axisFoldCurrent
    linear_combination (-2 * √3 / 9) * hs
  · unfold axisFoldVoltage; linarith
  · unfold axisFoldVoltage; linarith
  · unfold axisFoldCurrent; nlinarith
  · unfold axisCurrent axisFoldVoltage axisFoldCurrent
    linear_combination (E + (4 * √3 - 12) / 9) * hs

/-- **The fold voltage is the lower non-hyperbolic voltage at the threshold current**:
`E₋(I₀) = E_c`.

Source: derived here, for the Karma model (3.1) of M. E. Gonzalez Herrero, C. Kuehn and K.
Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes Excitability: Comparing Karma and
FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
https://doi.org/10.1007/s11538-021-00898-0. -/
public theorem lowerFoldVoltage_axisFoldCurrent :
    lowerFoldVoltage axisFoldCurrent = axisFoldVoltage := by
  have hs := sqrt3_sq
  obtain ⟨hlo, hhi⟩ := sqrt3_bounds
  unfold lowerFoldVoltage axisFoldCurrent axisFoldVoltage
  have hroot : √((4 + 3 * ((12 * √3 - 20) / 9)) ^ 2 - 64 * ((12 * √3 - 20) / 9)) =
      (20 * √3 - 24) / 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by linarith)]
    linear_combination (256 / 9 : ℝ) * hs
  rw [hroot]
  ring

private theorem hasDerivAt_axisCurrent (x : ℝ) :
    HasDerivAt axisCurrent (1 - 6 * x + 9 / 4 * x ^ 2) x := by
  have h1 := (hasDerivAt_pow 2 x).const_mul 3
  have h2 := (hasDerivAt_pow 3 x).const_mul (3 / 4)
  have h := ((hasDerivAt_id x).sub h1).add h2
  convert h using 1
  · funext y
    simp [axisCurrent]
  · simp
    ring

private theorem axisCurrent_strictMonoOn :
    StrictMonoOn axisCurrent (Set.Icc 0 axisFoldVoltage) := by
  obtain ⟨hlo, hhi⟩ := sqrt3_bounds
  have hs := sqrt3_sq
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (hasDerivAt_axisCurrent x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_axisCurrent x).deriv]
  have hfac : 1 - 6 * x + 9 / 4 * x ^ 2 =
      9 / 4 * (x - axisFoldVoltage) * (x - (4 + 2 * √3) / 3) := by
    unfold axisFoldVoltage
    linear_combination hs
  rw [hfac]
  have h1 : x - axisFoldVoltage < 0 := by linarith [hx.2]
  have h2 : x - (4 + 2 * √3) / 3 < 0 := by
    have : axisFoldVoltage < 1 := by unfold axisFoldVoltage; linarith
    linarith [hx.2]
  nlinarith [mul_pos_of_neg_of_neg h1 h2]

private theorem axisCurrent_strictAntiOn :
    StrictAntiOn axisCurrent (Set.Icc axisFoldVoltage 1) := by
  obtain ⟨hlo, hhi⟩ := sqrt3_bounds
  have hs := sqrt3_sq
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x _ => (hasDerivAt_axisCurrent x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_axisCurrent x).deriv]
  have hfac : 1 - 6 * x + 9 / 4 * x ^ 2 =
      9 / 4 * (x - axisFoldVoltage) * (x - (4 + 2 * √3) / 3) := by
    unfold axisFoldVoltage
    linear_combination hs
  rw [hfac]
  have h1 : 0 < x - axisFoldVoltage := by linarith [hx.1]
  have h2 : x - (4 + 2 * √3) / 3 < 0 := by linarith [hx.2]
  nlinarith [mul_neg_of_pos_of_neg h1 h2]

/-- **Equilibria on the voltage axis are the zeros of `axisCurrent - I` in `[0, 1]`**: for
`M > 0`, `ε ≠ 0` and `n_B > 0`, `(E, 0)` is an equilibrium of (3.1) in the strip exactly when
`0 ≤ E ≤ 1` and `axisCurrent E = I`; for `E > 1` the gate field `ε (E - 1) / n_B` does not
vanish.

Source: derived here, for the Karma model (3.1) of M. E. Gonzalez Herrero, C. Kuehn and K.
Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes Excitability: Comparing Karma and
FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
https://doi.org/10.1007/s11538-021-00898-0. -/
public theorem isAxisEquilibrium_iff {M : ℕ} (hM : 0 < M) {I ε nB E : ℝ} (hε : ε ≠ 0)
    (hnB : 0 < nB) :
    IsAxisEquilibrium M I ε nB E ↔ 0 ≤ E ∧ E ≤ 1 ∧ axisCurrent E = I := by
  have hfast : fastField M I 0 E = I - axisCurrent E := by
    simp [fastField, axisCurrent, zero_pow hM.ne']
    ring
  have hslow : slowField ε nB E 0 = 0 ↔ E ≤ 1 := by
    simp only [slowField, sub_zero, mul_eq_zero, hε, false_or, div_eq_zero_iff, hnB.ne',
      or_false]
    constructor
    · intro h
      by_contra hc
      have : max (E - 1) 0 = E - 1 := max_eq_left (by linarith)
      rw [this] at h
      linarith
    · intro h
      exact max_eq_right (by linarith)
  unfold IsAxisEquilibrium
  rw [hfast, hslow]
  constructor
  · rintro ⟨h0, -, h1, h2⟩
    exact ⟨h0, h2, by linarith⟩
  · rintro ⟨h0, h2, h1⟩
    exact ⟨h0, by linarith, by linarith, h2⟩

/-- **The gate field below threshold**: for `E < 1` the gate field `ε (θ(E - 1) / n_B - n)` has
voltage derivative `0` and gate derivative `-ε`, the second row `(0, -ε)` of the Jacobian of
(3.1) at `(E, n)`.

Source: derived here, for the Karma model (3.1) of M. E. Gonzalez Herrero, C. Kuehn and K.
Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes Excitability: Comparing Karma and
FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
https://doi.org/10.1007/s11538-021-00898-0. -/
public theorem hasDerivAt_slowField {E : ℝ} (ε nB : ℝ) (hE : E < 1) (n : ℝ) :
    HasDerivAt (fun E' => slowField ε nB E' n) 0 E ∧
      HasDerivAt (fun n' => slowField ε nB E n') (-ε) n := by
  constructor
  · refine (hasDerivAt_const E (ε * (0 / nB - n))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hE] with x hx
    simp only [slowField]
    rw [max_eq_right (by simp at hx; linarith)]
  · have h := ((hasDerivAt_id n).const_sub (max (E - 1) 0 / nB)).const_mul ε
    convert h using 1
    · funext y
      simp [slowField]
    · ring

/-- **Equilibria on the voltage axis** (Theorem 6 and Remark 3): let `M > 0`, `ε ≠ 0`,
`n_B > 0` and `I₀ = (12 √3 - 20) / 9`, `E_c = (4 - 2 √3) / 3`.

* For `0 ≤ I < I₀` there are exactly two equilibria of (3.1) on the axis `n = 0` in the strip,
  at voltages `0 ≤ E_l < E_c < E_u < 1`; the voltage derivative of the fast field is negative at
  `E_l` and positive at `E_u` (for `ε > 0`, with the gate row of `hasDerivAt_slowField`, the
  source's stable node and saddle on the `E`-axis).
* At `I = I₀` the only one is at `E_c`, where that derivative vanishes.
* For `I > I₀` there is none.

Source: M. E. Gonzalez Herrero, C. Kuehn and K. Tsaneva-Atanasova, "Reduced Models of Cardiomyocytes
Excitability: Comparing Karma and FitzHugh–Nagumo", Bulletin of Mathematical Biology 83 (2021) 88,
Theorem 6 (the equilibria on the `E`-axis for `I < I₀`) and Remark 3 (their collision at `I₀`),
https://doi.org/10.1007/s11538-021-00898-0; the exact values of `I₀` and `E_c` and the proofs are
given here. -/
public theorem axisEquilibria {M : ℕ} (hM : 0 < M) {I ε nB : ℝ} (hε : ε ≠ 0) (hnB : 0 < nB) :
    (0 ≤ I → I < axisFoldCurrent → ∃ El Eu : ℝ, 0 ≤ El ∧ El < axisFoldVoltage ∧
        axisFoldVoltage < Eu ∧ Eu < 1 ∧
        (∀ E, IsAxisEquilibrium M I ε nB E ↔ E = El ∨ E = Eu) ∧
        deriv (fastField M I 0) El < 0 ∧ 0 < deriv (fastField M I 0) Eu) ∧
      (I = axisFoldCurrent → (∀ E, IsAxisEquilibrium M I ε nB E ↔ E = axisFoldVoltage) ∧
        deriv (fastField M I 0) axisFoldVoltage = 0) ∧
      (axisFoldCurrent < I → ∀ E, ¬ IsAxisEquilibrium M I ε nB E) := by
  obtain ⟨hval, hc0, hc1, hI0, hfac⟩ := axisFold_spec
  obtain ⟨hlo, hhi⟩ := sqrt3_bounds
  have hs := sqrt3_sq
  have hderiv : ∀ x, deriv (fastField M I 0) x = -(1 - 6 * x + 9 / 4 * x ^ 2) := by
    intro x
    rw [(hasDerivAt_fastField_voltage M I 0 x).deriv, zero_pow hM.ne']
    ring
  have hfacd : ∀ x, 1 - 6 * x + 9 / 4 * x ^ 2 =
      9 / 4 * (x - axisFoldVoltage) * (x - (4 + 2 * √3) / 3) := by
    intro x
    unfold axisFoldVoltage
    linear_combination hs
  have hw : 1 < (4 + 4 * √3) / 3 := by linarith
  -- below the fold voltage on `[0, 1]`, `axisCurrent ≤ I₀`, with equality only at `E_c`
  have hle : ∀ E, E ≤ 1 → axisCurrent E ≤ axisFoldCurrent := by
    intro E hE
    have := hfac E
    nlinarith [sq_nonneg (E - axisFoldVoltage)]
  have hcont : Continuous axisCurrent := by unfold axisCurrent; fun_prop
  refine ⟨fun hI hlt => ?_, fun hI => ?_, fun hI E hE => ?_⟩
  · -- two equilibria
    have h0 : axisCurrent 0 = 0 := by simp [axisCurrent]
    have h1 : axisCurrent 1 = -5 / 4 := by norm_num [axisCurrent]
    obtain ⟨El, hElm, hElv⟩ : ∃ El ∈ Set.Icc 0 axisFoldVoltage, axisCurrent El = I :=
      intermediate_value_Icc hc0.le hcont.continuousOn ⟨by linarith, by linarith⟩
    obtain ⟨Eu, hEum, hEuv⟩ : ∃ Eu ∈ Set.Icc axisFoldVoltage 1, axisCurrent Eu = I :=
      intermediate_value_Icc' hc1.le hcont.continuousOn ⟨by linarith, by linarith⟩
    have hElc : El < axisFoldVoltage := lt_of_le_of_ne hElm.2 (fun h => by
      rw [h, hval] at hElv; linarith)
    have hEuc : axisFoldVoltage < Eu := lt_of_le_of_ne hEum.1 (fun h => by
      rw [← h, hval] at hEuv; linarith)
    have hEu1 : Eu < 1 := lt_of_le_of_ne hEum.2 (fun h => by
      rw [h, h1] at hEuv; linarith)
    refine ⟨El, Eu, hElm.1, hElc, hEuc, hEu1, fun E => ?_, ?_, ?_⟩
    · rw [isAxisEquilibrium_iff hM hε hnB]
      constructor
      · rintro ⟨hE0, hE1, hEv⟩
        rcases le_total E axisFoldVoltage with hEc | hEc
        · left
          exact axisCurrent_strictMonoOn.injOn ⟨hE0, hEc⟩ hElm (hEv.trans hElv.symm)
        · right
          exact axisCurrent_strictAntiOn.injOn ⟨hEc, hE1⟩ hEum (hEv.trans hEuv.symm)
      · rintro (rfl | rfl)
        · exact ⟨hElm.1, by linarith, hElv⟩
        · exact ⟨by linarith, hEum.2, hEuv⟩
    · rw [hderiv, hfacd]
      have h2 : El - (4 + 2 * √3) / 3 < 0 := by linarith
      nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hElc) h2]
    · rw [hderiv, hfacd]
      have h2 : Eu - (4 + 2 * √3) / 3 < 0 := by linarith
      nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hEuc) h2]
  · -- the fold
    subst hI
    refine ⟨fun E => ?_, ?_⟩
    · rw [isAxisEquilibrium_iff hM hε hnB]
      constructor
      · rintro ⟨hE0, hE1, hEv⟩
        have h := hfac E
        rw [hEv, sub_self] at h
        have hw' : E - (4 + 4 * √3) / 3 ≠ 0 := by linarith
        have : (E - axisFoldVoltage) ^ 2 = 0 := by
          rcases mul_eq_zero.mp h.symm with h' | h'
          · rcases mul_eq_zero.mp h' with h'' | h''
            · norm_num at h''
            · exact h''
          · exact absurd h' hw'
        have h2 : E - axisFoldVoltage = 0 := (pow_eq_zero_iff two_ne_zero).mp this
        linarith
      · rintro rfl
        exact ⟨hc0.le, hc1.le, hval⟩
    · rw [hderiv, hfacd]
      ring
  · rw [isAxisEquilibrium_iff hM hε hnB] at hE
    obtain ⟨-, hE1, hEv⟩ := hE
    have := hle E hE1
    linarith

end Domains.Biology.Biophysics.Karma
