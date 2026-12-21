/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.CompartmentKinetics
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Analysis.ODE.CompactIntervalDuhamel
import MathlibExt.Analysis.ODE.TimeStepping.EulerStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forced log-Gompertz dynamics

The concentration equation has a time-dependent input rate. In the discrete concentration
update the input is instead an amount per step, so its contribution is `U s / volume`,
not `h * U s / volume`. The log-population update uses the effective concentration above a
threshold, weighted by a time-dependent exponential for each drug and cell type.

## References

* T. Ajayi, S. Hosseinian, A. J. Schaefer and C. D. Fuller, “Combination Chemotherapy
  Optimization with Discrete Dosing”, *INFORMS Journal on Computing* 36 (2024), 434–455.
  https://doi.org/10.1287/ijoc.2022.0207. Equation and theorem numbers below refer to the
  authors' manuscript, https://arxiv.org/abs/2111.02000v1, §§2–3.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.LogGompertz

open Set Filter Topology

/-- Parameters of the forced log-Gompertz model shared by all profiles and scenarios:
compartment volume `V > 0`, elimination rates `ξ_d > 0`, real thresholds `c_{d,eff}`,
growth rate `Λ > 0`, potencies `η_{d,q} > 0` and resistance rates `ρ_{d,q} ≥ 0`.
Drugs are indexed by `D` and cell types by `Q`; initial values and capacities are supplied
separately on the log scale.

Source: T. Ajayi, S. Hosseinian, A. J. Schaefer and C. D. Fuller, *INFORMS Journal on Computing*
36 (2024), 434–455, https://doi.org/10.1287/ijoc.2022.0207; manuscript
https://arxiv.org/abs/2111.02000v1, §2, eqs. (1), (3) and (4), where the drugs and cell types form
finite sets; here neither index type need be finite. -/
structure Model (D Q : Type*) where
  /-- Effect-compartment volume `V` (the paper's `𝒱`). -/
  volume : ℝ
  /-- The compartment has positive volume: `0 < V`. -/
  volume_pos : 0 < volume
  /-- First-order elimination rate `ξ_d` for drug `d`. -/
  elim : D → ℝ
  /-- Each elimination rate satisfies `0 < ξ_d`. -/
  elim_pos : ∀ d, 0 < elim d
  /-- Concentration threshold `c_{d,eff}` for drug `d`, denoted `β_{d,eff}` in the manuscript. -/
  threshold : D → ℝ
  /-- The common Gompertz growth rate `Λ`. -/
  growth : ℝ
  /-- Growth has positive rate: `0 < Λ`. -/
  growth_pos : 0 < growth
  /-- Initial fractional-kill coefficient `η_{d,q}` for drug `d` and cell type `q`. -/
  potency : D → Q → ℝ
  /-- Every drug–cell-type coefficient satisfies `0 < η_{d,q}`. -/
  potency_pos : ∀ d q, 0 < potency d q
  /-- Rate `ρ_{d,q}` of exponential decay in the effectiveness of drug `d` on type `q`. -/
  resistance : D → Q → ℝ
  /-- Each decay rate satisfies `0 ≤ ρ_{d,q}`. -/
  resistance_nonneg : ∀ d q, 0 ≤ resistance d q

variable {D Q : Type*}

/-- Effective concentration of drug `d` at concentration `c`: `max 0 (c − threshold d)`.

Source: T. Ajayi, S. Hosseinian, A. J. Schaefer and C. D. Fuller, *INFORMS Journal on Computing*
36 (2024), 434–455, https://doi.org/10.1287/ijoc.2022.0207; manuscript
https://arxiv.org/abs/2111.02000v1, §2.3, the definition of `E_d(t)` after eq. (4). -/
noncomputable def Model.effective (m : Model D Q) (d : D) (c : ℝ) : ℝ := max 0 (c - m.threshold d)

/-- For cell type `q` at time `t` and effective concentrations `E`, the forcing is the finite
sum `F_q(t) = ∑ d, potency d q · exp(−resistance d q · t) · E d`.

Source: T. Ajayi, S. Hosseinian, A. J. Schaefer and C. D. Fuller, *INFORMS Journal on Computing*
36 (2024), 434–455, https://doi.org/10.1287/ijoc.2022.0207; manuscript
https://arxiv.org/abs/2111.02000v1, §2.3, the kill term of eq. (4) and of its
log-transformed form; §3, eq. (6d). -/
noncomputable def Model.forcing [Fintype D] (m : Model D Q) (q : Q) (t : ℝ) (E : D → ℝ) : ℝ :=
  ∑ d, m.potency d q * Real.exp (-m.resistance d q * t) * E d

/-- `SolvesOn T x₀ f x` means `x(0) = x₀` and `x′(t) = f(t, x(t))` at each `t ∈ [0,T]`.
The derivative is taken within `[0,T]`.

Source: derived here. -/
def SolvesOn (T x₀ : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (f t (x t)) (Icc 0 T) t

/-- The problem `x(0) = x₀`, `x′(t) = f(t, x(t))` within `[0,T]` has a solution `x`, and
every solution `y` of the same problem satisfies `y(t) = x(t)` for all `t ∈ [0,T]`.

Source: derived here. -/
def WellPosedOn (T x₀ : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ x, SolvesOn T x₀ f x ∧ ∀ y, SolvesOn T x₀ f y → EqOn y x (Icc 0 T)

private theorem affine_wellPosedOn {T : ℝ} (hT : 0 ≤ T) (a x₀ : ℝ) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Icc 0 T)) : WellPosedOn T x₀ (fun t x ↦ a * x + b t) := by
  let A := a • ContinuousLinearMap.id ℝ ℝ
  obtain ⟨_, _, hu, _, _, hz₀, hz, hzx, _⟩ := MathlibExt.Analysis.ODE.variation_of_constants_on_Icc
    A (ContinuousLinearMap.id ℝ ℝ) hT b hb x₀
  refine ⟨_, ?_, fun y hy ↦ (hu y hy.1 (fun _ t ht ↦ ?_)).trans hzx.symm⟩
  · refine ⟨hz₀, fun t ht ↦ ?_⟩
    simpa [A, max_eq_left ht.1, min_eq_left ht.2] using (hz t).hasDerivWithinAt (s := Icc 0 T)
  · simpa [A] using hy.2 t ht

/-- **Concentration and log-population initial value problems** (Theorems 1–2). Let `T ≥ 0`,
let the set of drugs be finite, and let every input rate `U_d` be continuous on `[0,T]`. Each
drug has a unique concentration on `[0,T]` satisfying `C_d(0) = 0` and
`C′_d(t) = −ξ_d C_d(t) + U_d(t)/V`. For any family of such concentrations, set
`E_d(t) = max 0 (C_d(t) − threshold d)` and `F_q(t) = ∑ d, η_{d,q} exp(−ρ_{d,q} t) E_d(t)`.
For every cell type `q`, initial value `initial q` and log-capacity `capacity q`, the problem
`P_q(0) = initial q`, `P′_q(t) = Λ (capacity q − P_q(t)) − F_q(t)` has a unique solution on
`[0,T]`. Derivatives are taken within `[0,T]`, both uniqueness statements concern only the
interval, and input rates may be signed.

Source: T. Ajayi, S. Hosseinian, A. J. Schaefer and C. D. Fuller, *INFORMS Journal on Computing*
36 (2024), 434–455, https://doi.org/10.1287/ijoc.2022.0207; manuscript
https://arxiv.org/abs/2111.02000v1, §3.3, Theorems 1–2 for eqs. (6b)–(6e), with proofs in
Appendix B. -/
theorem Model.wellPosed [Fintype D] (m : Model D Q) {T : ℝ} (hT : 0 ≤ T) (U : D → ℝ → ℝ)
    (hU : ∀ d, ContinuousOn (U d) (Icc 0 T)) (initial capacity : Q → ℝ) :
    (∀ d, WellPosedOn T 0 (fun t c ↦ -m.elim d * c + U d t / m.volume)) ∧
    ∀ C : D → ℝ → ℝ, (∀ d, SolvesOn T 0 (fun t c ↦ -m.elim d * c + U d t / m.volume) (C d)) →
      ∀ q, WellPosedOn T (initial q) (fun t p ↦ m.growth * (capacity q - p) -
        m.forcing q t (fun d ↦ m.effective d (C d t))) := by
  constructor
  · exact fun d ↦ affine_wellPosedOn hT _ _ ((hU d).div_const _)
  · intro C hC q
    have hc (d : D) : ContinuousOn (C d) (Icc 0 T) := fun t ht ↦
      ((hC d).2 t ht).continuousWithinAt
    let F := fun t ↦ m.forcing q t (fun d ↦ m.effective d (C d t))
    have hF : ContinuousOn F (Icc 0 T) := by
      unfold F Model.forcing Model.effective
      fun_prop
    have rhs (t p : ℝ) : m.growth * (capacity q - p) - F t =
        -m.growth * p + (m.growth * capacity q - F t) := by ring
    change WellPosedOn T _ (fun t p ↦ m.growth * (capacity q - p) - F t)
    simp only [rhs]
    exact affine_wellPosedOn hT _ _ (continuousOn_const.sub hF)

open MathlibExt.Biology.Biophysics.CompartmentKinetics in
/-- For every `T` and constant input rate `R`, let `C` be the one-compartment curve
`CompartmentKinetics.concentration` with clearance `elim d * volume`, volume `volume` and
initial amount zero. Then `C(0) = 0` and `C′(t) = −elim d · C(t) + R / volume` within
`[0,T]`.

Source: derived here. -/
theorem Model.solvesOn_concentration (m : Model D Q) (d : D) (R T : ℝ) :
    SolvesOn T 0 (fun _ c ↦ -m.elim d * c + R / m.volume)
      (concentration (m.elim d * m.volume) m.volume R 0) := by
  have hk : elimRate (m.elim d * m.volume) m.volume = m.elim d := by
    simp [elimRate, m.volume_pos.ne']
  constructor
  · simp [concentration]
  · intro t _
    unfold concentration
    rw [hk]
    have hd := ((hasDerivAt_amount (m.elim d) R 0 t).div_const m.volume).hasDerivWithinAt
      (s := Icc 0 T)
    convert hd using 1
    ring

/-- Euler concentration (equation (12b)) with elimination rate `ξ`, volume `V` and step `h`:
`c(0) = c₀` and `c(s+1) = c(s) − h ξ c(s) + U(s)/V`, where `U(s)` is the amount delivered in
step `s`, not a rate.

Source: T. Ajayi, S. Hosseinian, A. J. Schaefer and C. D. Fuller, *INFORMS Journal on Computing*
36 (2024), 434–455, https://doi.org/10.1287/ijoc.2022.0207; manuscript
https://arxiv.org/abs/2111.02000v1, §3.1, eqs. (7) and (12b)–(12c), which start from `c₀ = 0`. -/
noncomputable def concentrationEuler (ξ V h : ℝ) (U : ℕ → ℝ) (c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | s + 1 =>
    let c := concentrationEuler ξ V h U c₀ s
    c - h * ξ * c + U s / V

/-- Euler log-population (equation (15d)) with growth rate `Λ` and step `h`: `p(0) = p₀` and
`p(s+1) = p(s) + h (Λ (pCap − p(s)) − F(s))`, where `pCap` is the fixed log-capacity and
`F(s)` is the forcing applied in step `s`.

Source: T. Ajayi, S. Hosseinian, A. J. Schaefer and C. D. Fuller, *INFORMS Journal on Computing*
36 (2024), 434–455, https://doi.org/10.1287/ijoc.2022.0207; manuscript
https://arxiv.org/abs/2111.02000v1, §3.2, eq. (15d), and the difference equation of
Theorem 4 in §3.3. -/
noncomputable def logEuler (Λ h pCap : ℝ) (F : ℕ → ℝ) (p₀ : ℝ) : ℕ → ℝ
  | 0 => p₀
  | s + 1 =>
    let p := logEuler Λ h pCap F p₀ s
    p + h * (Λ * (pCap - p) - F s)

/-- For a family of trajectories `x(z,n)` indexed by a real `z`, stability means
`∀ z, ∃ M, ∀ n, |x(z,n)| ≤ M` and `x(z,n) − x(w,n) → 0` as `n → ∞` for all `z, w`.

Source: derived here. -/
def Stable (x : ℝ → ℕ → ℝ) : Prop :=
  (∀ z, ∃ M, ∀ n, |x z n| ≤ M) ∧ ∀ z w, Tendsto (fun n ↦ x z n - x w n) atTop (𝓝 0)

private theorem forced_stable {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (hstep : h < 2 / a)
    {b : ℕ → ℝ} {B : ℝ} (hb : ∀ n, |b n| ≤ B) {x : ℝ → ℕ → ℝ}
    (hx₀ : ∀ z, x z 0 = z) (hx : ∀ z n, x z (n + 1) = (1 - h * a) * x z n + b n) :
    Stable x := by
  let r := 1 - h * a
  have decay (z : ℝ) : Tendsto (fun n : ℕ ↦ r ^ n * z) atTop (𝓝 0) := by
    have e := MathlibExt.Analysis.ODE.TimeStepping.scalarEuler_real_tendsto_zero_iff
      (neg_neg_of_pos ha) hh
    simpa [r, sub_eq_add_neg] using (e.mpr (by simpa [abs_of_pos ha] using hstep) z)
  have hr : |r| < 1 := by
    rw [← Real.norm_eq_abs, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
    simpa using decay 1
  constructor
  · intro z
    let M := max |z| (B / (1 - |r|))
    have hM : B ≤ M * (1 - |r|) := (div_le_iff₀ (sub_pos.mpr hr)).mp (le_max_right ..)
    refine ⟨M, fun n ↦ ?_⟩
    induction n with
    | zero => rw [hx₀]; exact le_max_left ..
    | succ n ih =>
      rw [hx]
      calc |r * x z n + b n| ≤ |r| * |x z n| + |b n| := by rw [← abs_mul]; exact abs_add_le ..
           _ ≤ |r| * M + B := add_le_add (mul_le_mul_of_nonneg_left ih (abs_nonneg r)) (hb n)
           _ ≤ M := by linarith
  · intro z w
    apply (decay (z - w)).congr
    intro n
    induction n with
    | zero => simp [hx₀]
    | succ n ih =>
      rw [hx, hx, pow_succ', mul_assoc, ih]
      change r * (x z n - x w n) = r * x z n + b n - (r * x w n + b n)
      ring

/-- **Concentration stability** (Theorem 3). If the elimination rate satisfies `ξ > 0`, the
volume `V > 0`, the step `0 < h < 2/ξ`, and the per-step amounts satisfy `|U(s)| ≤ B` for
every `s`, then every Euler concentration trajectory is bounded. The difference between
trajectories with any two initial values and the same `U` tends to zero as the step index tends
to infinity.

Source: T. Ajayi, S. Hosseinian, A. J. Schaefer and C. D. Fuller, *INFORMS Journal on Computing*
36 (2024), 434–455, https://doi.org/10.1287/ijoc.2022.0207; manuscript
https://arxiv.org/abs/2111.02000v1, §3.3, Theorem 3, with proof in Appendix B; absolute stability is
read here as `Stable`. -/
theorem concentrationEuler_stable {ξ V h : ℝ} (hξ : 0 < ξ) (hV : 0 < V) (hh : 0 < h)
    (hstep : h < 2 / ξ) {U : ℕ → ℝ} {B : ℝ} (hU : ∀ s, |U s| ≤ B) :
    Stable (concentrationEuler ξ V h U) := by
  apply forced_stable hξ hh hstep (b := fun s ↦ U s / V) (B := B / V) _ (fun _ ↦ rfl)
  · intro z n
    let c := concentrationEuler ξ V h U z n
    change c - h * ξ * c + U n / V = (1 - h * ξ) * c + U n / V
    ring
  · intro n
    rw [abs_div, abs_of_pos hV]
    exact div_le_div_of_nonneg_right (hU n) hV.le

/-- **Log-population stability** (Theorem 4). If the growth rate satisfies `Λ > 0`, the step
`0 < h < 2/Λ`, and `|F(s)| ≤ B` for every `s`, then for any fixed log-capacity all Euler
log-population trajectories are bounded. With the same forcing and capacity, the difference
between trajectories from any two initial values tends to zero.

Source: T. Ajayi, S. Hosseinian, A. J. Schaefer and C. D. Fuller, *INFORMS Journal on Computing*
36 (2024), 434–455, https://doi.org/10.1287/ijoc.2022.0207; manuscript
https://arxiv.org/abs/2111.02000v1, §3.3, Theorem 4, with proof in Appendix B; absolute stability is
read here as `Stable`. -/
theorem logEuler_stable {Λ h : ℝ} (hΛ : 0 < Λ) (hh : 0 < h) (hstep : h < 2 / Λ)
    (pCap : ℝ) {F : ℕ → ℝ} {B : ℝ} (hF : ∀ s, |F s| ≤ B) : Stable (logEuler Λ h pCap F) := by
  apply forced_stable hΛ hh hstep (b := fun s ↦ h * (Λ * pCap - F s))
    (B := h * (|Λ * pCap| + B)) _ (fun _ ↦ rfl)
  · intro z n
    let p := logEuler Λ h pCap F z n
    change p + h * (Λ * (pCap - p) - F n) = (1 - h * Λ) * p + h * (Λ * pCap - F n)
    ring
  · intro n
    rw [abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add le_rfl (hF n))) hh.le

/-- Euler log-population of cell type `q` (equation (15d)) for step `h` and effective
concentrations `E(d,s)` at step `s`: `p(0) = initial q` and
`p(s+1) = p(s) + h (Λ (capacity q − p(s)) − F_q(s))`, with the forcing evaluated at the left
grid time `t = s · h`: `F_q(s) = ∑ d, η_{d,q} exp(−ρ_{d,q} s h) E(d,s)`. A scenario supplies
the initial values `initial` and the log-capacities `capacity`.

Source: T. Ajayi, S. Hosseinian, A. J. Schaefer and C. D. Fuller, *INFORMS Journal on Computing*
36 (2024), 434–455, https://doi.org/10.1287/ijoc.2022.0207; manuscript
https://arxiv.org/abs/2111.02000v1, §3.2, eq. (15d), with the grid times `t(s) = s h` of §3.1. -/
noncomputable def Model.logPopulation [Fintype D] (m : Model D Q) (h : ℝ)
    (initial capacity : Q → ℝ) (E : D → ℕ → ℝ) (q : Q) : ℕ → ℝ :=
  logEuler m.growth h (capacity q) (fun s ↦ m.forcing q (s * h) (fun d ↦ E d s)) (initial q)

/-- **Comparison of effective profiles** (Theorem 5). Let the step `h > 0` and the growth rate
`Λ` satisfy `Λ h ≤ 1`, and suppose `E₂(d,s) ≤ E₁(d,s)` for every drug `d` and every `s < S`.
In each scenario `k`, let `Pᵢ` be the log-population `Model.logPopulation` with step `h`,
profile `Eᵢ`, initial values `initial k` and log-capacities `capacity k`. Then
`P₁(q,S) ≤ P₂(q,S)` for every cell type `q`.

Source: T. Ajayi, S. Hosseinian, A. J. Schaefer and C. D. Fuller, *INFORMS Journal on Computing*
36 (2024), 434–455, https://doi.org/10.1287/ijoc.2022.0207; manuscript
https://arxiv.org/abs/2111.02000v1, §3.3, Theorem 5 for model (15), with proof in Appendix B. The
source also assumes feasible solutions and the order at `s = S`; this statement needs neither. -/
theorem Model.logPopulation_le_of_profile_le [Fintype D] (m : Model D Q) {K S : ℕ} {h : ℝ}
    (hh : 0 < h) (hstep : m.growth * h ≤ 1) (initial capacity : Fin K → Q → ℝ)
    {E₁ E₂ : D → ℕ → ℝ} (hE : ∀ d s, s < S → E₂ d s ≤ E₁ d s) (k : Fin K) (q : Q) :
    m.logPopulation h (initial k) (capacity k) E₁ q S ≤
      m.logPopulation h (initial k) (capacity k) E₂ q S := by
  let P := fun E ↦ m.logPopulation h (initial k) (capacity k) E q
  let F := fun (E : D → ℕ → ℝ) (s : ℕ) ↦ m.forcing q (s * h) (fun d ↦ E d s)
  have step (E : D → ℕ → ℝ) (s : ℕ) : P E (s + 1) =
      (1 - m.growth * h) * P E s + h * (m.growth * capacity k q - F E s) := by
    change P E s + h * (m.growth * (capacity k q - P E s) - F E s) = _
    ring
  change P E₁ S ≤ P E₂ S
  induction S with
  | zero => exact le_rfl
  | succ s ih =>
    have hP := ih (fun d i hi ↦ hE d i (Nat.lt_succ_of_lt hi))
    have hF : F E₂ s ≤ F E₁ s := by
      apply Finset.sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_left (hE d s (Nat.lt_succ_self s))
        (mul_nonneg (m.potency_pos d q).le (Real.exp_pos _).le)
    rw [step, step]
    exact add_le_add (mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hstep))
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hF _) hh.le)

end Domains.Biology.CancerGenomics.LogGompertz
