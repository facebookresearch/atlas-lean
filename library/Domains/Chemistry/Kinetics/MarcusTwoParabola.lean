/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.Basic

/-!
# Marcus's two-parabola model of electron transfer

The model describes weakly coupled donor and acceptor states. Their diabatic free-energy surfaces
are translated quadratics in the solvent coordinate `q`; the crossing is between these surfaces,
not between the adiabatic energies of the coupled system.
The energy polynomials are defined on all reals. In the model, `k = m * ω₀ ^ 2` is the common
curvature, `ΔG` is the standard free energy change and `-ΔG` is the driving force.
For `0 < k` their minima are unique: `0` at `d_D` and `ΔG` at `d_A`, respectively. Evaluating
either surface at the other center costs `λ = k * (d_D - d_A) ^ 2 / 2` relative to its center.

In the physical regime `0 < k`, `d_D ≠ d_A`, this cost is positive. The curves cross exactly at
`(d_D + d_A) / 2 + ΔG / (k * (d_A - d_D))`. The barrier above the donor minimum is
`(λ + ΔG) ^ 2 / (4 * λ)`: it is `λ / 4` at self-exchange, decreases with driving force up to
`-ΔG = λ` (where it vanishes at `d_D`), and increases thereafter. These are statements about
free energies; no rate law is assumed.

Source:

- R. A. Marcus, “On the Theory of Oxidation-Reduction Reactions Involving Electron Transfer. I”,
  *J. Chem. Phys.* 24 (1956), 966–978. https://doi.org/10.1063/1.1742723
- R. A. Marcus, “Electron transfer reactions in chemistry: Theory and experiment” (Nobel lecture),
  *Rev. Mod. Phys.* 65 (1993), 599–610, Eq. (5b). https://doi.org/10.1103/RevModPhys.65.599
- A. Tokmakoff, *Time-Dependent Quantum Mechanics and Spectroscopy*, Chemistry LibreTexts,
  2025e edition, §19.4, “Marcus Theory for Electron Transfer”, Eqs. 19.4.2–19.4.5.
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.MarcusTwoParabola

/-- The donor free energy is `k * (q - d_D) ^ 2 / 2`, defined for all real values of the
curvature `k`, donor center `d_D`, and solvent coordinate `q`. -/
noncomputable def donorFreeEnergy (k d_D q : ℝ) : ℝ := (1 / 2) * k * (q - d_D) ^ 2

/-- The acceptor free energy is `k * (q - d_A) ^ 2 / 2 + ΔG`, defined for all real values of
the curvature `k`, acceptor center `d_A`, energy offset `ΔG`, and solvent coordinate `q`. -/
noncomputable def acceptorFreeEnergy (k d_A ΔG q : ℝ) : ℝ := (1 / 2) * k * (q - d_A) ^ 2 + ΔG

/-- The reorganization energy `λ` is `k * (d_D - d_A) ^ 2 / 2`, defined for all real values
of the curvature `k`, donor center `d_D`, and acceptor center `d_A`. -/
noncomputable def reorgEnergy (k d_D d_A : ℝ) : ℝ := (1 / 2) * k * (d_D - d_A) ^ 2

/-- For any real `d_D` and `q`, if `0 < k`, the donor energy is at least zero, with equality
exactly at `q = d_D`. This single-well minimum needs no assumption on an acceptor center. -/
theorem donorFreeEnergy_minimum {k : ℝ} (hk : 0 < k) (d_D q : ℝ) :
    0 ≤ donorFreeEnergy k d_D q ∧ (donorFreeEnergy k d_D q = 0 ↔ q = d_D) := by
  exact ⟨mul_nonneg (mul_pos (one_div_pos.mpr zero_lt_two) hk).le (sq_nonneg _), by
    simp [donorFreeEnergy, hk.ne', sub_eq_zero]⟩

/-- For any real `d_A`, `ΔG` and `q`, if `0 < k`, the acceptor energy is at least `ΔG`, with
equality exactly at `q = d_A`. This single-well minimum needs no donor center. -/
theorem acceptorFreeEnergy_minimum {k : ℝ} (hk : 0 < k) (d_A ΔG q : ℝ) :
    ΔG ≤ acceptorFreeEnergy k d_A ΔG q ∧ (acceptorFreeEnergy k d_A ΔG q = ΔG ↔ q = d_A) := by
  simpa only [acceptorFreeEnergy, donorFreeEnergy, le_add_iff_nonneg_left, add_eq_right] using
    donorFreeEnergy_minimum hk d_A q

/-- For all real `k`, centers, offset `ΔG` and coordinate `q`, shifting `q` by `d_A - d_D`
changes the donor polynomial into the acceptor one up to the vertical offset `ΔG`.
This translation identity does not require positive curvature or distinct centers. -/
theorem acceptorFreeEnergy_translate (k d_D d_A ΔG q : ℝ) :
    acceptorFreeEnergy k d_A ΔG (q + (d_A - d_D)) = donorFreeEnergy k d_D q + ΔG := by
  unfold acceptorFreeEnergy donorFreeEnergy
  ring1

/-- For all real parameters, the acceptor energy at `d_D` minus its value at `d_A` equals `λ`. -/
theorem acceptorFreeEnergy_sub_at_centers (k d_D d_A ΔG : ℝ) :
    acceptorFreeEnergy k d_A ΔG d_D - acceptorFreeEnergy k d_A ΔG d_A = reorgEnergy k d_D d_A := by
  simp [acceptorFreeEnergy, reorgEnergy]

/-- For all real parameters, the donor energy at `d_A` minus its value at `d_D` equals `λ`. -/
theorem donorFreeEnergy_sub_at_centers (k d_D d_A : ℝ) :
    donorFreeEnergy k d_D d_A - donorFreeEnergy k d_D d_D = reorgEnergy k d_D d_A := by
  unfold donorFreeEnergy reorgEnergy
  ring1

/-- The real polynomial `reorgEnergy k d_D d_A` is strictly positive when `0 < k` and
`d_D ≠ d_A`: displacing either well to the other equilibrium costs energy. -/
theorem reorgEnergy_pos {k d_D d_A : ℝ} (hk : 0 < k) (hd : d_D ≠ d_A) :
    0 < reorgEnergy k d_D d_A :=
  mul_pos (mul_pos (one_div_pos.mpr zero_lt_two) hk) (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))

/-- For real curvature `k`, centers `d_D`, `d_A`, and energy offset `ΔG`, the crossing coordinate
is defined as `(d_D + d_A) / 2 + ΔG / (k * (d_A - d_D))`. When `k = 0` or `d_D = d_A`,
the second term uses Lean's convention `x / 0 = 0`. -/
noncomputable def crossingCoord (k d_D d_A ΔG : ℝ) : ℝ :=
  (d_D + d_A) / 2 + ΔG / (k * (d_A - d_D))

/-- For `0 < k`, `d_D ≠ d_A` and arbitrary real `q`, `ΔG`, the two free energies at `q` are
equal exactly when `q` is `crossingCoord k d_D d_A ΔG`. -/
theorem freeEnergy_eq_iff {k d_D d_A : ℝ} (hk : 0 < k) (hd : d_D ≠ d_A) (ΔG q : ℝ) :
    donorFreeEnergy k d_D q = acceptorFreeEnergy k d_A ΔG q ↔ q = crossingCoord k d_D d_A ΔG := by
  unfold donorFreeEnergy acceptorFreeEnergy crossingCoord
  rw [← sub_eq_iff_eq_add' (a := q), eq_div_iff (mul_ne_zero hk.ne' (sub_ne_zero.mpr hd.symm)),
    ← sub_eq_iff_eq_add' (b := 1 / 2 * k * (q - d_A) ^ 2)]
  apply iff_of_eq
  congr 1
  ring1

/-- For `0 < k`, `d_D ≠ d_A` and any real `ΔG`, exactly one real coordinate gives equal donor
and acceptor energies. The witness is the physical crossing, not a root chosen by convention. -/
theorem existsUnique_crossing {k d_D d_A : ℝ} (hk : 0 < k) (hd : d_D ≠ d_A) (ΔG : ℝ) :
    ∃! q, donorFreeEnergy k d_D q = acceptorFreeEnergy k d_A ΔG q :=
  ⟨crossingCoord k d_D d_A ΔG, (freeEnergy_eq_iff hk hd ΔG _).2 rfl,
    fun q h ↦ (freeEnergy_eq_iff hk hd ΔG q).1 h⟩

/-- With `0 < k`, `d_D ≠ d_A` and any real `ΔG`, the crossing is the midpoint plus
`(ΔG / (2 * λ)) * (d_A - d_D)`, where `λ` is the positive reorganization energy. -/
theorem crossingCoord_eq_midpoint_add {k d_D d_A : ℝ} (hk : 0 < k) (hd : d_D ≠ d_A) (ΔG : ℝ) :
    crossingCoord k d_D d_A ΔG = (d_D + d_A) / 2 + ΔG / (2 * reorgEnergy k d_D d_A) *
      (d_A - d_D) := by
  unfold crossingCoord reorgEnergy
  congr 1
  field_simp [sub_ne_zero.mpr hd.symm, sub_ne_zero.mpr hd, hk.ne']
  ring1

/-- For real curvature `k`, centers `d_D`, `d_A`, and energy offset `ΔG`, the activation free
energy is `donorFreeEnergy k d_D (crossingCoord k d_D d_A ΔG) - donorFreeEnergy k d_D d_D`. -/
noncomputable def activationFreeEnergy (k d_D d_A ΔG : ℝ) : ℝ :=
  donorFreeEnergy k d_D (crossingCoord k d_D d_A ΔG) - donorFreeEnergy k d_D d_D

/-- For all real parameters, the donor polynomial vanishes at `d_D`, so its value at
`crossingCoord` equals `activationFreeEnergy`. Interpreting this value as the energy at a unique
physical crossing requires `0 < k` and `d_D ≠ d_A`. -/
theorem donorFreeEnergy_at_crossing (k d_D d_A ΔG : ℝ) :
    donorFreeEnergy k d_D (crossingCoord k d_D d_A ΔG) = activationFreeEnergy k d_D d_A ΔG := by
  simp [activationFreeEnergy, donorFreeEnergy]

/-- For `0 < k`, `d_D ≠ d_A` and any real `ΔG`, the barrier above the donor minimum at the
unique crossing is `(λ + ΔG) ^ 2 / (4 * λ)`, where `λ` is the positive reorganization energy. -/
theorem activationFreeEnergy_eq {k d_D d_A : ℝ} (hk : 0 < k) (hd : d_D ≠ d_A) (ΔG : ℝ) :
    activationFreeEnergy k d_D d_A ΔG =
      (reorgEnergy k d_D d_A + ΔG) ^ 2 / (4 * reorgEnergy k d_D d_A) := by
  rw [← donorFreeEnergy_at_crossing]
  unfold donorFreeEnergy crossingCoord reorgEnergy
  field_simp [sub_ne_zero.mpr hd.symm, sub_ne_zero.mpr hd, hk.ne']
  ring1

/-- With `0 < k`, `d_D ≠ d_A` and real offset `ΔG`, the barrier at the physical crossing is
also `λ / 4 * (1 + ΔG / λ) ^ 2`, where `λ` is the reorganization energy of these wells. -/
theorem activationFreeEnergy_eq_scaled {k d_D d_A : ℝ} (hk : 0 < k) (hd : d_D ≠ d_A) (ΔG : ℝ) :
    activationFreeEnergy k d_D d_A ΔG =
      reorgEnergy k d_D d_A / 4 * (1 + ΔG / reorgEnergy k d_D d_A) ^ 2 := by
  rw [activationFreeEnergy_eq hk hd]
  field_simp [(reorgEnergy_pos hk hd).ne']

/-- If `0 < k`, `d_D ≠ d_A` and `ΔG` is any real offset, the activation free energy above the
donor minimum is nonnegative. -/
theorem activationFreeEnergy_nonneg {k d_D d_A : ℝ} (hk : 0 < k) (hd : d_D ≠ d_A) (ΔG : ℝ) :
    0 ≤ activationFreeEnergy k d_D d_A ΔG := by
  rw [activationFreeEnergy_eq hk hd]
  exact div_nonneg (sq_nonneg _) (mul_pos (by norm_num) (reorgEnergy_pos hk hd)).le

/-- With `0 < k`, `d_D ≠ d_A` and any real `ΔG`, the physical barrier vanishes exactly when
`ΔG = -λ`, that is, when the driving force equals the reorganization energy. -/
theorem activationFreeEnergy_eq_zero_iff {k d_D d_A : ℝ} (hk : 0 < k) (hd : d_D ≠ d_A) (ΔG : ℝ) :
    activationFreeEnergy k d_D d_A ΔG = 0 ↔ ΔG = -reorgEnergy k d_D d_A := by
  rw [activationFreeEnergy_eq hk hd, div_eq_zero_iff, or_iff_left
    (mul_ne_zero (by norm_num) (reorgEnergy_pos hk hd).ne'), sq_eq_zero_iff, add_comm,
    add_eq_zero_iff_eq_neg]

/-- For `0 < k`, `d_D ≠ d_A` and any real `ΔG`, the unique crossing is at the donor equilibrium
`d_D` exactly when `ΔG = -λ`. In particular the activationless crossing is at the donor minimum. -/
theorem crossingCoord_eq_donor_iff {k d_D d_A : ℝ} (hk : 0 < k) (hd : d_D ≠ d_A) (ΔG : ℝ) :
    crossingCoord k d_D d_A ΔG = d_D ↔ ΔG = -reorgEnergy k d_D d_A := by
  rw [← (donorFreeEnergy_minimum hk d_D _).2, donorFreeEnergy_at_crossing,
    activationFreeEnergy_eq_zero_iff hk hd]

/-- At `ΔG = 0` (self-exchange), assuming `0 < k` and `d_D ≠ d_A`, the barrier above the donor
minimum is one quarter of the reorganization energy. -/
theorem activationFreeEnergy_selfExchange {k d_D d_A : ℝ} (hk : 0 < k) (hd : d_D ≠ d_A) :
    activationFreeEnergy k d_D d_A 0 = reorgEnergy k d_D d_A / 4 := by
  simp [activationFreeEnergy_eq_scaled hk hd]

/-- In the physical model `0 < k`, `d_D ≠ d_A`, increasing the driving force from `D₁` to `D₂`
with `D₁ < D₂ ≤ λ` strictly lowers the barrier: its value at `ΔG = -D₂` is less than at `-D₁`. -/
theorem activationFreeEnergy_normal {k d_D d_A D₁ D₂ : ℝ} (hk : 0 < k) (hd : d_D ≠ d_A)
    (h₁₂ : D₁ < D₂) (hn : D₂ ≤ reorgEnergy k d_D d_A) :
    activationFreeEnergy k d_D d_A (-D₂) < activationFreeEnergy k d_D d_A (-D₁) := by
  rw [activationFreeEnergy_eq hk hd, activationFreeEnergy_eq hk hd,
    div_lt_div_iff_of_pos_right (mul_pos (by norm_num) (reorgEnergy_pos hk hd))]
  simp only [← sub_eq_add_neg]
  exact (sq_lt_sq₀ (sub_nonneg.mpr hn) (sub_nonneg.mpr (h₁₂.le.trans hn))).2
    (sub_lt_sub_left h₁₂ _)

/-- In the physical model `0 < k`, `d_D ≠ d_A`, increasing the driving force from `D₁` to `D₂`
with `λ ≤ D₁ < D₂` strictly raises the barrier: its value at `ΔG = -D₁` is less than at `-D₂`. -/
theorem activationFreeEnergy_inverted {k d_D d_A D₁ D₂ : ℝ} (hk : 0 < k) (hd : d_D ≠ d_A)
    (hi : reorgEnergy k d_D d_A ≤ D₁) (h₁₂ : D₁ < D₂) :
    activationFreeEnergy k d_D d_A (-D₁) < activationFreeEnergy k d_D d_A (-D₂) := by
  rw [activationFreeEnergy_eq hk hd, activationFreeEnergy_eq hk hd,
    div_lt_div_iff_of_pos_right (mul_pos (by norm_num) (reorgEnergy_pos hk hd))]
  simp only [← sub_eq_add_neg]
  rw [← neg_sq (_ - D₁), ← neg_sq (_ - D₂), neg_sub, neg_sub]
  exact (sq_lt_sq₀ (sub_nonneg.mpr hi) (sub_nonneg.mpr (hi.trans h₁₂.le))).2
    (sub_lt_sub_right h₁₂ _)

/-- If `0 < k` and `d_D ≠ d_A`, the barrier strictly decreases with driving force `D = -ΔG`
on `D ≤ λ`. -/
theorem activationFreeEnergy_strictAntiOn {k d_D d_A : ℝ} (hk : 0 < k) (hd : d_D ≠ d_A) :
    StrictAntiOn (fun D ↦ activationFreeEnergy k d_D d_A (-D)) (Set.Iic (reorgEnergy k d_D d_A)) :=
  fun _ _ _ h₂ h₁₂ ↦ activationFreeEnergy_normal hk hd h₁₂ h₂

/-- If `0 < k` and `d_D ≠ d_A`, the barrier strictly increases with driving force `D = -ΔG`
on `λ ≤ D`. -/
theorem activationFreeEnergy_strictMonoOn {k d_D d_A : ℝ} (hk : 0 < k) (hd : d_D ≠ d_A) :
    StrictMonoOn (fun D ↦ activationFreeEnergy k d_D d_A (-D)) (Set.Ici (reorgEnergy k d_D d_A)) :=
  fun _ h₁ _ _ h₁₂ ↦ activationFreeEnergy_inverted hk hd h₁ h₁₂

end Domains.Chemistry.Kinetics.MarcusTwoParabola
