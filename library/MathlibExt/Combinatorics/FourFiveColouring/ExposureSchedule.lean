/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.ExposureBridge
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A reference schedule with constant graph-edge exposure. Counts are normalized by the
initial star degree to the power one (stars) or $3-j$ (grade $j$), not by a possibly zero
stratum trajectory. -/

@[expose] public section

namespace FourFiveColouring

namespace ExposureSchedule

/-- **Uncovered reference fraction.** For mesh width $\eta$ and integer time $i\geq0$, set
$u_i=(1-\eta)^i$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def u (η : ℝ) (t : ℕ) := (1 - η)^t

/-- **Hazard coefficient along the reference trajectory.** At time $i$, the reference hazard
coefficient is $\beta_i=8+3\ell u_i(1-u_i)^2$, with initial link density $\ell$ and uncovered
fraction $u_i$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def beta (ℓ η : ℝ) (t : ℕ) := 8 + 3 * ℓ * u η t * (1 - u η t)^2

/-- **Reference availability recurrence.** With hazard coefficient $\beta_i$ and mesh width
$\eta$, take $a_0=1$ and $a_{i+1}=a_i(1-\eta\beta_i)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def availability (ℓ η : ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => availability ℓ η t * (1 - η * beta ℓ η t)

/-- **Normalized star reference.** At time $i$, divide the reference availability $a_i$ by the
uncovered reference fraction $u_i$ to obtain $d_i=a_i/u_i$. The trajectory uses $u_i>0$; if
$u_i=0$, Lean's real division gives $d_i=0$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def star (ℓ η : ℝ) (t : ℕ) := availability ℓ η t / u η t

/-- **Reference count with no old labels.** For initial link density $\ell$ and availability
$a_i$, the normalized zero-old count is $\ell a_i^3$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def y₀ (ℓ η : ℝ) (t : ℕ) := ℓ * availability ℓ η t ^ 3
/-- **Reference count with one old label.** For initial link density $\ell$, uncovered reference
$u_i$ and availability $a_i$, the normalized one-old count is $3\ell(1-u_i)a_i^2$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def y₁ (ℓ η : ℝ) (t : ℕ) := 3 * ℓ * (1 - u η t) * availability ℓ η t ^ 2
/-- **Reference count with two old labels.** For initial link density $\ell$, uncovered reference
$u_i$ and availability $a_i$, the normalized two-old count is $3\ell(1-u_i)^2a_i$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def y₂ (ℓ η : ℝ) (t : ℕ) := 3 * ℓ * (1 - u η t)^2 * availability ℓ η t

/-- **Bounds on the reference hazard.** If $0\leq\ell\leq L$ and $0\leq\eta\leq1$, then
$8\leq\beta_t\leq8+3L$ at every integer time $t\geq0$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem beta_bounds {ℓ L η : ℝ} (hl : 0 ≤ ℓ) (hL : ℓ ≤ L) (hη : 0 ≤ η) (hη' : η ≤ 1) (t : ℕ) :
    8 ≤ beta ℓ η t ∧ beta ℓ η t ≤ 8 + 3 * L := by
  have hu : 0 ≤ u η t := pow_nonneg (sub_nonneg.mpr hη') _
  have hu' : u η t ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hη') (sub_le_self _ hη)
  have sq := pow_le_one₀ (n := 2) (sub_nonneg.mpr hu') (sub_le_self 1 hu)
  unfold beta
  constructor
  · linarith only [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hl) hu)
      (sq_nonneg (1 - u η t))]
  · have h := mul_le_of_le_one_right (mul_nonneg (by positivity : 0 ≤ 3*ℓ) hu) sq
    linarith only [h, mul_le_of_le_one_right (by positivity : 0 ≤ 3*ℓ) hu', hL]

/-- **Decomposition of the reference blockage rate.** For $\eta<1$ and any density $\ell$, the
star reference $d_t$ and two-old reference $y_{2,t}$ satisfy $\beta_t d_t=8d_t+y_{2,t}$ at each
time.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem hazard (ℓ η : ℝ) (hη : η < 1) (t : ℕ) :
    beta ℓ η t * star ℓ η t = 8 * star ℓ η t + y₂ ℓ η t := by
  have hu : 0 < u η t := pow_pos (sub_pos.mpr hη) _
  dsimp [beta, star, y₂]; field_simp [hu.ne']

private theorem exp_lower {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / 2) : Real.exp (-2*z) ≤ 1-z := by
  have e := Real.add_one_le_exp (2*z)
  have hp : 0 ≤ 1-z := by linarith
  rw [show -2*z = -(2*z) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left e hp
  nlinarith only [h, mul_nonneg hz (show 0 ≤ 1-2*z by linarith)]

/-- **Uniform floor over two windows.** If $0\leq\ell\leq L$, $0\leq\eta<1$ and
$\eta(8+3L)\leq1/2$, both availability and star reference are at least $\exp(-4m\eta(8+3L))$
through round $2m$, and the star reference is at most one.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem floor_bound {ℓ L η : ℝ} (hl : 0 ≤ ℓ) (hL : ℓ ≤ L) (hη : 0 ≤ η) (hη' : η < 1)
    (hs : η * (8 + 3 * L) ≤ 1 / 2) (m t : ℕ) (ht : t ≤ 2 * m) :
    let floor := Real.exp (-4 * (m : ℝ) * η * (8 + 3 * L))
    floor ≤ availability ℓ η t ∧ floor ≤ star ℓ η t ∧ star ℓ η t ≤ 1 := by
  intro floor
  let D := 8 + 3 * L
  have D₀ : 0 ≤ D := by dsimp [D]; linarith
  have base : Real.exp (-2 * (η * D)) ≤ 1 - η * D := exp_lower (mul_nonneg hη D₀) hs
  have au (i : ℕ) : Real.exp ((i : ℝ) * (-2 * (η * D))) ≤ availability ℓ η i ∧
      availability ℓ η i ≤ u η i := by
    induction i with
    | zero => simp [availability, u]
    | succ i ih =>
      have bound := beta_bounds hl hL hη hη'.le i
      have low : Real.exp (-2 * (η * D)) ≤ 1 - η * beta ℓ η i :=
        base.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left bound.2 hη) _)
      have hi : 1 - η * beta ℓ η i ≤ 1 - η := by
        have h := mul_le_mul_of_nonneg_left (show 1 ≤ beta ℓ η i by linarith only [bound.1]) hη
        linarith only [h]
      have eq : u η (i+1) = u η i * (1-η) := pow_succ ..
      rw [availability, eq, Nat.cast_succ, add_mul, one_mul, Real.exp_add]
      exact ⟨mul_le_mul ih.1 low (Real.exp_pos _).le ((Real.exp_pos _).le.trans ih.1),
        mul_le_mul ih.2 hi ((Real.exp_pos _).le.trans low) (pow_pos (sub_pos.mpr hη') _).le⟩
  have ord : (t : ℝ) ≤ 2 * m := by exact_mod_cast ht
  have before : floor ≤ Real.exp ((t : ℝ) * (-2 * (η * D))) := by
    dsimp [floor]; apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonpos_right ord (by nlinarith only [mul_nonneg hη D₀] : -2*(η*D) ≤ 0)
    dsimp [D] at h ⊢; linarith only [h]
  have av := before.trans (au t).1
  have pos : 0 < u η t := pow_pos (sub_pos.mpr hη') _
  refine ⟨av, (le_div_iff₀ pos).mpr ((mul_le_of_le_one_right (Real.exp_pos _).le
    (pow_le_one₀ (sub_pos.mpr hη').le (sub_le_self _ hη))).trans av), (div_le_iff₀ pos).mpr ?_⟩
  simpa only [one_mul] using (au t).2

end ExposureSchedule

attribute [inherit_doc ExposureSchedule.u] ExposureSchedule.u.eq_1

/-- **Successor reference availability.** With mesh width $\eta$ and reference hazard $\beta_t$,
the update is $a_{t+1}=a_t(1-\eta\beta_t)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application. -/
add_decl_doc ExposureSchedule.availability.eq_2

/-- **Initial reference availability.** For any initial density and mesh width the reference
availability at time zero is $a_0=1$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application. -/
add_decl_doc ExposureSchedule.availability.eq_1

attribute [inherit_doc ExposureSchedule.y₀] ExposureSchedule.y₀.eq_1
attribute [inherit_doc ExposureSchedule.y₂] ExposureSchedule.y₂.eq_1
attribute [inherit_doc ExposureSchedule.star] ExposureSchedule.star.eq_1
attribute [inherit_doc ExposureSchedule.y₁] ExposureSchedule.y₁.eq_1

end FourFiveColouring
