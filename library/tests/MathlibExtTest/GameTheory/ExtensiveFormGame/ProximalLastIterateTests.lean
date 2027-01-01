/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExtensiveFormGame.ProximalLastIterate
import MathlibExt.InformationTheory.Pinsker

/-!
**Tests of the proximal run in sequence form.** With one information set and no predecessor, the
plans are the mixed strategies and the weighted relative entropy is the usual one: this is the
case of a matrix game. A player who moves twice, the second time only after the second action,
has the plans whose second masses add up to the mass of that action. In matching pennies, the
run that stays at the uniform strategies satisfies the hypotheses of the convergence theorem,
which then identifies the uniform pair as the equilibrium with the largest supports. When one
action of the first player is better than the other against the only action of the second, every
run converges to the plan that plays it, whose other entry is `0`.

Source: derived here.
-/

namespace MathlibExtTest.GameTheory.ProximalLastIterate

open MathlibExt.GameTheory.ProximalLastIterate Finset Filter Topology Matrix

/-! ### One information set -/

-- One information set with two actions, and no predecessor.
private abbrev one : Unit → Option (Σ _ : Unit, Bool) := fun _ => none

theorem isPlan_one_iff (x : (Σ _ : Unit, Bool) → ℝ) :
    IsPlan one x ↔ (∀ s, 0 ≤ x s) ∧ x ⟨(), false⟩ + x ⟨(), true⟩ = 1 := by
  simp only [IsPlan, parMass, Fintype.sum_bool, Option.elim, and_congr_right_iff]
  intro _
  constructor
  · intro h
    linarith [h ()]
  · intro h _
    linarith

theorem seqKL_one (x x' : (Σ _ : Unit, Bool) → ℝ) :
    seqKL one (fun _ => 1) x x' = x ⟨(), false⟩ * Real.log (x ⟨(), false⟩ / x' ⟨(), false⟩) +
      x ⟨(), true⟩ * Real.log (x ⟨(), true⟩ / x' ⟨(), true⟩) := by
  simp [seqKL, parMass]
  ring

/-! ### Two information sets -/

-- The first information set is `false`; the second, `true`, follows the action `true` at the first.
private abbrev two : Bool → Option (Σ _ : Bool, Bool) := fun h =>
  if h then some ⟨false, true⟩ else none

theorem rank_two (h h' : Bool) (a : Bool) (hp : two h = some ⟨h', a⟩) :
    (if h' then 1 else 0) < (if h then 1 else 0) := by
  cases h <;> cases h' <;> simp_all [two]

theorem isPlan_two_iff (x : (Σ _ : Bool, Bool) → ℝ) :
    IsPlan two x ↔ (∀ s, 0 ≤ x s) ∧ x ⟨false, false⟩ + x ⟨false, true⟩ = 1 ∧
      x ⟨true, false⟩ + x ⟨true, true⟩ = x ⟨false, true⟩ := by
  simp only [IsPlan, parMass, two, Fintype.sum_bool, Bool.forall_bool, Option.elim,
    Bool.false_eq_true, ↓reduceIte, and_congr_right_iff]
  intro _
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

-- A plan that plays both actions with probability `1 / 2`, then `false` with probability `2 / 3`.
theorem isPlan_two_example :
    IsPlan two fun s => match s with
      | ⟨false, false⟩ => 1 / 2
      | ⟨false, true⟩ => 1 / 2
      | ⟨true, false⟩ => 1 / 3
      | ⟨true, true⟩ => 1 / 6 := by
  rw [isPlan_two_iff]
  refine ⟨fun s => ?_, by norm_num, by norm_num⟩
  rcases s with ⟨_ | _, _ | _⟩ <;> norm_num

-- The second masses must add up to the mass of the action that leads to them.
theorem not_isPlan_two :
    ¬ IsPlan two fun s => match s with
      | ⟨false, _⟩ => 1 / 2
      | ⟨true, _⟩ => 1 / 2 := by
  rw [isPlan_two_iff]
  norm_num

/-! ### Matching pennies -/

-- Matching pennies: the first player wins `1` when the actions match and loses `1` otherwise.
private def pennies : Matrix (Σ _ : Unit, Bool) (Σ _ : Unit, Bool) ℝ :=
  fun s t => if s.2 = t.2 then 1 else -1

-- The uniform strategy.
private noncomputable def unif : (Σ _ : Unit, Bool) → ℝ := fun _ => 1 / 2

private theorem isPlan_unif : IsPlan one unif := by
  rw [isPlan_one_iff]
  refine ⟨fun s => ?_, ?_⟩ <;> norm_num [unif]

private theorem pennies_unif : pennies *ᵥ unif = 0 := by
  funext s
  rcases s with ⟨_, _ | _⟩ <;> norm_num [pennies, unif, mulVec, dotProduct, Fintype.sum_sigma]

private theorem unif_pennies (w : (Σ _ : Unit, Bool) → ℝ) : unif ⬝ᵥ (pennies *ᵥ w) = 0 := by
  simp only [dotProduct, mulVec, unif, pennies, Fintype.sum_sigma, Fintype.univ_bool,
    Fintype.univ_unit, sum_singleton, mem_singleton, Bool.true_eq_false, not_false_eq_true,
    sum_insert]
  norm_num
  ring

-- The relative entropy from a plan to the uniform strategy is nonnegative, by Pinsker's inequality.
private theorem seqKL_unif_nonneg {u : (Σ _ : Unit, Bool) → ℝ} (hu : IsPlan one u) :
    0 ≤ seqKL one (fun _ => 1) u unif := by
  rw [isPlan_one_iff] at hu
  have h := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_nonneg
    (fun a => u ⟨(), a⟩) (fun _ => 1 / 2) (fun a => hu.1 _) (fun _ => by norm_num)
    (by simpa [add_comm] using hu.2) (by norm_num)
  rw [seqKL_one]
  simp only [Fintype.sum_bool] at h
  simp only [unif]
  nlinarith [sq_nonneg (|u ⟨(), true⟩ - 1 / 2| + |u ⟨(), false⟩ - 1 / 2|)]

private theorem seqKL_unif_self : seqKL one (fun _ => 1) unif unif = 0 := by
  rw [seqKL_one]
  norm_num [unif]

-- The run that stays at the uniform strategies satisfies the hypotheses of the theorem.
private theorem unif_isMaxOn (η : ℝ) (hη : 0 < η) :
    IsMaxOn (fun u => u ⬝ᵥ (pennies *ᵥ unif) - η * seqKL one (fun _ => 1) u unif)
      {u | IsPlan one u} unif := by
  intro u hu
  simp only [Set.mem_ofPred_eq, pennies_unif, dotProduct_zero, seqKL_unif_self, mul_zero,
    sub_zero, zero_sub, neg_nonpos]
  exact mul_nonneg hη.le (seqKL_unif_nonneg hu)

private theorem unif_isMinOn (η : ℝ) (hη : 0 < η) :
    IsMinOn (fun w => unif ⬝ᵥ (pennies *ᵥ w) + η * seqKL one (fun _ => 1) w unif)
      {w | IsPlan one w} unif := by
  intro w hw
  simp only [Set.mem_ofPred_eq, unif_pennies, seqKL_unif_self, mul_zero, add_zero, zero_add]
  exact mul_nonneg hη.le (seqKL_unif_nonneg hw)

-- In matching pennies the uniform pair is the equilibrium whose supports contain those of every
-- equilibrium: all four pairs of an information set and an action.
theorem pennies_unif_largest :
    ∃ xb yb, IsPlan one xb ∧ IsPlan one yb ∧
      (∀ u, IsPlan one u → u ⬝ᵥ (pennies *ᵥ yb) ≤ xb ⬝ᵥ (pennies *ᵥ yb)) ∧
      (∀ w, IsPlan one w → xb ⬝ᵥ (pennies *ᵥ yb) ≤ xb ⬝ᵥ (pennies *ᵥ w)) ∧
      xb = unif ∧ yb = unif := by
  have hr : ∀ (h h' : Unit) (a : Bool), one h = some ⟨h', a⟩ → (0 : ℕ) < 0 := by simp
  obtain ⟨xb, yb, hxb, hyb, h1, h2, -, hx, hy⟩ := proximal_tendsto (rank₁ := fun _ => 0)
    (rank₂ := fun _ => 0) (G := pennies) (η := 1) (x := fun _ => unif) (y := fun _ => unif)
    hr hr (fun _ => one_pos) (fun _ => one_pos) one_pos isPlan_unif (fun _ => by norm_num [unif])
    isPlan_unif (fun _ => by norm_num [unif]) (fun _ => ⟨isPlan_unif, unif_isMaxOn 1 one_pos⟩)
    fun _ => ⟨isPlan_unif, unif_isMinOn 1 one_pos⟩
  exact ⟨xb, yb, hxb, hyb, h1, h2, tendsto_nhds_unique hx tendsto_const_nhds,
    tendsto_nhds_unique hy tendsto_const_nhds⟩

/-! ### An equilibrium with a zero entry -/

-- One information set with one action.
private abbrev single : Unit → Option (Σ _ : Unit, Unit) := fun _ => none

-- The first player wins `1` with the action `true` and `0` with the action `false`.
private def bonus : Matrix (Σ _ : Unit, Bool) (Σ _ : Unit, Unit) ℝ :=
  fun s _ => if s.2 then 1 else 0

private theorem dotProduct_bonus (u : (Σ _ : Unit, Bool) → ℝ) {w : (Σ _ : Unit, Unit) → ℝ}
    (hw : IsPlan single w) : u ⬝ᵥ (bonus *ᵥ w) = u ⟨(), true⟩ := by
  have h1 : w ⟨(), ()⟩ = 1 := by simpa [parMass] using hw.2 ()
  simp [dotProduct, mulVec, bonus, Fintype.sum_sigma, h1]

-- Every run converges to the plan of the action `true`, whose other entry is `0`.
theorem bonus_tendsto {η : ℝ} (hη : 0 < η) {x : ℕ → (Σ _ : Unit, Bool) → ℝ}
    {y : ℕ → (Σ _ : Unit, Unit) → ℝ} (hx₀ : IsPlan one (x 0)) (hx₀0 : ∀ s, 0 < x 0 s)
    (hy₀ : IsPlan single (y 0)) (hy₀0 : ∀ t, 0 < y 0 t)
    (hx : ∀ k, IsPlan one (x (k + 1)) ∧ IsMaxOn (fun u => u ⬝ᵥ (bonus *ᵥ y (k + 1)) -
      η * seqKL one (fun _ => 1) u (x k)) {u | IsPlan one u} (x (k + 1)))
    (hy : ∀ k, IsPlan single (y (k + 1)) ∧ IsMinOn (fun w => x (k + 1) ⬝ᵥ (bonus *ᵥ w) +
      η * seqKL single (fun _ => 1) w (y k)) {w | IsPlan single w} (y (k + 1))) :
    Tendsto x atTop (𝓝 fun s => if s.2 then 1 else 0) := by
  obtain ⟨xb, yb, hxb, hyb, h1, -, -, hlim, -⟩ := proximal_tendsto (rank₁ := fun _ => 0)
    (rank₂ := fun _ => 0) (by simp) (by simp) (fun _ => one_pos) (fun _ => one_pos) hη hx₀ hx₀0
    hy₀ hy₀0 hx hy
  have hu : IsPlan one fun s => if s.2 then 1 else 0 := by
    rw [isPlan_one_iff]
    exact ⟨fun s => by split_ifs <;> norm_num, by norm_num⟩
  have h := h1 _ hu
  simp only [dotProduct_bonus _ hyb, ↓reduceIte] at h
  rw [isPlan_one_iff] at hxb
  have h0 := hxb.1 ⟨(), false⟩
  have e : xb = fun s => if s.2 then 1 else 0 := by
    funext s
    rcases s with ⟨_, _ | _⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    · simp only [↓reduceIte]
      linarith
  rwa [e] at hlim

end MathlibExtTest.GameTheory.ProximalLastIterate
