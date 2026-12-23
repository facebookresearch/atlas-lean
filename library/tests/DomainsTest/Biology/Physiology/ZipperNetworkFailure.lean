/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.ZipperNetworkFailure
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Boundary cases for the zipper network -/

@[expose] public section

namespace ZipperNetworkTest

open ZipperNetwork

private def tips : Tips := fun _ => 4

-- The two fibers overlap in projection but stop well before the opposite grip.
example : (Bond.row 1 14).isElastin tips = true ∧ (Bond.row 1 15).isElastin tips = false ∧
    (Bond.row 2 4).isElastin tips = false ∧ (Bond.row 2 5).isElastin tips = true ∧
    (Bond.oddLink 0 0).isElastin tips = false := by decide

-- Two consecutive row bonds carry exactly one hinge, in addition to the two stretches.
example : (modes {Bond.row 1 0, Bond.row 1 1}).card = 3 := by decide

-- A pair of springs without a shared pin has no angular mode.
example : (modes {Bond.row 1 0, Bond.row 2 0}).card = 2 := by decide

private noncomputable def stretch (L : ℝ) : Position := fun v =>
  EuclideanSpace.single 0 ((v.2.val : ℝ) * L)

private theorem first_length (L : ℝ) (hL : 0 ≤ L) (i : Fin 10) :
    measure (stretch L) (.inl (.row i 0)) = L := by
  simp only [ZipperNetwork.measure, Bond.ends, stretch]
  rw [PiLp.dist_single_same, Real.dist_eq]
  norm_num [abs_of_nonneg hL]

-- An isolated elastin spring stores 6(L−1)²/2, with no spurious torsional energy.
example (L : ℝ) (hL : 0 ≤ L) :
    energy tips (stretch 1) {Bond.row 1 0} (stretch L) = 3 * (L - 1)^2 := by
  have hm : modes {Bond.row 1 0} = {Sum.inl (Bond.row 1 0)} := by decide
  have hc : coefficient tips (.inl (.row 1 0)) = 6 := by rfl
  rw [energy, hm, Finset.sum_singleton, first_length L hL, first_length 1 (by norm_num), hc]
  ring

-- A proteoglycan just at its 0.5% limit survives. Any further extension removes it.
example (L : ℝ) (hL : 0 ≤ L) : Bond.row 0 0 ∈ survivors tips (stretch 1) (stretch L)
    {Bond.row 0 0} ↔ L ≤ 201 / 200 := by
  have hr := first_length 1 (by norm_num) 0
  rw [mem_survivors_iff tips _ _ _ _ (by rw [hr]; norm_num), hr, first_length L hL]
  norm_num [Bond.threshold, Bond.isElastin]

-- The elastin failure limit of 200% strain corresponds to *three* times the rest length.
example (L : ℝ) (hL : 0 ≤ L) : Bond.row 1 0 ∈ survivors tips (stretch 1) (stretch L)
    {Bond.row 1 0} ↔ L ≤ 3 := by
  have hr := first_length 1 (by norm_num) 1
  rw [mem_survivors_iff tips _ _ _ _ (by rw [hr]; norm_num), hr, first_length L hL]
  norm_num [Bond.threshold, Bond.isElastin, tips]

-- Moving the grips leaves the ungripped top row free and shifts the right grip horizontally.
example (r p : Position) (w ε : ℝ) :
    clamp r p w ε (0, 1) = p (0, 1) ∧
    clamp r p w ε (3, 0) = r (3, 0) ∧
    clamp r p w ε (4, 20) = r (4, 20) + EuclideanSpace.single 0 (ε * w) := by
  norm_num [clamp]

-- Each horizontal row of the rectangular rest grid is straight, including at its elastin joints.
example (ts : Tips) (i : Fin 10) :
    ¬ HasRestBend ts (fun v => !₂[(v.2.val : ℝ), (v.1.val : ℝ)]) i := by
  rintro ⟨j, _, _, hturn⟩
  simp [Bond.ends] at hturn

-- For an axial coordinate at 2 with its equilibrated target at 1, every proposed coordinate
-- lies in [1, 2). It cannot jump to 4, even when the temperature or cap is large.
example (a : Trial) (x : EuclideanSpace ℝ (Fin 2)) (hx : x 0 = 2) (ht : a.target 0 = 1) :
    1 ≤ a.proposal x 0 ∧ a.proposal x 0 < 2 := by
  simp only [Trial.proposal, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hx, ht]
  constructor <;> linarith [a.fraction.property.1, a.fraction.property.2]

-- An over-cap displacement aborts, rather than masquerading as a quiet Metropolis rejection.
example (r p : Position) (s : Finset Bond) (cap : {h : ℝ // 0 < h}) (v : FreePin) (a : Trial)
    (h : cap.val < dist (a.proposal (p v.val)) (p v.val)) :
    annealTrial tips r s cap p v a = none := by
  classical
  have bad : ¬ a.Admissible tips r s cap p v := fun ha => (not_le_of_gt h) ha.2.2
  simp [annealTrial, bad]

-- A large downhill change is not quiet just because the signed ΔE/E is negative. At zero
-- preceding energy the zero-to-zero transition is quiet and a positive gain is not.
example : ¬ QuietSweepChange (1/10) 4 2 ∧ QuietSweepChange (1/10) 0 0 ∧
    ¬ QuietSweepChange (1/10) 0 1 := by norm_num [QuietSweepChange]

private def stay (p : Position) (v : FreePin) : Trial where
  target := p v.val
  fraction := ⟨1, by norm_num⟩
  temperature := ⟨1, by norm_num⟩
  draw := ⟨0, by norm_num⟩

private noncomputable def restSweep (p : Position) : Sweep where
  order := (Fintype.equivFin FreePin).symm
  trial := stay p

-- On an empty intact set a sweep across every pin can complete: all one-pin energies are
-- constant, the current positions are equilibria, and the ten-sweep zero-energy window stops.
example (r p : Position) (cap : {h : ℝ // 0 < h}) :
    Anneals tips r ∅ cap 1 (fun _ => restSweep p) p p := by
  classical
  have hm : modes ∅ = ∅ := by decide
  have he (z : Position) : energy tips r ∅ z = 0 := by simp [energy, hm]
  have one (v : FreePin) : annealTrial tips r ∅ cap p v (stay p v) = some p := by
    have eqm : IsPinEquilibrium tips r ∅ p v (p v.val) := by
      simp only [IsPinEquilibrium, he]
      exact ⟨isLocalMin_const, hasFDerivAt_const _ _⟩
    have valid : (stay p v).Admissible tips r ∅ cap p v := by
      refine ⟨eqm, fun _ => rfl, ?_⟩
      simpa [Trial.proposal, stay] using cap.property.le
    simp only [annealTrial, valid, ↓reduceIte]
    simp [Trial.proposal, stay, Function.update_eq_self]
  have visits (l : List FreePin) : l.foldlM
      (fun z v => annealTrial tips r ∅ cap z v (stay p v)) p = some p := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      rw [List.foldlM_cons, one]
      exact ih
  have full : (restSweep p).run tips r ∅ cap p = some p :=
    visits (List.ofFn (restSweep p).order)
  have path (n : ℕ) : annealPath tips r ∅ cap p (fun _ => restSweep p) n = some p := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [annealPath, ih, Option.bind_some, full]
  refine ⟨by norm_num, 10, ⟨⟨le_rfl, ?_⟩, ?_⟩, path 10⟩
  · intro j
    exact ⟨p, p, path _, path _, by simp [he, QuietSweepChange]⟩
  · exact fun _ hk => hk.1

private noncomputable def freePath (u : ℝ → ℝ) (t : ℝ) : Position := stretch (1 + (u t) ^ 2)

private def width : {w : ℝ // 0 < w} := ⟨20, by norm_num⟩

private noncomputable def pathEnergy (u : ℝ → ℝ) : ℝ → ℝ :=
  loadingEnergy tips (stretch 1) {Bond.row 1 0} width (freePath u)

private theorem branch_energy (u : ℝ → ℝ) (t : ℝ) : pathEnergy u t = 3 * (u t) ^ 4 := by
  have hm : modes {Bond.row 1 0} = {Sum.inl (Bond.row 1 0)} := by decide
  have hc : coefficient tips (.inl (.row 1 0)) = 6 := by rfl
  have hl : ZipperNetwork.measure (clamp (stretch 1) (freePath u t) width.val t)
      (.inl (.row 1 0)) = 1 + (u t) ^ 2 := by
    calc
      _ = ZipperNetwork.measure (stretch (1 + (u t) ^ 2)) (.inl (.row 1 0)) := by
        norm_num [ZipperNetwork.measure, Bond.ends, clamp, freePath, stretch]
      _ = _ := first_length _ (by positivity) 1
  rw [pathEnergy, loadingEnergy, energy, hm, Finset.sum_singleton, hc, hl,
    first_length 1 (by norm_num)]
  ring

-- Two paths use the same grips, agree at both sampled configurations, and have interval
-- secant three. Their energy derivatives at the right endpoint are nevertheless 12 and 24.
example :
    let p := freePath id
    let q := freePath (fun t => t ^ 2)
    clamp (stretch 1) (p 0) width.val 0 = clamp (stretch 1) (q 0) width.val 0 ∧
    clamp (stretch 1) (p 1) width.val 1 = clamp (stretch 1) (q 1) width.val 1 ∧
    slope (pathEnergy id) 0 1 = 3 ∧ slope (pathEnergy (fun t => t ^ 2)) 0 1 = 3 ∧
    HasDerivAt (pathEnergy id) 12 1 ∧ HasDerivAt (pathEnergy (fun t => t ^ 2)) 24 1 := by
  have h₁ : pathEnergy id = fun t => 3 * t ^ 4 := funext (branch_energy id)
  have h₂ : pathEnergy (fun t => t ^ 2) = fun t => 3 * t ^ 8 := by
    funext t
    rw [branch_energy]
    ring
  refine ⟨by simp [freePath], by simp [freePath], ?_, ?_, ?_, ?_⟩
  · rw [slope_def_field, h₁]
    norm_num
  · rw [slope_def_field, h₂]
    norm_num
  · rw [h₁]
    exact (((hasDerivAt_id (1 : ℝ)).fun_pow 4).const_mul (3 : ℝ)).congr_deriv (by norm_num)
  · rw [h₂]
    exact (((hasDerivAt_id (1 : ℝ)).fun_pow 8).const_mul (3 : ℝ)).congr_deriv (by norm_num)

end ZipperNetworkTest
