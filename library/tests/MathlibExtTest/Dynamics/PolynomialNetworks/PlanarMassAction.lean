/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Dynamics.PolynomialNetworks.PlanarMassAction
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Tests for planar mass-action systems

* The Lotka–Volterra network `X → 2X`, `X + Y → 2Y`, `Y → ∅` is nondegenerate, of order `2` and
  not reversible, and its planar mass-action field is `(k₀ x - k₁ x y, k₁ x y - k₂ y)`; a network
  with no reactions has order `0`.
* The zero system, the linear system `ẋ = 1 - x`, `ẏ = x - y` and the system `ẋ = x (1 - x)`,
  `ẏ = y (x - 1)` are mass-action realisable; the system `ẋ = -1`, `ẏ = 0` is not.
* For `h = (x - 2)² + (y - 2)² - 1` the gradient does not vanish on the zero set, and for every
  `ε` the oval system is mass-action realisable, its larger total degree is `2 deg h + 1`, and at
  the point `(3, 2)` of the zero set its field is `(0, 12 ε)`, which is `(0, 0)` for `ε = 0`.
* For a constant `h` the oval system is `(0, 0)`, of total degree `0`.
* `W^a(0) = 0`, both for the count over the reversible networks of order at most `0` and for
  Craciun and Erban's count.
-/

open Set MvPolynomial MathlibExt.Biology.Dynamics.ComplexBalanced
  MathlibExt.Dynamics.PolynomialNetworks.PlanarMassAction MathlibExt.Analysis.ODE.PlanarLimitCycles

namespace MathlibExtTest.Dynamics.PolynomialNetworks.PlanarMassAction

-- The reactions `X → 2X`, `X + Y → 2Y` and `Y → ∅`, in that order (`0 = X`, `1 = Y`).
private def lotkaVolterra : ReactionNetwork (Fin 2) (Fin 3) :=
  ⟨![![1, 0], ![1, 1], ![0, 1]], ![![2, 0], ![0, 2], ![0, 0]]⟩

/-- `ReactionNetwork.planarField`: for all rate constants $k$, the planar mass-action field of the
Lotka–Volterra network at $(x, y)$ is $(k_0 x - k_1 x y, k_1 x y - k_2 y)$. -/
example (k : Fin 3 → ℝ) (x y : ℝ) :
    lotkaVolterra.planarField k (x, y) = (k 0 * x - k 1 * x * y, k 1 * x * y - k 2 * y) := by
  simp only [ReactionNetwork.planarField, ReactionNetwork.massActionField, lotkaVolterra,
    Fin.sum_univ_three, Fin.prod_univ_two]
  simp
  constructor <;> ring

/-- `ReactionNetwork.IsNondegenerate`: the Lotka–Volterra network is nondegenerate. -/
example : lotkaVolterra.IsNondegenerate := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- `ReactionNetwork.order`: the Lotka–Volterra network has order $2$. -/
example : lotkaVolterra.order = 2 := by
  decide

/-- `ReactionNetwork.order`: a network on two species with no reactions has order $0$. -/
example : (⟨Fin.elim0, Fin.elim0⟩ : ReactionNetwork (Fin 2) (Fin 0)).order = 0 := by
  decide

/-- `ReactionNetwork.IsReversible`: the Lotka–Volterra network is not reversible. -/
example : ¬ lotkaVolterra.IsReversible := by
  unfold ReactionNetwork.IsReversible
  decide

/-- `isMassActionRealisable_iff`: the zero system $\dot x = 0$, $\dot y = 0$ is mass-action
realisable. -/
example : IsMassActionRealisable 0 0 :=
  isMassActionRealisable_iff.mpr ⟨fun d hd => by simp at hd, fun d hd => by simp at hd⟩

/-- `isMassActionRealisable_iff`: the linear system $\dot x = 1 - x$, $\dot y = x - y$ is
mass-action realisable. -/
example : IsMassActionRealisable (1 - X 0) (X 0 - X 1) := by
  classical
  rw [isMassActionRealisable_iff]
  refine ⟨fun d hd h0 => ?_, fun d hd h1 => ?_⟩
  · have hne : Finsupp.single 0 1 ≠ d := fun h => by
      rw [← h] at h0
      simp at h0
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_one, coeff_X] at hd
    split_ifs at hd <;> norm_num at hd
    all_goals exact (Ne.symm hne) (by assumption)
  · have hne : Finsupp.single 1 1 ≠ d := fun h => by
      rw [← h] at h1
      simp at h1
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_X, coeff_X] at hd
    split_ifs at hd <;> norm_num at hd
    all_goals exact (Ne.symm hne) (by assumption)

/-- `isMassActionRealisable_X_mul`: the system $\dot x = x (1 - x)$, $\dot y = y (x - 1)$ is
mass-action realisable. -/
example : IsMassActionRealisable (X 0 * (1 - X 0)) (X 1 * (X 0 - 1)) :=
  isMassActionRealisable_X_mul _ _

/-- `isMassActionRealisable_iff`: the system $\dot x = -1$, $\dot y = 0$ is not mass-action
realisable. -/
example : ¬ IsMassActionRealisable (C (-1)) 0 := by
  rw [isMassActionRealisable_iff]
  rintro ⟨h, -⟩
  exact h 0 (by simp) rfl

-- The polynomial `(x - 2)² + (y - 2)² - 1`.
private noncomputable def circlePoly : MvPolynomial (Fin 2) ℝ :=
  (X 0 - C 2) ^ 2 + (X 1 - C 2) ^ 2 - 1

private theorem pderiv_zero_circlePoly : pderiv 0 circlePoly = 2 * (X 0 - C 2) := by
  simp [circlePoly, pderiv_X]

private theorem pderiv_one_circlePoly : pderiv 1 circlePoly = 2 * (X 1 - C 2) := by
  simp [circlePoly, pderiv_X]

private theorem circlePoly_totalDegree_ne_zero : circlePoly.totalDegree ≠ 0 := by
  intro h0
  have hc := totalDegree_eq_zero_iff_eq_C.mp h0
  have e1 : eval ![2, 2] circlePoly = -1 := by
    simp [circlePoly]
  have e2 : eval ![3, 2] circlePoly = 0 := by
    simp [circlePoly]
    norm_num
  rw [hc, eval_C] at e1 e2
  linarith

/-- The gradient of $(x - 2)^2 + (y - 2)^2 - 1$ does not vanish on its zero set. -/
example (p : ℝ × ℝ) (hp : eval ![p.1, p.2] circlePoly = 0) :
    (eval ![p.1, p.2] (pderiv 0 circlePoly), eval ![p.1, p.2] (pderiv 1 circlePoly)) ≠ 0 := by
  rw [pderiv_zero_circlePoly, pderiv_one_circlePoly]
  simp only [circlePoly] at hp
  simp only [map_mul, map_sub, map_ofNat, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, ne_eq, Prod.mk_eq_zero, not_and] at hp ⊢
  simp only [map_add, map_sub, map_pow, eval_X, map_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hp
  intro h1 h2
  have ha : p.1 = 2 := by linarith
  have hb : p.2 = 2 := by linarith
  rw [ha, hb] at hp
  norm_num at hp

/-- `isMassActionRealisable_ovalSystem`: for every $\varepsilon$, the oval system of
$(x - 2)^2 + (y - 2)^2 - 1$ is mass-action realisable. -/
example (ε : ℝ) : IsMassActionRealisable (ovalSystem circlePoly ε).1 (ovalSystem circlePoly ε).2 :=
  isMassActionRealisable_ovalSystem circlePoly ε

/-- `totalDegree_ovalSystem`: for every $\varepsilon$, the larger total degree of the two
components of the oval system of $h = (x - 2)^2 + (y - 2)^2 - 1$ is twice the total degree of $h$
plus one. -/
example (ε : ℝ) :
    max (ovalSystem circlePoly ε).1.totalDegree (ovalSystem circlePoly ε).2.totalDegree =
      2 * circlePoly.totalDegree + 1 :=
  totalDegree_ovalSystem circlePoly circlePoly_totalDegree_ne_zero ε

/-- `ovalSystem`: for every $\varepsilon$, the vector field of the oval system of
$(x - 2)^2 + (y - 2)^2 - 1$ at the point $(3, 2)$ is $(0, 12 \varepsilon)$. -/
example (ε : ℝ) :
    polynomialField (ovalSystem circlePoly ε).1 (ovalSystem circlePoly ε).2 (3, 2) =
      (0, 12 * ε) := by
  simp only [polynomialField, ovalSystem, circlePoly]
  norm_num
  ring

/-- `ovalSystem`, $\varepsilon = 0$: the vector field of the oval system of
$(x - 2)^2 + (y - 2)^2 - 1$ with $\varepsilon = 0$ vanishes at the point $(3, 2)$. -/
example :
    polynomialField (ovalSystem circlePoly 0).1 (ovalSystem circlePoly 0).2 (3, 2) = (0, 0) := by
  simp only [polynomialField, ovalSystem, circlePoly]
  norm_num

/-- `ovalSystem`: for a constant polynomial $h = c$ and every $\varepsilon$, the oval system is
$(0, 0)$. -/
example (c ε : ℝ) : ovalSystem (C c) ε = (0, 0) := by
  simp [ovalSystem]

/-- `totalDegree_ovalSystem`, constant $h$: for a constant polynomial $h = c$ and every
$\varepsilon$, both components of the oval system have total degree $0$, while
$2 \deg h + 1 = 1$. -/
example (c ε : ℝ) : max (ovalSystem (C c) ε).1.totalDegree (ovalSystem (C c) ε).2.totalDegree = 0 ∧
    2 * (C c : MvPolynomial (Fin 2) ℝ).totalDegree + 1 = 1 := by
  simp [ovalSystem]

/-- `reversibleAlgebraicLimitCycleNumber`: $W^a(0) = 0$, the count over the reversible networks of
order at most $0$. -/
example : reversibleAlgebraicLimitCycleNumber 0 = 0 := by
  refine le_antisymm (iSup_le fun m => iSup_le fun N => iSup_le fun k => iSup_le fun h => ?_)
    (zero_le)
  obtain ⟨-, hrev, hord⟩ := h
  have hs : ∀ r, N.src r = 0 := fun r => funext fun s =>
    Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp ((Finset.le_sup (f := fun r => ∑ s, N.src r s)
      (Finset.mem_univ r)).trans hord)) s (Finset.mem_univ s)
  have hp : ∀ r, N.prod r = 0 := fun r => by
    obtain ⟨r', h1, -⟩ := hrev r
    rw [← h1, hs]
  have hF : N.planarField k = fun _ => 0 := by
    funext p
    simp [ReactionNetwork.planarField, ReactionNetwork.massActionField, hs, hp]
  rw [nonpos_iff_eq_zero, encard_eq_zero, eq_empty_iff_forall_notMem]
  rintro _ ⟨γ, hγ, -⟩
  obtain ⟨⟨hcurve, -, -, t, ht⟩, -⟩ := isLimitCycle_def.mp (isAlgebraicLimitCycle_def.mp hγ).1
  rw [hF] at hcurve
  exact ht (is_const_of_deriv_eq_zero (fun s => (hcurve s).differentiableAt)
    (fun s => (hcurve s).deriv) t 0)

/-- `weaklyReversibleAlgebraicLimitCycleNumber`: $W^a(0) = 0$, Craciun and Erban's count. -/
example : weaklyReversibleAlgebraicLimitCycleNumber 0 = 0 := by
  refine le_antisymm (iSup_le fun m => iSup_le fun N => iSup_le fun k => iSup_le fun h => ?_)
    (zero_le)
  obtain ⟨⟨-, hne, hocc⟩, -, -, hmol⟩ := h
  obtain ⟨r, -⟩ := hocc 0
  have hs : N.src r = 0 := funext fun s =>
    Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp (hmol r).1) s (Finset.mem_univ s)
  have hp : N.prod r = 0 := funext fun s =>
    Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp (hmol r).2) s (Finset.mem_univ s)
  exact absurd (hs.trans hp.symm) (hne r)

end MathlibExtTest.Dynamics.PolynomialNetworks.PlanarMassAction
