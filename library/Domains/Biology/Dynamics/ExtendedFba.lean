/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.SystemsBiology
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Order.Filter.Extr

/-!
# Flux balance analysis with possibly infinite bounds

The steady-state problem has right-hand side `b = 0`. Varying `b` also gives the family
of problems used to define shadow prices. Only the endpoints and the optimal value are
extended: the fluxes, objective coefficients and multipliers are real. In particular,
a missing bound has a zero multiplier, not a charge at an infinite price.

The model follows the ATLAS roadmap, *Flux balance analysis as a linear program*.
The dual uses the signs and multiplier order of `SystemsBiology.fbaDualFeasible`.
-/

@[expose] public section

namespace MathlibExt.Biology.Dynamics.SystemsBiology.ExtendedFba

open Matrix

variable {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (ℓ : Fin n → WithBot ℝ) (u : Fin n → WithTop ℝ) (c : Fin n → ℝ)

/-- For an `m × n` stoichiometric matrix `S`, the real fluxes `v` with `S v = b` and
coordinatewise bounds `ℓ ≤ v ≤ u`. A lower endpoint may be `−∞` and an upper endpoint `+∞`.
At steady state the net production vector `b` is zero.

Source: ATLAS roadmap, *Flux balance analysis as a linear program*, setting and part 5. -/
def feasible (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {v | S *ᵥ v = b ∧ (∀ j, ℓ j ≤ (v j : WithBot ℝ)) ∧ ∀ j, (v j : WithTop ℝ) ≤ u j}

/-- With real endpoints this is exactly the finite-bound feasible set, even for an empty box. -/
@[simp] theorem feasible_coe (l r : Fin n → ℝ) (b : Fin m → ℝ) :
    feasible S (fun j => ↑(l j)) (fun j => ↑(r j)) b = fbaFeasible S l r b := by
  ext v
  simp only [feasible, fbaFeasible, Set.mem_ofPred_eq, WithBot.coe_le_coe, WithTop.coe_le_coe]
  rfl

/-- The supremum of `cᵀv` over the fluxes feasible at `b`. It is `−∞` for an empty region and
`+∞` for an objective unbounded above, so neither case can be mistaken for a finite optimum.

Source: ATLAS roadmap, *Flux balance analysis as a linear program*, setting and part 5;
the extended-real convention is used here to distinguish the exceptional cases. -/
noncomputable def value (b : Fin m → ℝ) : EReal :=
  sSup ((fun v => (↑(c ⬝ᵥ v) : EReal)) '' feasible S ℓ u b)

/-- For finite bounds and a feasible right-hand side the extended value agrees with `fbaValue`.
Feasibility matters because `fbaValue` assigns zero to the empty problem. -/
theorem value_coe_of_nonempty (l r : Fin n → ℝ) (b : Fin m → ℝ)
    (h : (fbaFeasible S l r b).Nonempty) :
    value S (fun j => ↑(l j)) (fun j => ↑(r j)) c b = ↑(fbaValue S l r c b) := by
  obtain ⟨v, hv, heq, hmax⟩ := exists_fbaValue_eq (c := c) h
  rw [value, feasible_coe, heq]
  refine IsGreatest.csSup_eq ⟨⟨v, hv, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hmax w hw)

/-- The steady-state fluxes maximizing `cᵀv` subject to the balances and bounds. This set is
empty if there is no feasible maximizer.

Source: ATLAS roadmap, *Flux balance analysis as a linear program*, setting and part 2. -/
def optimalFluxes : Set (Fin n → ℝ) :=
  {v ∈ feasible S ℓ u 0 | IsMaxOn (fun w => c ⬝ᵥ w) (feasible S ℓ u 0) v}

/-- Tightening any bounds cannot increase the steady-state value. This also compares infeasible
and unbounded problems under the extended-real convention.

Source: ATLAS roadmap, *Flux balance analysis as a linear program*, part 4. -/
theorem value_le_of_tighter_bounds {ℓ' : Fin n → WithBot ℝ} {u' : Fin n → WithTop ℝ}
    (hl : ℓ ≤ ℓ') (hu : u' ≤ u) : value S ℓ' u' c 0 ≤ value S ℓ u c 0 := by
  apply sSup_le_sSup
  apply Set.image_mono
  exact fun _ hv => ⟨hv.1, fun j => (hl j).trans (hv.2.1 j), fun j => (hv.2.2 j).trans (hu j)⟩

/-- If zero is allowed on every coordinate of `K`, fixing those coordinates to zero cannot
increase the steady-state value. Here `K` represents the reactions lost in a knockout.

Source: ATLAS roadmap, *Flux balance analysis as a linear program*, part 4. -/
theorem value_zeroed_le (K : Finset (Fin n)) (hK : ∀ j ∈ K, ℓ j ≤ 0 ∧ 0 ≤ u j) :
    value S (K.piecewise 0 ℓ) (K.piecewise 0 u) c 0 ≤ value S ℓ u c 0 := by
  apply value_le_of_tighter_bounds
  · intro j
    by_cases hj : j ∈ K
    · simpa [hj] using (hK j hj).1
    · simp [hj]
  · intro j
    by_cases hj : j ∈ K
    · simpa [hj] using (hK j hj).2
    · simp [hj]

/-- Model convention for a biomass objective: after fixing the coordinates in `K` to zero,
the steady-state problem is infeasible or the maximum flux at `biomass` is zero. This is a
prediction of the model only.

Source: ATLAS roadmap, *Flux balance analysis as a linear program*, part 4. -/
def PredictsLethality (K : Finset (Fin n)) (biomass : Fin n) : Prop :=
  let l := K.piecewise 0 ℓ
  let r := K.piecewise 0 u
  feasible S l r 0 = ∅ ∨ value S l r (Pi.single biomass 1) 0 = 0

/-- Dual feasibility: `Sᵀ y + α − β = c`, with nonnegative upper and lower multipliers `α, β`.
A missing inequality has zero multiplier.

Source: ATLAS roadmap, *Flux balance analysis as a linear program*, part 5, using the
`fbaDualFeasible` convention with absent constraints omitted. -/
def dualFeasible (y : Fin m → ℝ) (α β : Fin n → ℝ) : Prop :=
  fbaDualFeasible S c y α β ∧ (∀ j, u j = ⊤ → α j = 0) ∧ ∀ j, ℓ j = ⊥ → β j = 0

/-- The dual cost `bᵀy + uᵀα − ℓᵀβ`, with missing endpoints replaced by zero because their
multipliers vanish at every dual feasible point.

Source: ATLAS roadmap, *Flux balance analysis as a linear program*, part 5, with the
objective of `fbaDualValue` on the finite endpoints. -/
def dualValue (b y : Fin m → ℝ) (α β : Fin n → ℝ) : ℝ :=
  fbaDualValue (fun j => (ℓ j).unbotD 0) (fun j => (u j).untopD 0) b y α β

/-- A steady-state optimal price `y` admits bound multipliers minimizing the dual cost at
`b = 0` over all dual feasible triples. No agreement with the primal value is assumed.

Source: ATLAS roadmap, *Flux balance analysis as a linear program*, part 5. -/
def IsOptimalPrice (y : Fin m → ℝ) : Prop :=
  ∃ α β, dualFeasible S ℓ u c y α β ∧ ∀ y' α' β', dualFeasible S ℓ u c y' α' β' →
    dualValue ℓ u 0 y α β ≤ dualValue ℓ u 0 y' α' β'

end MathlibExt.Biology.Dynamics.SystemsBiology.ExtendedFba
