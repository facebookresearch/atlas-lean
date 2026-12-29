/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schaefer's maximum sustainable yield and Gordon's bionomic equilibrium

Schaefer (1954) models a fished stock by `dP/dt = f(P) - k₂ F P` with logistic natural increase
`f(P) = k₁ P (L - P)`, attaining its unique maximum equilibrium catch `k₁ L² / 4` at `P = L / 2`.
Gordon (1954) showed that under open access, fishing effort expands until total revenue equals
total cost, yielding a unique positive zero-rent bionomic equilibrium iff `c / (π q) < K`.

## Main definitions

* `naturalIncrease k₁ L P`: Schaefer's natural increase `k₁ * P * (L - P)`.
* `IsBionomicEquilibrium r K q π c P E`: positive stock `P > 0` and effort `E > 0` at biological
  equilibrium `r P (1 - P / K) = q E P` with zero net revenue `π q E P - c E = 0`.

## Main results

* `naturalIncrease_le`: for `k₁ > 0` and any `L : ℝ`, `naturalIncrease k₁ L P ≤ k₁ * L ^ 2 / 4` with
  equality iff `P = L / 2`.
* `bionomicEquilibrium_iff`: for `r, K, q, π, c > 0`, a bionomic equilibrium exists iff
  `c / (π * q) < K`, and whenever it exists it is uniquely given by `P = c / (π * q)` and
  `E = r / q * (1 - c / (π * q * K))`.

## References

* M. B. Schaefer, *Some aspects of the dynamics of populations important to the management of the
  commercial marine fisheries*, Bull. Inter-Am. Trop. Tuna Comm. **1** (1954), 25–56.
* H. S. Gordon, *The economic theory of a common-property resource: the fishery*, J. Polit. Econ.
  **62** (1954), 124–142. https://doi.org/10.1086/257497
-/

@[expose] public section

namespace Domains.Biology.Ecology.SchaeferGordon

/-- **Natural increase.** Schaefer's logistic natural increase `f(P) = k₁ * P * (L - P)` for
growth parameter `k₁`, maximum population `L`, and stock level `P`. -/
def naturalIncrease (k₁ L P : ℝ) : ℝ := k₁ * P * (L - P)

/-- **Schaefer's maximum equilibrium catch** (Schaefer 1954): for every `k₁ > 0`, any real `L`
(no `L > 0` assumption is needed for completing the square), and every `P : ℝ`,
`naturalIncrease k₁ L P ≤ k₁ * L ^ 2 / 4`, with equality if and only if `P = L / 2`.

Source: Schaefer (1954). -/
theorem naturalIncrease_le (k₁ L : ℝ) (hk₁ : 0 < k₁) (P : ℝ) :
    naturalIncrease k₁ L P ≤ k₁ * L ^ 2 / 4 ∧
      (naturalIncrease k₁ L P = k₁ * L ^ 2 / 4 ↔ P = L / 2) := by
  have hsq : k₁ * L ^ 2 / 4 - naturalIncrease k₁ L P = k₁ * (P - L / 2) ^ 2 := by
    simp only [naturalIncrease]
    ring
  have hnn : 0 ≤ k₁ * (P - L / 2) ^ 2 := mul_nonneg hk₁.le (sq_nonneg _)
  refine ⟨by linarith, ⟨fun heq => ?_, fun hP => ?_⟩⟩
  · have hzero : k₁ * (P - L / 2) ^ 2 = 0 := by linarith
    have hsq0 : (P - L / 2) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left hk₁.ne'
    have hsub0 : P - L / 2 = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  · subst hP
    simp only [naturalIncrease]
    ring

/-- **Bionomic equilibrium.** `(P, E)` is a bionomic equilibrium of the Gordon–Schaefer fishery
with intrinsic growth rate `r`, carrying capacity `K`, catchability `q`, price `π`, and cost `c`
per unit effort when `0 < P`, `0 < E`, `r * P * (1 - P / K) = q * E * P`, and
`π * q * E * P - c * E = 0`. -/
def IsBionomicEquilibrium (r K q π c P E : ℝ) : Prop :=
  0 < P ∧ 0 < E ∧ r * P * (1 - P / K) = q * E * P ∧ π * q * E * P - c * E = 0

/-- **Gordon's bionomic equilibrium** (Gordon 1954; Schaefer 1954): for `r, K, q, π, c > 0`, a
bionomic equilibrium `IsBionomicEquilibrium r K q π c P E` exists if and only if `c / (π * q) < K`,
and any bionomic equilibrium `(P, E)` uniquely satisfies `P = c / (π * q)` and
`E = r / q * (1 - c / (π * q * K))`.

Sources: Gordon (1954); Schaefer (1954). -/
theorem bionomicEquilibrium_iff (r K q π c : ℝ) (hr : 0 < r) (hK : 0 < K)
    (hq : 0 < q) (hπ : 0 < π) (hc : 0 < c) :
    ((∃ P E, IsBionomicEquilibrium r K q π c P E) ↔ c / (π * q) < K) ∧
      ∀ P E, IsBionomicEquilibrium r K q π c P E →
        P = c / (π * q) ∧ E = r / q * (1 - c / (π * q * K)) := by
  have hπq : 0 < π * q := mul_pos hπ hq
  have huniq : ∀ P E, IsBionomicEquilibrium r K q π c P E →
      P = c / (π * q) ∧ E = r / q * (1 - c / (π * q * K)) := by
    rintro P E ⟨hP, hE, hbio, hrev⟩
    have hrev' : (π * q * P - c) * E = 0 := by linarith
    have hPmul : π * q * P = c := by
      have := (mul_eq_zero.mp hrev').resolve_right hE.ne'
      linarith
    have hPeq : P = c / (π * q) := (eq_div_iff hπq.ne').mpr (by linarith)
    have hbio' : (r * (1 - P / K) - q * E) * P = 0 := by linarith
    have hEmul : q * E = r * (1 - P / K) := by
      have := (mul_eq_zero.mp hbio').resolve_right hP.ne'
      linarith
    have hEeq : E = r / q * (1 - c / (π * q * K)) := by
      rw [hPeq, div_div] at hEmul
      rw [div_mul_eq_mul_div, eq_div_iff hq.ne']
      linarith
    exact ⟨hPeq, hEeq⟩
  refine ⟨⟨?_, ?_⟩, huniq⟩
  · rintro ⟨P, E, h⟩
    obtain ⟨_, hEeq⟩ := huniq P E h
    have hEpos : 0 < r / q * (1 - c / (π * q * K)) := hEeq ▸ h.2.1
    have h1sub : 0 < 1 - c / (π * q * K) :=
      pos_of_mul_pos_right hEpos (div_pos hr hq).le
    have hlt1 : c / (π * q) / K < 1 := by
      rw [div_div]
      linarith
    exact (div_lt_one hK).mp hlt1
  · intro hlt
    refine ⟨c / (π * q), r / q * (1 - c / (π * q * K)), ?_, ?_, ?_, ?_⟩
    · positivity
    · have hlt1 : c / (π * q * K) < 1 := by
        rw [← div_div]
        exact (div_lt_one hK).mpr hlt
      have h1sub : 0 < 1 - c / (π * q * K) := by linarith
      positivity
    · field_simp [hq.ne', hπ.ne', hK.ne']
    · field_simp [hq.ne', hπ.ne', hK.ne']
      ring

end Domains.Biology.Ecology.SchaeferGordon
