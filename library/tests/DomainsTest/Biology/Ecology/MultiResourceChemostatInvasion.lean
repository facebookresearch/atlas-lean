/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.MultiResourceChemostatInvasion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for invasion fitness and coexistence in the multi-resource chemostat

The tests use one resource with inflow concentration $2$ and traits $t \in [0, 1]$, with
consumption efficiency $1 + t$ and death rate $1 + t/2$: a larger trait consumes more and dies
faster. Every trait coexists alone, at the resource concentration $d(t)/\eta(t)$ that the
equilibrium equation fixes, and the invasion fitness of a trait $y$ in the community of $t$ is
$(y - t) / (2(1 + t))$, so that the larger trait invades and the smaller one does not. The state
with no consumer and the full inflow of resource is an equilibrium that is not saturated, since an
absent consumer would grow.

## Main results

* `DomainsTest.Biology.Ecology.MultiResourceChemostatInvasion.mem_coexistenceDomain_one`
* `DomainsTest.Biology.Ecology.MultiResourceChemostatInvasion.invasionFitness_eq`
* `DomainsTest.Biology.Ecology.MultiResourceChemostatInvasion.invasion_asymmetric`
* `DomainsTest.Biology.Ecology.MultiResourceChemostatInvasion.not_isSaturatedEquilibrium_empty`
-/

@[expose] public section

namespace DomainsTest.Biology.Ecology.MultiResourceChemostatInvasion

open Domains.Biology.Ecology.MultiResourceChemostat
open Domains.Biology.Ecology.MultiResourceChemostatInvasion

/-- The death rate: $1 + t/2$ for the trait $t$. -/
noncomputable def death (t : ℝ) : ℝ := 1 + t / 2

/-- The consumption efficiency of the single resource: $1 + t$ for the trait $t$. -/
def efficiency (_ : Fin 1) (t : ℝ) : ℝ := 1 + t

/-- The inflow concentration of the single resource: $2$. -/
def inflow (_ : Fin 1) : ℝ := 2

/-- Every trait of $[0, 1]$ coexists alone, by `coexistenceDomain_one`. -/
theorem mem_coexistenceDomain_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ![t] ∈ coexistenceDomain death efficiency inflow (Set.Icc 0 1) 1 := by
  rw [coexistenceDomain_one (d := death) (η := efficiency) (g := inflow)
    (fun y hy => by simp only [death]; linarith [hy.1])
    (fun _ y hy => by simp only [efficiency]; linarith [hy.1]) (fun _ => two_pos)
    (fun y hy => by simp [death, efficiency, inflow]; linarith [hy.1])]
  simpa using ht

/-- The invasion fitness of a trait $y$ in the community of a trait $t \in [0, 1]$ is
$(y - t) / (2(1 + t))$: the equilibrium equation of
`isSaturatedEquilibrium_of_mem_coexistenceDomain` fixes the resource concentration at
$d(t)/\eta(t) = (1 + t/2)/(1 + t)$. -/
theorem invasionFitness_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    invasionFitness death efficiency inflow ![t] y = (y - t) / (2 * (1 + t)) := by
  obtain ⟨-, hres, hdens⟩ :=
    isSaturatedEquilibrium_of_mem_coexistenceDomain (g := inflow) (fun _ => two_pos)
      (mem_coexistenceDomain_one ht)
  have h1 := hdens 0
  rw [Fin.sum_univ_one, ← hres 0] at h1
  simp only [death, efficiency, Matrix.cons_val_fin_one] at h1
  have ht1 : 0 < 1 + t := by linarith [ht.1]
  have hR : (saturatedEquilibrium death efficiency inflow ![t]).2 0 = (1 + t / 2) / (1 + t) := by
    rw [h1]
    field_simp
  simp only [invasionFitness, death, efficiency, Fin.sum_univ_one, hR]
  field_simp
  ring

/-- Between the traits $0$ and $1$, only the larger one invades the community of the other:
$f(1; 0) = 1/2 > 0$ while $f(0; 1) = -1/4 < 0$. -/
theorem invasion_asymmetric :
    invasionFitness death efficiency inflow ![0] 1 = 1 / 2 ∧
      invasionFitness death efficiency inflow ![1] 0 = -1 / 4 := by
  rw [invasionFitness_eq (by norm_num), invasionFitness_eq (by norm_num)]
  norm_num

/-- With no consumer of the trait $0$ and the full inflow $2$ of resource, the system is at an
equilibrium that is not saturated: the absent consumer has growth rate $-1 + 1 \cdot 2 = 1 > 0$. -/
theorem not_isSaturatedEquilibrium_empty :
    vectorField death efficiency inflow ![0] (0, inflow) = 0 ∧
      ¬IsSaturatedEquilibrium death efficiency inflow ![0] (0, inflow) := by
  refine ⟨Prod.ext (funext fun i => ?_) (funext fun k => ?_), fun h => ?_⟩
  · simp [vectorField]
  · simp [vectorField]
  · have := h.2.2 0 rfl
    simp [death, efficiency, inflow] at this

end DomainsTest.Biology.Ecology.MultiResourceChemostatInvasion
