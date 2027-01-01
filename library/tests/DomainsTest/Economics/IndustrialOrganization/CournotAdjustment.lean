/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.IndustrialOrganization.CournotAdjustment
import Mathlib.Tactic

/-!
# Tests for best-response dynamics in a Cournot market

* Two firms: for $b > 0$, $a \ge c$ and $A = (a - c)/(2b)$, both firms producing $2A/3 = (a -
  c)/(3b)$ is a Cournot–Nash equilibrium.
* Three firms with $A = 2$: the linear responses move every output from $2$ to $0$ and back.
* $4$ firms with $A = 5/2$: after two rounds of linear responses from outputs $2$ the total is $13$;
  the best responses move every output from $2$ to $0$ and from $0$ to $5/2$.
* Three firms from outputs $0$ with $A = 2$: every output stays at distance at least $1$ from $1$.
* One firm: the best response is $A$ for $A \ge 0$, whatever the output.
-/

namespace DomainsTest.Economics.IndustrialOrganization.CournotAdjustment

open MathlibExt.Economics.Cournot MathlibExt.Economics.Cournot.Adjustment

/-- **For two firms with $b > 0$ and $a \ge c$, the common output $2A/3$ with $A = (a - c)/(2b)$ is
$(a - 2c + c)/(3b)$, and both firms producing it is a Cournot–Nash equilibrium.** -/
theorem two_firms_nash {a b c : ℝ} (hb : 0 < b) (hac : 0 ≤ a - c) :
    eqOutput 2 ((a - c) / (2 * b)) = (a - 2 * c + c) / (3 * b) ∧
      IsCournotNash a b c c (eqOutput 2 ((a - c) / (2 * b)))
        (eqOutput 2 ((a - c) / (2 * b))) := by
  have h : eqOutput 2 ((a - c) / (2 * b)) = (a - 2 * c + c) / (3 * b) := by
    rw [eqOutput]
    field_simp
    ring
  refine ⟨h, ?_⟩
  rw [h]
  exact isCournotNash_linear hb (by linarith) (by linarith)

/-- **For three firms with $A = 2$, so that $q^* = 1$, the linear responses move every output from
$2$ to $0$ and from $0$ to $2$.** -/
theorem n3_linear_alternate :
    eqOutput 3 2 = 1 ∧ linearResponse 2 (fun _ : Fin 3 => 2) = (fun _ => 0) ∧
      linearResponse 2 (fun _ : Fin 3 => 0) = (fun _ => 2) := by
  refine ⟨by norm_num [eqOutput], ?_, ?_⟩ <;> funext i <;> norm_num [linearResponse]

/-- **For $4$ firms with $A = 5/2$, so that $q^* = 1$, two rounds of linear responses from outputs
$2$ give the total $13$.** -/
theorem n4_linear_total :
    eqOutput 4 (5 / 2) = 1 ∧
      ∑ i, (linearResponse (5 / 2))^[2] (fun _ : Fin 4 => (2 : ℝ)) i = 13 := by
  have he : eqOutput 4 (5 / 2) = 1 := by norm_num [eqOutput]
  have h := (linearResponse_iterate (5 / 2) (fun _ : Fin 4 => (2 : ℝ)) 2).1
  set S := ∑ i, (linearResponse (5 / 2))^[2] (fun _ : Fin 4 => (2 : ℝ)) i with hS
  rw [he] at h
  norm_num at h
  exact ⟨he, by linarith⟩

/-- **For $4$ firms with $A = 5/2$, the best responses move every output from $2$ to $0$ and from
$0$ to $5/2$.** -/
theorem n4_best_response :
    bestResponse (5 / 2) (fun _ : Fin 4 => 2) = (fun _ => 0) ∧
      bestResponse (5 / 2) (fun _ : Fin 4 => 0) = (fun _ => 5 / 2) := by
  constructor <;> funext i <;> norm_num [bestResponse]

/-- **For three firms with $A = 2$, so that $q^* = 1$, the best responses from outputs $0$ keep
every output at distance at least $1$ from $1$ in every round.** -/
theorem n3_best_response_from_zero (t : ℕ) (i : Fin 3) :
    1 ≤ |(bestResponse 2)^[t] (fun _ : Fin 3 => 0) i - 1| := by
  have he : eqOutput 3 2 = 1 := by norm_num [eqOutput]
  have h := (bestResponse_iterate (n := 3) (by norm_num : (0 : ℝ) < 2)).2 le_rfl (-1)
    (by norm_num) (by rw [he]) t i
  simpa [he] using h

/-- **For one firm and $A \ge 0$, the best response is $A$ whatever the output, and $q^* = A$.** -/
theorem one_firm {A : ℝ} (hA : 0 ≤ A) (q : Fin 1 → ℝ) :
    bestResponse A q = (fun _ => A) ∧ eqOutput 1 A = A := by
  refine ⟨?_, by norm_num [eqOutput]⟩
  funext i
  rw [bestResponse, Fin.sum_univ_one, Subsingleton.elim i 0, sub_self, zero_div, sub_zero,
    max_eq_right hA]

end DomainsTest.Economics.IndustrialOrganization.CournotAdjustment
