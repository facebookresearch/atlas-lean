/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.IndustrialOrganization.ImitationOfTheMostProfitable
public import Domains.Economics.Cournot
public import Domains.Economics.IndustrialOrganization.LinearMonopoly
import Mathlib.Tactic

/-! # Tests for imitation of the most profitable firm

The examples show that the profit of the linear Cournot duopoly is the profit of two firms with
linear demand and a constant unit cost, work out three firms with the demand `10 - Q` and the
unit cost `1`, compare the Cournot and the Walrasian outputs of two such firms, relate the linear
Walrasian output to the competitive quantity of the linear monopoly model, and show that at least
two firms and a strictly decreasing demand are needed. The example on the competitive quantity
takes `N > 0` as hypothesis; every other hypothesis is proved. -/

open Domains.Economics.IndustrialOrganization.ImitationOfTheMostProfitable

namespace DomainsTest.Economics.IndustrialOrganization.ImitationOfTheMostProfitable

/-- The profit of the linear Cournot duopoly is the profit of firm `0` of two firms with the
inverse demand `a - b Q` and the unit cost `c`. -/
example (a b c q r : ℝ) :
    MathlibExt.Economics.Cournot.profit a b c q r =
      profit (fun Q => a - b * Q) (fun y => c * y) ![q, r] 0 := by
  simp [MathlibExt.Economics.Cournot.profit, profit, Fin.sum_univ_two]
  ring

/-- With three firms, the demand `10 - Q` and the unit cost `1`, the output `3` is Walrasian
over all real outputs and earns `0`. -/
example : IsWalrasian 3 (fun Q => 10 - Q) (fun y => y) Set.univ 3 ∧
    profit (fun Q => 10 - Q) (fun y => y) (fun _ : Fin 3 => (3 : ℝ)) 0 = 0 := by
  have h := isWalrasian_linear (ι := Fin 3) (a := 10) (b := 1) (c := 1) one_ne_zero (by simp)
  norm_num at h
  refine ⟨?_, ?_⟩
  · simpa using h.1
  · simpa using h.2 0

-- The profile in which firm `0` produces `2` and the two other firms `3`.
private lemma profile_eq :
    Function.update (fun _ : Fin 3 => (3 : ℝ)) 0 2 = ![2, 3, 3] := by
  funext k
  fin_cases k <;> simp

-- The output `3` is Walrasian for three firms with the demand `10 - Q` and the unit cost `1`.
private lemma walrasian_three : IsWalrasian (Fintype.card (Fin 3)) (fun Q : ℝ => 10 - Q)
    (fun y => y) Set.univ 3 := by
  refine ⟨Set.mem_univ _, isMaxOn_iff.2 fun y _ => ?_⟩
  simp only [Fintype.card_fin]
  norm_num

/-- In the profile `(2, 3, 3)` the price is `2`: firm `0` earns `2` and the two others `3`, as
the theorem on a deviant says. -/
example : profit (fun Q => 10 - Q) (fun y => y) ![(2 : ℝ), 3, 3] 0 = 2 ∧
    profit (fun Q => 10 - Q) (fun y => y) ![(2 : ℝ), 3, 3] 1 = 3 ∧
    profit (fun Q => 10 - Q) (fun y => y) ![(2 : ℝ), 3, 3] 0 <
      profit (fun Q => 10 - Q) (fun y => y) ![(2 : ℝ), 3, 3] 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [profit, Fin.sum_univ_three]
    norm_num
  · simp [profit, Fin.sum_univ_three]
    norm_num
  · rw [← profile_eq]
    exact profit_deviant_lt (fun x y h => by linarith) walrasian_three (Set.mem_univ 2)
      (by norm_num) (by decide)

/-- One round of imitation from `(2, 3, 3)` gives every firm the output `3`. -/
example {q' : Fin 3 → ℝ} (h : IsImitation (fun Q => 10 - Q) (fun y => y) ![(2 : ℝ), 3, 3] q') :
    q' = fun _ => 3 := by
  rw [← profile_eq] at h
  exact (isImitation_walrasian (fun x y h => by linarith) walrasian_three (Set.mem_univ 2)
    (by simp) 0).1 h

/-- With two firms, the demand `10 - Q` and the unit cost `1`, the Cournot outputs `3` of the
duopoly are an equilibrium and earn `9` each, while the Walrasian outputs `9 / 2` earn `0`. -/
example : MathlibExt.Economics.Cournot.IsCournotNash 10 1 1 1 3 3 ∧
    profit (fun Q => 10 - Q) (fun y => y) (fun _ : Fin 2 => (3 : ℝ)) 0 = 9 ∧
    IsWalrasian 2 (fun Q => 10 - Q) (fun y => y) Set.univ (9 / 2) ∧
    profit (fun Q => 10 - Q) (fun y => y) (fun _ : Fin 2 => (9 / 2 : ℝ)) 0 = 0 := by
  have hc := MathlibExt.Economics.Cournot.isCournotNash_linear (a := 10) (b := 1) (c₁ := 1)
    (c₂ := 1) one_pos (by norm_num) (by norm_num)
  norm_num at hc
  refine ⟨hc, ?_, ⟨Set.mem_univ _, isMaxOn_iff.2 fun y _ => ?_⟩, ?_⟩
  · simp [profit]
    norm_num
  · norm_num
  · simp [profit]
    norm_num

/-- With a linear demand, `N` firms at the Walrasian output produce together the competitive
quantity of the linear monopoly model. -/
example (m : MathlibExt.Economics.LinearMonopoly.Model) (N : ℕ) (hN : 0 < N) :
    N * ((m.a - m.c) / (m.b * N)) = MathlibExt.Economics.LinearMonopoly.competitiveQuantity m := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hb : m.b ≠ 0 := m.b_pos.ne'
  rw [MathlibExt.Economics.LinearMonopoly.competitiveQuantity]
  field_simp

/-- With one firm, the firm that produces `2` copies itself: one round of imitation need not give
the Walrasian output `9`, so at least two firms are needed. -/
example : IsWalrasian (Fintype.card (Fin 1)) (fun Q => 10 - Q) (fun y => y) Set.univ 9 ∧
    IsImitation (fun Q => 10 - Q) (fun y => y) (fun _ : Fin 1 => (2 : ℝ)) (fun _ => 2) ∧
    (fun _ : Fin 1 => (2 : ℝ)) ≠ fun _ => 9 := by
  refine ⟨⟨Set.mem_univ _, isMaxOn_iff.2 fun y _ => ?_⟩, fun i => ⟨0, fun k => le_of_eq (by
    rw [Subsingleton.elim k 0]), rfl⟩, fun h => ?_⟩
  · simp only [Fintype.card_fin]
    norm_num
  · have := congrFun h 0
    norm_num at this

/-- With the constant price `1` and the cost `y`, every output is Walrasian and every firm
earns `0`: a firm at another output then earns as much as the others, so the strict decrease of
the demand is needed. -/
example : IsWalrasian 2 (fun _ => 1) (fun y => y) Set.univ 0 ∧
    profit (fun _ => (1 : ℝ)) (fun y => y) ![1, 0] 0 =
      profit (fun _ => (1 : ℝ)) (fun y => y) ![1, 0] 1 := by
  refine ⟨⟨Set.mem_univ _, isMaxOn_iff.2 fun y _ => ?_⟩, ?_⟩
  · norm_num
  · simp [profit]

end DomainsTest.Economics.IndustrialOrganization.ImitationOfTheMostProfitable
