/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.BucketEliminationBayesNet
public import CSLibExtTest.MachineLearning.GraphicalModels.GraphicalModelsTests
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# Tests for bucket elimination on Bayesian networks

* The Asia network of Lauritzen and Spiegelhalter (1988) (`asia`), on `Bool` with `true` for yes
  and its eight nodes in a topological order: a visit to Asia (`0`, probability of yes `1/100`),
  smoking (`1`, `1/2`), tuberculosis (`2`, `1/20` after a visit and `1/100` otherwise), lung cancer
  (`3`, `1/10` for a smoker and `1/100` otherwise), bronchitis (`4`, `3/5` for a smoker and `3/10`
  otherwise), the deterministic node "tuberculosis or lung cancer" (`5`, yes exactly when node `2`
  or node `3` is yes), a positive X-ray (`6`, `49/50` when node `5` is yes and `1/20` otherwise)
  and dyspnoea (`7`, `9/10`, `7/10`, `4/5` and `1/10` when nodes `5` and `4` are both yes, when
  only node `5` is, when only node `4` is, and when neither is). The tests unfold the table,
  indicator and evidence factors directly, and check one joint probability, the probability of
  tuberculosis, a positive X-ray and dyspnoea for every ordering, an ordering that ranks
  tuberculosis first, a query set, and the deterministic node.
* The path `0 → 1 → 2` on `Bool` with asymmetric tables (`pathNet`): `P(X₀) = 1/5`,
  `P(X₁ | X₀) = 9/10`, `P(X₁ | ¬X₀) = 3/10`, `P(X₂ | X₁) = 4/5` and `P(X₂ | ¬X₁) = 1/10`, with the
  parents `pathPar` (vertex `2` has parent `1`, not the root). Its tree model with the evidence
  `X₂ = true` has the expected unary and edge factors, and elimination from the root agrees with
  variable elimination on that tree.
* The two-node network `rainNet` of the graphical-model tests: root messages of its tree model,
  with and without evidence.
* Controls: an observed and contradicted query node gives `0`; without the evidence factors,
  bucket elimination gives `1`; the Asia network is not a tree, and its root-star tree model gives
  weight `0` to an assignment of positive probability.

## References

* S. L. Lauritzen and D. J. Spiegelhalter, *Local computations with probabilities on graphical
  structures and their application to expert systems*, Journal of the Royal Statistical Society,
  Series B 50(2) (1988), 157-224: the Asia network.
-/

@[expose] public section

namespace Cslib.MachineLearning.BucketEliminationBayesNetTests

open Cslib.MachineLearning GraphicalModels BucketElimination GraphicalModelsTests Finset

/-- The parents in the Asia network (`asia`): node `2` has parent `0`, nodes `3` and `4` have
parent `1`, node `5` has parents `2` and `3`, node `6` has parent `5`, and node `7` has parents
`4` and `5`; nodes `0` and `1` have none. -/
def asiaPa (k : Fin 8) : Finset (Fin k) :=
  if h : (k : ℕ) = 2 then {⟨0, by omega⟩}
  else if h : (k : ℕ) = 3 then {⟨1, by omega⟩}
  else if h : (k : ℕ) = 4 then {⟨1, by omega⟩}
  else if h : (k : ℕ) = 5 then {⟨2, by omega⟩, ⟨3, by omega⟩}
  else if h : (k : ℕ) = 6 then {⟨5, by omega⟩}
  else if h : (k : ℕ) = 7 then {⟨4, by omega⟩, ⟨5, by omega⟩}
  else ∅

/-- The Asia network of Lauritzen and Spiegelhalter (1988) on `Bool`, with `true` for yes and the
parents `asiaPa`. The probability of yes is `1/100` for a visit to Asia (node `0`) and `1/2` for
smoking (`1`); `1/20` for tuberculosis (`2`) after a visit and `1/100` otherwise; `1/10` for lung
cancer (`3`) and `3/5` for bronchitis (`4`) for a smoker, and `1/100` and `3/10` otherwise; `1`
for "tuberculosis or lung cancer" (`5`) when node `2` or node `3` is yes and `0` otherwise;
`49/50` for a positive X-ray (`6`) when node `5` is yes and `1/20` otherwise; and for dyspnoea
(`7`), `9/10` when nodes `5` and `4` are yes, `7/10` when only node `5` is, `4/5` when only node
`4` is, and `1/10` when neither is. -/
noncomputable def asia : BayesNet Bool 8 where
  pa := asiaPa
  cpt k u :=
    if h0 : (k : ℕ) = 0 then coin (1 / 100) (by norm_num) (by norm_num)
    else if h1 : (k : ℕ) = 1 then coin (1 / 2) (by norm_num) (by norm_num)
    else if h2 : (k : ℕ) = 2 then
      if u ⟨⟨0, by omega⟩, by simp [asiaPa, h2]⟩ then coin (1 / 20) (by norm_num) (by norm_num)
      else coin (1 / 100) (by norm_num) (by norm_num)
    else if h3 : (k : ℕ) = 3 then
      if u ⟨⟨1, by omega⟩, by simp [asiaPa, h3]⟩ then coin (1 / 10) (by norm_num) (by norm_num)
      else coin (1 / 100) (by norm_num) (by norm_num)
    else if h4 : (k : ℕ) = 4 then
      if u ⟨⟨1, by omega⟩, by simp [asiaPa, h4]⟩ then coin (3 / 5) (by norm_num) (by norm_num)
      else coin (3 / 10) (by norm_num) (by norm_num)
    else if h5 : (k : ℕ) = 5 then
      if u ⟨⟨2, by omega⟩, by simp [asiaPa, h5]⟩ || u ⟨⟨3, by omega⟩, by simp [asiaPa, h5]⟩ then
        coin 1 (by norm_num) (by norm_num)
      else coin 0 (by norm_num) (by norm_num)
    else if h6 : (k : ℕ) = 6 then
      if u ⟨⟨5, by omega⟩, by simp [asiaPa, h6]⟩ then coin (49 / 50) (by norm_num) (by norm_num)
      else coin (1 / 20) (by norm_num) (by norm_num)
    else
      have h7 : (k : ℕ) = 7 := by have := k.2; omega
      if u ⟨⟨5, by omega⟩, by simp [asiaPa, h7]⟩ then
        if u ⟨⟨4, by omega⟩, by simp [asiaPa, h7]⟩ then coin (9 / 10) (by norm_num) (by norm_num)
        else coin (7 / 10) (by norm_num) (by norm_num)
      else if u ⟨⟨4, by omega⟩, by simp [asiaPa, h7]⟩ then
        coin (4 / 5) (by norm_num) (by norm_num)
      else coin (1 / 10) (by norm_num) (by norm_num)

/-- The path `0 → 1 → 2` on `Bool` with asymmetric tables: `P(X₀) = 1/5`,
`P(X₁ | X₀) = 9/10`, `P(X₁ | ¬X₀) = 3/10`, `P(X₂ | X₁) = 4/5` and `P(X₂ | ¬X₁) = 1/10`. -/
noncomputable def pathNet : BayesNet Bool 3 where
  pa k := if h : (k : ℕ) = 1 then {⟨0, by omega⟩}
    else if h : (k : ℕ) = 2 then {⟨1, by omega⟩} else ∅
  cpt k u :=
    if h1 : (k : ℕ) = 1 then
      if u ⟨⟨0, by omega⟩, by simp [h1]⟩ then coin (9 / 10) (by norm_num) (by norm_num)
      else coin (3 / 10) (by norm_num) (by norm_num)
    else if h2 : (k : ℕ) = 2 then
      if u ⟨⟨1, by omega⟩, by simp [h2]⟩ then coin (4 / 5) (by norm_num) (by norm_num)
      else coin (1 / 10) (by norm_num) (by norm_num)
    else coin (1 / 5) (by norm_num) (by norm_num)

/-- The parents of the path `0 → 1 → 2` as a tree: vertex `1` has parent `0` and vertex `2` has
parent `1`, not the root. -/
def pathPar (k : Fin 2) : Fin (k + 1) :=
  Fin.last k

-- Direct unfolding of each new definition (asymmetric parameters).
theorem tF1_tableFactor_asia :
    (asia.tableFactor 7).scope = ({4, 5, 7} : Finset (Fin 8)) ∧
      (asia.tableFactor 0).scope = ({0} : Finset (Fin 8)) ∧
      (asia.tableFactor 7).fn ![false, false, false, false, false, true, false, true] = 7 / 10 ∧
      (asia.tableFactor 7).fn ![false, false, false, false, true, false, false, true] = 4 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [BayesNet.tableFactor, BayesNet.paVal, parentSet, asia, asiaPa]
    decide
  · simp only [BayesNet.tableFactor, BayesNet.paVal, parentSet, asia, asiaPa]
    decide
  · simp only [BayesNet.tableFactor, BayesNet.paVal, parentSet, asia, asiaPa]
    simp [coin_true]
  · simp only [BayesNet.tableFactor, BayesNet.paVal, parentSet, asia, asiaPa]
    simp [coin_true]

theorem tF2_indicator :
    (Factor.indicator (D := fun _ : Fin 8 => Bool) (R := ℝ) 6 true).scope = {6} ∧
      (Factor.indicator (D := fun _ : Fin 8 => Bool) (R := ℝ) 6 true).fn
        (Function.update (fun _ => false) 6 true) = 1 ∧
      (Factor.indicator (D := fun _ : Fin 8 => Bool) (R := ℝ) 6 true).fn (fun _ => false) = 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [Factor.indicator, Function.update_self]
  · simp [Factor.indicator]

theorem tF3_evidenceFactors :
    (evidenceFactors (R := ℝ) ({7, 2, 6} : Finset (Fin 8)) fun _ => true) =
      [Factor.indicator 2 true, Factor.indicator 6 true, Factor.indicator 7 true] := by
  have h :
      (List.finRange 8).filter (· ∈ ({7, 2, 6} : Finset (Fin 8))) =
        [2, 6, 7] := by
    decide
  simp only [evidenceFactors, h]
  rfl

-- Asia network.
theorem tA1_asia_joint :
    asia.joint ![false, true, false, true, true, true, true, true] = 12966723 / 500000000 := by
  rw [BayesNet.joint_eq_prod, Fin.prod_univ_eight]
  simp [asia, asiaPa, coin_true, coin_false, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num

private theorem ebn_tb_sum_fin0 (h : (Fin 0 → Bool) → ℝ) :
    ∑ y, h y = h ![] := by
  apply Finset.sum_eq_single
  · intro y _ hy
    exact absurd (Subsingleton.elim y ![]) hy
  · intro hne
    exact absurd (Finset.mem_univ ![]) hne

/-- P(tuberculosis, positive X-ray, dyspnoea), every ordering. -/
theorem tA2_asia_bucketElim (order : Fin 8 ≃ Fin 8) (x : Fin 8 → Bool) :
    bucketElim order (asia.tableFactors ++ evidenceFactors {2, 6, 7} fun _ => true) x =
      50323 / 6250000 := by
  rw [BayesNet.bucketElim_eq_evidenceProb]
  unfold BayesNet.evidenceProb
  rw [Finset.sum_filter]
  rw [sum_snoc, sum_snoc, sum_snoc, sum_snoc, sum_snoc, sum_snoc, sum_snoc, sum_snoc]
  rw [ebn_tb_sum_fin0]
  simp
  repeat
    (conv in (asia.joint _) =>
      rw [BayesNet.joint_eq_prod]
      rw [Fin.prod_univ_eight]
      simp [asia, asiaPa, coin_true, coin_false])
  norm_num

/-- Elimination initiated by tuberculosis, with evidence X-ray and dyspnoea. -/
theorem tA3_asia_elimBel (x : Fin 8 → Bool) :
    ((pendingAt (Equiv.swap (0 : Fin 8) 2)
        (asia.tableFactors ++ evidenceFactors {6, 7} fun _ => true) 2).map fun f => f.fn x).prod =
      if x 2 = true then 50323 / 6250000 else 156546061 / 2500000000 := by
  have hv : ∀ u, (Equiv.swap (0 : Fin 8) 2) 2 ≤ (Equiv.swap (0 : Fin 8) 2) u := by
    intro u
    rw [Equiv.swap_apply_right]
    exact Fin.zero_le _
  have hvE : (2 : Fin 8) ∉ ({6, 7} : Finset (Fin 8)) := by decide
  have hPB := BayesNet.prod_pendingAt_eq_evidenceProb asia (Equiv.swap (0 : Fin 8) 2) hv hvE
    (fun _ => true) x
  rw [hPB]
  by_cases hx : x 2 = true
  · rw [ite_eq_left hx, hx]
    have hupd : Function.update (fun _ : Fin 8 => true) 2 true = fun _ => true := by
      funext i
      by_cases hi : i = 2
      · simp [hi, Function.update_self]
      · simp [hi, Function.update_of_ne]
    rw [hupd]
    rw [show insert 2 ({6, 7} : Finset (Fin 8)) = {2, 6, 7} from by decide]
    have hT2 := tA2_asia_bucketElim (Equiv.refl (Fin 8)) x
    rw [BayesNet.bucketElim_eq_evidenceProb] at hT2
    exact hT2
  · rw [ite_eq_right hx]
    have hxF : x 2 = false := by cases h : x 2 <;> simp_all
    rw [hxF]
    unfold BayesNet.evidenceProb
    rw [Finset.sum_filter]
    rw [sum_snoc, sum_snoc, sum_snoc, sum_snoc, sum_snoc, sum_snoc, sum_snoc, sum_snoc]
    rw [ebn_tb_sum_fin0]
    simp [Function.update_self, Function.update_of_ne]
    repeat
      (conv in (asia.joint _) =>
        rw [BayesNet.joint_eq_prod]
        rw [Fin.prod_univ_eight]
        simp [asia, asiaPa, coin_true, coin_false])
    norm_num

/-- A query set {tuberculosis, lung cancer} with evidence X-ray. -/
theorem tA4_asia_query_set (x : Fin 8 → Bool) :
    bucketElim (Equiv.refl (Fin 8)) (asia.tableFactors ++ evidenceFactors {2, 3, 6} fun _ => true) x =
      7007 / 12500000 := by
  rw [BayesNet.bucketElim_eq_evidenceProb]
  unfold BayesNet.evidenceProb
  rw [Finset.sum_filter]
  rw [sum_snoc, sum_snoc, sum_snoc, sum_snoc, sum_snoc, sum_snoc, sum_snoc, sum_snoc]
  rw [ebn_tb_sum_fin0]
  simp
  repeat
    (conv in (asia.joint _) =>
      rw [BayesNet.joint_eq_prod]
      rw [Fin.prod_univ_eight]
      simp [asia, asiaPa, coin_true, coin_false])
  norm_num

/-- The node `tuberculosis or lung cancer` is deterministic. -/
theorem tA5_asia_either (order : Fin 8 ≃ Fin 8) (x : Fin 8 → Bool) :
    bucketElim order (asia.tableFactors ++
      evidenceFactors {2, 3, 5} ![false, false, false, false, false, true, false, false]) x = 0 := by
  rw [BayesNet.bucketElim_eq_evidenceProb]
  unfold BayesNet.evidenceProb
  apply Finset.sum_eq_zero
  intro y hy
  obtain ⟨-, hcond⟩ := Finset.mem_filter.mp hy
  rw [BayesNet.joint_eq_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ 5)
  simp [asia, asiaPa, coin_true, Matrix.cons_val, hcond]

-- Tree specialization.
theorem tT1_toTreeModel_path :
    (pathNet.toTreeModel pathPar {2} fun _ => true).unary 0 true = 1 / 5 ∧
      (pathNet.toTreeModel pathPar {2} fun _ => true).unary 1 false = 1 ∧
      (pathNet.toTreeModel pathPar {2} fun _ => true).unary 2 false = 0 ∧
      (pathNet.toTreeModel pathPar {2} fun _ => true).unary 2 true = 1 ∧
      (pathNet.toTreeModel pathPar {2} fun _ => true).pair 0 true false = 3 / 10 ∧
      (pathNet.toTreeModel pathPar {2} fun _ => true).pair 0 false true = 1 / 10 ∧
      (pathNet.toTreeModel pathPar {2} fun _ => true).pair 1 true false = 1 / 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [BayesNet.toTreeModel, pathNet]
    simp [coin_true]
  · simp only [BayesNet.toTreeModel, pathNet]
    simp
  · simp only [BayesNet.toTreeModel, pathNet]
    simp
  · simp only [BayesNet.toTreeModel, pathNet]
    simp
  · simp only [BayesNet.toTreeModel, pathNet]
    simp [coin_true]
  · simp only [BayesNet.toTreeModel, pathNet]
    simp [coin_false]
    norm_num
  · simp only [BayesNet.toTreeModel, pathNet]
    simp [coin_true]

theorem tT2_path_agreement :
    (∀ x : Fin 3 → Bool,
      ((pendingAt (Equiv.refl (Fin 3)) (pathNet.tableFactors ++ evidenceFactors {2} fun _ => true)
          0).map fun f => f.fn x).prod =
        (pathNet.toTreeModel pathPar {2} fun _ => true).rootMessage (x 0)) ∧
      (pathNet.toTreeModel pathPar {2} fun _ => true).rootMessage true = 73 / 500 ∧
      (pathNet.toTreeModel pathPar {2} fun _ => true).rootMessage false = 31 / 125 := by
  have hpa : ∀ k : Fin 2, pathNet.pa k.succ = {pathPar k} := by
    intro k
    fin_cases k
    · simp only [pathNet, pathPar]
      decide
    · simp only [pathNet, pathPar]
      decide
  have h0 : ∀ u, (Equiv.refl (Fin 3)) 0 ≤ (Equiv.refl (Fin 3)) u := by
    intro u
    simp only [Equiv.refl_apply]
    exact Fin.zero_le u
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact BayesNet.prod_pendingAt_eq_rootMessage pathNet hpa _ h0 _ _ _
  · simp only [TreeModel.rootMessage, TreeModel.eliminate, TreeModel.message,
      TreeModel.lastParent, BayesNet.toTreeModel, pathNet, pathPar]
    simp [coin_true, coin_false]
    norm_num
  · simp only [TreeModel.rootMessage, TreeModel.eliminate, TreeModel.message,
      TreeModel.lastParent, BayesNet.toTreeModel, pathNet, pathPar]
    simp [coin_true, coin_false]
    norm_num

theorem tT3_rain_tree :
    (rainNet.toTreeModel (fun _ => 0) {1} fun _ => true).rootMessage true = 9 / 50 ∧
      (rainNet.toTreeModel (fun _ => 0) {1} fun _ => true).rootMessage false = 2 / 25 ∧
      (rainNet.toTreeModel (fun _ => 0) ∅ fun _ => true).rootMessage true = 1 / 5 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [TreeModel.rootMessage, TreeModel.eliminate, TreeModel.message,
      TreeModel.lastParent, BayesNet.toTreeModel, rainNet]
    simp [coin_true]
    norm_num
  · simp only [TreeModel.rootMessage, TreeModel.eliminate, TreeModel.message,
      TreeModel.lastParent, BayesNet.toTreeModel, rainNet]
    simp [coin_true, coin_false]
    norm_num
  · simp only [TreeModel.rootMessage, TreeModel.eliminate, TreeModel.message,
      TreeModel.lastParent, BayesNet.toTreeModel, rainNet]
    simp [coin_true, coin_false]

-- Negative controls.
/-- `BayesNet.prod_pendingAt_eq_evidenceProb` needs the query node unobserved: observed and
contradicted, the pending product is `0` while the probability on its right is `4/5`. -/
theorem tN1_observed_query :
    ((pendingAt (Equiv.refl (Fin 2)) (rainNet.tableFactors ++ evidenceFactors {0} fun _ => true)
        0).map fun f => f.fn (fun _ => false)).prod = 0 ∧
      rainNet.evidenceProb (insert 0 {0}) (Function.update (fun _ => true) 0 false) = 4 / 5 := by
  refine ⟨?_, ?_⟩
  · have hfil : (List.finRange 2).reverse.filter
        (fun i => (Equiv.refl (Fin 2)) 0 < i) = [1] := by decide
    unfold pendingAt
    rw [hfil]
    simp only [List.foldl_cons, List.foldl_nil, Equiv.refl_symm,
      Equiv.refl_apply]
    have hrange : (List.finRange 2).filter
        (· ∈ ({0} : Finset (Fin 2))) = [0] := by decide
    have hev : evidenceFactors (R := ℝ) ({0} : Finset (Fin 2))
        (fun _ => true) = [Factor.indicator (D := fun _ : Fin 2 => Bool)
          (R := ℝ) 0 true] := by
      simp only [evidenceFactors, hrange]
      rfl
    have hscope : (1 : Fin 2) ∉
        (Factor.indicator (D := fun _ : Fin 2 => Bool) (R := ℝ) 0 true).scope := by
      simp only [Factor.indicator]
      decide
    have hmemF : Factor.indicator (D := fun _ : Fin 2 => Bool) (R := ℝ) 0 true ∈
        rainNet.tableFactors ++ evidenceFactors {0} fun _ => true := by
      rw [hev]
      exact List.mem_append.mpr (Or.inr (by simp))
    have hmemElim : Factor.indicator (D := fun _ : Fin 2 => Bool) (R := ℝ) 0 true ∈
        eliminate (1 : Fin 2)
          (rainNet.tableFactors ++ evidenceFactors {0} fun _ => true) := by
      unfold eliminate
      exact List.mem_append.mpr
        (Or.inl (List.mem_filter.mpr ⟨hmemF, by simp [hscope]⟩))
    have hval : (Factor.indicator (D := fun _ : Fin 2 => Bool) (R := ℝ) 0 true).fn
        (fun _ => false) = (0 : ℝ) := by
      simp [Factor.indicator]
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨_, hmemElim, hval⟩
  · have hins : insert 0 ({0} : Finset (Fin 2)) = {0} := by decide
    rw [hins]
    unfold BayesNet.evidenceProb
    rw [Finset.sum_filter]
    rw [sum_snoc, sum_snoc]
    rw [ebn_tb_sum_fin0]
    simp [Function.update_self]
    repeat
      (conv in (rainNet.joint _) =>
        rw [BayesNet.joint_eq_prod]
        rw [Fin.prod_univ_two]
        simp [rainNet, coin_true, coin_false])
    norm_num

/-- The evidence factors matter: without them bucket elimination gives `1`. -/
theorem tN2_evidence_needed (x : Fin 2 → Bool) :
    bucketElim (Equiv.refl (Fin 2)) rainNet.tableFactors x = 1 ∧
      bucketElim (Equiv.refl (Fin 2)) (rainNet.tableFactors ++ evidenceFactors {1} fun _ => true) x =
        13 / 50 := by
  refine ⟨?_, ?_⟩
  · have hempty : (List.finRange 2).filter
        (· ∈ (∅ : Finset (Fin 2))) = [] := by decide
    have hev : evidenceFactors (R := ℝ) (∅ : Finset (Fin 2)) x = [] := by
      simp only [evidenceFactors, hempty]
      rfl
    have happ : rainNet.tableFactors =
        rainNet.tableFactors ++ evidenceFactors (∅ : Finset (Fin 2)) x := by
      rw [hev, List.append_nil]
    rw [happ, BayesNet.bucketElim_eq_evidenceProb,
      BayesNet.evidenceProb_empty]
  · rw [BayesNet.bucketElim_eq_evidenceProb]
    unfold BayesNet.evidenceProb
    rw [Finset.sum_filter]
    rw [sum_snoc, sum_snoc]
    rw [ebn_tb_sum_fin0]
    simp
    repeat
      (conv in (rainNet.joint _) =>
        rw [BayesNet.joint_eq_prod]
        rw [Fin.prod_univ_two]
        simp [rainNet, coin_true, coin_false])
    norm_num

/-- `BayesNet.weight_toTreeModel` needs the tree hypothesis: Asia is not a tree, and its root-star
tree model gives weight `0` to an assignment of positive probability. -/
theorem tN3_tree_hypothesis :
    (¬ ∃ par : (k : Fin 7) → Fin (k + 1), ∀ k, asia.pa k.succ = {par k}) ∧
      (asia.toTreeModel (fun _ => 0) ∅ fun _ => true).weight
        ![false, false, true, false, false, true, false, false] = 0 ∧
      asia.joint ![false, false, true, false, false, true, false, false] = 205821 / 10000000000 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨par, hpar⟩ := h
    have h1 : asia.pa (0 : Fin 7).succ = ∅ := by decide
    have h0 := hpar 0
    rw [h1] at h0
    exact Finset.singleton_ne_empty _ h0.symm
  · have hs4 : (4 : Fin 7).succ = 5 := by decide
    have hpar4 : (asia.toTreeModel (fun _ => 0) ∅ fun _ => true).parent 4 = 0 := by decide
    unfold TreeModel.weight
    rw [mul_eq_zero]
    refine Or.inr ?_
    apply Finset.prod_eq_zero (Finset.mem_univ 4)
    rw [hpar4]
    simp [BayesNet.toTreeModel, asia, asiaPa, coin_true, Matrix.cons_val, hs4]
  · rw [BayesNet.joint_eq_prod, Fin.prod_univ_eight]
    simp [asia, asiaPa, coin_true, coin_false, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num

end Cslib.MachineLearning.BucketEliminationBayesNetTests
