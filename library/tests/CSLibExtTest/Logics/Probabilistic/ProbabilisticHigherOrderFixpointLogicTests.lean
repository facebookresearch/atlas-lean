/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Probabilistic.ProbabilisticHigherOrderFixpointLogic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum

/-! # Tests for probabilistic higher-order fixpoint logic -/

open MathlibExt.Logic.ProbabilisticHigherOrderFixpointLogicWanted
open Cslib.Probabilistic
open scoped ENNReal

namespace Cslib.Probabilistic.PHFLTest

/-! ## Degenerate case 1: single state and empty atomic alphabet -/

private noncomputable def emptyAtomChain : DTMC (Fin 1) Empty where
  initial := 0
  transition _ := PMF.pure 0
  label _ := ∅

private theorem emptyAtom_hneg :
    ∀ (s : Fin 1) (p : Empty), Empty.elim p ∈ emptyAtomChain.label s ↔ p ∉ emptyAtomChain.label s :=
  fun _ p => p.elim

-- `probabilisticHigherOrderFixpointLogic` agrees definitionally with the general construction.
example :
    probabilisticHigherOrderFixpointLogic (Fin 1) Empty emptyAtomChain Empty.elim emptyAtom_hneg =
      PHFL.semantics emptyAtomChain := rfl

-- Degenerate fixpoints on `Empty`: `μ X. X = 0` and `ν X. X = 1`.
example :
    (PHFL.semantics emptyAtomChain).eval
      (.mu (.var .zero) : Formula Empty [] .prop) (emptyEnvironment (Fin 1)) 0 = 0 := by
  let E := PHFL.semantics emptyAtomChain
  rw [E.mu_eq]
  apply le_antisymm _ bot_le
  have hle : ((E.eval (.var .zero : Formula Empty [.prop] .prop)).comp
      (extendHom (τ := .prop) (emptyEnvironment (Fin 1)))).lfp ≤
      (fun _ => (0 : unitInterval)) := by
    apply OrderHom.lfp_le
    intro s
    change E.eval (.var .zero : Formula Empty [.prop] .prop)
      (extendEnvironment (emptyEnvironment (Fin 1)) (fun _ => 0)) s ≤ 0
    rw [E.var_eq]
    exact le_rfl
  exact hle 0

example :
    (PHFL.semantics emptyAtomChain).eval
      (.nu (.var .zero) : Formula Empty [] .prop) (emptyEnvironment (Fin 1)) 0 = 1 := by
  let E := PHFL.semantics emptyAtomChain
  rw [E.nu_eq]
  apply le_antisymm le_top
  have hle : (fun _ => (1 : unitInterval)) ≤
      ((E.eval (.var .zero : Formula Empty [.prop] .prop)).comp
        (extendHom (τ := .prop) (emptyEnvironment (Fin 1)))).gfp := by
    apply OrderHom.le_gfp
    intro s
    change (1 : unitInterval) ≤ E.eval (.var .zero : Formula Empty [.prop] .prop)
      (extendEnvironment (emptyEnvironment (Fin 1)) (fun _ => 1)) s
    rw [E.var_eq]
    exact le_rfl
  exact hle 0

-- β-reduction of `(λ X. X) (ν X. X)` evaluates to `1`.
example :
    (PHFL.semantics emptyAtomChain).eval
      (.app (.lam (.var .zero)) (.nu (.var .zero)) : Formula Empty [] .prop)
      (emptyEnvironment (Fin 1)) 0 = 1 := by
  let E := PHFL.semantics emptyAtomChain
  rw [E.app_eq, E.lam_eq]
  change E.eval (.var .zero : Formula Empty [.prop] .prop)
    (extendEnvironment (emptyEnvironment (Fin 1))
      (E.eval (.nu (.var .zero) : Formula Empty [] .prop) (emptyEnvironment (Fin 1)))) 0 = 1
  rw [E.var_eq]
  change E.eval (.nu (.var .zero) : Formula Empty [] .prop) (emptyEnvironment (Fin 1)) 0 = 1
  rw [E.nu_eq]
  apply le_antisymm le_top
  have hle : (fun _ => (1 : unitInterval)) ≤
      ((E.eval (.var .zero : Formula Empty [.prop] .prop)).comp
        (extendHom (τ := .prop) (emptyEnvironment (Fin 1)))).gfp := by
    apply OrderHom.le_gfp
    intro s
    change (1 : unitInterval) ≤ E.eval (.var .zero : Formula Empty [.prop] .prop)
      (extendEnvironment (emptyEnvironment (Fin 1)) (fun _ => 1)) s
    rw [E.var_eq]
    exact le_rfl
  exact hle 0

/-! ## Degenerate case 2: chain without negation closure on `AP` -/

private noncomputable def noNegChain : DTMC (Fin 1) Unit where
  initial := 0
  transition _ := PMF.pure 0
  label _ := {()}

-- No negation map exists on `Unit` for `noNegChain`, yet `PHFL.semantics` still applies.
example : ¬ ∃ negAP : Unit → Unit,
    ∀ s p, negAP p ∈ noNegChain.label s ↔ p ∉ noNegChain.label s := by
  rintro ⟨negAP, h⟩
  have h0 := h 0 ()
  have hmem : () ∈ noNegChain.label 0 := rfl
  have hneg_eq : negAP () = () := Subsingleton.elim _ _
  rw [hneg_eq] at h0
  exact h0.mp hmem hmem

example : (PHFL.semantics noNegChain).satisfies (.atom ()) := by
  change (PHFL.semantics noNegChain).eval (.atom ()) (emptyEnvironment (Fin 1)) 0 = 1
  rw [(PHFL.semantics noNegChain).atom_eq]
  simp [indicator, noNegChain]

/-! ## Three-state probabilistic chain with fractional and zero-probability transitions -/

private def threeProbs (s t : Fin 3) : ℚ :=
  match s.val, t.val with
  | 0, 1 => 1 / 3
  | 0, 2 => 2 / 3
  | 1, 1 => 1
  | 2, 2 => 1
  | _, _ => 0

private theorem threeProbs_nonneg (s t : Fin 3) : 0 ≤ threeProbs s t := by
  fin_cases s <;> fin_cases t <;> norm_num [threeProbs]

private theorem threeProbs_le_one (s t : Fin 3) : threeProbs s t ≤ 1 := by
  fin_cases s <;> fin_cases t <;> norm_num [threeProbs]

private theorem threeProbs_row_sum (s : Fin 3) : ∑ t : Fin 3, threeProbs s t = 1 := by
  rw [Fin.sum_univ_three]
  fin_cases s <;> norm_num [threeProbs]

private noncomputable def threeChain : DTMC (Fin 3) Bool where
  initial := 0
  transition s := PMF.ofFintype (fun t => ENNReal.ofReal (threeProbs s t : ℝ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => by exact_mod_cast threeProbs_nonneg s t)]
    have hsum : (∑ t : Fin 3, (threeProbs s t : ℝ)) = 1 := by
      exact_mod_cast threeProbs_row_sum s
    rw [hsum, ENNReal.ofReal_one])
  label s := if s = 1 then {true} else {false}

private theorem threeChain_hneg :
    ∀ (s : Fin 3) (p : Bool), (!p) ∈ threeChain.label s ↔ p ∉ threeChain.label s := by
  intro s p
  fin_cases s <;> cases p <;> simp [threeChain]

private noncomputable def threeSem : Semantics threeChain :=
  probabilisticHigherOrderFixpointLogic (Fin 3) Bool threeChain (!·) threeChain_hneg

private theorem three_trans_toReal (s t : Fin 3) :
    (threeChain.transition s t).toReal = (threeProbs s t : ℝ) := by
  simp only [threeChain, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (by exact_mod_cast threeProbs_nonneg s t)

private theorem three_trans_pos_0 :
    0 < threeChain.transition 0 1 ∧ 0 < threeChain.transition 0 2 ∧
      ¬ 0 < threeChain.transition 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [threeChain, PMF.ofFintype_apply, threeProbs]
  · simp [threeChain, PMF.ofFintype_apply, threeProbs]
  · simp [threeChain, PMF.ofFintype_apply, threeProbs]

private theorem three_trans_pos_1 :
    0 < threeChain.transition 1 1 ∧ ¬ 0 < threeChain.transition 1 0 ∧
      ¬ 0 < threeChain.transition 1 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [threeChain, PMF.ofFintype_apply, threeProbs]

private theorem three_trans_pos_2 :
    0 < threeChain.transition 2 2 ∧ ¬ 0 < threeChain.transition 2 0 ∧
      ¬ 0 < threeChain.transition 2 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [threeChain, PMF.ofFintype_apply, threeProbs]

private theorem eval_atom_true (s : Fin 3) :
    threeSem.eval (.atom true) (emptyEnvironment (Fin 3)) s = if s = 1 then 1 else 0 := by
  rw [threeSem.atom_eq]
  fin_cases s <;> simp [indicator, threeChain]

private theorem eval_atom_false (s : Fin 3) :
    threeSem.eval (.atom false) (emptyEnvironment (Fin 3)) s = if s = 1 then 0 else 1 := by
  rw [threeSem.atom_eq]
  fin_cases s <;> simp [indicator, threeChain]

-- Uniqueness: any `Semantics threeChain` equals `threeSem`.
example (E : Semantics threeChain) : E = threeSem :=
  PHFL.semantics_unique threeChain E threeSem

-- Next modality gives the exact fractional probabilities `1/3` and `2/3` at state `0`.
private theorem eval_next_true_zero :
    (threeSem.eval (.next (.atom true)) (emptyEnvironment (Fin 3)) 0 : ℝ) = 1 / 3 := by
  rw [threeSem.next_eq, Fin.sum_univ_three]
  simp [three_trans_toReal, threeProbs, eval_atom_true]

private theorem eval_next_false_zero :
    (threeSem.eval (.next (.atom false)) (emptyEnvironment (Fin 3)) 0 : ℝ) = 2 / 3 := by
  rw [threeSem.next_eq, Fin.sum_univ_three]
  simp [three_trans_toReal, threeProbs, eval_atom_false]

-- Disjunction and conjunction on fractional values at state `0`.
example :
    (threeSem.eval (.disj (.next (.atom true)) (.next (.atom false)))
      (emptyEnvironment (Fin 3)) 0 : ℝ) = 2 / 3 := by
  rw [threeSem.disj_eq]
  change max (threeSem.eval (.next (.atom true)) (emptyEnvironment (Fin 3)) 0 : ℝ)
    (threeSem.eval (.next (.atom false)) (emptyEnvironment (Fin 3)) 0 : ℝ) = 2 / 3
  rw [eval_next_true_zero, eval_next_false_zero]
  norm_num

example :
    (threeSem.eval (.conj (.next (.atom true)) (.next (.atom false)))
      (emptyEnvironment (Fin 3)) 0 : ℝ) = 1 / 3 := by
  rw [threeSem.conj_eq]
  change min (threeSem.eval (.next (.atom true)) (emptyEnvironment (Fin 3)) 0 : ℝ)
    (threeSem.eval (.next (.atom false)) (emptyEnvironment (Fin 3)) 0 : ℝ) = 1 / 3
  rw [eval_next_true_zero, eval_next_false_zero]
  norm_num

-- Box and diamond ignore zero-probability transitions.
example :
    threeSem.eval (.box (.atom true)) (emptyEnvironment (Fin 3)) 0 = 0 ∧
    threeSem.eval (.box (.atom true)) (emptyEnvironment (Fin 3)) 1 = 1 ∧
    threeSem.eval (.diamond (.atom true)) (emptyEnvironment (Fin 3)) 0 = 1 ∧
    threeSem.eval (.diamond (.atom true)) (emptyEnvironment (Fin 3)) 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [threeSem.box_eq]
    apply le_antisymm _ bot_le
    calc (⨅ t : Fin 3, ⨅ (_ : 0 < threeChain.transition 0 t),
            threeSem.eval (.atom true) (emptyEnvironment (Fin 3)) t)
        ≤ threeSem.eval (.atom true) (emptyEnvironment (Fin 3)) 2 :=
          iInf_le_of_le 2 (iInf_le_of_le three_trans_pos_0.2.1 le_rfl)
      _ = 0 := by simp [eval_atom_true]
  · rw [threeSem.box_eq]
    apply le_antisymm le_top
    refine le_iInf fun t => le_iInf fun ht => ?_
    fin_cases t
    · exact absurd ht three_trans_pos_1.2.1
    · rw [eval_atom_true]; exact le_rfl
    · exact absurd ht three_trans_pos_1.2.2
  · rw [threeSem.diamond_eq]
    apply le_antisymm le_top
    calc (1 : unitInterval)
        = threeSem.eval (.atom true) (emptyEnvironment (Fin 3)) 1 := by simp [eval_atom_true]
      _ ≤ ⨆ t : Fin 3, ⨆ (_ : 0 < threeChain.transition 0 t),
            threeSem.eval (.atom true) (emptyEnvironment (Fin 3)) t :=
          le_iSup_of_le 1 (le_iSup_of_le three_trans_pos_0.1 le_rfl)
  · rw [threeSem.diamond_eq]
    apply le_antisymm _ bot_le
    refine iSup_le fun t => iSup_le fun ht => ?_
    fin_cases t
    · exact absurd ht three_trans_pos_2.2.1
    · exact absurd ht three_trans_pos_2.2.2
    · rw [eval_atom_true]; exact le_rfl

-- Threshold boundaries: `> 1/3` vs `≥ 1/3` at `1/3`, strict `> 0` at `0` and `1/3`, and `≥ 1`.
private def thrGtThird : Threshold := .gt (1 / 3) (by norm_num) (by norm_num)
private def thrGeThird : Threshold := .ge (1 / 3) (by norm_num) (by norm_num)
private def thrGtZero : Threshold := .gt 0 (by norm_num) (by norm_num)
private def thrGeOne : Threshold := .ge 1 (by norm_num) (by norm_num)

example :
    threeSem.eval (.threshold (.next (.atom true)) thrGtThird) (emptyEnvironment (Fin 3)) 0 = 0 ∧
    threeSem.eval (.threshold (.next (.atom true)) thrGeThird) (emptyEnvironment (Fin 3)) 0 = 1 ∧
    threeSem.eval (.threshold (.atom true) thrGtZero) (emptyEnvironment (Fin 3)) 0 = 0 ∧
    threeSem.eval (.threshold (.next (.atom true)) thrGtZero) (emptyEnvironment (Fin 3)) 0 = 1 ∧
    threeSem.eval (.threshold (.next (.atom true)) thrGeOne) (emptyEnvironment (Fin 3)) 0 = 0 ∧
    threeSem.eval (.threshold (.atom true) thrGeOne) (emptyEnvironment (Fin 3)) 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [threeSem.threshold_eq]
    simp [indicator, Threshold.holds, thrGtThird, eval_next_true_zero]
  · rw [threeSem.threshold_eq]
    simp [indicator, Threshold.holds, thrGeThird, eval_next_true_zero]
  · rw [threeSem.threshold_eq]
    simp [indicator, Threshold.holds, thrGtZero, eval_atom_true]
  · rw [threeSem.threshold_eq]
    simp [indicator, Threshold.holds, thrGtZero, eval_next_true_zero]
  · rw [threeSem.threshold_eq]
    simp [indicator, Threshold.holds, thrGeOne, eval_next_true_zero]
    norm_num
  · rw [threeSem.threshold_eq]
    simp [indicator, Threshold.holds, thrGeOne, eval_atom_true]

-- Higher-order λ-abstraction and application: `(λ X. ○ X) p` has value `1/3` at state `0`.
example :
    (threeSem.eval (.app (.lam (.next (.var .zero))) (.atom true))
      (emptyEnvironment (Fin 3)) 0 : ℝ) = 1 / 3 := by
  rw [threeSem.app_eq, threeSem.lam_eq]
  change (threeSem.eval (.next (.var .zero))
    (extendEnvironment (emptyEnvironment (Fin 3))
      (threeSem.eval (.atom true) (emptyEnvironment (Fin 3)))) 0 : ℝ) = 1 / 3
  rw [threeSem.next_eq, Fin.sum_univ_three]
  simp [threeSem.var_eq, extendEnvironment, three_trans_toReal, threeProbs, eval_atom_true]

-- Order-0 least fixpoint `μ X. p ∨ ○ X` evaluates to `1/3` at state `0`.
example :
    (threeSem.eval (.mu (.disj (.atom true) (.next (.var .zero))))
      (emptyEnvironment (Fin 3)) 0 : ℝ) = 1 / 3 := by
  let φ : Formula Bool [.prop] .prop := .disj (.atom true) (.next (.var .zero))
  let F : Domain (Fin 3) .prop →o Domain (Fin 3) .prop :=
    (threeSem.eval φ).comp (extendHom (τ := .prop) (emptyEnvironment (Fin 3)))
  let g : Domain (Fin 3) .prop := fun s =>
    match s.val with
    | 0 => ⟨1 / 3, by norm_num, by norm_num⟩
    | 1 => 1
    | _ => 0
  have hpre : F g ≤ g := by
    intro s
    change threeSem.eval φ (extendEnvironment (emptyEnvironment (Fin 3)) g) s ≤ g s
    rw [threeSem.disj_eq]
    have hnext : (threeSem.eval (.next (.var .zero))
        (extendEnvironment (emptyEnvironment (Fin 3)) g) s : ℝ) =
        ∑ t : Fin 3, (threeProbs s t : ℝ) * (g t : ℝ) := by
      rw [threeSem.next_eq]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [three_trans_toReal, threeSem.var_eq]
      rfl
    change max (threeSem.eval (.atom true) (extendEnvironment (emptyEnvironment (Fin 3)) g) s : ℝ)
      (threeSem.eval (.next (.var .zero))
        (extendEnvironment (emptyEnvironment (Fin 3)) g) s : ℝ) ≤ (g s : ℝ)
    rw [hnext, Fin.sum_univ_three, threeSem.atom_eq]
    fin_cases s <;> norm_num [indicator, threeChain, threeProbs, g]
  have hupper : (F.lfp 0 : ℝ) ≤ 1 / 3 := OrderHom.lfp_le F hpre 0
  have hunfold : F F.lfp = F.lfp := F.map_lfp
  have h1 : (1 : ℝ) ≤ (F.lfp 1 : ℝ) := by
    have h := congrFun hunfold 1
    rw [← h]
    change (1 : ℝ) ≤ (threeSem.eval φ (extendEnvironment (emptyEnvironment (Fin 3)) F.lfp) 1 : ℝ)
    rw [threeSem.disj_eq]
    calc (1 : ℝ)
        = (threeSem.eval (.atom true)
            (extendEnvironment (emptyEnvironment (Fin 3)) F.lfp) 1 : ℝ) := by
            rw [threeSem.atom_eq]
            simp [indicator, threeChain]
      _ ≤ _ := le_max_left _ _
  have hlower : 1 / 3 ≤ (F.lfp 0 : ℝ) := by
    have h := congrFun hunfold 0
    rw [← h]
    change 1 / 3 ≤ (threeSem.eval φ (extendEnvironment (emptyEnvironment (Fin 3)) F.lfp) 0 : ℝ)
    rw [threeSem.disj_eq]
    refine le_trans ?_ (le_max_right _ _)
    rw [threeSem.next_eq, Fin.sum_univ_three]
    have hv : ∀ t, threeSem.eval (.var .zero)
        (extendEnvironment (emptyEnvironment (Fin 3)) F.lfp) t = F.lfp t := fun t => by
      rw [threeSem.var_eq]; rfl
    simp only [three_trans_toReal, hv]
    have h2 : (0 : ℝ) ≤ (F.lfp 2 : ℝ) := unitInterval.nonneg _
    norm_num [threeProbs]
    linarith
  rw [threeSem.mu_eq]
  exact le_antisymm hupper hlower

-- Order-0 greatest fixpoint `ν X. (¬p) ∧ ○ X` evaluates to `2/3` at state `0`.
example :
    (threeSem.eval (.nu (.conj (.atom false) (.next (.var .zero))))
      (emptyEnvironment (Fin 3)) 0 : ℝ) = 2 / 3 := by
  let φ : Formula Bool [.prop] .prop := .conj (.atom false) (.next (.var .zero))
  let F : Domain (Fin 3) .prop →o Domain (Fin 3) .prop :=
    (threeSem.eval φ).comp (extendHom (τ := .prop) (emptyEnvironment (Fin 3)))
  let g : Domain (Fin 3) .prop := fun s =>
    match s.val with
    | 0 => ⟨2 / 3, by norm_num, by norm_num⟩
    | 1 => 0
    | _ => 1
  have hpost : g ≤ F g := by
    intro s
    change g s ≤ threeSem.eval φ (extendEnvironment (emptyEnvironment (Fin 3)) g) s
    rw [threeSem.conj_eq]
    have hnext : (threeSem.eval (.next (.var .zero))
        (extendEnvironment (emptyEnvironment (Fin 3)) g) s : ℝ) =
        ∑ t : Fin 3, (threeProbs s t : ℝ) * (g t : ℝ) := by
      rw [threeSem.next_eq]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [three_trans_toReal, threeSem.var_eq]
      rfl
    change (g s : ℝ) ≤
      min (threeSem.eval (.atom false) (extendEnvironment (emptyEnvironment (Fin 3)) g) s : ℝ)
        (threeSem.eval (.next (.var .zero))
          (extendEnvironment (emptyEnvironment (Fin 3)) g) s : ℝ)
    rw [hnext, Fin.sum_univ_three, threeSem.atom_eq]
    fin_cases s <;> norm_num [indicator, threeChain, threeProbs, g]
  have hlower : 2 / 3 ≤ (F.gfp 0 : ℝ) := OrderHom.le_gfp F hpost 0
  have hunfold : F F.gfp = F.gfp := F.map_gfp
  have h1 : (F.gfp 1 : ℝ) ≤ 0 := by
    have h := congrFun hunfold 1
    rw [← h]
    change (threeSem.eval φ (extendEnvironment (emptyEnvironment (Fin 3)) F.gfp) 1 : ℝ) ≤ 0
    rw [threeSem.conj_eq]
    refine le_trans (min_le_left _ _) ?_
    rw [threeSem.atom_eq]
    simp [indicator, threeChain]
  have hupper : (F.gfp 0 : ℝ) ≤ 2 / 3 := by
    have h := congrFun hunfold 0
    rw [← h]
    change (threeSem.eval φ (extendEnvironment (emptyEnvironment (Fin 3)) F.gfp) 0 : ℝ) ≤ 2 / 3
    rw [threeSem.conj_eq]
    refine le_trans (min_le_right _ _) ?_
    rw [threeSem.next_eq, Fin.sum_univ_three]
    have hv : ∀ t, threeSem.eval (.var .zero)
        (extendEnvironment (emptyEnvironment (Fin 3)) F.gfp) t = F.gfp t := fun t => by
      rw [threeSem.var_eq]; rfl
    simp only [three_trans_toReal, hv]
    have h2 : (F.gfp 2 : ℝ) ≤ 1 := unitInterval.le_one _
    norm_num [threeProbs]
    linarith
  rw [threeSem.nu_eq]
  exact le_antisymm hupper hlower

-- Order-1 fixpoint `(μ F. λ X. X ∨ F (○ X)) p` (Mitani, Kobayashi, Tsukada, Ex. 2.3 and 2.8).
private def hoReach : Formula Bool [] .prop :=
  .app (.mu (.lam (.disj (.var .zero) (.app (.var (.succ .zero)) (.next (.var .zero))))))
    (.atom true)

example : hoReach.order = 1 := rfl

example : (threeSem.eval hoReach (emptyEnvironment (Fin 3)) 0 : ℝ) = 1 / 3 := by
  let body : Formula Bool [.arrow .prop .prop] (.arrow .prop .prop) :=
    .lam (.disj (.var .zero) (.app (.var (.succ .zero)) (.next (.var .zero))))
  let Φ : Domain (Fin 3) (.arrow .prop .prop) →o Domain (Fin 3) (.arrow .prop .prop) :=
    (threeSem.eval body).comp (extendHom (τ := .arrow .prop .prop) (emptyEnvironment (Fin 3)))
  let avg (x : Fin 3 → unitInterval) : unitInterval :=
    ⟨1 / 3 * (x 1 : ℝ) + 2 / 3 * (x 2 : ℝ),
      by
        have h1 := unitInterval.nonneg (x 1)
        have h2 := unitInterval.nonneg (x 2)
        linarith,
      by
        have h1 := unitInterval.le_one (x 1)
        have h2 := unitInterval.le_one (x 2)
        linarith⟩
  let G : (Fin 3 → unitInterval) →o (Fin 3 → unitInterval) :=
    ⟨fun x s => if s = 0 then max (x 0) (avg x) else x s, fun x y h s => by
      by_cases hs : s = 0
      · simp only [hs, ↓reduceIte]
        apply max_le_max (h 0)
        change 1 / 3 * (x 1 : ℝ) + 2 / 3 * (x 2 : ℝ) ≤ 1 / 3 * (y 1 : ℝ) + 2 / 3 * (y 2 : ℝ)
        have h1 : (x 1 : ℝ) ≤ (y 1 : ℝ) := h 1
        have h2 : (x 2 : ℝ) ≤ (y 2 : ℝ) := h 2
        linarith
      · simp only [hs, ↓reduceIte]
        exact h s⟩
  have hpre : Φ G ≤ G := by
    intro x s
    let ηG := extendEnvironment (τ := .arrow .prop .prop) (emptyEnvironment (Fin 3)) G
    let ηGx := extendEnvironment (τ := .prop) ηG x
    change OrderHom.toFun (threeSem.eval body ηG : Domain (Fin 3) .prop →o Domain (Fin 3) .prop)
      x s ≤ G x s
    rw [threeSem.lam_eq]
    change threeSem.eval (.disj (.var .zero)
      (.app (.var (.succ .zero)) (.next (.var .zero)))) ηGx s ≤ G x s
    rw [threeSem.disj_eq, threeSem.var_eq, threeSem.app_eq, threeSem.var_eq]
    change max (x s) (G (threeSem.eval (.next (.var .zero)) ηGx) s) ≤ G x s
    have hnx0 : (threeSem.eval (.next (.var .zero)) ηGx 0 : ℝ) =
        1 / 3 * (x 1 : ℝ) + 2 / 3 * (x 2 : ℝ) := by
      rw [threeSem.next_eq, Fin.sum_univ_three]
      simp [three_trans_toReal, threeProbs, threeSem.var_eq, ηGx, extendEnvironment]
    have hnx1 : threeSem.eval (.next (.var .zero)) ηGx 1 = x 1 := by
      apply Subtype.ext
      rw [threeSem.next_eq, Fin.sum_univ_three]
      simp [three_trans_toReal, threeProbs, threeSem.var_eq, ηGx, extendEnvironment]
    have hnx2 : threeSem.eval (.next (.var .zero)) ηGx 2 = x 2 := by
      apply Subtype.ext
      rw [threeSem.next_eq, Fin.sum_univ_three]
      simp [three_trans_toReal, threeProbs, threeSem.var_eq, ηGx, extendEnvironment]
    fin_cases s
    · change max (x 0 : ℝ) (max (threeSem.eval (.next (.var .zero)) ηGx 0 : ℝ)
        (1 / 3 * (threeSem.eval (.next (.var .zero)) ηGx 1 : ℝ) +
          2 / 3 * (threeSem.eval (.next (.var .zero)) ηGx 2 : ℝ))) ≤
        max (x 0 : ℝ) (1 / 3 * (x 1 : ℝ) + 2 / 3 * (x 2 : ℝ))
      rw [hnx0, hnx1, hnx2, max_self]
    · change max (x 1) (threeSem.eval (.next (.var .zero)) ηGx 1) ≤ x 1
      rw [hnx1, max_self]
    · change max (x 2) (threeSem.eval (.next (.var .zero)) ηGx 2) ≤ x 2
      rw [hnx2, max_self]
  have hleG : Φ.lfp ≤ G := OrderHom.lfp_le Φ hpre
  let fLfp : (Fin 3 → unitInterval) →o (Fin 3 → unitInterval) := Φ.lfp
  have hunfold : Φ Φ.lfp = Φ.lfp := Φ.map_lfp
  have hge_id : ∀ x : Domain (Fin 3) .prop, x ≤ fLfp x := by
    intro x s
    have h : OrderHom.toFun (Φ Φ.lfp : Domain (Fin 3) .prop →o Domain (Fin 3) .prop) x =
        fLfp x := congrFun (congrArg OrderHom.toFun hunfold) x
    rw [← congrFun h s]
    change x s ≤ OrderHom.toFun (threeSem.eval body
      (extendEnvironment (emptyEnvironment (Fin 3)) Φ.lfp) :
      Domain (Fin 3) .prop →o Domain (Fin 3) .prop) x s
    rw [threeSem.lam_eq]
    change x s ≤ threeSem.eval (.disj (.var .zero)
      (.app (.var (.succ .zero)) (.next (.var .zero))))
      (extendEnvironment (τ := .prop) (extendEnvironment (emptyEnvironment (Fin 3)) Φ.lfp) x) s
    rw [threeSem.disj_eq, threeSem.var_eq]
    exact le_max_left _ _
  have hge_next : ∀ x : Domain (Fin 3) .prop,
      (threeSem.eval (.next (.var .zero))
        (extendEnvironment (τ := .prop)
          (extendEnvironment (emptyEnvironment (Fin 3)) Φ.lfp) x) 0 : ℝ) ≤
      (fLfp x 0 : ℝ) := by
    intro x
    have h : OrderHom.toFun (Φ Φ.lfp : Domain (Fin 3) .prop →o Domain (Fin 3) .prop) x =
        fLfp x := congrFun (congrArg OrderHom.toFun hunfold) x
    rw [← congrFun h 0]
    change _ ≤ (OrderHom.toFun (threeSem.eval body
      (extendEnvironment (emptyEnvironment (Fin 3)) Φ.lfp) :
      Domain (Fin 3) .prop →o Domain (Fin 3) .prop) x 0 : ℝ)
    rw [threeSem.lam_eq]
    change _ ≤ (threeSem.eval (.disj (.var .zero)
      (.app (.var (.succ .zero)) (.next (.var .zero))))
      (extendEnvironment (τ := .prop) (extendEnvironment (emptyEnvironment (Fin 3)) Φ.lfp) x) 0 : ℝ)
    rw [threeSem.disj_eq]
    refine le_trans ?_ (le_max_right _ _)
    rw [threeSem.app_eq, threeSem.var_eq]
    exact hge_id _ 0
  have hgoal : threeSem.eval hoReach (emptyEnvironment (Fin 3)) 0 =
      fLfp (threeSem.eval (.atom true) (emptyEnvironment (Fin 3))) 0 := by
    change threeSem.eval (.app (.mu body) (.atom true)) (emptyEnvironment (Fin 3)) 0 = _
    rw [threeSem.app_eq, threeSem.mu_eq]
    rfl
  rw [hgoal]
  apply le_antisymm
  · have hup := hleG (threeSem.eval (.atom true) (emptyEnvironment (Fin 3))) 0
    change (fLfp (threeSem.eval (.atom true) (emptyEnvironment (Fin 3))) 0 : ℝ) ≤
      max (threeSem.eval (.atom true) (emptyEnvironment (Fin 3)) 0 : ℝ)
        (1 / 3 * (threeSem.eval (.atom true) (emptyEnvironment (Fin 3)) 1 : ℝ) +
          2 / 3 * (threeSem.eval (.atom true) (emptyEnvironment (Fin 3)) 2 : ℝ)) at hup
    simp only [eval_atom_true] at hup
    norm_num at hup
    exact hup
  · have hlo := hge_next (threeSem.eval (.atom true) (emptyEnvironment (Fin 3)))
    rw [threeSem.next_eq, Fin.sum_univ_three] at hlo
    simp only [three_trans_toReal, threeSem.var_eq, extendEnvironment, eval_atom_true] at hlo
    norm_num [threeProbs] at hlo
    exact hlo

/-! ## Finite-table `ModelCheckingInput` and `ofMuFormula` -/

private noncomputable def threeTableChain : DTMC (Fin 3) (Fin 2) where
  initial := 0
  transition := threeChain.transition
  label s := if s = 1 then {1} else {0}

private noncomputable def mkInput (φ : Formula (Fin 2) [] .prop) : ModelCheckingInput where
  stateCount := 3
  atomCount := 2
  chain := threeTableChain
  probabilities := threeProbs
  probabilities_nonneg := threeProbs_nonneg
  probabilities_le_one := threeProbs_le_one
  row_sum := threeProbs_row_sum
  transition_eq := fun _ _ => rfl
  labels := fun s p => decide (if s = 1 then p = 1 else p = 0)
  label_eq := fun s p => by fin_cases s <;> fin_cases p <;> simp [threeTableChain]
  negAP := fun p => if p = 0 then 1 else 0
  label_negation := fun s p => by fin_cases s <;> fin_cases p <;> simp [threeTableChain]
  formula := φ

example : (mkInput (.threshold (.next (.atom 1)) thrGeThird)).problem
    (PHFL.semantics threeTableChain) := by
  let E := PHFL.semantics threeTableChain
  change E.eval (.threshold (.next (.atom 1)) thrGeThird) (emptyEnvironment (Fin 3)) 0 = 1
  rw [E.threshold_eq]
  have hnext : (E.eval (.next (.atom 1)) (emptyEnvironment (Fin 3)) 0 : ℝ) = 1 / 3 := by
    rw [E.next_eq, Fin.sum_univ_three]
    have ha : ∀ t, E.eval (.atom 1) (emptyEnvironment (Fin 3)) t = if t = 1 then 1 else 0 := by
      intro t; rw [E.atom_eq]; fin_cases t <;> simp [indicator, threeTableChain]
    simp [threeTableChain, three_trans_toReal, threeProbs, ha]
  simp [indicator, Threshold.holds, thrGeThird, hnext]

example : ¬ (mkInput (.threshold (.next (.atom 1)) thrGtThird)).problem
    (PHFL.semantics threeTableChain) := by
  let E := PHFL.semantics threeTableChain
  change E.eval (.threshold (.next (.atom 1)) thrGtThird) (emptyEnvironment (Fin 3)) 0 ≠ 1
  rw [E.threshold_eq]
  have hnext : (E.eval (.next (.atom 1)) (emptyEnvironment (Fin 3)) 0 : ℝ) = 1 / 3 := by
    rw [E.next_eq, Fin.sum_univ_three]
    have ha : ∀ t, E.eval (.atom 1) (emptyEnvironment (Fin 3)) t = if t = 1 then 1 else 0 := by
      intro t; rw [E.atom_eq]; fin_cases t <;> simp [indicator, threeTableChain]
    simp [threeTableChain, three_trans_toReal, threeProbs, ha]
  simp [indicator, Threshold.holds, thrGtThird, hnext]

-- At `n = 0`, `ofMuFormula` translates closed modal μ-calculus formulas into order-0 PHFL
-- and rejects free variables.
example : ofMuFormula (!·) true (Cslib.Modal.MuCalculus.MuFormula.var 0) 0 = none := rfl

example : ∃ φ : MuPFormula Bool [],
    ofMuFormula (!·) true (Cslib.Modal.MuCalculus.EF true) 0 = some φ.1 ∧
    threeSem.satisfies φ.1 := by
  let φ : Formula Bool [] .prop := .mu (.disj (.atom true) (.diamond (.var .zero)))
  refine ⟨⟨φ, rfl⟩, rfl, ?_⟩
  change threeSem.eval φ (emptyEnvironment (Fin 3)) 0 = 1
  let body : Formula Bool [.prop] .prop := .disj (.atom true) (.diamond (.var .zero))
  let F : Domain (Fin 3) .prop →o Domain (Fin 3) .prop :=
    (threeSem.eval body).comp (extendHom (τ := .prop) (emptyEnvironment (Fin 3)))
  rw [threeSem.mu_eq]
  apply le_antisymm le_top
  have hunfold : F F.lfp = F.lfp := F.map_lfp
  have h1 : (1 : unitInterval) ≤ F.lfp 1 := by
    rw [← congrFun hunfold 1]
    change (1 : unitInterval) ≤
      threeSem.eval body (extendEnvironment (emptyEnvironment (Fin 3)) F.lfp) 1
    rw [threeSem.disj_eq]
    refine le_trans ?_ (le_max_left _ _)
    rw [threeSem.atom_eq]
    simp [indicator, threeChain]
  rw [← congrFun hunfold 0]
  change (1 : unitInterval) ≤
    threeSem.eval body (extendEnvironment (emptyEnvironment (Fin 3)) F.lfp) 0
  rw [threeSem.disj_eq]
  refine le_trans ?_ (le_max_right _ _)
  rw [threeSem.diamond_eq]
  refine le_trans h1 (le_iSup_of_le 1 (le_iSup_of_le three_trans_pos_0.1 ?_))
  rw [threeSem.var_eq]
  exact le_rfl

end Cslib.Probabilistic.PHFLTest
