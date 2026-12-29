/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveCausalKernel

/-!
# Marginals of flipped triple couplings

Left and right marginals, and their sums, of the flipped (cross) triple probabilities along the
decision-tree triple order.

## i. Overview

Summing the flipped triple probabilities over one of the two outputs recovers the pair coupling of
the other. These marginal identities are unconditional for a positive probability weight. Part of
the causal-kernel proof of the decision-tree OSSS inequality for monotonic measures
(`AdaptiveCausalKernel` → `AdaptiveCausalOSSS.adaptive_tree_osss`).

## ii. Key results

- `flipTripleProb_left_marginal_extendDecisionTreeTriple`: left marginal of the flipped triple
  coupling.
- `flipCrossTripleProb_right_marginal_extendDecisionTreeTriple`: right marginal of the flipped cross
  coupling.

## iii. Table of contents

- A. Flipped triple marginals
- B. Flipped cross-triple marginals

## iv. References

* R. O'Donnell, M. Saks, O. Schramm, R. Servedio, *Every decision tree has an influential variable*,
  FOCS 2005.
-/

@[expose] public section

open scoped BigOperators

namespace StatMech
namespace OSSS
namespace AdaptiveCausalKernel

open Coding Monotonic

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ## A. Flipped triple marginals -/

/-- If `R = univ \ F` and `q ∈ R`, then `q ∉ F` and `R.erase q = univ \ insert q F`. -/
private lemma erase_eq_univ_sdiff_insert {F R : Finset E} {q : E}
    (hR : R = Finset.univ \ F) (hqR : q ∈ R) :
    q ∉ F ∧ R.erase q = Finset.univ \ insert q F := by
  subst hR
  exact ⟨by simpa using hqR, (Finset.sdiff_insert Finset.univ F q).symm⟩

omit [Fintype E] in
/-- For `q ∉ F`, a configuration `x` agreeing with `Function.update seed q b` on `insert q F`
  has `x q = b` and agrees with `seed` on `F`. -/
private lemma agree_insert_update {F : Finset E} {q : E} (hqF : q ∉ F)
    {seed x : ConfigSpace E} {b : Bool}
    (h : Agree (insert q F) (Function.update seed q b) x) : x q = b ∧ Agree F seed x := by
  refine ⟨by simpa using h q (Finset.mem_insert_self q F), fun y hy => ?_⟩
  have hyq : y ≠ q := fun hyq => hqF (hyq ▸ hy)
  simpa [Function.update_of_ne hyq] using h y (Finset.mem_insert_of_mem hy)

private lemma baseSum_mul_add_mul (F : Finset E) (seed : ConfigSpace E) (a b : ℝ)
    (f g : ConfigSpace E → ℝ) :
    baseSum F seed (fun x => a * f x + b * g x) = a * baseSum F seed f + b * baseSum F seed g := by
  unfold baseSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : Agree F seed x <;> simp [hx]

/-- If both child sums have the same marginal, summing the split weight over the new bit
  restores the conditional mass of the target before the split. -/
private lemma baseSum_splitWeight_mul {mu : ConfigSpace E → ℝ} (hpos : ∀ x, 0 < mu x)
    {F : Finset E} {q : E} (hqF : q ∉ F) (independent : Bool) {seed target : ConfigSpace E}
    {f : ConfigSpace E → ℝ} {p : ℝ}
    (h : ∀ b, baseSum (insert q F) (Function.update seed q b) f =
      condMass mu (insert q F) target target * p) :
    baseSum F seed (fun x => splitWeight independent (condProbClosed mu F x q)
      (condProbClosed mu F target q) (x q) (target q) * f x) = condMass mu F target target * p := by
  have hbranch (b : Bool) :
      baseSum (insert q F) (Function.update seed q b) (fun x =>
        splitWeight independent (condProbClosed mu F x q)
          (condProbClosed mu F target q) (x q) (target q) * f x) =
        splitWeight independent (condProbClosed mu F seed q)
          (condProbClosed mu F target q) b (target q) *
            (condMass mu (insert q F) target target * p) := by
    rw [← h b]
    unfold baseSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hA : Agree (insert q F) (Function.update seed q b) x
    · obtain ⟨hbit, hag⟩ := agree_insert_update hqF hA
      simp only [hA, ite_true, condProbClosed_congr mu F x seed q hag, hbit]
    · simp [hA]
  rw [baseSum_split F seed _ q hqF, hbranch false, hbranch true, ← add_mul,
    splitWeight_sum_base, condMass_chain_step mu hpos F target q,
    condProbBit_eq_closed_or_one_sub mu hpos, mul_assoc]
  rfl

lemma flipTripleProb_left_marginal_extendDecisionTreeTriple
    (mu : ConfigSpace E → Real) (hpos : ∀ omega, 0 < mu omega)
    (F : Finset E) (driver leftSeed right : ConfigSpace E) (z : E)
    (t : Nat) (T : DecisionTree E) (known : ConfigSpace E) (R : Finset E)
    (hR : R = Finset.univ \ F) :
    baseSum F leftSeed (fun left =>
      flipTripleProb mu F driver left right z
        (extendDecisionTreeTriple (some t) T known R)) =
      condMass mu F right right *
        flipBaseProb mu F driver z
          (extendDecisionTreeTriple (some t) T known R) := by
  induction T generalizing t F driver leftSeed known R with
  | leaf b => simp [extendDecisionTreeTriple, baseSum]
  | node q opened closed iho ihc =>
      rw [extendDecisionTreeTriple]
      by_cases hqR : q ∈ R
      · rw [dite_eq_left hqR]
        obtain ⟨hqF, hchild⟩ := erase_eq_univ_sdiff_insert hR hqR
        cases t with
        | zero =>
            by_cases hzq : z = q
            · subst z
              simp only [flipTripleProb, ite_true, flipBaseProb]
              rw [baseSum_tripleProb_left_eq_targetProb mu hpos F driver right leftSeed
                (.node q hqR .flip
                  (extendDecisionTreeTriple none closed
                    (Function.update known q false) (R.erase q))
                  (extendDecisionTreeTriple none opened
                    (Function.update known q true) (R.erase q))) hR]
              rw [targetProb_eq_condMass_core mu hpos F driver right]
              · ring
              · exact hR
            · simp [flipTripleProb, flipBaseProb, hzq, baseSum]
        | succ t =>
            by_cases hzq : z = q
            · simp [flipTripleProb, flipBaseProb, hzq, baseSum]
            · have hc := baseSum_splitWeight_mul hpos hqF false (seed := leftSeed)
                (fun b => ihc (insert q F) (Function.update driver q false)
                  (Function.update leftSeed q b) t (Function.update known q false) _ hchild)
              have ho := baseSum_splitWeight_mul hpos hqF false (seed := leftSeed)
                (fun b => iho (insert q F) (Function.update driver q true)
                  (Function.update leftSeed q b) t (Function.update known q true) _ hchild)
              simp only [splitWeight, Bool.false_eq_true, ite_false] at hc ho
              simp only [flipTripleProb, flipBaseProb, hzq, ite_false, tripleWeight, mul_assoc,
                baseSum_mul_add_mul]
              rw [hc, ho]
              ring
      · rw [dite_eq_right hqR]
        by_cases hkq : known q
        · simp only [hkq, ite_true]
          exact iho F driver leftSeed t known R hR
        · simp only [hkq, Bool.false_eq_true, ite_false]
          exact ihc F driver leftSeed t known R hR

lemma sum_flipTripleProb_right_extendDecisionTreeTriple
    (mu : ConfigSpace E → ℝ) (hpos : ∀ omega, 0 < mu omega)
    (hmu : ∑ omega, mu omega = 1) (driver left rightSeed : ConfigSpace E)
    (z : E) (t : ℕ) (T : DecisionTree E) (known : ConfigSpace E) :
    (∑ right, flipTripleProb mu ∅ driver left right z
      (extendDecisionTreeTriple (some t) T known Finset.univ)) =
      mu left * flipBaseProb mu ∅ driver z
        (extendDecisionTreeTriple (some t) T known Finset.univ) := by
  have h := flipTripleProb_right_marginal_extendDecisionTreeTriple
    mu hpos ∅ driver left rightSeed z t T known Finset.univ (by simp)
  simpa [baseSum, Agree, condMass, condNorm_empty, hmu] using h

lemma sum_flipTripleProb_left_extendDecisionTreeTriple
    (mu : ConfigSpace E → ℝ) (hpos : ∀ omega, 0 < mu omega)
    (hmu : ∑ omega, mu omega = 1) (driver leftSeed right : ConfigSpace E)
    (z : E) (t : ℕ) (T : DecisionTree E) (known : ConfigSpace E) :
    (∑ left, flipTripleProb mu ∅ driver left right z
      (extendDecisionTreeTriple (some t) T known Finset.univ)) =
      mu right * flipBaseProb mu ∅ driver z
        (extendDecisionTreeTriple (some t) T known Finset.univ) := by
  have h := flipTripleProb_left_marginal_extendDecisionTreeTriple
    mu hpos ∅ driver leftSeed right z t T known Finset.univ (by simp)
  simpa [baseSum, Agree, condMass, condNorm_empty, hmu] using h

/-! ## B. Flipped cross-triple marginals -/

lemma flipCrossTripleProb_right_marginal_extendDecisionTreeTriple
    (mu : ConfigSpace E → ℝ) (hpos : ∀ omega, 0 < mu omega)
    (F : Finset E) (driver left rightSeed : ConfigSpace E) (z : E)
    (t : ℕ) (T : DecisionTree E) (known : ConfigSpace E) (R : Finset E)
    (hR : R = Finset.univ \ F) :
    baseSum F rightSeed (fun right =>
      flipCrossTripleProb mu F driver left right z
        (extendDecisionTreeTriple (some t) T known R)) =
      condMass mu F left left *
        flipBaseProb mu F driver z
          (extendDecisionTreeTriple (some t) T known R) := by
  induction T generalizing t F driver rightSeed known R with
  | leaf b => simp [extendDecisionTreeTriple, baseSum]
  | node q opened closed iho ihc =>
      rw [extendDecisionTreeTriple]
      by_cases hqR : q ∈ R
      · rw [dite_eq_left hqR]
        obtain ⟨hqF, hchild⟩ := erase_eq_univ_sdiff_insert hR hqR
        cases t with
        | zero =>
            by_cases hzq : z = q
            · subst z
              simp only [flipCrossTripleProb, ite_true, flipBaseProb,
                ]
              rw [baseSum_crossTripleProb_right_eq_targetProb mu hpos F driver left
                rightSeed
                (.node q hqR .flip
                  (extendDecisionTreeTriple none closed
                    (Function.update known q false) (R.erase q))
                  (extendDecisionTreeTriple none opened
                    (Function.update known q true) (R.erase q))) hR]
              rw [targetProb_eq_condMass_core mu hpos F driver left]
              · ring
              · exact hR
            · simp [flipCrossTripleProb, flipBaseProb, hzq, baseSum]
        | succ t =>
            by_cases hzq : z = q
            · simp [flipCrossTripleProb, flipBaseProb, hzq, baseSum]
            · have hc := baseSum_splitWeight_mul hpos hqF true (seed := rightSeed)
                (fun b => ihc (insert q F) (Function.update driver q false)
                  (Function.update rightSeed q b) t (Function.update known q false) _ hchild)
              have ho := baseSum_splitWeight_mul hpos hqF true (seed := rightSeed)
                (fun b => iho (insert q F) (Function.update driver q true)
                  (Function.update rightSeed q b) t (Function.update known q true) _ hchild)
              simp only [splitWeight, ite_true, independentWeight, mul_assoc] at hc ho
              simp only [flipCrossTripleProb, flipBaseProb, hzq, ite_false, crossTripleWeight,
                mul_assoc, mul_left_comm (bitWeight (condProbClosed mu F left q) (left q)),
                baseSum_mul_add_mul]
              rw [hc, ho]
              ring
      · rw [dite_eq_right hqR]
        by_cases hkq : known q
        · simp only [hkq, ite_true]
          exact iho F driver rightSeed t known R hR
        · simp only [hkq, Bool.false_eq_true, ite_false]
          exact ihc F driver rightSeed t known R hR

lemma flipCrossTripleProb_left_marginal_extendDecisionTreeTriple
    (mu : ConfigSpace E → ℝ) (hpos : ∀ omega, 0 < mu omega)
    (F : Finset E) (driver leftSeed right : ConfigSpace E) (z : E)
    (t : ℕ) (T : DecisionTree E) (known : ConfigSpace E) (R : Finset E)
    (hR : R = Finset.univ \ F) :
    baseSum F leftSeed (fun left =>
      flipCrossTripleProb mu F driver left right z
        (extendDecisionTreeTriple (some t) T known R)) =
      condMass mu F right right *
        flipBaseProb mu F driver z
          (extendDecisionTreeTriple (some t) T known R) := by
  induction T generalizing t F driver leftSeed known R with
  | leaf b => simp [extendDecisionTreeTriple, baseSum]
  | node q opened closed iho ihc =>
      rw [extendDecisionTreeTriple]
      by_cases hqR : q ∈ R
      · rw [dite_eq_left hqR]
        obtain ⟨hqF, hchild⟩ := erase_eq_univ_sdiff_insert hR hqR
        cases t with
        | zero =>
            by_cases hzq : z = q
            · subst z
              simp only [flipCrossTripleProb, ite_true, flipBaseProb,
                ]
              rw [baseSum_crossTripleProb_left_eq_targetProb mu hpos F driver right
                leftSeed
                (.node q hqR .flip
                  (extendDecisionTreeTriple none closed
                    (Function.update known q false) (R.erase q))
                  (extendDecisionTreeTriple none opened
                    (Function.update known q true) (R.erase q))) hR]
              rw [targetProb_eq_condMass_core mu hpos F driver right]
              · ring
              · exact hR
            · simp [flipCrossTripleProb, flipBaseProb, hzq, baseSum]
        | succ t =>
            by_cases hzq : z = q
            · simp [flipCrossTripleProb, flipBaseProb, hzq, baseSum]
            · have hc := baseSum_splitWeight_mul hpos hqF true (seed := leftSeed)
                (fun b => ihc (insert q F) (Function.update driver q false)
                  (Function.update leftSeed q b) t (Function.update known q false) _ hchild)
              have ho := baseSum_splitWeight_mul hpos hqF true (seed := leftSeed)
                (fun b => iho (insert q F) (Function.update driver q true)
                  (Function.update leftSeed q b) t (Function.update known q true) _ hchild)
              simp only [splitWeight, ite_true, independentWeight, mul_assoc] at hc ho
              simp only [flipCrossTripleProb, flipBaseProb, hzq, ite_false, crossTripleWeight,
                mul_assoc, baseSum_mul_add_mul]
              rw [hc, ho]
              ring
      · rw [dite_eq_right hqR]
        by_cases hkq : known q
        · simp only [hkq, ite_true]
          exact iho F driver leftSeed t known R hR
        · simp only [hkq, Bool.false_eq_true, ite_false]
          exact ihc F driver leftSeed t known R hR

lemma sum_flipCrossTripleProb_right_extendDecisionTreeTriple
    (mu : ConfigSpace E → ℝ) (hpos : ∀ omega, 0 < mu omega)
    (hmu : ∑ omega, mu omega = 1) (driver left rightSeed : ConfigSpace E)
    (z : E) (t : ℕ) (T : DecisionTree E) (known : ConfigSpace E) :
    (∑ right, flipCrossTripleProb mu ∅ driver left right z
      (extendDecisionTreeTriple (some t) T known Finset.univ)) =
      mu left * flipBaseProb mu ∅ driver z
        (extendDecisionTreeTriple (some t) T known Finset.univ) := by
  have h := flipCrossTripleProb_right_marginal_extendDecisionTreeTriple
    mu hpos ∅ driver left rightSeed z t T known Finset.univ (by simp)
  simpa [baseSum, Agree, condMass, condNorm_empty, hmu] using h

lemma sum_flipCrossTripleProb_left_extendDecisionTreeTriple
    (mu : ConfigSpace E → ℝ) (hpos : ∀ omega, 0 < mu omega)
    (hmu : ∑ omega, mu omega = 1) (driver leftSeed right : ConfigSpace E)
    (z : E) (t : ℕ) (T : DecisionTree E) (known : ConfigSpace E) :
    (∑ left, flipCrossTripleProb mu ∅ driver left right z
      (extendDecisionTreeTriple (some t) T known Finset.univ)) =
      mu right * flipBaseProb mu ∅ driver z
        (extendDecisionTreeTriple (some t) T known Finset.univ) := by
  have h := flipCrossTripleProb_left_marginal_extendDecisionTreeTriple
    mu hpos ∅ driver leftSeed right z t T known Finset.univ (by simp)
  simpa [baseSum, Agree, condMass, condNorm_empty, hmu] using h

end AdaptiveCausalKernel
end OSSS
end StatMech
