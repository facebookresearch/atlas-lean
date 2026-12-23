/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.MLSupertree.Attainment
import Domains.Biology.Phylogenetics.MLSupertree.Risk
import Domains.Biology.Phylogenetics.MLSupertree.UniformRisk
import Mathlib.Tactic.NormNum

/-! # Regression tests for restrictions, quartet coverage, supertree likelihood and uniform risk -/

open Finset Domains.Biology.Phylogenetics.MLSupertree

private abbrev Taxon := Fin 3
private def p₀ : Sym2 (Finset Taxon) := s({0}, {1, 2})
private def p₁ : Sym2 (Finset Taxon) := s({1}, {0, 2})
private def retained : Finset Taxon := {0, 1}
private def pair : Sym2 (Finset Taxon) := s({0}, {1})

private noncomputable def threeTips :
    Domains.Biology.Phylogenetics.MLSupertree.Tree (univ : Finset Taxon) where
  length a := if a = p₀ then 2 else if a = p₁ then 3 else 0
  nonneg := by intro a; split_ifs <;> norm_num
  split_of_pos := by
    intro a ha
    split_ifs at ha with h₀ h₁
    · exact ⟨{0}, {1, 2}, by decide, by decide, by decide, by decide, h₀⟩
    · exact ⟨{1}, {0, 2}, by decide, by decide, by decide, by decide, h₁⟩
    · exact (lt_irrefl 0 ha).elim
  compatible := by
    intro A B C D hAB hCD
    have h (a : Sym2 (Finset Taxon)) (hpos : 0 < if a = p₀ then (2 : ℝ)
        else if a = p₁ then 3 else 0) : a = p₀ ∨ a = p₁ := by
      split_ifs at hpos with h₀ h₁
      · exact Or.inl h₀
      · exact Or.inr h₁
      · exact (lt_irrefl 0 hpos).elim
    rcases h s(A, B) hAB with h₁ | h₁ <;> rcases h s(C, D) hCD with h₂ | h₂ <;>
      simp only [p₀, p₁, Sym2.eq_iff] at h₁ h₂ <;>
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

-- Removing the third leaf makes the two original pendant edges one edge of length 5.
example : ((Restrictions.canonical Taxon).restrict retained threeTips).length pair = 5 := by
  classical
  rw [Restrictions.length_eq, Tree.restrictedLength, ite_eq_left]
  · have hm₀ : Sym2.map (fun B => B ∩ retained) p₀ = pair := by decide
    have hm₁ : Sym2.map (fun B => B ∩ retained) p₁ = pair := by decide
    have hne : p₁ ≠ p₀ := by decide
    have hterm (a : Sym2 (Finset Taxon)) :
        (if Sym2.map (fun B => B ∩ retained) a = pair then threeTips.length a else 0) =
          (if a = p₀ then 2 else 0) + (if a = p₁ then 3 else 0) := by
      by_cases h₀ : a = p₀
      · subst a
        simp [threeTips, hm₀, hne.symm]
      · by_cases h₁ : a = p₁
        · subst a
          simp [threeTips, hm₁, hne]
        · simp [threeTips, h₀, h₁]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp
    norm_num
  · exact ⟨{0}, {1}, by decide, by decide, by decide, rfl, rfl⟩

private def coveredLeaves (i : ℕ) : Finset (Fin 5) :=
  if i = 1 then {0, 1, 2} else univ

-- A strict superset covers the quartet, but a three-leaf observation does not.
example : coverageCount coveredLeaves {0, 1, 2, 3} 3 = 2 := by
  classical
  have h : ((range 3).filter (fun i => ({0, 1, 2, 3} : Finset (Fin 5)) ⊆ coveredLeaves i)) =
      {0, 2} := by
    ext i
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hi, hc⟩
      have hne : i ≠ 1 := by
        rintro rfl
        have hbad := hc (show (3 : Fin 5) ∈ ({0, 1, 2, 3} : Finset (Fin 5)) by decide)
        simp [coveredLeaves] at hbad
      omega
    · rintro (rfl | rfl) <;> simp [coveredLeaves]
  unfold coverageCount
  have he : ((range 3).filter (fun i => ({0, 1, 2, 3} : Finset (Fin 5)) ⊆ coveredLeaves i)).card =
      2 := by rw [h]; decide
  exact he

section Likelihood

open MeasureTheory
open scoped ENNReal

private def starZero (A : Finset Taxon) : Domains.Biology.Phylogenetics.MLSupertree.Tree A where
  length _ := 0
  nonneg _ := le_rfl
  split_of_pos _ h := (lt_irrefl _ h).elim
  compatible _ _ _ _ h _ := (lt_irrefl _ h).elim

private noncomputable def otherObservation (A : Finset Taxon) :
    Domains.Biology.Phylogenetics.MLSupertree.Tree A :=
  if h : A = univ then h.symm ▸ threeTips else starZero A

private noncomputable def modelDensity (T : BoundedTree (univ : Finset Taxon) 3)
    (A : Finset Taxon) (y : Domains.Biology.Phylogenetics.MLSupertree.Tree A) : ℝ≥0∞ := by
  classical
  exact ENNReal.ofReal (if T.val.length p₀ = 0 ∧ starZero A ≠ otherObservation A then
    if y = starZero A then 3 / 4 else 1 / 4
    else 1 / 2)

local instance (A : Finset Taxon) :
    MeasurableSpace (Domains.Biology.Phylogenetics.MLSupertree.Tree A) := ⊤

private noncomputable def twoPointModel : Model Taxon 3 where
  base A := Measure.dirac (starZero A) + Measure.dirac (otherObservation A)
  sigmaFinite_base _ := inferInstance
  density := modelDensity
  measurable_density _ _ := fun _ _ => trivial
  normalizes T A := by
    classical
    rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    by_cases h : T.val.length p₀ = 0 ∧ starZero A ≠ otherObservation A
    · have hl : modelDensity T A (starZero A) = ENNReal.ofReal (3 / 4) := by
        unfold modelDensity
        rw [ite_eq_left h, ite_eq_left rfl]
      have hr : modelDensity T A (otherObservation A) = ENNReal.ofReal (1 / 4) := by
        unfold modelDensity
        rw [ite_eq_left h, ite_eq_right h.2.symm]
      rw [hl, hr, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · simp only [modelDensity, h, ite_false]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

private def truth : BoundedTree (univ : Finset Taxon) 3 := ⟨starZero univ, by
  intro a
  change (0 : ℝ) ≤ 3
  norm_num⟩

private noncomputable def candidate : BoundedTree (univ : Finset Taxon) 3 := ⟨threeTips, by
  intro a
  change (if a = p₀ then (2 : ℝ) else if a = p₁ then 3 else 0) ≤ 3
  split_ifs <;> norm_num⟩

-- Two copies of the same observation are normalized by k; the ratio is truth over candidate.
example : twoPointModel.risk truth candidate (L := fun _ => univ) (k := 2)
    (fun _ => starZero univ) = Real.log (3 / 4) - Real.log (1 / 2) := by
  have hne : starZero (univ : Finset Taxon) ≠ otherObservation univ := by
    rw [otherObservation, dite_eq_left rfl]
    intro e
    have h := congrArg (fun t => t.length p₀) e
    norm_num [starZero, threeTips] at h
  have ht : truth.val.length p₀ = 0 := rfl
  have hp : candidate.val.length p₀ ≠ 0 := by norm_num [candidate, threeTips]
  have hv₀ : twoPointModel.density truth univ (starZero univ) = ENNReal.ofReal (3 / 4) := by
    change modelDensity truth univ (starZero univ) = _
    simp [modelDensity, ht, hne]
  have hv₁ : twoPointModel.density candidate univ (starZero univ) = ENNReal.ofReal (1 / 2) := by
    change modelDensity candidate univ (starZero univ) = _
    simp [modelDensity, hp]
  simp only [Model.risk, Model.logRatio, Model.logDensity, Fin.sum_univ_two, hv₀, hv₁,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

-- One maximizer works simultaneously against every comparison tree, even when the sampled
-- leaf sets vary and no positivity or identifiability hypothesis is available.
example (M : Model Taxon 3) (hLip : M.LocalLogLipschitz) {L : ℕ → Finset Taxon} {k : ℕ}
    (y : Sample L k) : ∃ T, ∀ U, M.risk U T y ≤ 0 := by
  obtain ⟨T, hT⟩ := exists_mle M (by norm_num) hLip y
  exact ⟨T, fun U => risk_mle_nonpos M U T y hT⟩

-- With no observations, the collapsed tree and the tree with positive branches tie.
example (L : ℕ → Finset Taxon) (y : Sample L 0) :
    twoPointModel.IsMLE y truth ∧ twoPointModel.IsMLE y candidate := by
  constructor <;> intro U <;> simp [Model.logLikelihood]

-- A single constant works at every sample size from three onwards, even when the
-- candidate is chosen after seeing the sample and the choice need not be measurable.
example (M : Model Taxon 3) (hpos : M.Positive) (hLip : M.LocalLogLipschitz)
    (L : ℕ → Finset Taxon) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≥ 3, ∀ pick : Sample L k → BoundedTree univ 3,
      (M.sampleLaw truth L k).real {y | C * Real.log k / Real.sqrt k <
        |M.risk truth (pick y) y - M.meanRisk truth (pick y) L k|} ≤ 1 / 2 := by
  obtain ⟨C, hC, h⟩ := uniform_risk_tail M (by norm_num) truth L hpos hLip (1 / 2) (by norm_num)
  refine ⟨C, hC, fun k hk pick => ?_⟩
  let _ : IsProbabilityMeasure (M.sampleLaw truth L k) := by unfold Model.sampleLaw; infer_instance
  refine le_trans (measureReal_mono ?_) (h k hk)
  exact fun y hy => ⟨pick y, hy⟩

end Likelihood

section QuartetOrthants

private abbrev QuartetTree :=
  Domains.Biology.Phylogenetics.MLSupertree.Tree (univ : Finset (Fin 4))

private def oneSplit (A B : Finset (Fin 4)) (r : ℝ) (hr : 0 ≤ r)
    (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B) (hu : A ∪ B = univ) :
    QuartetTree where
  length e := if e = s(A, B) then r else 0
  nonneg e := by split_ifs <;> first | exact hr | exact le_rfl
  split_of_pos e h := by
    split_ifs at h with he
    · exact ⟨A, B, ha, hb, hd, hu, he⟩
    · exact (lt_irrefl _ h).elim
  compatible := by
    intro P Q U V hp hq
    have he (e : Sym2 (Finset (Fin 4))) (h : 0 < if e = s(A, B) then r else 0) :
        e = s(A, B) := by
      split_ifs at h with he
      · exact he
      · exact (lt_irrefl _ h).elim
    rcases Sym2.eq_iff.mp (he s(P, Q) hp) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp (he s(U, V) hq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl hd)
    · exact Or.inl hd
    · exact Or.inl hd.symm
    · exact Or.inr (Or.inl hd.symm)

private def quartet01 : QuartetTree :=
  oneSplit {0, 1} {2, 3} 3 (by norm_num) (by decide) (by decide) (by decide) (by decide)

private def quartet02 : QuartetTree :=
  oneSplit {0, 2} {1, 3} 4 (by norm_num) (by decide) (by decide) (by decide) (by decide)

private def quartetStar : QuartetTree :=
  oneSplit {0, 1} {2, 3} 0 le_rfl (by decide) (by decide) (by decide) (by decide)

-- All four intersections are inhabited, so the length-3 and length-4 axes cannot meet
-- in a common orthant. The unconstrained Euclidean segment is not a valid single segment.
example : ¬ quartet01.SameOrthant quartet02 := by
  rintro ⟨W, hW⟩
  have h01 : 0 < W.length s({0, 1}, {2, 3}) :=
    hW _ (Or.inl (by norm_num [quartet01, oneSplit]))
  have h02 : 0 < W.length s({0, 2}, {1, 3}) :=
    hW _ (Or.inr (by norm_num [quartet02, oneSplit]))
  have hbad : ¬ (Disjoint ({0, 1} : Finset (Fin 4)) {0, 2} ∨
      Disjoint ({0, 1} : Finset (Fin 4)) {1, 3} ∨ Disjoint ({2, 3} : Finset (Fin 4)) {0, 2} ∨
      Disjoint ({2, 3} : Finset (Fin 4)) {1, 3}) := by decide
  exact hbad (W.compatible _ _ _ _ h01 h02)

-- The zero profile belongs to the closure of both orthants.
example : quartet01.SameOrthant quartetStar ∧ quartet02.SameOrthant quartetStar := by
  constructor
  · refine ⟨quartet01, fun e h => h.resolve_right ?_⟩
    simp [quartetStar, oneSplit]
  · refine ⟨quartet02, fun e h => h.resolve_right ?_⟩
    simp [quartetStar, oneSplit]

end QuartetOrthants
