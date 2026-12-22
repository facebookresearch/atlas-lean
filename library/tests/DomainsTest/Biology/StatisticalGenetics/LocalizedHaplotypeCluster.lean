/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.LocalizedHaplotypeCluster

/-! # Tests for the localized haplotype-cluster HMM -/

namespace DomainsTest.Biology.StatisticalGenetics.LocalizedHaplotypeCluster

open WantedExt.Biology.LocalizedHaplotypeClusterWanted
open Cslib.MachineLearning.Sequence.HiddenMarkov
open scoped ENNReal

private instance : Quiver (Fin 3) where
  Hom u v := { _b : Bool // u.val + 1 = v.val }

private def edge (i : Fin 2) (b : Bool) : Edge (Fin 3) :=
  ⟨i.castSucc, i.succ, ⟨b, rfl⟩⟩

private def graph : ClusterGraph 2 (fun _ => Bool) (Fin 3) where
  root := 0
  terminal := 2
  level := id
  marker e := ⟨(parent e).val, by
    have h := e.2.2.property
    have hv := (child e).isLt
    change (parent e).val + 1 = (child e).val at h
    omega⟩
  label e := e.2.2.val

private def sample : Multiset (Fin 2 → Bool) :=
  {fun _ => false, fun _ => false, fun _ => true}

private lemma complete_edges (p : Fin 2 → Bool) :
    CompletePath graph (fun i => edge i (p i)) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i hi
    exact Fin.ext hi
  · intro i j hij
    exact Fin.ext hij
  · intro i hi
    exact Fin.ext hi

private lemma spells_constant (b : Bool) : Spells graph (fun _ => b) (fun i => edge i b) :=
  ⟨complete_edges _, fun _ => rfl⟩

private lemma sample_model : IsModel graph sample := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro v
    constructor
    · intro hn
      by_contra hv
      have hv' : v.val ≠ 0 := fun h => hv (Fin.ext h)
      let u : Fin 3 := ⟨v.val - 1, by omega⟩
      exact hn ⟨⟨u, v, ⟨false, by dsimp [u]; omega⟩⟩, rfl⟩
    · rintro rfl ⟨e, he⟩
      have hn : (parent e).val + 1 = (child e).val := e.2.2.property
      change child e = 0 at he
      rw [he] at hn
      omega
  · intro v
    constructor
    · intro hn
      by_contra hv
      have hv' : v.val ≠ 2 := fun h => hv (Fin.ext h)
      let u : Fin 3 := ⟨v.val + 1, by omega⟩
      exact hn ⟨⟨v, u, ⟨false, rfl⟩⟩, rfl⟩
    · rintro rfl ⟨e, he⟩
      have hn : (parent e).val + 1 = (child e).val := e.2.2.property
      change parent e = 2 at he
      have hv := (child e).isLt
      rw [he] at hn
      omega
  · intro e
    exact ⟨rfl, e.2.2.property.symm⟩
  · rintro ⟨u, v, b⟩ ⟨u', v', b'⟩ hu hb
    change u = u' at hu
    subst u'
    have hv : v = v' := Fin.ext (b.property.symm.trans b'.property)
    subst v'
    have he : b = b' := Subtype.ext (congrArg (fun a : Σ _ : Fin 2, Bool => a.2) hb)
    rw [he]
  · intro h hh
    simp [sample] at hh
    rcases hh with rfl | rfl
    · exact ⟨_, spells_constant false⟩
    · exact ⟨_, spells_constant true⟩
  · intro e
    let b : Bool := e.2.2.val
    refine ⟨fun _ => b, ?_, _, spells_constant b, graph.marker e, ?_⟩
    · cases b <;> simp [sample]
    · rcases e with ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨a, ha⟩⟩
      change u + 1 = v at ha
      subst v
      rfl

example :
    (∀ p : Quiver.Path (1 : Fin 3) 1, p.length = 0) ∧
    (∃! p, Spells graph (fun _ => false) p) ∧
    (∀ e, 0 < edgeCount graph sample e ∧ 0 < parentCount graph sample e) ∧
    nodeCount graph sample graph.root = 3 ∧
    (∑' e : Edge (Fin 3), if parent e = 1 then (edgeCount graph sample e : ℝ≥0∞) else 0) =
      nodeCount graph sample 1 := by
  classical
  obtain ⟨hcycle, hunique, hpos, hroot, hbalance, -⟩ :=
    localizedHaplotypeCluster_inducedHMM 2 (fun _ => Bool) (Fin 3) sample graph sample_model
  refine ⟨hcycle 1, hunique _ (by simp [sample]), hpos, hroot, ?_⟩
  refine Eq.trans ?_ (hbalance 1 (by decide))
  exact tsum_congr fun e => by by_cases h : parent e = (1 : Fin 3) <;> simp [h]

private def mixedPath (i : Fin 2) : Edge (Fin 3) :=
  edge i (decide (i = 1))

private def impossiblePath : Fin 2 → Edge (Fin 3) := fun _ => edge 1 true

private def trueFuture : Set ({i : Fin 2 // (0 : Fin 2).val < i.val} → (Σ _ : Fin 2, Bool)) :=
  {a | a ⟨1, by decide⟩ = ⟨1, true⟩}

example :
    ∃ hedge : Finite (Edge (Fin 3)),
      let := hedge
      ∃ K : HMM (Edge (Fin 3)) (Σ _ : Fin 2, Bool) ℝ≥0∞,
        K.init (edge 0 false) =
          (edgeCount graph sample (edge 0 false) : ℝ≥0∞) / parentCount graph sample (edge 0 false) ∧
        K.init (edge 1 true) = 0 ∧
        K.trans (edge 0 false) (edge 1 true) =
          (edgeCount graph sample (edge 1 true) : ℝ≥0∞) / parentCount graph sample (edge 1 true) ∧
        K.trans (edge 0 false) (edge 0 true) = 0 ∧
        K.emit (edge 0 false) ⟨0, false⟩ = 1 ∧
        K.emit (edge 0 false) ⟨0, true⟩ = 0 ∧
        (∑' e, K.init e) = 1 ∧
        (∑' e, K.trans (edge 0 false) e) = 1 ∧
        (∀ f, K.trans (edge 1 true) f = 0) ∧
        (∑' a, K.emit (edge 0 false) a) = 1 ∧
        K.trans (edge 0 false) = K.trans (edge 0 true) ∧
        ∃ μ : PMF (Fin 2 → Edge (Fin 3)),
          μ mixedPath = hiddenPathWeight K mixedPath ∧
          mixedPath ∈ μ.support ∧ μ impossiblePath = 0 ∧
          CompletePath graph mixedPath ∧ (∀ i, mixedPath i ∈ layer graph i) ∧
          ClusterMarkov graph μ ∧
          μ.toOuterMeasure {p | p 0 = edge 0 false ∧ futureAlleles graph 0 p ∈ trueFuture} *
            μ.toOuterMeasure {p | p 0 = edge 0 true} =
          μ.toOuterMeasure {p | p 0 = edge 0 true ∧ futureAlleles graph 0 p ∈ trueFuture} *
            μ.toOuterMeasure {p | p 0 = edge 0 false} := by
  classical
  obtain ⟨-, -, hpos, -, -, hedge, K, hi, ht, he, hiSum, htSum, htEnd, heSum, hrow,
    μ, hm, hs, -, hmarkov, hf⟩ :=
    localizedHaplotypeCluster_inducedHMM 2 (fun _ => Bool) (Fin 3) sample graph sample_model
  have hi₀ : K.init (edge 0 false) =
      (edgeCount graph sample (edge 0 false) : ℝ≥0∞) / parentCount graph sample (edge 0 false) :=
    (hi _).trans (ite_eq_left rfl)
  have hi₁ : K.init (edge 1 true) = 0 := (hi _).trans (ite_eq_right (by decide))
  have ht₁ : K.trans (edge 0 false) (edge 1 true) =
      (edgeCount graph sample (edge 1 true) : ℝ≥0∞) / parentCount graph sample (edge 1 true) :=
    (ht _ _).trans (ite_eq_left rfl)
  have hratio (e : Edge (Fin 3)) :
      (edgeCount graph sample e : ℝ≥0∞) / parentCount graph sample e ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast (hpos e).1.ne', ENNReal.natCast_ne_top _⟩
  have hmixed : mixedPath ∈ μ.support := by
    change μ mixedPath ≠ 0
    rw [hm, hiddenPathWeight, Fin.prod_univ_two]
    change K.init (edge 0 false) * K.trans (edge 0 false) (edge 1 true) ≠ 0
    rw [hi₀, ht₁]
    exact mul_ne_zero (hratio _) (hratio _)
  have himpossible : μ impossiblePath = 0 := by
    rw [hm, hiddenPathWeight, Fin.prod_univ_two]
    change K.init (edge 1 true) * _ = 0
    rw [hi₁, zero_mul]
  exact ⟨hedge, K, hi₀, hi₁, ht₁, (ht _ _).trans (ite_eq_right (by decide)),
    (he _ _).trans (ite_eq_left rfl), (he _ _).trans (ite_eq_right (by decide)),
    hiSum (by decide), htSum _ (by decide), htEnd _ rfl, heSum _, hrow _ _ rfl,
    μ, hm _, hmixed, himpossible, (hs _ hmixed).1, (hs _ hmixed).2, hmarkov,
    hf 0 (edge 0 false) (edge 0 true) rfl trueFuture⟩

private instance : Quiver (Fin 1) where
  Hom _ _ := Empty

private def emptyGraph : ClusterGraph 0 (fun _ => Bool) (Fin 1) where
  root := 0
  terminal := 0
  level := id
  marker e := e.2.2.elim
  label e := e.2.2.elim

private lemma empty_model : IsModel emptyGraph (0 : Multiset (Fin 0 → Bool)) := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro v
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ ⟨e, _⟩ => e.2.2.elim⟩
  · intro v
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ ⟨e, _⟩ => e.2.2.elim⟩
  · exact fun e => e.2.2.elim
  · exact fun e => e.2.2.elim
  · simp
  · exact fun e => e.2.2.elim

example : ∃ μ : PMF (Fin 0 → Edge (Fin 1)), ∀ p, μ p = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, μ, -, -, hzero, -, -⟩ :=
    localizedHaplotypeCluster_inducedHMM 0 (fun _ => Bool) (Fin 1) 0 emptyGraph empty_model
  exact ⟨μ, hzero rfl⟩

end DomainsTest.Biology.StatisticalGenetics.LocalizedHaplotypeCluster
