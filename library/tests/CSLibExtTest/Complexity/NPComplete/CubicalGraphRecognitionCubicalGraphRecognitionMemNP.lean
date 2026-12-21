/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CubicalGraphRecognitionCubicalGraphRecognitionMemNP
import Mathlib.Tactic.NormNum

/-!
# Tests for CUBICAL GRAPH RECOGNITION in NP
-/

namespace MetaMathlibExt.Complexity.NPComplete.CubicalGraphRecognition

open BitstringEncoding

private abbrev singleEdge : CubicalGraphRecognitionInstance := (2 ^ 40, [(0, 1)])

private theorem singleEdge_accepted : cubicalGraphRecognitionDec (bitEncode singleEdge) = true := by
  classical
  simp only [cubicalGraphRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · norm_num [WellFormed, singleEdge]
  · let zero : Fin (2 ^ 40) := 0
    let one : Fin (2 ^ 40) := 1
    let label (v j : Fin (2 ^ 40)) : Bool := decide (v = j ∧ v ≠ zero)
    refine ⟨2 ^ 40, ⟨⟨⟨label, ?_⟩, ?_⟩⟩⟩
    · intro u v h
      change u ≠ v ∧ ((u.val, v.val) ∈ [(0, 1)] ∨ (v.val, u.val) ∈ [(0, 1)]) at h
      change (SimpleGraph.hypercubeGraph (2 ^ 40)).Adj (label u) (label v)
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      have hz (j : Fin (2 ^ 40)) : label zero j = false := by simp [label]
      have hn : one ≠ zero := by decide
      have ho (j : Fin (2 ^ 40)) : label one j = decide (one = j) := by simp [label, hn]
      have h01 : (SimpleGraph.hypercubeGraph (2 ^ 40)).Adj (label zero) (label one) := by
        rw [SimpleGraph.hypercubeGraph_adj]
        refine ⟨one, by simp [hz, ho], ?_⟩
        intro j hj
        by_contra hne
        exact hj (by simp [hz, ho, Ne.symm hne])
      rcases h.2 with huv | huv
      · have hu : u = zero := Fin.ext huv.1
        have hv : v = one := Fin.ext huv.2
        exact hu.symm ▸ hv.symm ▸ h01
      · have hu : u = one := Fin.ext huv.2
        have hv : v = zero := Fin.ext huv.1
        exact hu.symm ▸ hv.symm ▸ h01.symm
    · intro u v h
      change label u = label v at h
      have he (j : Fin (2 ^ 40)) : (u = j ∧ u ≠ zero) ↔ (v = j ∧ v ≠ zero) := by
        simpa only [label, decide_eq_true_eq] using Bool.eq_iff_iff.mp (congrFun h j)
      by_cases hu : u = zero
      · by_contra hne
        have hv : v ≠ zero := fun hv => hne (hu.trans hv.symm)
        exact ((he v).mpr ⟨rfl, hv⟩).2 hu
      · exact ((he u).mp ⟨rfl, hu⟩).1.symm

private def repeatedEdge : CubicalGraphRecognitionInstance := (2, [(0, 1), (0, 1)])

private theorem repeatedEdge_rejected :
    cubicalGraphRecognitionDec (bitEncode repeatedEdge) = false := by
  simp [cubicalGraphRecognitionDec, WellFormed, repeatedEdge]

private abbrev triangle : CubicalGraphRecognitionInstance := (3, [(0, 1), (1, 2), (0, 2)])

private theorem triangle_rejected : cubicalGraphRecognitionDec (bitEncode triangle) = false := by
  simp only [cubicalGraphRecognitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, d, ⟨f⟩⟩
  let a : Fin 3 := 0
  let b : Fin 3 := 1
  let c : Fin 3 := 2
  have h01 : (Graph triangle).Adj a b := by
    exact ⟨by decide, Or.inl (by decide)⟩
  have h12 : (Graph triangle).Adj b c := by
    exact ⟨by decide, Or.inl (by decide)⟩
  have h02 : (Graph triangle).Adj a c := by
    exact ⟨by decide, Or.inl (by decide)⟩
  have h02' := f.toHom.map_adj h02
  obtain ⟨j, hj, hjuniq⟩ := (SimpleGraph.hypercubeGraph_adj d _ _).mp (f.toHom.map_adj h01)
  obtain ⟨k, hk, hkuniq⟩ := (SimpleGraph.hypercubeGraph_adj d _ _).mp (f.toHom.map_adj h12)
  by_cases he : j = k
  · subst k
    apply h02'.ne
    funext l
    by_cases hl : l = j
    · subst l
      have twoFlips (x y z : Bool) (hxy : x ≠ y) (hyz : y ≠ z) : x = z := by
        cases x <;> cases y <;> cases z <;> simp_all
      exact twoFlips _ _ _ hj hk
    · exact (not_not.mp (fun h => hl (hjuniq l h))).trans
        (not_not.mp (fun h => hl (hkuniq l h)))
  · obtain ⟨l, _, hluniq⟩ := (SimpleGraph.hypercubeGraph_adj d _ _).mp h02'
    have hj' : f.toHom a j ≠ f.toHom c j := by
      have h := not_not.mp (fun h => he (hkuniq j h))
      rwa [← h]
    have hk' : f.toHom a k ≠ f.toHom c k := by
      have h := not_not.mp (fun h => he (hjuniq k h).symm)
      rwa [h]
    exact he ((hluniq j hj').trans (hluniq k hk').symm)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode singleEdge).length ∧ R (bitEncode singleEdge, w)) ∧
    (∀ w, w.length ≤ p.eval 0 → R ([], w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode repeatedEdge).length →
      R (bitEncode repeatedEdge, w) = false) ∧
    ∀ w, w.length ≤ p.eval (bitEncode triangle).length →
      R (bitEncode triangle, w) = false := by
  obtain ⟨p, R, hR, h⟩ := cubicalGraphRecognition_mem_NP
  have rejected {x : List Bool} (hx : cubicalGraphRecognitionDec x = false)
      (w : List Bool) (hw : w.length ≤ p.eval x.length) : R (x, w) = false := by
    cases hr : R (x, w)
    · rfl
    · have ha := (h x).mpr ⟨w, hw, hr⟩
      rw [hx] at ha
      contradiction
  exact ⟨p, R, hR, (h _).mp singleEdge_accepted, rejected (x := []) rfl, rejected repeatedEdge_rejected,
    rejected triangle_rejected⟩

end MetaMathlibExt.Complexity.NPComplete.CubicalGraphRecognition
