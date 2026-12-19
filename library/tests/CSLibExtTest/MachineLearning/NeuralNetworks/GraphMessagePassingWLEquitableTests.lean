/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingWLEquitable
import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

/-! # Tests for 1-WL equitable colorings -/

set_option autoImplicit false

namespace CSLibExtTest.MachineLearning.NeuralNetworks.GraphMessagePassingWLEquitable

open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

-- The six-vertex cycle.
private def c6 : SimpleGraph (Fin 6) where
  Adj v w := (v.val + 1) % 6 = w.val ∨ (w.val + 1) % 6 = v.val
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel c6.Adj := fun v w =>
  inferInstanceAs (Decidable ((v.val + 1) % 6 = w.val ∨
    (w.val + 1) % 6 = v.val))

-- Two disjoint triangles on six vertices.
private def tri2 : SimpleGraph (Fin 6) where
  Adj v w := v.val / 3 = w.val / 3 ∧ v ≠ w
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel tri2.Adj := fun v w =>
  inferInstanceAs (Decidable (v.val / 3 = w.val / 3 ∧ v ≠ w))

-- The five-vertex path.
private def p5 : SimpleGraph (Fin 5) where
  Adj v w := v.val + 1 = w.val ∨ w.val + 1 = v.val
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel p5.Adj := fun v w =>
  inferInstanceAs (Decidable (v.val + 1 = w.val ∨ w.val + 1 = v.val))

-- The three-vertex path.
private def p3 : SimpleGraph (Fin 3) where
  Adj v w := v.val + 1 = w.val ∨ w.val + 1 = v.val
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel p3.Adj := fun v w =>
  inferInstanceAs (Decidable (v.val + 1 = w.val ∨ w.val + 1 = v.val))

-- The two-vertex complete graph and the two-vertex empty graph.
private def edge : SimpleGraph (Fin 2) := ⊤
private def empty : SimpleGraph (Fin 2) := ⊥

private instance : DecidableRel edge.Adj :=
  fun v w => decidable_of_iff (v ≠ w) (by rfl)
private instance : DecidableRel empty.Adj :=
  fun v w => decidable_of_iff False (by rfl)

-- A single isolated vertex, and the empty vertex type.
private def single : SimpleGraph (Fin 1) := ⊥
private def empty0 : SimpleGraph (Fin 0) := ⊥

private instance : DecidableRel single.Adj :=
  fun v w => decidable_of_iff False (by rfl)
private instance : DecidableRel empty0.Adj :=
  fun v w => decidable_of_iff False (by rfl)

-- Decidable equality on concrete colors, so `decide` can evaluate them.
private instance : DecidableEq (WLColor ℕ 0) := Nat.decEq
private instance : DecidableEq (WLColor ℕ 1) :=
  inferInstanceAs (DecidableEq (ℕ × Multiset ℕ))

-- The constant coloring is a common equitable coloring of the six-cycle and
-- two disjoint triangles: both are 2-regular on six vertices.
private theorem hcommon_c6_tri2 :
    IsCommonEquitableColoring c6 tri2 (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ))
      (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) := by
  unfold IsCommonEquitableColoring
  refine ⟨by decide, by decide, by decide⟩

-- Equal 1-WL color multisets at every round for the six-cycle and triangles.
example (k : ℕ) : wlColors c6 (fun _ => (0 : ℕ)) k =
    wlColors tri2 (fun _ => (0 : ℕ)) k :=
  wlColors_eq_of_isCommonEquitableColoring c6 tri2 _ _ _ _
    hcommon_c6_tri2 k

-- Equal GNN embeddings at an arbitrary depth for the six-cycle and triangles.
example {F : ℕ → Type} {O : Type} (layers : (k : ℕ) → Layer (F k) (F (k + 1)))
    (φ0 : ℕ → F 0) (readout : Multiset (F 7) → O) :
    graphEmbedding c6 layers (φ0 ∘ fun _ => (0 : ℕ)) 7 readout =
      graphEmbedding tri2 layers (φ0 ∘ fun _ => (0 : ℕ)) 7 readout :=
  graphEmbedding_eq_of_isCommonEquitableColoring c6 tri2 layers φ0 _ _ _ _
    hcommon_c6_tri2 7 readout

-- The common coloring restricts to an equitable coloring on each side.
example : IsEquitableColoring c6 (fun _ => (0 : ℕ)) :=
  IsCommonEquitableColoring.isEquitableColoring_left c6 tri2 hcommon_c6_tri2

example : IsEquitableColoring tri2 (fun _ => (0 : ℕ)) :=
  IsCommonEquitableColoring.isEquitableColoring_right c6 tri2 hcommon_c6_tri2

-- The six-cycle and triangles admit a common equitable coloring, through the
-- all-round characterization.
example : ∃ (α : Type) (cG : Fin 6 → α) (cH : Fin 6 → α),
    IsCommonEquitableColoring c6 tri2 (fun _ => (0 : ℕ))
      (fun _ => (0 : ℕ)) cG cH :=
  (wlColors_forall_eq_iff_exists_isCommonEquitableColoring c6 tri2 _ _).mp
    (fun k => wlColors_eq_of_isCommonEquitableColoring c6 tri2 _ _ _ _
      hcommon_c6_tri2 k)

-- Multiset equitability as equal per-color-class neighbor counts on the cycle.
example : ∀ u v : Fin 6, (0 : ℕ) = 0 → ∀ a : ℕ,
    ((c6.neighborFinset u).filter (fun _ => (0 : ℕ) = a)).card =
      ((c6.neighborFinset v).filter (fun _ => (0 : ℕ) = a)).card :=
  (isEquitableColoring_iff_card_filter_eq c6 (fun _ => (0 : ℕ))).mp
    (by unfold IsEquitableColoring; decide)

-- On the five-vertex path, the round-one coloring is not equitable: the
-- middle vertex shares its round-one color with its neighbors but sees a
-- different neighbor color multiset.
example : ¬ IsEquitableColoring p5 (wlColor p5 (fun _ => (0 : ℕ)) 1) := by
  unfold IsEquitableColoring
  decide

-- Round one therefore does not stabilize on the five-vertex path.
example : ¬ ∀ u v : Fin 5, wlColor p5 (fun _ => (0 : ℕ)) 1 u =
    wlColor p5 (fun _ => (0 : ℕ)) 1 v →
    wlColor p5 (fun _ => (0 : ℕ)) 2 u =
      wlColor p5 (fun _ => (0 : ℕ)) 2 v := by
  intro hstab
  have hneg : ¬ IsEquitableColoring p5 (wlColor p5 (fun _ => (0 : ℕ)) 1) := by
    unfold IsEquitableColoring
    decide
  exact hneg ((isEquitableColoring_wlColor_iff_stabilizes p5 _ 1).mpr hstab)

-- At the stabilization round, the coloring is equitable.
example : IsEquitableColoring p5 (wlColor p5 (fun _ => (0 : ℕ)) 4) :=
  isEquitableColoring_wlColor_of_le p5 (fun _ => (0 : ℕ)) (by decide)

-- The orbit coloring of the five-vertex path: distance to the nearer end.
private def orbit : Fin 5 → ℕ := fun v => min v.val (4 - v.val)

private theorem orbit_equitable : IsEquitableColoring p5 orbit := by
  unfold IsEquitableColoring
  decide

-- An equitable coloring induces equitability of its kernel's quotient colors.
private theorem isEquitable_quot_mk_of_isEquitable {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} (c : V → α)
    (heq : IsEquitableColoring G c) :
    IsEquitableColoring G (Quotient.mk (Setoid.ker c)) := by
  intro u v huv
  have huv' : c u = c v := Quotient.eq.mp huv
  have ho := heq u v huv'
  simp only [neighborFeatures] at ho ⊢
  let e : Quotient (Setoid.ker c) → α := Quotient.lift c (fun x y h => h)
  have e_inj : Function.Injective e := by
    intro a b hab
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        apply Quotient.sound
        exact hab
  have he : e ∘ Quotient.mk (Setoid.ker c) = c := rfl
  have hmap : Multiset.map e (Multiset.map (Quotient.mk (Setoid.ker c))
      (G.neighborFinset u).val) =
      Multiset.map e (Multiset.map (Quotient.mk (Setoid.ker c))
      (G.neighborFinset v).val) := by
    rw [Multiset.map_map, Multiset.map_map, he]
    exact ho
  exact Multiset.map_injective e_inj hmap

-- The orbit coloring lies below the stable setoid, by the greatest property.
example : Setoid.ker orbit ≤ wlStableSetoid p5 (fun _ => (0 : ℕ)) := by
  have hmem : Setoid.ker orbit ∈ {s : Setoid (Fin 5) |
      s ≤ Setoid.ker (fun _ => (0 : ℕ)) ∧
      IsEquitableColoring p5 (Quotient.mk s)} := by
    constructor
    · rw [Setoid.le_def]
      intro x y _
      rfl
    · exact isEquitable_quot_mk_of_isEquitable p5 orbit orbit_equitable
  have hgreatest := wlStableSetoid_isGreatest p5 (fun _ => (0 : ℕ))
  have hle : ∀ b ∈ {s : Setoid (Fin 5) |
      s ≤ Setoid.ker (fun _ => (0 : ℕ)) ∧
      IsEquitableColoring p5 (Quotient.mk s)},
      b ≤ wlStableSetoid p5 (fun _ => (0 : ℕ)) := hgreatest.2
  exact hle _ hmem

-- The orbit coloring refines every round of 1-WL on the path.
example (k : ℕ) (u v : Fin 5) (h : orbit u = orbit v) :
    wlColor p5 (fun _ => (0 : ℕ)) k u =
      wlColor p5 (fun _ => (0 : ℕ)) k v :=
  wlColor_eq_of_isEquitableColoring p5 _ orbit orbit_equitable
    (fun _ _ _ => rfl) k u v h

-- Reversal on three vertices.
private def rev : Fin 3 → Fin 3 := fun v => ⟨2 - v.val, by
  have h := v.isLt
  omega⟩

private def revEquiv : Fin 3 ≃ Fin 3 where
  toFun := rev
  invFun := rev
  left_inv := by decide
  right_inv := by decide

private def revIso : p3 ≃g p3 where
  toEquiv := revEquiv
  map_rel_iff' := by decide

-- Non-constant symmetric initial colors for the three-vertex path.
private def init3 : Fin 3 → ℕ := fun v => v.val % 2

private theorem hinit_rev : ∀ v : Fin 3, init3 (revIso v) = init3 v := by
  decide

-- The reversal isomorphism is nontrivial.
example : revIso 0 = 2 := rfl

-- The color-preserving reversal preserves exact 1-WL colors.
example (k : ℕ) (v : Fin 3) : wlColor p3 init3 k (revIso v) =
    wlColor p3 init3 k v :=
  wlColor_iso p3 p3 init3 init3 revIso hinit_rev k v

-- The color-preserving reversal preserves 1-WL color multisets.
example (k : ℕ) : wlColors p3 init3 k = wlColors p3 init3 k :=
  wlColors_iso p3 p3 init3 init3 revIso hinit_rev k

-- The color-preserving reversal preserves GNN embeddings.
example {F : ℕ → Type} {O : Type} (layers : (k : ℕ) → Layer (F k) (F (k + 1)))
    (φ0 : ℕ → F 0) (readout : Multiset (F 3) → O) :
    graphEmbedding p3 layers (φ0 ∘ init3) 3 readout =
      graphEmbedding p3 layers (φ0 ∘ init3) 3 readout :=
  graphEmbedding_iso p3 p3 layers φ0 init3 init3 revIso hinit_rev 3 readout

-- The complete graph and the empty graph on two vertices admit no common
-- equitable coloring, through the finite-round characterization at round one.
example : ¬ ∃ (α : Type) (cG : Fin 2 → α) (cH : Fin 2 → α),
    IsCommonEquitableColoring edge empty (fun _ => (0 : ℕ))
      (fun _ => (0 : ℕ)) cG cH := by
  rw [← wlColors_eq_of_le_iff_exists_isCommonEquitableColoring edge empty
    (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) (K := 1) (by decide)]
  decide

-- Boundary: the empty graph is equitable at round zero.
example : IsEquitableColoring empty0 (wlColor empty0 (fun _ => (0 : ℕ)) 0) :=
  isEquitableColoring_wlColor_of_le empty0 (fun _ => (0 : ℕ)) (by decide)

-- Boundary: the singleton graph is equitable at round zero.
example : IsEquitableColoring single (wlColor single (fun _ => (0 : ℕ)) 0) :=
  isEquitableColoring_wlColor_of_le single (fun _ => (0 : ℕ)) (by decide)

-- Boundary: two empty graphs admit the constant common equitable coloring.
example : ∃ (α : Type) (cG : Fin 0 → α) (cH : Fin 0 → α),
    IsCommonEquitableColoring empty0 empty0 (fun _ => (0 : ℕ))
      (fun _ => (0 : ℕ)) cG cH := by
  refine ⟨ℕ, fun _ => (0 : ℕ), fun _ => (0 : ℕ), ?_⟩
  unfold IsCommonEquitableColoring
  refine ⟨by decide, by decide, by decide⟩

-- Boundary: the stable setoid on a singleton agrees with round zero.
example (u v : Fin 1) : (wlStableSetoid single (fun _ => (0 : ℕ))).r u v ↔
    wlColor single (fun _ => (0 : ℕ)) 0 u =
      wlColor single (fun _ => (0 : ℕ)) 0 v :=
  wlStableSetoid_iff_of_le single (fun _ => (0 : ℕ)) (by decide) u v

-- Mismatched cardinalities admit no common equitable coloring.
example : ¬ ∃ (α : Type) (cG : Fin 2 → α) (cH : Fin 1 → α),
    IsCommonEquitableColoring edge single (fun _ => (0 : ℕ))
      (fun _ => (0 : ℕ)) cG cH := by
  rw [← wlColors_eq_of_le_iff_exists_isCommonEquitableColoring edge single
    (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) (K := 0) (by decide)]
  decide

#print axioms isEquitableColoring_iff_card_filter_eq
#print axioms isEquitableColoring_wlColor_iff_stabilizes
#print axioms isEquitableColoring_wlColor_of_le
#print axioms wlColor_eq_of_isEquitableColoring
#print axioms wlStableSetoid_iff_of_le
#print axioms wlStableSetoid_isGreatest
#print axioms IsCommonEquitableColoring.isEquitableColoring_left
#print axioms IsCommonEquitableColoring.isEquitableColoring_right
#print axioms wlColor_iso
#print axioms wlColors_iso
#print axioms graphEmbedding_iso
#print axioms wlColors_eq_of_isCommonEquitableColoring
#print axioms wlColors_forall_eq_iff_exists_isCommonEquitableColoring
#print axioms wlColors_eq_of_le_iff_exists_isCommonEquitableColoring
#print axioms graphEmbedding_eq_of_isCommonEquitableColoring

end CSLibExtTest.MachineLearning.NeuralNetworks.GraphMessagePassingWLEquitable
