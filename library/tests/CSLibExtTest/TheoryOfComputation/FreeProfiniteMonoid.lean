/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.FreeProfiniteMonoid
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Order

/-!
# Tests for the free profinite monoid

These tests use a two-letter alphabet and its finite transformation monoid to check
separation, the metric properties, completion multiplication, and extension uniqueness.

Source: J.-É. Pin, _Mathematical Foundations of Automata Theory_, lecture notes,
version of March 24, 2025, Section X.2.1 (separation, Proposition X.2.2, the
definitions of `r` and `d`, Propositions X.2.3 and X.2.6), Section X.2.2
(the completion, Theorem X.2.8 and Proposition X.2.9) and Section X.2.3 (the
unique extension of a map on the alphabet, Proposition X.2.11).
-/

namespace CSLibExtTest.TheoryOfComputation.FreeProfiniteMonoid

open Cslib.Language Cslib.FreeProfiniteMonoidWanted
open UniformSpace (Completion)

private instance : Fintype (Function.End Bool) := inferInstanceAs (Fintype (Bool → Bool))

private instance : TopologicalSpace (Function.End Bool) := ⊥

private instance : DiscreteTopology (Function.End Bool) :=
  discreteTopology_bot (Function.End Bool)

example : ∃ (M : Type) (_ : Monoid M) (_ : Fintype M),
    Separates Bool M (FreeMonoid.of true * FreeMonoid.of false)
      (FreeMonoid.of false * FreeMonoid.of true) := by
  apply (profinite_metric_free_profinite_monoid.{0, 0} Bool).1
  intro h
  simpa using congrArg FreeMonoid.toList h

example : ∃ (_ps : PseudoMetricSpace (FreeMonoid Bool)),
    dist (FreeMonoid.of true) (FreeMonoid.of true) = 0 ∧
    dist (FreeMonoid.of true) (FreeMonoid.of false) =
      profiniteDist Bool (FreeMonoid.of true) (FreeMonoid.of false) ∧
    IsUltrametricDist (FreeMonoid Bool) ∧
    dist (FreeMonoid.of true * FreeMonoid.of false)
      (FreeMonoid.of false * FreeMonoid.of false) ≤
      dist (FreeMonoid.of true) (FreeMonoid.of false) ∧
    dist (FreeMonoid.of false * FreeMonoid.of true)
      (FreeMonoid.of false * FreeMonoid.of false) ≤
      dist (FreeMonoid.of true) (FreeMonoid.of false) ∧
    TotallyBounded (Set.univ : Set (FreeMonoid Bool)) ∧
    CompactSpace (Completion (FreeMonoid Bool)) ∧
    UniformContinuous (fun p : FreeMonoid Bool × FreeMonoid Bool => p.1 * p.2) := by
  obtain ⟨_, ps, hd, hu, hr, hl, htb, hc, huc, _⟩ :=
    profinite_metric_free_profinite_monoid.{0, 0} Bool
  let := ps
  exact ⟨ps, dist_self _, hd _ _, hu, hr _ _ _, hl _ _ _, htb, hc, huc⟩

example : ∃ (_ps : PseudoMetricSpace (FreeMonoid Bool))
    (e : Completion (FreeMonoid Bool))
    (mul : Completion (FreeMonoid Bool) → Completion (FreeMonoid Bool) →
      Completion (FreeMonoid Bool)),
    Continuous (fun p : Completion (FreeMonoid Bool) × Completion (FreeMonoid Bool) =>
      mul p.1 p.2) ∧
    (↑(1 : FreeMonoid Bool) : Completion (FreeMonoid Bool)) = e ∧
    mul ↑(FreeMonoid.of true) ↑(FreeMonoid.of false) =
      ↑(FreeMonoid.of true * FreeMonoid.of false) ∧
    mul (mul ↑(FreeMonoid.of true) ↑(FreeMonoid.of false)) ↑(FreeMonoid.of true) =
      mul ↑(FreeMonoid.of true) (mul ↑(FreeMonoid.of false) ↑(FreeMonoid.of true)) ∧
    mul e ↑(FreeMonoid.of true) = ↑(FreeMonoid.of true) ∧
    mul ↑(FreeMonoid.of false) e = ↑(FreeMonoid.of false) := by
  obtain ⟨_, ps, _, _, _, _, _, _, _, e, mul, hc, he, hm, ha, hl, hr, _⟩ :=
    profinite_metric_free_profinite_monoid.{0, 0} Bool
  exact ⟨ps, e, mul, hc, he, hm _ _, ha _ _ _, hl _, hr _⟩

example : ∃ (_ps : PseudoMetricSpace (FreeMonoid Bool))
    (e : Completion (FreeMonoid Bool))
    (mul : Completion (FreeMonoid Bool) → Completion (FreeMonoid Bool) →
      Completion (FreeMonoid Bool))
    (F : Completion (FreeMonoid Bool) → Function.End Bool),
    Continuous F ∧
    F e = 1 ∧
    F (mul ↑(FreeMonoid.of true) ↑(FreeMonoid.of false)) = (fun _ => true) ∧
    F (mul ↑(FreeMonoid.of false) ↑(FreeMonoid.of true)) = (fun _ => false) ∧
    ∀ G : Completion (FreeMonoid Bool) → Function.End Bool,
      Continuous G → G e = 1 → (∀ x y, G (mul x y) = G x * G y) →
      G ↑(FreeMonoid.of true) = Bool.not →
      G ↑(FreeMonoid.of false) = (fun _ => false) → G = F := by
  obtain ⟨_, ps, _, _, _, _, _, _, _, e, mul, _, _, _, _, _, _, hext⟩ :=
    profinite_metric_free_profinite_monoid.{0, 0} Bool
  let f : Bool → Function.End Bool := fun a => if a then Bool.not else fun _ => false
  obtain ⟨F, ⟨hF, hFe, hmul, hgen⟩, huniq⟩ := hext (Function.End Bool) f
  refine ⟨ps, e, mul, F, hF, hFe, ?_, ?_, ?_⟩
  · rw [hmul, hgen, hgen]
    rfl
  · rw [hmul, hgen, hgen]
    rfl
  · intro G hG hGe hGmul htrue hfalse
    apply huniq G
    refine ⟨hG, hGe, hGmul, ?_⟩
    intro a
    cases a
    · exact hfalse
    · exact htrue

open Cslib Cslib.FreeProfiniteMonoid
open scoped Cslib.ProfiniteWord

-- Distinct words stay distinct in the completion, including words with the same letters in
-- different orders. This needs a genuine metric, not merely a pseudometric.
example : ofWord (FreeMonoid.of true * FreeMonoid.of false) ≠
    ofWord (FreeMonoid.of false * FreeMonoid.of true) := by
  intro h
  have hw := isometry_ofWord.injective h
  simpa using congrArg FreeMonoid.toList hw

-- Even the alphabet with no letters gives a compact monoid with a unit.
example : CompactSpace (Cslib.FreeProfiniteMonoid Empty) := inferInstance

example : ofWord (1 : FreeMonoid Empty) = 1 := map_one _

-- Extension evaluates an ordered product in a genuinely noncommutative finite target.
example : let f : Bool → Function.End Bool := fun a ↦ if a then Bool.not else fun _ ↦ false
    extend (FreeMonoid.lift f) (ofWord (FreeMonoid.of true * FreeMonoid.of false)) true = true ∧
    extend (FreeMonoid.lift f) (ofWord (FreeMonoid.of false * FreeMonoid.of true)) true = false := by
  dsimp only
  rw [extend_ofWord, extend_ofWord, map_mul, map_mul]
  exact ⟨rfl, rfl⟩

-- Restricting the canonical extension recovers the entire assignment on letters.
example (f : Bool → Function.End Bool) :
    (fun a ↦ lift f (ofWord (FreeMonoid.of a))) = f := lift.symm_apply_apply f

end CSLibExtTest.TheoryOfComputation.FreeProfiniteMonoid
