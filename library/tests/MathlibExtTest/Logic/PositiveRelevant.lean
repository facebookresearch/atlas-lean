/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Data.Finset.Insert
public import MathlibExt.Logic.PositiveRelevant.Correspondence

/-! # Positive relevant logic: countermodels and boundary cases -/

namespace MathlibExt.Logic.PositiveRelevant.Tests

private abbrev p := Formula.atom 0
private abbrev q := Formula.atom 1

-- An empty-set-only assignment on finite sets need not persist along inclusion.
private def onlyEmpty : (semilatticeFrame (Finset ℕ)).Valuation :=
  semilatticeValuation fun _ => {∅}

example : (semilatticeFrame (Finset ℕ)).Sat onlyEmpty p ∅ := rfl

example : ¬ (semilatticeFrame (Finset ℕ)).Sat onlyEmpty p {0} := by
  change ¬ ({0} : Finset ℕ) = ∅
  decide

-- Identity is valid at the normal point but can fail at the nonnormal point {0},
-- even though its antecedent is false there. Implication is not material implication.
example : (semilatticeFrame (Finset ℕ)).Valid (.imp p p) :=
  ((semilatticeFrame _).valid_imp_iff _ _).2 fun _ _ hp => hp

example : ¬ (semilatticeFrame (Finset ℕ)).Sat onlyEmpty (.imp p p) {0} := by
  intro h
  have ha := (semilattice_sat_imp onlyEmpty p p {0}).1 h ∅ rfl
  change ({0} : Finset ℕ) ∪ ∅ = ∅ at ha
  exact (by decide : ¬ ({0} : Finset ℕ) ∪ ∅ = ∅) ha

-- The two E schemes are distinct, and neither is assertion.
example (a b : Formula) : Scheme.elimE.form a b p = .imp (.imp (.imp a a) b) b := rfl
example (a b : Formula) : Scheme.meetE.form a b p =
    .imp (.conj a.box b.box) (.imp (.imp (.conj a b) (.conj a b)) (.conj a b)) := rfl
example : ¬ System.t.includes .meetE ∧ System.e.includes .meetE ∧ ¬ System.e.includes .assertion :=
  by simp [System.includes]

example : Derives .twj (.conj (.imp p p) (.imp q q)) :=
  .adj (.mp (.ax .id trivial p p p) (.ax .id trivial (.imp p p) p p)) (.ax .id trivial q p p)

-- TWJ⁺ correspondence is stronger than soundness: theorem validity forces each frame law.
example {K : Type*} (F : Frame K) (h : ∀ a, Derives .twj a → F.Valid a)
    {x y z u v : K} (hxy : F.rel x y u) (huz : F.rel u z v) :
    ∃ w, F.rel y z w ∧ F.rel x w v := (F.twj_frame_iff.2 h).prefixing hxy huz

-- Preserve the test-library name; the counterexample is a theorem of the proved library.
public alias positiveE_without_rightNormal := Frame.positiveE_without_rightNormal

-- The counterframe actually separates E⁺ validity from R⁺ assertion. If assertion were
-- valid, exchange would turn a left normal witness for reflexivity into a right one.
example : ∃ F : Frame Bool, (∀ a, Derives .e a → F.Valid a) ∧ ¬ F.ValidScheme .assertion := by
  obtain ⟨F, hE, hno⟩ := positiveE_without_rightNormal
  refine ⟨F, hE, fun h => ?_⟩
  obtain ⟨n, hn, hr⟩ := F.refl true
  exact hno ⟨n, hn, F.assertion_iff.1 h hr⟩

end MathlibExt.Logic.PositiveRelevant.Tests
