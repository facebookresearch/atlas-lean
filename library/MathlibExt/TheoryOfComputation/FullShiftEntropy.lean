/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.RightFolnerSequence
public import MathlibExt.Dynamics.SymbolicDynamics.FolnerPatternEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Entropy of the full shift

The pattern entropy of the full shift along a right Følner sequence equals `log |A|`.

## Main results

* `Cslib.FullShiftEntropyWanted.folner_full_shift_entropy_eq_log_card`: for a countable
  group `G`, a finite nonempty alphabet `A`, and a right Følner sequence `F`, the pattern
  entropy of the full shift `A ^ G` along `F` equals `Real.log (Fintype.card A)`.

Source: T. Ceccherini-Silberstein and M. Coornaert, _The Garden of Eden theorem: old and
new_, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.2, immediately after
equation (5.12).
-/

@[expose] public section

namespace Cslib.FullShiftEntropyWanted

/-- The pattern set of the full shift on any window is everything: each pattern extends to a
global configuration by an arbitrary default letter off the window. -/
private theorem patternSet_univ_eq_univ {G A : Type*} [Nonempty A]
    (E : Finset G) :
    Cslib.FolnerPatternEntropyWanted.patternSet (Set.univ : Set (G → A)) E = Set.univ := by
  classical
  obtain ⟨a0⟩ := (inferInstance : Nonempty A)
  ext p
  simp only [Cslib.FolnerPatternEntropyWanted.patternSet, Set.image_univ, Set.mem_range,
    Set.mem_univ, iff_true]
  refine ⟨fun g => if h : g ∈ E then p ⟨g, h⟩ else a0, ?_⟩
  funext e
  simp [e.2]

/-- The pattern set of the full shift on `E` has `(Fintype.card A) ^ E.card` elements. -/
private theorem natCard_patternSet_univ {G A : Type*} [Fintype A]
    [Nonempty A] (E : Finset G) :
    Nat.card ↥(Cslib.FolnerPatternEntropyWanted.patternSet (Set.univ : Set (G → A)) E) =
      Fintype.card A ^ E.card := by
  classical
  rw [patternSet_univ_eq_univ, Nat.card_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_coe]

/-- For a nonempty window `E`, the normalized log term of the full shift on `E` equals
`Real.log (Fintype.card A)`. -/
private theorem full_shift_term_eq {G A : Type*} [Fintype A] [Nonempty A]
    (E : Finset G) (hE : E.Nonempty) :
    Real.log ((Nat.card ↥(Cslib.FolnerPatternEntropyWanted.patternSet
      (Set.univ : Set (G → A)) E) : ℕ) : ℝ) / ((E.card : ℕ) : ℝ) =
      Real.log (Fintype.card A) := by
  rw [natCard_patternSet_univ, Nat.cast_pow, Real.log_pow]
  have hcard : ((E.card : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne'
  rw [mul_div_cancel_left₀ _ hcard]

/-- **Entropy of the full shift.** For a countable group `G`, a finite nonempty alphabet `A`,
and a right Følner sequence `F`, the pattern entropy of the full shift `A ^ G` along `F`
equals `log |A|`. The full shift is the set of all configurations, `Set.univ`.

Source: T. Ceccherini-Silberstein and M. Coornaert, _The Garden of Eden theorem: old and
new_, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.2, immediately after
equation (5.12). -/
public theorem folner_full_shift_entropy_eq_log_card {G A : Type*}
    [Group G] [Countable G] [DecidableEq G] [Fintype A] [Nonempty A]
    (F : ℕ → Finset G) (hF : RightFolner.IsRightFolnerSequence F) :
    Cslib.FolnerPatternEntropyWanted.patternEntropy F (Set.univ : Set (G → A)) =
      Real.log (Fintype.card A)
    := by
  unfold Cslib.FolnerPatternEntropyWanted.patternEntropy
  have h : (fun n => Real.log ((Nat.card ↥(Cslib.FolnerPatternEntropyWanted.patternSet
      (Set.univ : Set (G → A)) (F n)) : ℕ) : ℝ) / (((F n).card : ℕ) : ℝ)) =
      fun _ => Real.log (Fintype.card A) := by
    funext n
    exact full_shift_term_eq (F n) (hF.1 n)
  rw [h]
  exact Filter.limsup_const _

end Cslib.FullShiftEntropyWanted
