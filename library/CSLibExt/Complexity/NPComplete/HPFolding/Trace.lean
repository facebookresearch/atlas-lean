/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Straight
import Mathlib.Tactic

/-!
# The ends of hydrophobic runs in a square
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open StatMech.Lattice

def Inside (m : ℕ) (v : Site 2) := 0 ≤ v 0 ∧ v 0 ≤ m ∧ 0 ≤ v 1 ∧ v 1 ≤ m

def Rim (m : ℕ) (v : Site 2) := v 0 = 0 ∨ v 0 = m ∨ v 1 = 0 ∨ v 1 = m

def Corner (m : ℕ) (v : Site 2) := (v 0 = 0 ∨ v 0 = m) ∧ (v 1 = 0 ∨ v 1 = m)

def dist (v w : Site 2) := (v 0 - w 0).natAbs + (v 1 - w 1).natAbs

structure Trace (m : ℕ) (s : List Bool) where
  pt : ℕ → Site 2
  inj : ∀ i j, i < s.length → j < s.length → pt i = pt j → i = j
  mem : ∀ i, i < s.length → (s.getD i false = true ↔ Inside m (pt i))
  moves : ∀ i, i + 1 < s.length → dist (pt i) (pt (i + 1)) = 1

variable {m : ℕ} {s : List Bool}

theorem Trace.localGeometry (t : Trace m s) :
    (∀ i j, i < s.length → j < s.length → s.getD i false = true → s.getD j false = false →
      dist (t.pt i) (t.pt j) = 1 → Rim m (t.pt i)) ∧
    (∀ i, 0 < i → i + 1 < s.length → s.getD i false = true →
      s.getD (i - 1) false = false → s.getD (i + 1) false = false → Corner m (t.pt i)) ∧
    (∀ i j, i + 1 < j → j < s.length → s.getD i false = true → s.getD j false = true →
      s.getD (i + 1) false = false → s.getD (j - 1) false = false →
      dist (t.pt i) (t.pt j) + 2 ≤ j - i) := by
  have out (i : ℕ) (hi : i < s.length) (h : s.getD i false = false) : ¬ Inside m (t.pt i) :=
    fun he => Bool.false_ne_true (h.symm.trans ((t.mem i hi).mpr he))
  let clip (x : ℤ) := max 0 (min x (m : ℤ))
  let proj (v : Site 2) : Site 2 := fun k => clip (v k)
  have lips (a b : ℤ) : (clip a - clip b).natAbs ≤ (a - b).natAbs := by unfold clip; omega
  have adj (v w : Site 2) (hv : Inside m v) (hw : ¬Inside m w) (h : dist v w = 1) :
      (w 0 = -1 ∧ v 0 = 0 ∧ w 1 = v 1) ∨ (w 0 = ↑m + 1 ∧ v 0 = m ∧ w 1 = v 1) ∨
      (w 1 = -1 ∧ v 1 = 0 ∧ w 0 = v 0) ∨ (w 1 = ↑m + 1 ∧ v 1 = m ∧ w 0 = v 0) := by
    unfold Inside at hv hw
    unfold dist at h
    omega
  have project (v w : Site 2) (hv : Inside m v) (hw : ¬Inside m w) (h : dist v w = 1) :
      proj w = v := by
    have e := adj _ _ hv hw h
    unfold Inside at hv
    funext k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, proj, clip] <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj h₁ h₂ h₃
    have := adj _ _ ((t.mem i hi).mp h₁) (out j hj h₂) h₃
    unfold Rim
    omega
  · intro i hi hj he h₁ h₂
    have hv := (t.mem i (by omega)).mp he
    have h := t.moves (i - 1) (by omega)
    rw [Nat.sub_add_cancel hi] at h
    have a := adj _ _ hv (out (i - 1) (by omega) h₁) (by unfold dist at *; omega)
    have b := adj _ _ hv (out (i + 1) hj h₂) (t.moves i hj)
    have ne : t.pt (i - 1) 0 ≠ t.pt (i + 1) 0 ∨ t.pt (i - 1) 1 ≠ t.pt (i + 1) 1 := by
      by_contra! hq
      have := t.inj (i - 1) (i + 1) (by omega) hj (by
        funext k; fin_cases k <;> first | exact hq.1 | exact hq.2)
      omega
    unfold Inside at hv
    unfold Corner
    omega
  · intro i j hij hj h₁ h₂ h₃ h₄
    have triangle (v w z : Site 2) : dist v z ≤ dist v w + dist w z := by unfold dist; omega
    have path (u v : ℕ) (hu : u ≤ v) (hv : v < s.length) :
        dist (proj (t.pt u)) (proj (t.pt v)) ≤ v - u := by
      induction v, hu using Nat.le_induction with
      | base => simp [dist]
      | succ v hl ih =>
        have h := t.moves v hv
        have e : dist (proj (t.pt v)) (proj (t.pt (v + 1))) ≤ 1 := by
          exact le_trans (b := dist (t.pt v) (t.pt (v + 1)))
            (Nat.add_le_add (lips _ _) (lips _ _)) h.le
        specialize ih (by omega)
        exact le_trans (triangle _ _ _) ((Nat.add_le_add ih e).trans (by omega))
    have h := t.moves (j - 1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at h
    have e := project _ _ ((t.mem i (by omega)).mp h₁) (out (i + 1) (by omega) h₃)
      (t.moves _ (by omega))
    have e' := project _ _ ((t.mem j hj).mp h₂) (out (j - 1) (by omega) h₄)
      (by unfold dist at h ⊢; omega)
    have bound := path (i + 1) (j - 1) (by omega) (by omega)
    rw [e, e'] at bound
    omega

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
