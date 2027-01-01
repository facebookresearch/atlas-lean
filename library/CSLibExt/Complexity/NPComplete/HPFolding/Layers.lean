/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Extend
import Mathlib.Tactic

/-!
# The layers surrounding a central bundle
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

variable {d : Data} {s : List Bool} {t w n : ℕ} {a b y z : ℤ} {F G : ℤ → Prop}

theorem leftArch (hn : n + 1 ≤ d.visits) (ha : a % 2 = 1) (hb : b % 2 = 0)
    (lo : (d.core : ℤ) + 1 ≤ |b - a|)
    (hi : |b - a| ≤ (d.core : ℤ) + (d.scale * d.budget : ℕ) + 2 * (n + 1 : ℕ)) :
    Draw (Cell (edge d)) (Dry d.jump) (-1,a) (-1,b)
      (fun x i => Arc a b (radius n + 1) (radius (n+1)) (-x) i) := by
  let r := radius n + 1
  have er : radius (n+1) = r+2 := by unfold r radius; omega
  let u := ((d.jump : ℤ) - 2*(r+2) - |b-a| + 1) / 2
  have pad : (d.pad : ℤ) = 12 * ((d.visits : ℤ) + 2) := by simp [Data.pad]
  have ej : (d.jump : ℤ) = d.core + ((d.scale * d.budget : ℕ) : ℤ) + d.pad + 2 := by
    simp [Data.jump]
  have meg : d.pad + d.scale * d.budget < d.core := by unfold Data.core Data.scale; omega
  have parity : (d.jump : ℤ) % 2 = 0 := by
    unfold Data.jump Data.core Data.scale Data.pad
    rw [mul_assoc 2 (12 * _)]
    omega
  have odd : |b-a| % 2 = 1 := by
    rcases le_total a b with h | h
    · rw [abs_of_nonneg (by omega : 0 ≤ b-a)]; omega
    · rw [abs_of_nonpos (by omega : b-a ≤ 0)]; omega
  have depth : r = 3 * (n : ℤ) + 4 := by unfold r radius; omega
  have h₁ : 0 ≤ u := by unfold u; omega
  have h₂ : u < |b-a| := by unfold u; omega
  have tot : (2*(r+2) + 2*u + |b-a| - 1).toNat = d.jump := by unfold u; omega
  have h := atLeft (m := edge d) (paddedArch (a := a) (b := b) (by omega)
    (show 2 ≤ r by omega) h₁ h₂)
  rw [tot, ← er] at h
  exact h

theorem layerDraw (hn : n + 1 ≤ d.visits) (hw : w % 2 = 0)
    (ha : 0 ≤ a ∧ a ≤ edge d) (hb : 0 ≤ b ∧ b ≤ edge d)
    (ha' : a % 2 = 1) (hb' : b % 2 = 0)
    (hz : (z = a + w ∧ z < b) ∨ (z = a - w ∧ b < z))
    (lo : (d.core : ℤ) + 1 ≤ |b - z|)
    (hi : |b - z| ≤ (d.core : ℤ) + (d.scale * d.budget : ℕ) + 2 * (n + 1 : ℕ))
    (free : ∀ i, Span a b i → F i) (spent : ∀ i, G i → ¬Span a z i ∧ i ≠ b) :
    Draw (Cell (edge d)) (strands d w ++ Dry d.jump ++ Wet d.width) (edge d,a) (edge d,b)
      (PieceArea d a b (radius (n+1)) (radius n) F G) := by
  have h := snake d w a z ha (by omega) (by omega)
  rw [finishX, portal, ite_eq_left hw, ite_eq_left hw] at h
  have arch := leftArch (a := z) hn (by omega) hb' lo hi
  have hm : 0 ≤ edge d := ha.1.trans ha.2
  have head := h.join arch (by simp [Step]) (by
    intro x i hx hi
    unfold Strip Span at hx
    unfold Arc Span at hi
    omega)
  have full := head.join (straightRow d hb) (by simp [Step]) (by
    unfold Merge Bar Strip Arc Span; intros; omega)
  refine full.widen fun x i hx => ?_
  have act : Span a b i := by
    unfold Merge Strip Arc Bar Span at hx
    unfold Span
    omega
  have rad : 1 ≤ radius n ∧ radius n < radius (n+1) := by unfold radius; omega
  have ge := free _ act
  refine ⟨?_,?_, ge, ?_, ?_, ?_⟩
  · unfold Merge Strip Arc Bar at hx; omega
  · unfold Merge Strip Arc Bar at hx; omega
  · unfold Merge Strip Arc Bar at hx; omega
  · unfold Merge Strip Arc Bar Span at hx; omega
  · intro gi
    have ⟨h₁,h₂⟩ := spent _ gi
    rcases hx with (hs | harc) | he
    · exact (h₁ hs.2.2.1).elim
    · have h' := harc.2.2.2
      have hne : i ≠ z := fun e => h₁ (by unfold Span; omega)
      omega
    · exact (h₂ he.2.2).elim

theorem Filled.layer (done : Filled d s t y (radius (n + 1)) F) (hn : n + 1 ≤ d.visits)
    (hw : w % 2 = 0) (hy : 0 ≤ y ∧ y ≤ edge d) (hy' : y % 2 = 0)
    (ha : 0 ≤ a ∧ a ≤ edge d) (hb : 0 ≤ b ∧ b ≤ edge d)
    (ha' : a % 2 = 1) (hb' : b % 2 = 0) (hyb : ¬ Span y a b)
    (hz : (z = a + w ∧ z < b) ∨ (z = a - w ∧ b < z))
    (lo : (d.core : ℤ) + 1 ≤ |b - z|)
    (hi : |b - z| ≤ (d.core : ℤ) + (d.scale * d.budget : ℕ) + 2 * (n + 1 : ℕ))
    (free : ∀ i, Span a b i → F i) (sub : ∀ i, G i → F i)
    (quiet : ∀ i, G i → ¬Span y a i) (spent : ∀ i, G i → ¬Span a z i ∧ i ≠ b) :
    Filled d (s ++ d.body (d.layer w t)) (t+1) b (radius n) G := by
  have h := done.extend hy hy' ha ha' hyb (by unfold radius; omega) (by unfold radius; omega)
    (free _ (by unfold Span; omega)) sub quiet (layerDraw hn hw ha hb ha' hb' hz lo hi free spent)
  simpa only [Data.body, Data.layer, List.flatMap_append, List.flatMap_singleton, List.append_assoc,
    Dry, Wet, strands] using h

theorem Filled.centre (done : Filled d s t y (radius 0) F)
    (hy : 0 ≤ y ∧ y ≤ edge d) (hy' : y % 2 = 0)
    (ha : 0 ≤ a ∧ a ≤ edge d) (ha' : a % 2 = 1) (hya : y < a)
    (hb : b = a + d.core - 1) (hb' : b ≤ edge d)
    (free : ∀ i, a ≤ i → i ≤ b → F i) (sub : ∀ i, G i → F i) (gt : ∀ i, G i → b < i) :
    Filled d (s ++ (Dry (d.bridge t) ++ strands d (d.core-1))) (t+1) b (radius 0) G := by
  have hc : 2 ≤ d.core := by unfold Data.core; omega
  have hp : (d.core-1)%2 ≠ 0 := by unfold Data.core; omega
  have h := snake d (d.core-1) a b ha (by omega) (by omega)
  rw [finishX, portal, ite_eq_right hp, ite_eq_right hp] at h
  apply done.extend hy hy' ha ha' (by unfold Span; omega) (by unfold radius; omega) le_rfl
    (free a le_rfl (by omega)) sub (fun i hi => by have := gt _ hi; unfold Span; omega)
  refine h.widen fun x i hx => ?_
  unfold Strip Span at hx
  exact ⟨by unfold radius; omega, hx.2.1, free i (by omega) (by omega), by omega, by omega,
    fun hi => by have := gt i hi; omega⟩

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
