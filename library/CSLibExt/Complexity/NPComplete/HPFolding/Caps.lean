/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Trace
import Mathlib.Tactic

/-!
# The two opposite sides occupied by the caps
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open StatMech.Lattice

variable {m : ℕ} {s : List Bool}

structure CapSide (t : Trace m s) (a : ℕ) where
  first : Corner m (t.pt a)
  last : Corner m (t.pt (a + m + 4))
  same : t.pt a 0 = t.pt (a + m + 4) 0 ∨ t.pt a 1 = t.pt (a + m + 4) 1
  ne : t.pt a ≠ t.pt (a + m + 4)
  bound : a + m + 4 < s.length
  cover : ∀ v, Inside m v →
    ((t.pt a 0 = t.pt (a + m + 4) 0 ∧ v 0 = t.pt a 0) ∨
     (t.pt a 1 = t.pt (a + m + 4) 1 ∧ v 1 = t.pt a 1)) →
      ∃ j, a ≤ j ∧ j ≤ a + m + 4 ∧ t.pt j = v

theorem capSide (t : Trace m s) (hm : 4 ≤ m) (a : ℕ) (ha : 0 < a)
    (he : a + m + 5 < s.length)
    (h₀ : s.getD (a - 1) false = false) (h₁ : s.getD a false = true)
    (h₂ : s.getD (a + 1) false = false) (h₃ : s.getD (a + 2) false = false)
    (h₄ : ∀ j, a + 3 ≤ j → j ≤ a + m + 1 → s.getD j false = true)
    (h₅ : s.getD (a + m + 2) false = false) (h₆ : s.getD (a + m + 3) false = false)
    (h₇ : s.getD (a + m + 4) false = true) (h₈ : s.getD (a + m + 5) false = false) :
    CapSide t a := by
  let u := t.pt a
  let v := t.pt (a + m + 4)
  have hu : Corner m u := t.localGeometry.2.1 a ha (by omega) h₁ h₀ h₂
  have hv : Corner m v := t.localGeometry.2.1 (a + m + 4) (by omega) he h₇
    (by rw [show a + m + 4 - 1 = a + m + 3 by omega]; exact h₆) h₈
  have ne : u ≠ v := fun h => absurd (t.inj a (a + m + 4) (by omega) (by omega) h) (by omega)
  have diff : u 0 ≠ v 0 ∨ u 1 ≠ v 1 := by
    by_contra! h
    exact ne (by funext k; fin_cases k <;> first | exact h.1 | exact h.2)
  let b := a + 3
  let c := a + m + 1
  have h₉ : dist u (t.pt b) ≤ 1 := by
    have e := t.localGeometry.2.2 a b (by unfold b; omega) (by unfold b; omega)
      h₁ (h₄ b le_rfl (by unfold b; omega)) h₂ (by unfold b; simpa using h₃)
    have : b = a + 3 := rfl
    unfold u
    omega
  have h₁₀ : dist (t.pt c) v ≤ 1 := by
    have e := t.localGeometry.2.2 c (a + m + 4) (by unfold c; omega) (by omega)
      (h₄ c (by unfold c; omega) le_rfl) h₇ h₅ (by simpa using h₆)
    have : c = a + m + 1 := rfl
    unfold v
    omega
  have tri (x y z : Site 2) : dist x z ≤ dist x y + dist y z := by unfold dist; omega
  have walk (i j : ℕ) (h : i ≤ j) (hj : j < s.length) : dist (t.pt i) (t.pt j) ≤ j - i := by
    induction j, h using Nat.le_induction with
    | base => simp [dist]
    | succ j h ih =>
      have := tri (t.pt i) (t.pt j) (t.pt (j + 1))
      have step := t.moves j hj
      specialize ih (by omega)
      omega
  have l : b = a + 3 := rfl
  have r : c = a + m + 1 := rfl
  have mid (j : ℕ) (hj : b ≤ j) (hj' : j ≤ c) :
      dist u (t.pt j) ≤ j - b + 1 ∧ dist (t.pt j) v ≤ c - j + 1 := by
    have hx := walk b j hj (by omega)
    have hy := walk j c hj' (by omega)
    have h := tri u (t.pt b) (t.pt j)
    have h' := tri (t.pt j) (t.pt c) v
    omega
  have huv : dist u v ≤ m := by
    have := tri u (t.pt b) v
    have := mid b le_rfl (by omega)
    omega
  have side : u 0 = v 0 ∨ u 1 = v 1 := by
    unfold Corner at hu hv
    unfold dist at huv
    omega
  refine ⟨hu, hv, side, ne, by omega, ?_⟩
  intro z hz h
  change (u 0 = v 0 ∧ z 0 = u 0) ∨ (u 1 = v 1 ∧ z 1 = u 1) at h
  have eq : dist u z + dist z v = m ∧ dist u v = m := by
    unfold Inside at hz
    unfold Corner at hu hv
    unfold dist
    omega
  have sep (x y : Site 2) (heq : dist x y = 0) : x = y := by
    unfold dist at heq
    funext k; fin_cases k
    · change x 0 = y 0; omega
    · change x 1 = y 1; omega
  by_cases j₀ : dist u z = 0
  · exact ⟨a, le_rfl, by omega, sep _ _ j₀⟩
  by_cases j₁ : dist z v = 0
  · exact ⟨_, by omega, le_rfl, (sep _ _ j₁).symm⟩
  let j := b + dist u z - 1
  have hmid := mid j (by unfold j; omega) (by unfold j; omega)
  have hj : j = b + dist u z - 1 := rfl
  refine ⟨j, by omega, by omega, ?_⟩
  have ha' : dist u (t.pt j) ≤ dist u z ∧ dist (t.pt j) v ≤ dist z v := by omega
  have pathEq := tri u (t.pt j) v
  have eql : dist u (t.pt j) = dist u z := by omega
  have eql' : dist u (t.pt j) + dist (t.pt j) v = dist u v := by omega
  have inside := (t.mem j (by omega)).mp (h₄ j (by omega) (by omega))
  clear hmid h₉ h₁₀ eq huv j₀ j₁ hj ha' pathEq diff side hv
  unfold Corner at hu
  unfold Inside at hz inside
  unfold dist at eql eql'
  rcases h with ⟨e, e'⟩ | ⟨e, e'⟩
  · rw [← e] at eql'
    have hₓ : t.pt j 0 = u 0 := by omega
    rw [hₓ, e'] at eql
    have hᵧ : t.pt j 1 = z 1 := by omega
    funext k; fin_cases k <;> first | exact hₓ.trans e'.symm | exact hᵧ
  · rw [← e] at eql'
    have hᵧ : t.pt j 1 = u 1 := by omega
    rw [hᵧ, e'] at eql
    have hₓ : t.pt j 0 = z 0 := by omega
    funext k; fin_cases k <;> first | exact hₓ | exact hᵧ.trans e'.symm

def Away (m a b i : ℕ) := (i < a ∨ a + m + 4 < i) ∧ (i < b ∨ b + m + 4 < i)

structure Axes (t : Trace m s) (a b : ℕ) where
  xy : Site 2 → Site 2
  inj : Function.Injective xy
  iso : ∀ x y, dist (xy x) (xy y) = dist x y
  top : xy (t.pt (a + m + 4)) 1 = m
  bottom : xy (t.pt b) 1 = 0
  middle : ∀ i, i < s.length → Away m a b i → Inside m (t.pt i) →
    0 ≤ xy (t.pt i) 0 ∧ xy (t.pt i) 0 ≤ m ∧
    1 ≤ xy (t.pt i) 1 ∧ xy (t.pt i) 1 ≤ (m : ℤ) - 1 ∧
    (Rim m (t.pt i) → xy (t.pt i) 0 = 0 ∨ xy (t.pt i) 0 = m)

theorem axes {t : Trace m s} {a b : ℕ} (ha : CapSide t a) (hb : CapSide t b)
    (hlt : a + m + 4 < b) : Nonempty (Axes t a b) := by
  let u := t.pt a
  let v := t.pt (a + m + 4)
  let r := t.pt b
  let z := t.pt (b + m + 4)
  have hu : Corner m u := ha.first
  have hv : Corner m v := ha.last
  have hr : Corner m r := hb.first
  have hz : Corner m z := hb.last
  have inner (x : Site 2) (hx : Corner m x) : Inside m x := by
    unfold Corner at hx; unfold Inside; omega
  have e : u 0 = v 0 ∨ u 1 = v 1 := ha.same
  have ez : r 0 = z 0 ∨ r 1 = z 1 := hb.same
  have excl (i : ℕ) (hi : i < s.length) (hl : a + m + 4 < i)
      (h : Inside m (t.pt i)) :
      ¬ ((u 0 = v 0 ∧ t.pt i 0 = u 0) ∨ (u 1 = v 1 ∧ t.pt i 1 = u 1)) := by
    intro h'
    obtain ⟨j, -, hj, he⟩ := ha.cover _ h h'
    have := t.inj _ _ (hj.trans_lt ha.bound) hi he
    omega
  have er : ¬ ((u 0 = v 0 ∧ r 0 = u 0) ∨ (u 1 = v 1 ∧ r 1 = u 1)) :=
    excl b (lt_of_le_of_lt (by omega) hb.bound) hlt (inner r hr)
  have et : ¬ ((u 0 = v 0 ∧ z 0 = u 0) ∨ (u 1 = v 1 ∧ z 1 = u 1)) :=
    excl _ hb.bound (by omega) (inner z hz)
  have mid (i : ℕ) (hi : i < s.length) (away : Away m a b i) (h : Inside m (t.pt i)) :
      (¬ ((u 0 = v 0 ∧ t.pt i 0 = u 0) ∨ (u 1 = v 1 ∧ t.pt i 1 = u 1))) ∧
      (¬ ((r 0 = z 0 ∧ t.pt i 0 = r 0) ∨ (r 1 = z 1 ∧ t.pt i 1 = r 1))) := by
    unfold Away at away
    constructor
    · intro he
      obtain ⟨j, hj, hj', hh⟩ := ha.cover _ h he
      have := t.inj _ _ (hj'.trans_lt ha.bound) hi hh
      omega
    · intro he
      obtain ⟨j, hj, hj', hh⟩ := hb.cover _ h he
      have := t.inj _ _ (hj'.trans_lt hb.bound) hi hh
      omega
  have ext (x y : Site 2) (hx : x 0 = y 0) (hy : x 1 = y 1) : x = y := by
    funext k; fin_cases k <;> first | exact hx | exact hy
  clear ez hv inner excl hlt
  rcases e with e | e
  · have he : r 0 ≠ u 0 := fun p => er (.inl ⟨e, p⟩)
    have he' : z 0 ≠ u 0 := fun p => et (.inl ⟨e, p⟩)
    have h₁ := hu.1
    have h₂ := hr.1
    have h₃ := hz.1
    clear hu hr hz er et
    have other : r 0 = z 0 := by omega
    clear h₃ he'
    have mid' (i : ℕ) (hi : i < s.length) (away : Away m a b i) (h : Inside m (t.pt i)) :
        0 < t.pt i 0 ∧ t.pt i 0 < m := by
      have ⟨w, w'⟩ := mid i hi away h
      have ne : t.pt i 0 ≠ u 0 := fun p => w (.inl ⟨e, p⟩)
      have ne' : t.pt i 0 ≠ r 0 := fun p => w' (.inl ⟨other, p⟩)
      clear w w'
      unfold Inside at h
      omega
    clear other mid
    rcases h₁ with hu | hu
    · refine ⟨⟨fun p => ![p 1, (m : ℤ) - p 0], ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro x y h
        have h₁ : x 1 = y 1 := congrFun h 0
        have h₂ : (m : ℤ) - x 0 = m - y 0 := congrFun h 1
        exact ext _ _ (by omega) h₁
      · intro x y; simp [dist]; omega
      · change (m : ℤ) - v 0 = m; omega
      · change (m : ℤ) - r 0 = 0; omega
      · intro i hi away h
        have := mid' i hi away h
        unfold Inside at h
        simp only [Rim, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        omega
    · refine ⟨⟨fun p => ![p 1, p 0], ?_, ?_, ?_, ?_, ?_⟩⟩
      · exact fun _ _ h => ext _ _ (congrFun h 1) (congrFun h 0)
      · intro x y; simp [dist, add_comm]
      · exact e.symm.trans hu
      · change r 0 = 0; omega
      · intro i hi away h
        have := mid' i hi away h
        unfold Inside at h
        simp only [Rim, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        omega
  · have he : r 1 ≠ u 1 := fun p => er (.inr ⟨e, p⟩)
    have he' : z 1 ≠ u 1 := fun p => et (.inr ⟨e, p⟩)
    have h₁ := hu.2
    have h₂ := hr.2
    have h₃ := hz.2
    clear hu hr hz er et
    have other : r 1 = z 1 := by omega
    clear h₃ he'
    have mid' (i : ℕ) (hi : i < s.length) (away : Away m a b i) (h : Inside m (t.pt i)) :
        0 < t.pt i 1 ∧ t.pt i 1 < m := by
      have ⟨w, w'⟩ := mid i hi away h
      have ne : t.pt i 1 ≠ u 1 := fun p => w (.inr ⟨e, p⟩)
      have ne' : t.pt i 1 ≠ r 1 := fun p => w' (.inr ⟨other, p⟩)
      clear w w'
      unfold Inside at h
      omega
    clear other mid
    rcases h₁ with hu | hu
    · refine ⟨⟨fun p => ![p 0, (m : ℤ) - p 1], ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro x y h
        have h₁ : x 0 = y 0 := congrFun h 0
        have h₂ : (m : ℤ) - x 1 = m - y 1 := congrFun h 1
        exact ext _ _ h₁ (by omega)
      · intro x y; simp [dist]; omega
      · change (m : ℤ) - v 1 = m; omega
      · change (m : ℤ) - r 1 = 0; omega
      · intro i hi away h
        have := mid' i hi away h
        unfold Inside at h
        simp only [Rim, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        omega
    · refine ⟨⟨id, Function.injective_id, fun _ _ => rfl, e.symm.trans hu, ?_, ?_⟩⟩
      · change r 1 = 0; omega
      · intro i hi away h
        have := mid' i hi away h
        unfold Inside at h
        simp only [Rim, id_eq]
        omega

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
