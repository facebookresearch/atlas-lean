/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Spans
public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Breakpoints

/-!
# The chord diagram of a signed permutation

The gray matching of a valid signed permutation, together with the element pairs of its unsigned
image, connects all positions: the values `0, 1, 2, …, 2n + 1` form a path that alternates between
gray partners `{2t, 2t + 1}` and the two ends `{2x - 1, 2x}` of an element. Hence the gray matching
is a `ChordDiagram`, and the orbits of the cycle step stay inside components of the overlap graph.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Function (forwardOrbit)
open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

/-- The two ends of an element are adjacent positions holding partner values. -/
theorem img_elt {n : ℕ} {π : List ℤ} (h : SValid n π) {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ 2 * n) :
    img n π (elt (2 * n + 2) p) =
      if img n π p % 2 = 1 then img n π p + 1 else img n π p - 1 := by
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 ∨ p = 2 * k + 2 := ⟨(p - 1) / 2, by omega⟩
  have hkn : k < n := by omega
  obtain ⟨m, hm, hpair⟩ := image_pair h hkn
  rcases hk with rfl | rfl
  · have : elt (2 * n + 2) (2 * k + 1) = 2 * k + 2 := by
      unfold elt; split_ifs <;> omega
    rw [this]
    rcases hpair with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [a1, a2] <;> split_ifs <;> omega
  · have : elt (2 * n + 2) (2 * k + 2) = 2 * k + 1 := by
      unfold elt; split_ifs <;> omega
    rw [this]
    rcases hpair with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [a1, a2] <;> split_ifs <;> omega

theorem img_zero {n : ℕ} {π : List ℤ} (_h : SValid n π) : img n π 0 = 0 := by
  unfold img
  rw [List.getD_eq_getElem?_getD, image_getElem?_zero]
  rfl

theorem img_last {n : ℕ} {π : List ℤ} (h : SValid n π) : img n π (2 * n + 1) = 2 * n + 1 := by
  unfold img
  rw [List.getD_eq_getElem?_getD, image_getElem?_succ h (2 * n)]
  simp
  omega

/-- **The gray matching of a signed permutation is a chord diagram.** -/
theorem chordDiagram_gray {n : ℕ} {π : List ℤ} (h : SValid n π) :
    ChordDiagram (2 * n + 2) (gray n π) := by
  have hN : (2 * n + 2) % 2 = 0 := by omega
  refine ⟨hN, matching_gray h, ?_⟩
  intro S hG hE ⟨x0, hx0, hSx0⟩
  -- the set of values whose position is in `S`
  let V : ℕ → Prop := fun v => S (pos n π v)
  have hVblk : ∀ v, v < 2 * n + 2 → V v → V (blk v) := by
    intro v hv hV
    have := hG (pos n π v) (pos_lt h hv) hV
    have e : gray n π (pos n π v) = pos n π (blk v) := by
      unfold gray; rw [img_pos h hv]
    rwa [e] at this
  have hVptn : ∀ v, 1 ≤ v → v ≤ 2 * n → V v →
      V (if v % 2 = 1 then v + 1 else v - 1) := by
    intro v h1 h2 hV
    have hv : v < 2 * n + 2 := by omega
    have hp : 1 ≤ pos n π v ∧ pos n π v ≤ 2 * n := by
      have hpl := pos_lt h hv
      have hne0 : pos n π v ≠ 0 := by
        intro e
        have := img_pos h hv
        rw [e, img_zero h] at this
        omega
      have hne1 : pos n π v ≠ 2 * n + 1 := by
        intro e
        have := img_pos h hv
        rw [e, img_last h] at this
        omega
      omega
    have := hE (pos n π v) (pos_lt h hv) hV
    have e : pos n π (if v % 2 = 1 then v + 1 else v - 1) = elt (2 * n + 2) (pos n π v) := by
      have hi := img_elt h hp.1 hp.2
      rw [img_pos h hv] at hi
      have hlt : elt (2 * n + 2) (pos n π v) < 2 * n + 2 := by
        unfold elt; split_ifs <;> omega
      have := pos_img h hlt
      rw [hi] at this
      exact this
    rwa [← e] at this
  -- every value is reached: first `0`, then upwards
  have hdown : ∀ w, w ≤ 2 * n + 1 → V w → V 0 := by
    intro w
    induction w with
    | zero => intro _ hV; exact hV
    | succ w ih =>
      intro hw hV
      apply ih (by omega)
      by_cases hodd : (w + 1) % 2 = 1
      · have := hVblk (w + 1) (by omega) hV
        have e : blk (w + 1) = w := by rw [blk_eq]; split_ifs <;> omega
        rwa [e] at this
      · have := hVptn (w + 1) (by omega) (by omega) hV
        simp only [hodd, ↓reduceIte] at this
        simpa using this
  have hV0 : V 0 := hdown (img n π x0) (by have := img_lt h hx0; omega)
    (by change S (pos n π (img n π x0)); rwa [pos_img h hx0])
  have hup : ∀ w, w ≤ 2 * n + 1 → V w := by
    intro w
    induction w with
    | zero => intro _; exact hV0
    | succ w ih =>
      intro hw
      have hw' := ih (by omega)
      by_cases hev : w % 2 = 0
      · have := hVblk w (by omega) hw'
        have e : blk w = w + 1 := by rw [blk_eq]; split_ifs; omega
        rwa [e] at this
      · have := hVptn w (by omega) (by omega) hw'
        have hodd : w % 2 = 1 := by omega
        simpa [hodd] using this
  intro x hx
  have := hup (img n π x) (by have := img_lt h hx; omega)
  simpa [V, pos_img h hx] using this

/-- **The orbits of the cycle step stay inside components.** Every step goes from a position to the
other end of its black edge, whose chords are in one component (`black_edge_conn`), and then along
a gray chord. -/
theorem conn_of_reach {n : ℕ} {π : List ℤ} (h : SValid n π) {x y : ℕ} (hx : x < 2 * n + 2)
    (hr : y ∈ forwardOrbit (cycleStep n π) x) : Conn (2 * n + 2) (gray n π) x y := by
  have hD := chordDiagram_gray h
  have hN : (2 * n + 2) % 2 = 0 := by omega
  rw [Function.mem_forwardOrbit] at hr
  obtain ⟨k, rfl⟩ := hr
  induction k generalizing x with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hbx := blk_lt hN hx
    have hstep : Conn (2 * n + 2) (gray n π) x (cycleStep n π x) := by
      have h1 : Conn (2 * n + 2) (gray n π) x (blk x) := by
        have hs : ∀ s, 2 * s + 1 < 2 * n + 2 → Conn (2 * n + 2) (gray n π) (2 * s) (2 * s + 1) :=
          fun s hs => black_edge_conn hD hs
        rw [blk_eq]
        split_ifs with hev
        · have := hs (x / 2) (by omega)
          rwa [show 2 * (x / 2) = x by omega] at this
        · have := (hs ((x - 1) / 2) (by omega)).symm hD.matching
          rwa [show 2 * ((x - 1) / 2) + 1 = x by omega, show 2 * ((x - 1) / 2) = x - 1 by omega]
            at this
      exact h1.partner' hD.matching hbx
    exact hstep.trans (ih ((permOn_cycleStep h).lt x hx))

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
