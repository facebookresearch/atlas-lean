/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Layout

/-!
# Using a live signal to collect a prize

Tap the terminal by raising it three cells and placing the test's private contact at its
right. The joining domino and the prize then fit in the side strip at heights one and two
above the raised terminal, even when the second endpoint activates the join.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction

variable {A B C : List PlacedCell} {i k j x y w : ℕ} {a b : ℤ}

/-- A strip of four columns, including its signal spine. -/
def Strip (a : ℤ) (u : ℤ × ℤ) := a ≤ u.1 ∧ u.1 ≤ a + 3

/-- There exists a height `b > 0` with color `w` at `(a, b)` and color `x` at `(a + 1, b)`
on `B` and no cell higher than `b` in columns `a` through `a + 3`. -/
def Hot (B : List PlacedCell) (w x : ℕ) (a : ℤ) :=
  ∃ b : ℤ, 0 < b ∧ Occupied B w (a, b) ∧ Occupied B x (a + 1, b) ∧
    ∀ c ∈ B, Strip a c.1 → c.1.2 ≤ b

/-- A hot contact also preserves the terminal for future tests. -/
theorem Hot.ready (h : Hot B w x a) : Ready B w a := by
  obtain ⟨b, hb, hw, _, hc⟩ := h
  refine ⟨b, hb, hw, fun c h => ?_⟩
  have := hc c h
  unfold Strip at this
  omega

/-- If `Hot B w x a`, `B ⊆ C`, and `Adds B C (Strip b)` hold with `a + 3 < b` or `b + 3 < a`,
then `Hot C w x a` holds. -/
theorem Hot.keep (h : Hot B w x a) (s : B ⊆ C) (g : Adds B C (Strip b))
    (apart : a + 3 < b ∨ b + 3 < a) : Hot C w x a := by
  obtain ⟨j, hj, hw, hx, hc⟩ := h
  refine ⟨j, hj, hw.mono s, hx.mono s, ?_⟩
  intro c he hs
  rcases g c he with h | h
  · exact hc c h hs
  · unfold Strip at h hs; omega

/-- If `Fits B` holds and the terminal of port `k` at vertex `i` is ready in column `a`,
then for any even contact color `x` there is a play of `tap i x k` preserving `Fits`, adding
cells only in `Strip a` and establishing a hot contact of color `x` there. -/
theorem fire (h : Ready B (wire i k 401) a) (fit : Fits B) (hx : x % 2 = 0) :
    ∃ C, Plays B (tap i x k) C ∧ Fits C ∧ Adds B C (Strip a) ∧ Hot C (wire i k 401) x a := by
  obtain ⟨b, hb, old, clear⟩ := h
  let w := wire i k 401
  have he : w % 2 = 0 := by unfold w wire; omega
  have free {u : ℤ × ℤ} (h : (u.1 = a ∧ b < u.2) ∨ (u.1 = a + 1 ∧ b + 2 < u.2)) :
      Free B u := by
    refine ⟨by intro e; rw [e] at h; simp [tower] at h; omega, ?_⟩
    intro c hc e
    have hc' := clear c hc
    rw [e] at hc'
    omega
  have m := lay (y := w) old (free (u := (a, b + 1)) (by dsimp; omega))
    (free (u := (a, b + 2)) (by dsimp; omega)) (adj_of_step (by dsimp; omega))
    (adj_of_step (by dsimp; omega))
  let M := B ++ [((a, b + 1), w, w % 2), ((a, b + 2), w, w % 2)]
  have top : Occupied M w (a, b + 2) := ⟨_, List.mem_append_right _ (.tail _ (.head _))⟩
  have f (u : ℤ × ℤ) (hu : u.1 = a ∨ u.1 = a + 1) (hv : u.2 = b + 3) : Free M u := by
    apply Free.extend (free (by omega)) <;> simp only [Ne, Prod.ext_iff] <;> omega
  have n := lay (y := x) top (f (a, b + 3) (.inl rfl) rfl) (f (a + 1, b + 3) (.inr rfl) rfl)
    (adj_of_step (by dsimp; omega)) (adj_of_step (by dsimp; omega))
  refine ⟨_, .cons m (.cons n .nil), (fit.silent m he he).silent n he hx, ?_, b + 3,
    by omega, ⟨_, List.mem_append_right _ (.head _)⟩,
    ⟨_, List.mem_append_right _ (.tail _ (.head _))⟩, ?_⟩
  · apply Adds.trans (B := M) <;> apply adds_pair <;> unfold Strip <;> dsimp <;> omega
  · intro c hc hs
    simp only [M, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    unfold Strip at hs
    rcases hc with (hc | rfl | rfl) | rfl | rfl
    · have := clear c hc; omega
    all_goals dsimp; omega

private theorem side_free {u : ℤ × ℤ} (hb : 0 < b)
    (hc : ∀ c ∈ B, Strip a c.1 → c.1.2 ≤ b) (hs : Strip a u) (hy : b < u.2) : Free B u := by
  refine ⟨by intro e; rw [e] at hy; simp [tower] at hy; omega, ?_⟩
  intro c h e
  have := hc c h (e.symm ▸ hs)
  rw [e] at this
  omega

/-- Suppose `Fits B` holds, `x` and `y` are even, `j` is odd and absent from `B`, and signal
`w` has a hot contact of color `x` or `y` in strip `a`. There is a play of `tile x y` followed
by `tile j x` preserving `Fits`, adding cells only in `Strip a` and leaving `w` ready in
column `a`. -/
theorem collect (hot : Hot B w x a ∨ Hot B w y a) (fit : Fits B) (fresh : Absent B j)
    (hx : x % 2 = 0) (hy : y % 2 = 0) (hj : j % 2 = 1) :
    ∃ C, Plays B [tile x y, tile j x] C ∧ Fits C ∧ Adds B C (Strip a) ∧ Ready C w a := by
  have init : ∃ b : ℤ, 0 < b ∧ Occupied B w (a, b) ∧
      (Occupied B x (a + 1, b) ∨ Occupied B y (a + 1, b)) ∧
      ∀ c ∈ B, Strip a c.1 → c.1.2 ≤ b := by
    rcases hot with ⟨b, hb, h, g, p⟩ | ⟨b, hb, h, g, p⟩
    · exact ⟨b, hb, h, .inl g, p⟩
    · exact ⟨b, hb, h, .inr g, p⟩
  obtain ⟨b, hb, hw, pick, hc⟩ := init
  have f (l : ℤ) (hl : b < l) : Free B (a + 1, l) :=
    side_free hb hc (by unfold Strip; dsimp; omega) hl
  have place : ∃ r s : ℤ, b < r ∧ r ≤ b + 2 ∧ b < s ∧ s ≤ b + 2 ∧
      Move B (tile x y) (B ++ [((a + 1, r), x, x % 2), ((a + 1, s), y, y % 2)]) := by
    rcases pick with h | h
    · exact ⟨b + 1, b + 2, by omega, by omega, by omega, le_rfl,
        lay h (f _ (by omega)) (f _ (by omega)) (adj_of_step (by dsimp; omega))
          (adj_of_step (by dsimp; omega))⟩
    · exact ⟨b + 2, b + 1, by omega, le_rfl, by omega, by omega,
        layRight h (f _ (by omega)) (f _ (by omega)) (adj_of_step (by dsimp; omega))
          (adj_of_step (by dsimp; omega))⟩
  obtain ⟨r, s, r₁, r₂, s₁, s₂, m⟩ := place
  let M := B ++ [((a + 1, r), x, x % 2), ((a + 1, s), y, y % 2)]
  have side (l : ℤ) (hl : a + 2 ≤ l) (ht : l ≤ a + 3) : Free M (l, r) := by
    apply Free.extend (side_free hb hc (by unfold Strip; dsimp; omega) r₁) <;>
      simp only [Ne, Prod.ext_iff] <;> omega
  have occ : Occupied M x (a + 1, r) := ⟨_, List.mem_append_right _ (.head _)⟩
  have n := layRight (x := j) occ (side (a + 3) (by omega) le_rfl)
    (side (a + 2) le_rfl (by omega)) (adj_of_step (by dsimp; omega)) (adj_of_step (by dsimp; omega))
  have no := m.absent fresh (by omega) (by omega)
  refine ⟨_, .cons m (.cons n .nil), (fit.silent m hx hy).prize n no hj hx, ?_, b, hb,
    hw.mono (List.Subset.trans m.subset n.subset), ?_⟩
  · apply Adds.trans (B := M) <;> apply adds_pair <;> unfold Strip <;> dsimp <;> omega
  · intro c h
    simp only [M, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (h | rfl | rfl) | rfl | rfl
    · have h' := hc c h; unfold Strip at h'; omega
    all_goals dsimp; omega

end MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction
