/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Certificate
import Mathlib.Tactic.FinCases

/-!
# A three-bridge layout for the selector

The two exposed seeds sit in columns 4 and 10. The third, in column 8, is surrounded on
all four sides. Rotate the three bridges according to the chosen vertex color without
changing the sequence of dominoes.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction.Local

/-- Rail cells supporting the three starter tiles of a selector. -/
def rail : List Dot := [((7, 0), 0), ((6, 0), 0), ((9, 0), 0)]

/-- Choose among three positions by rotating the port order. -/
def pos (m : Fin 3) (k : ℕ) (x y z : ℤ × ℤ) :=
  if k = m.val then y else if (k + 1) % 3 = m.val then x else z

/-- Placement of the lower contact of a bridge. -/
def foot (m : Fin 3) (k : ℕ) : Dot × Dot :=
  ((pos m k (6, 3) (7, 3) (9, 3), lower 0), (pos m k (6, 4) (7, 4) (9, 4), bar 0 k))

/-- Placement of the output cell and its bridge partner. -/
def probe (m : Fin 3) (k : ℕ) : Dot × Dot :=
  ((pos m k (5, 4) (8, 4) (9, 5), bar 0 k), (pos m k (4, 4) (8, 5) (10, 5), wire 0 k 0))

/-- Placement of the upper contact of a bridge. -/
def cap (m : Fin 3) (k : ℕ) : Dot × Dot :=
  ((pos m k (6, 6) (7, 6) (8, 6), upper 0), (pos m k (6, 5) (7, 5) (9, 6), bar 0 k))

/-- The thirteen dominoes in their prescribed order with local coordinates. -/
def diagram (m : Fin 3) : List (Dot × Dot) :=
  [(((7, 1), 0), ((7, 2), lower 0)), (((6, 1), 0), ((6, 2), lower 0)),
    (((9, 1), 0), ((9, 2), lower 0)), (((8, 2), lower 0), ((8, 3), lower 0)),
    foot m 0, foot m 1, foot m 2, probe m 0, probe m 1, probe m 2, cap m 0, cap m 1, cap m 2]

/-- The local placements work for every choice of the buried port. -/
theorem checked (m : Fin 3) : legal rail (diagram m) = true := by fin_cases m <;> decide +kernel

/-- For each choice of buried port, the local descent check `linked` succeeds on the cells of
the corresponding diagram. -/
theorem connected (m : Fin 3) : linked (dots (diagram m)) = true := by
  fin_cases m <;> decide +kernel

/-- Forgetting the positions gives precisely the same tape in every case. -/
theorem diagram_tiles (i : ℕ) (m : Fin 3) : tiles i (diagram m) = core i := by
  simp [tiles, diagram, core, foot, probe, cap, ink, lower, bar, upper, wire, Nat.add_assoc]

/-- Each active seed sits at the top of its reserved strip. -/
private abbrev clear (L : List Dot) (k : ℕ) (x y : ℤ) :=
  ((x, y), wire 0 k 0) ∈ L ∧ ∀ q ∈ L, (q.1.1 = x → q.1.2 ≤ y) ∧
    (x < q.1.1 → q.1.1 ≤ x + 3 → q.1.2 ≤ y + 2)

private theorem clear_seed (m k : Fin 3) (hne : k ≠ m) :
    if (k.val + 1) % 3 = m.val then clear (dots (diagram m)) k 4 4
    else clear (dots (diagram m)) k 10 5 := by
  revert hne
  fin_cases m <;> fin_cases k <;> decide +kernel

private theorem blocked (m : Fin 3) :
    (∀ q ∈ dots (diagram m), q.2 = wire 0 m 0 → q.1 = (8, 5)) ∧
    (∀ p ∈ ([(7, 5), (9, 5), (8, 4), (8, 6)] : List (ℤ × ℤ)),
      ∃ q ∈ dots (diagram m), q.1 = p) := by
  fin_cases m <;> decide +kernel

private theorem profile (m : Fin 3) : ∀ q ∈ dots (diagram m), InRect q.1 ∧
    (q.2 = 0 ∨ (11 ≤ q.2 ∧ q.2 ≤ 19) ∨ ∃ k ∈ [0, 1, 2], q.2 = wire 0 k 0) := by
  fin_cases m <;> decide +kernel

variable {B : List PlacedCell} {i : ℕ} {f : ℕ → Fin 3}

private theorem code (i : ℕ) (k : Fin 3) : ink i (wire 0 k 0) = wire i k 0 := by
  simp [wire, ink, Nat.add_assoc]

private theorem marked {d : Dot} {m : Fin 3} (hd : d ∈ dots (diagram m)) :
    ink i d.2 = 0 ∨ Hub i (ink i d.2) ∨ ∃ k < 3, ink i d.2 = wire i k 0 := by
  rcases (profile m d hd).2 with h | h | ⟨k, hk, e⟩
  · left; simp [ink, h]
  · right; left; unfold Hub ink; split <;> omega
  · have hk' : k < 3 := by simp at hk; omega
    exact .inr (.inr ⟨k, hk', by rw [e]; exact code i ⟨k, hk'⟩⟩)

/-- A rail reaching the selector and clear space above it. -/
def Space (B : List PlacedCell) (i : ℕ) : Prop :=
  rail.map (put i) ⊆ B ∧ ∀ c ∈ B, 12 * (i : ℤ) + 4 ≤ c.1.1 → c.1.2 ≤ 0

private theorem ready_of_clear {L : List Dot} {k : Fin 3} {x y : ℤ} (sp : Space B i)
    (hx : 4 ≤ x) (hy : 0 < y) (h : clear L k x y) :
    Ready (B ++ L.map (put i)) (wire i k 0) (12 * i + x) := by
  refine ⟨y, hy, ?_, ?_⟩
  · have mem : put i ((x, y), wire 0 k 0) ∈ L.map (put i) := List.mem_map.mpr ⟨_, h.1, rfl⟩
    simp only [put, shift, code] at mem
    exact ⟨_, List.mem_append_right _ mem⟩
  · intro c hc
    rcases List.mem_append.mp hc with old | new
    · have := sp.2 c old; omega
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp new
    have := h.2 d hd
    simp only [put, shift]
    omega

private theorem bury (m : Fin 3) (prior : ∀ x, Zone i x → Absent B x) :
    Buried (B ++ (dots (diagram m)).map (put i)) (wire i m 0) := by
  rintro u ⟨a, ha⟩ v hv
  rcases List.mem_append.mp ha with old | new
  · exact (prior _ (wire_zone m.isLt (Nat.zero_le 401)).1 _ old rfl).elim
  obtain ⟨d, hd, e⟩ := List.mem_map.mp new
  have e' : ink i d.2 = wire i m 0 := congrArg (fun c : PlacedCell => c.2.1) e
  rw [← code] at e'
  have pos := (blocked m).1 d hd (ink_inj i e')
  have hu : shift i d.1 = u := congrArg Prod.fst e
  rw [pos] at hu
  have h := Selector.step hv
  rw [← hu] at h
  let p := (v.1 - 12 * (i : ℤ), v.2)
  have hp : p ∈ ([(7, 5), (9, 5), (8, 4), (8, 6)] : List (ℤ × ℤ)) := by
    simp only [p, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
    simp only [shift] at h
    omega
  obtain ⟨q, hq, hpos⟩ := (blocked m).2 _ hp
  refine ⟨put i q, List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩), ?_⟩
  change shift i q.1 = v
  rw [hpos]
  exact Prod.ext (by simp only [shift, p]; omega) rfl

/-- **Place the selector.** Suppose `Fits B`, `Space B i` and `Prior B i` hold: the board has
parity tags and joined crowned colors, the rail and clear space for selector `i`, and only
colors at most seven or in zones reserved for earlier selectors. For any `f` there is a play
of `core i` preserving `Fits` and establishing `Seed` for all three ports, with the chosen seed
buried and the other two ready. It adds cells only at positive heights in columns `12 * i + 4`
through `12 * i + 10`. -/
theorem layCore (f : ℕ → Fin 3) (g : Fits B) (sp : Space B i) (prior : Prior B i) :
    ∃ C, Plays B (core i) C ∧ Fits C ∧ (∀ k < 3, Seed C f i k) ∧
      Adds B C (fun u => 12 * (i : ℤ) + 4 ≤ u.1 ∧ u.1 ≤ 12 * (i : ℤ) + 10 ∧ 0 < u.2) := by
  let m := f i
  let L := dots (diagram m)
  have support : Supports i rail B := by
    refine ⟨sp.1, fun u hu _ => ⟨?_, ?_⟩⟩
    · simp only [shift, tower, Ne, Prod.mk.injEq]
      have := hu.2.2; omega
    · intro c hc he
      have h := sp.2 c hc
      rw [he] at h
      simp only [shift] at h
      unfold InRect at hu
      omega
  have play' := play support (checked m)
  rw [diagram_tiles] at play'
  have hl : Fits (L.map (put i)) := fits (connected m) i
  have no (x : ℕ) (h : Zone i x) := prior.free x h
  refine ⟨_, play', ⟨?_, g.2.append hl.2 ?_⟩, ?_, ?_⟩
  · rw [List.map_append, Tagged, List.forall_mem_append]
    exact ⟨g.1, hl.1⟩
  · intro c hc d hd he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
    change c.2.1 = ink i q.2 at he
    rcases marked (i := i) hq with h | h | ⟨k, hk, h⟩
    · have e : c.2.2 = c.2.1 % 2 := g.1 _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      rw [e, he]; simp [put, h]
    · exact (no _ (by unfold Hub at h; unfold Zone; omega) c hc he).elim
    · exact (no _ (wire_zone hk (Nat.zero_le 401)).1 c hc (he.trans h)).elim
  · intro k hk
    let l : Fin 3 := ⟨k, hk⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a ha ha' c hc he
      rcases List.mem_append.mp hc with old | new
      · exact no _ (wire_zone hk ha').1 _ old he
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp new
      change ink i d.2 = wire i k a at he
      rcases marked (i := i) hd with h | h | ⟨j, hj, h⟩
      · unfold wire at he; omega
      · exact (wire_zone hk ha').2 (he ▸ h)
      · unfold wire at he h; omega
    · intro e; subst k; exact bury (f i) prior.free
    · intro e
      have ne : l ≠ m := fun he => e (congrArg Fin.val he)
      have h := clear_seed m l ne
      change Ready (B ++ L.map (put i)) (wire i l 0) (lane f i l)
      unfold lane
      change (if (l.val + 1) % 3 = (f i).val then clear L l 4 4 else clear L l 10 5) at h
      split <;> rename_i hh
      · simp only [hh, ↓reduceIte] at h
        exact ready_of_clear sp le_rfl (by decide) h
      · simp only [hh, ↓reduceIte] at h
        exact ready_of_clear sp (by decide) (by decide) h
  · intro c hc
    rcases List.mem_append.mp hc with old | new
    · exact .inl old
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp new
    have h := (profile _ _ hd).1
    unfold InRect at h
    right
    simp only [put, shift]
    omega

end MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction.Local
