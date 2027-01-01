/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeMania.Forced
import Mathlib.Data.Finset.Max

/-!
# The end of the route and the forced vertical legs

The last pitch on the output leg of the cut wire has no horizontal exits. A route must meet
it, so the highest used edge there leads to the final tile. Everywhere below that pitch a
vertical leg is forced, one pitch at a time.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

open Switch

variable {c : List (List ℕ)} {q x y : ℕ} {w : List (ℕ × ℕ)}

/-- Highest possible level of an uncut wire, measured from the port row. -/
def ceiling (n : ℕ) : ℕ := 4 * n * pitch n

/-- The cut tips lie one pitch beyond all uncut wires. -/
theorem height_eq (n : ℕ) : height n = ceiling n + pitch n := by
  rw [height, ceiling, Nat.add_mul, Nat.one_mul]

/-- Uncut wires cannot reach the final pitch. -/
theorem altitude_le {p : Port c} (hp : address (c := c) p ≠ (0, 0)) :
    altitude c p ≤ ceiling c.length := by
  unfold altitude rise ceiling
  rw [ite_eq_right hp]
  apply Nat.mul_le_mul_right
  unfold address
  dsimp only
  omega

private theorem level_mul (p : Port c) : ∃ k, altitude c p = k * pitch c.length := by
  unfold altitude rise
  split
  · exact ⟨4 * c.length + 1, rfl⟩
  · exact ⟨_, rfl⟩

private theorem no_bar {z : ℕ × ℕ} (h : Route (board q c) w) (hn : 0 < c.length)
    (hy : 16 < y) (hbar : ∀ p : Port c, address (c := c) p ≠ (0, 0) → y ≠ 16 + altitude c p)
    (he : s((y, x), z) ∈ usedEdges (board q c) w) :
    z = (y - 1, x) ∨ z = (y + 1, x) := by
  obtain ⟨a, b⟩ := z
  have hw := wellFormed_board (q := q) hn
  have hz := h.free_of_mem hw he
  have hv := h.free_of_mem hw (Sym2.eq_swap ▸ he : s((a, b), (y, x)) ∈ usedEdges _ _)
  obtain ⟨_, _, ht⟩ := h.adjacent_of_mem he
  simp only [Toward] at ht
  rcases ht with ⟨_, ha, hb⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · left; exact Prod.ext (by dsimp; omega) hb
  · obtain ⟨p, e, hp, _⟩ := horizontal_edge hy hv hz
    exact (hbar p hp.1 e).elim
  · exact Or.inr rfl
  · obtain ⟨p, e, hp, _⟩ := horizontal_edge hy hz hv
    exact (hbar p hp.1 e).elim

/-- For a nonempty family with at least `q` triples, the route must finish on the outermost
pitch of the cut output leg, in column eight. No ring gap or crossing is the last visit. -/
theorem ends_on_tail (hn : 0 < c.length) (hq : q ≤ c.length) (h : Route (board q c) w) :
    ∃ y, 16 + ceiling c.length < y ∧ tile (board q c) w (target (board q c)) = (y, 8) := by
  let p : Port c := (⟨0, hn⟩, 0)
  have hp : Leg c p 8 := Or.inl rfl
  have hh : altitude c p = height c.length := rfl
  obtain ⟨j, hj, he⟩ := meets_pitch hq h hp (y := 16 + ceiling c.length) (by omega)
    (by rw [hh, height_eq]; omega)
  let U := usedEdges (board q c) w
  let S := (Finset.range (16 + height c.length)).filter fun k => vert k 8 ∈ U
  have ne : S.Nonempty := by
    refine ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, he⟩⟩
    rw [height_eq]
    omega
  let m := S.max' ne
  have hm : m ∈ S := Finset.max'_mem S ne
  have hi : 16 + ceiling c.length + j ≤ m := by
    apply Finset.le_max'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [height_eq]; omega), he⟩
  have hm' : vert m 8 ∈ U := (Finset.mem_filter.mp hm).2
  refine ⟨m + 1, by omega, ?_⟩
  by_contra hlast
  have hsrc : (m + 1, 8) ≠ source (board q c) := by
    rw [source_board hn]
    intro e
    have h8 : 8 = endCol c p := congrArg Prod.snd e
    have hs : startCol c p = 8 := rfl
    have := leg_spacing p
    omega
  have hu : s((m + 1, 8), (m, 8)) ∈ U := Sym2.eq_swap ▸ hm'
  obtain ⟨v, hv, hv'⟩ := h.other_edge hu hsrc (Ne.symm hlast)
  have hb (r : Port c) (hr : address (c := c) r ≠ (0, 0)) : m + 1 ≠ 16 + altitude c r := by
    have := altitude_le hr
    omega
  rcases no_bar h hn (by omega) hb hv' with e | rfl
  · exact hv (by simpa using e)
  · have he' := ((free_iff _).mp (h.free_of_mem (wellFormed_board hn) hv')).1
    change m + 1 + 1 < height c.length + 17 at he'
    have hmem : m + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv'⟩
    exact (Nat.not_succ_le_self m) (Finset.le_max' S _ hmem)

private theorem interval {a b : ℕ} (ha : a < b * pitch c.length) :
    (a / pitch c.length + 1) * pitch c.length ≤ b * pitch c.length := by
  have hG : 0 < pitch c.length := by unfold pitch; omega
  exact Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul hG).mpr ha)

private theorem no_level (k j : ℕ) (hj : 0 < j) (he : j < pitch c.length) (p : Port c) :
    16 + k * pitch c.length + j ≠ 16 + altitude c p := by
  obtain ⟨a, ha⟩ := level_mul p
  rcases le_or_gt a k with h | h
  · have := Nat.mul_le_mul_right (pitch c.length) h
    omega
  · have t := Nat.mul_le_mul_right (pitch c.length) (show k + 1 ≤ a from h)
    rw [Nat.add_mul, Nat.one_mul] at t
    omega

/-- If there are at least `q` triples, each vertical leg edge up to the highest uncut wire
level must be used. -/
theorem forced_vertical {p : Port c} (hq : q ≤ c.length) (h : Route (board q c) w)
    (hx : Leg c p x) (hy : y < altitude c p) (ht : y < ceiling c.length) :
    vert (16 + y) x ∈ usedEdges (board q c) w := by
  have hn := Nat.zero_lt_of_lt p.1.isLt
  let k := y / pitch c.length
  let a := 16 + k * pitch c.length
  have hi : a + pitch c.length ≤ 16 + altitude c p := by
    obtain ⟨b, hb⟩ := level_mul p
    rw [hb] at hy ⊢
    have hle := interval hy
    rw [Nat.add_mul, Nat.one_mul] at hle
    unfold a k
    omega
  have hc : a + pitch c.length ≤ 16 + ceiling c.length := by
    unfold ceiling at ht ⊢
    have hle := interval ht
    rw [Nat.add_mul, Nat.one_mul] at hle
    unfold a k
    omega
  obtain ⟨j, hj, hu⟩ := meets_pitch hq h hx (y := a) (by unfold a; omega) hi
  obtain ⟨b, hb, hb'⟩ := ends_on_tail hn hq h
  let P := fun m => vert (a + m) x ∈ usedEdges (board q c) w
  have link (m : ℕ) (hm : m + 1 < pitch c.length) : P (m + 1) ↔ P m := by
    let v := (a + (m + 1), x)
    have hv : v ≠ source (board q c) := by
      rw [source_board hn, height_eq]
      intro e
      have := congrArg Prod.fst e
      dsimp only [v] at this
      omega
    have he : v ≠ tile (board q c) w (target (board q c)) := by
      rw [hb']
      intro e
      have := congrArg Prod.fst e
      dsimp only [v] at this
      omega
    have around (z : ℕ × ℕ) (hz : s(v, z) ∈ usedEdges (board q c) w) :
        z = (a + m, x) ∨ z = (a + (m + 1) + 1, x) := by
      have hbar := no_bar h hn (y := a + (m + 1)) (by unfold a; omega)
        (fun r _ => no_level k (m + 1) (by omega) hm r) hz
      simpa [Nat.add_assoc] using hbar
    constructor
    · intro e
      obtain ⟨z, hne, hz⟩ := h.other_edge (x := (a + (m + 1) + 1, x)) e hv he
      obtain rfl := (around z hz).resolve_right hne
      rw [Sym2.eq_swap] at hz
      exact hz
    · intro e
      have h' : s(v, (a + m, x)) ∈ usedEdges (board q c) w := Sym2.eq_swap ▸ e
      obtain ⟨z, hne, hz⟩ := h.other_edge h' hv he
      obtain rfl := (around z hz).resolve_left hne
      exact hz
  have all (m : ℕ) (hm : m < pitch c.length) : P m ↔ P 0 := by
    induction m with
    | zero => rfl
    | succ m ih => exact (link m hm).trans (ih (by omega))
  have hG : 0 < pitch c.length := by unfold pitch; omega
  have he := (all (y % pitch c.length) (Nat.mod_lt _ hG)).mpr ((all j hj).mp hu)
  unfold P a k at he
  rw [Nat.add_assoc, Nat.mul_comm (y / pitch c.length), Nat.div_add_mod] at he
  exact he

private theorem boundary (hn : 0 < c.length) (h : Route (board q c) w)
    (hx : Leg c (⟨0, hn⟩, 0) x) (hq : q ≤ c.length) :
    vert (16 + ceiling c.length) x ∈ usedEdges (board q c) w := by
  let p : Port c := (⟨0, hn⟩, 0)
  let B := 16 + ceiling c.length
  let P := fun v : ℕ × ℕ => B < v.1 ∧ v.2 = x
  by_contra hmiss
  have move (a b : ℕ × ℕ) (e : s(a, b) ∈ usedEdges (board q c) w) (ha : P a) : P b := by
    obtain ⟨y, u⟩ := a
    obtain ⟨hy, rfl⟩ := ha
    have hbar (r : Port c) (hr : address (c := c) r ≠ (0, 0)) : y ≠ 16 + altitude c r := by
      have := altitude_le hr
      unfold B at hy
      omega
    have h16 : 16 < y := by unfold B at hy; omega
    rcases no_bar h hn h16 hbar e with rfl | rfl
    · by_cases hb : y = B + 1
      · subst y
        apply (hmiss _).elim
        rw [Sym2.eq_swap] at e
        exact e
      · exact ⟨by dsimp; omega, rfl⟩
    · exact ⟨by dsimp; omega, rfl⟩
  have same (k : ℕ) (hk : k ≤ target (board q c)) :
      P (tile (board q c) w k) ↔ P (source (board q c)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have he := h.step_mem (show k < target (board q c) from hk)
      exact Iff.trans ⟨move _ _ (Sym2.eq_swap ▸ he), move _ _ he⟩ (ih (by omega))
  have eq := same _ (le_refl _)
  obtain ⟨y, hy, he⟩ := ends_on_tail hn hq h
  rw [he, source_board hn] at eq
  change (B < y ∧ 8 = x) ↔ (B < height c.length + 16 ∧ endCol c p = x) at eq
  have hg : 0 < pitch c.length := by unfold pitch; omega
  have h8 : startCol c p = 8 := rfl
  have := leg_spacing p
  rw [height_eq] at eq
  change x = startCol c p ∨ x = endCol c p at hx
  unfold B at eq
  omega

/-- If there are at least `q` triples, the route uses every leg edge starting at or below the
highest uncut wire level, including the first edge of the last pitch on both cut legs. -/
theorem forced_through {p : Port c} (hq : q ≤ c.length) (h : Route (board q c) w)
    (hx : Leg c p x) (hy : y < altitude c p) (ht : y ≤ ceiling c.length) :
    vert (16 + y) x ∈ usedEdges (board q c) w := by
  rcases ht.eq_or_lt with rfl | hlt
  · have he : address (c := c) p = (0, 0) := by
      by_contra hn
      have := altitude_le hn
      omega
    have hn := Nat.zero_lt_of_lt p.1.isLt
    have hp : p = (⟨0, hn⟩, 0) := Prod.ext (Fin.ext (congrArg Prod.fst he))
      (Fin.ext (congrArg Prod.snd he))
    exact boundary hn h (hp ▸ hx) hq
  · exact forced_vertical hq h hx hy hlt

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
