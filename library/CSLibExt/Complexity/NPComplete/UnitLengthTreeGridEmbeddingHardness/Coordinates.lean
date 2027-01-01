/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingHardness.Tree

/-!
# An explicit drawing from a satisfying choice of literals
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb

open Vertex

namespace Table

variable {t : Table}

/-- A top tooth label at each abscissa and, for each side and row below `t.m`,
a station strictly between the guards with a hit on that side. The upper side uses the top
label and the lower side its negation. -/
structure Layout (t : Table) where
  top : ℕ → Bool
  cut : Bool → ℕ → ℕ
  good : ∀ u j, j < t.m → 0 < cut u j ∧ cut u j < t.n + 2 ∧
    t.hit (cut u j) (if u then top (station (cut u j)) else !top (station (cut u j))) j = true

private theorem layout (hs : t.Sat) : Nonempty t.Layout := by
  obtain ⟨a, ha⟩ := hs
  let top (x : ℕ) := if (x - 2) / 4 = t.n + 1 then false else a ((x - 2) / 4 - 1)
  have ht (i : ℕ) : top (station i) = if i = t.n + 1 then false else a (i - 1) := by
    unfold top station
    rw [show (2 + 4 * i - 2) / 4 = i by omega]
  have hex : ∀ j, ∃ i, j < t.m → i < t.n ∧ t.bit i (a i) j = true := by
    intro j
    by_cases hj : j < t.m
    · obtain ⟨i, hi, h⟩ := ha j hj
      exact ⟨i, fun _ => ⟨hi, h⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose w hw using hex
  refine ⟨top, fun u j => if u then w j + 1 else t.n + 1, ?_⟩
  intro u j hj
  obtain ⟨hi, h⟩ := hw j hj
  cases u
  · simp [hit, ht]
  · simp [hit, ht, Nat.ne_of_lt hi, show w j ≠ t.n + 1 by omega, h]
    omega

namespace Layout

variable (l : t.Layout)

private def side (x : ℕ) (b : Bool) := b == l.top x

private def y (u : Bool) (r : ℕ) : ℤ := if u then (r : ℤ) + 2 else -((r : ℤ) + 2)

private def dir (i : ℕ) (u : Bool) (r : ℕ) (s : Bool) : ℤ :=
  if s = decide (i < l.cut u (r - 1)) then -1 else 1

private theorem unit (i : ℕ) (u : Bool) (r : ℕ) (s : Bool) :
    l.dir i u r s = -1 ∨ l.dir i u r s = 1 := by
  unfold dir
  split <;> simp

private def pos : Vertex → Point
  | bar k => ((k : ℤ) - 1, 0)
  | tooth x b => ((x : ℤ), if l.side x b then 1 else -1)
  | hub i b r => ((station i : ℤ), y (l.side (station i) b) r)
  | leaf i b r s =>
    let u := l.side (station i) b
    ((station i : ℤ) + l.dir i u r s, y u r)
  | flag i b j s =>
    if t.active i b j s then
      let u := l.side (station i) b
      ((station i : ℤ) + 2 * l.dir i u (j + 1) s, y u (j + 1))
    else
      let x := t.spare i b j s
      ((x : ℤ), y (l.side x true) 0)

private theorem edge {v : Vertex} (hne : v ≠ bar 0) : Step (l.pos v) (l.pos (t.parent v)) := by
  cases v with
  | bar k => simp only [ne_eq, bar.injEq, parent, pos, Step] at *; omega
  | tooth x b => simp only [parent, pos, Step]; split <;> omega
  | hub i b r => cases r <;> simp only [parent, pos, Step, y] <;> split <;> omega
  | leaf i b r s =>
    have := l.unit i (l.side (station i) b) r s
    simp only [Step, pos, parent]
    omega
  | flag i b j s =>
    have := l.unit i (l.side (station i) b) (j + 1) s
    simp only [parent, pos]
    split
    · simp only [Step]; omega
    · simp only [Step, y]; split <;> omega

private theorem y_inj {u v : Bool} {r k : ℕ} (he : y u r = y v k) : u = v ∧ r = k := by
  cases u <;> cases v <;> simp [y] at * <;> omega

private theorem side_inj {x : ℕ} {b c : Bool} (he : l.side x b = l.side x c) : b = c := by
  cases b <;> cases c <;> cases h : l.top x <;> simp [side, h] at *

private theorem dir_inj {i r : ℕ} {u s v : Bool} (he : l.dir i u r s = l.dir i u r v) :
    s = v := by
  unfold dir at he
  generalize decide (i < l.cut u (r - 1)) = z at he
  cases s <;> cases v <;> cases z <;> simp_all

private theorem gap {i j : ℕ} {b s : Bool} (hj : j < t.m)
    (ha : t.active i b j s = true) :
    let u := l.side (station i) b
    let k := l.cut u j
    (l.dir i u (j + 1) s = 1 → i < k ∨ i = t.n + 2) ∧
    (l.dir i u (j + 1) s = -1 → k < i ∨ i = 0) := by
  let u := l.side (station i) b
  obtain ⟨hl, hr, hh⟩ := l.good u j hj
  have hu : (if u then l.top (station i) else !l.top (station i)) = b := by
    cases b <;> cases he : l.top (station i) <;> simp [u, side, he]
  change (_ → i < l.cut u j ∨ _) ∧ (_ → l.cut u j < i ∨ _)
  by_cases hz : i = 0
  · omega
  by_cases hn : i = t.n + 2
  · omega
  have hne : i ≠ l.cut u j := by
    intro e
    rw [← e, hu] at hh
    simp [active, hz, hn, hh] at ha
  have hs : s = false := by
    cases s
    · rfl
    · simp [active, hz, hn] at ha
  subst s
  by_cases hc : i < l.cut u j
  · simp [dir, ← show u = l.side (station i) b from rfl, hc]
  · have hk : l.cut u j < i := by omega
    simp [dir, ← show u = l.side (station i) b from rfl, hc, hk]

private theorem flags {i k j m : ℕ} {b c s v : Bool}
    (hi : i < t.cols) (hk : k < t.cols) (hj : j < t.m)
    (ha : t.active i b j s = true) (hd : t.active k c m v = true)
    (hx : (station i : ℤ) + 2 * l.dir i (l.side (station i) b) (j + 1) s =
      (station k : ℤ) + 2 * l.dir k (l.side (station k) c) (m + 1) v)
    (hy : y (l.side (station i) b) (j + 1) = y (l.side (station k) c) (m + 1)) :
    flag i b j s = flag k c m v := by
  obtain ⟨hu, he⟩ := y_inj hy
  have : j = m := Nat.succ.inj he
  subst m
  have h₁ := l.gap hj ha
  have h₂ := l.gap hj hd
  have h₃ := l.unit i (l.side (station i) b) (j + 1) s
  have h₄ := l.unit k (l.side (station k) c) (j + 1) v
  dsimp only at h₁ h₂
  rw [← hu] at hx h₂ h₄
  have eik : i = k := by
    unfold cols at hi hk
    simp only [station] at hx h₁ h₂ h₃ h₄
    omega
  subst k
  have := l.side_inj hu
  subst c
  have heq := l.dir_inj (i := i) (u := l.side (station i) b) (r := j + 1)
    (s := s) (v := v) (by omega)
  rw [heq]

private theorem flag_inj {i k j m : ℕ} {b c s v : Bool}
    (h : t.Valid (flag i b j s)) (h' : t.Valid (flag k c m v))
    (e : l.pos (flag i b j s) = l.pos (flag k c m v)) :
    flag i b j s = flag k c m v := by
  have hi := t.station_lt h.1
  have hk := t.station_lt h'.1
  have h₁ := l.unit i (l.side (station i) b) (j + 1) s
  have h₂ := l.unit k (l.side (station k) c) (m + 1) v
  simp only [pos] at e
  split at e <;> split at e <;> simp only [Prod.mk.injEq] at e
  · exact l.flags h.1 h'.1 h.2 (by assumption) (by assumption) e.1 e.2
  · unfold spare at e; omega
  · unfold spare at e; omega
  · apply t.label_inj h h'
    simp only [label]
    unfold spare at e
    omega

private theorem leaf_inj {i k r z : ℕ} {b c s v : Bool}
    (e : l.pos (leaf i b r s) = l.pos (leaf k c z v)) : leaf i b r s = leaf k c z v := by
  have h₁ := l.unit i (l.side (station i) b) r s
  have h₂ := l.unit k (l.side (station k) c) z v
  simp only [pos, Prod.mk.injEq] at e
  obtain ⟨hu, hr⟩ := y_inj e.2
  have hik : i = k := by simp only [station] at h₁ h₂ e; omega
  subst k z
  have := l.side_inj hu
  subst c
  have he := l.dir_inj (i := i) (u := l.side (station i) b) (r := r)
    (s := s) (v := v) (by omega)
  rw [he]

private def band (p : Point) : ℕ :=
  if p.2 = 0 then 0 else if p.2.natAbs = 1 then 1 else
    if (t.start : ℤ) ≤ p.1 then 4 else if p.1 % 4 = 2 then 2 else if p.1 % 4 = 0 then 4 else 3

private def kind : Vertex → ℕ
  | bar _ => 0
  | tooth .. => 1
  | hub .. => 2
  | leaf .. => 3
  | flag .. => 4

private theorem band_y (x : ℤ) (u : Bool) (r : ℕ) :
    band (t := t) (x, y u r) =
      if (t.start : ℤ) ≤ x then 4 else if x % 4 = 2 then 2 else if x % 4 = 0 then 4 else 3 := by
  have h₁ : y u r ≠ 0 := by unfold y; split <;> omega
  have h₂ : (y u r).natAbs ≠ 1 := by unfold y; split <;> omega
  simp [band, h₁, h₂]

private theorem band_pos {v : Vertex} (hv : t.Valid v) :
    band (t := t) (l.pos v) = kind v := by
  cases v with
  | bar k => simp [pos, band, kind]
  | tooth x b => simp only [pos, band, kind]; split <;> simp
  | hub i b r =>
    have hi := t.station_lt hv.1
    simp only [kind, pos, band_y, station] at *
    split_ifs <;> omega
  | leaf i b r s =>
    have hi := t.station_lt hv.1
    have hd := l.unit i (l.side (station i) b) r s
    simp only [kind, pos, band_y, station] at *
    split_ifs <;> omega
  | flag i b j s =>
    have hi := t.station_lt hv.1
    have hd := l.unit i (l.side (station i) b) (j + 1) s
    simp only [pos]
    split <;> simp only [kind, band_y, station, spare] at * <;> split_ifs <;> omega

private theorem injective {u v : Vertex} (hu : t.Valid u) (hv : t.Valid v)
    (he : l.pos u = l.pos v) : u = v := by
  have hk : kind u = kind v := by rw [← l.band_pos hu, ← l.band_pos hv, he]
  cases u <;> cases v <;> simp only [kind] at hk <;> try contradiction
  · simp only [pos, Prod.mk.injEq] at he
    congr 1
    omega
  · rename_i x b z c
    simp only [pos, Prod.mk.injEq, Int.natCast_inj] at he
    obtain ⟨rfl, he⟩ := he
    have h : l.side x b = l.side x c := by
      cases hb : l.side x b <;> cases hc : l.side x c <;> simp_all
    rw [l.side_inj h]
  · rename_i i b r k c z
    simp only [pos, Prod.mk.injEq] at he
    have hik : i = k := by simp only [station] at he; omega
    subst k
    obtain ⟨h, rfl⟩ := y_inj he.2
    rw [l.side_inj h]
  · exact l.leaf_inj he
  · exact l.flag_inj hu hv he

/-- The chosen cuts separate the extended leaves and give an injective placement. -/
private def drawing (l : t.Layout) : Drawing t where
  pos := l.pos
  inj := l.injective
  step _ h := l.edge h

end Layout

/-- A satisfying assignment gives a unit-length embedding, including when there are no rows. -/
theorem sat_feasible (hs : t.Sat) : UnitLengthTreeGridEmbeddingFeasible t.tree := by
  obtain ⟨l⟩ := layout hs
  exact t.feasible l.drawing

end Table
end MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb
