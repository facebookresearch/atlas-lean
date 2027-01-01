/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness.Wheels
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Cost of a cycle of ports

Give a port with a foreign label 128 units of credit for its predecessor. This pays even for
a spurious equality of two neighboring labels. Credits cancel on the cycle. A foreign label or
a transition from the hub to a satellite still costs at least 128 units extra.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut

open Finset

/-- Label by terminal indices, with each of the first `t` vertices fixed. -/
def Pinned (t : ℕ) (f : ℕ → ℕ) : Prop := (∀ x, f x < t) ∧ ∀ x < t, f x = x

/-- Cost with repetitions counted. -/
def charge (f : ℕ → ℕ) (es : List Edge) : ℕ :=
  (es.filter fun e => f e.1 != f e.2).length

/-- For any labeling, charges add over appended edge lists, by `List.countP_append`. -/
theorem charge_append (f : ℕ → ℕ) (xs ys : List Edge) :
    charge f (xs ++ ys) = charge f xs + charge f ys := by
  simp only [charge, ← List.countP_eq_length_filter, List.countP_append]

/-- By `List.countP_replicate`, `n` copies cost zero for equal labels and `n` otherwise. -/
theorem charge_repeat (f : ℕ → ℕ) (n : ℕ) (e : Edge) :
    charge f (List.replicate n e) = if f e.1 = f e.2 then 0 else n := by
  simp only [charge, ← List.countP_eq_length_filter, List.countP_replicate, bne_iff_ne, ite_not]

/-- For any assignment, the charge on a concatenation of edge lists is the sum of the
individual charges, by `List.countP_flatMap`. -/
theorem charge_flat {α : Type} (f : ℕ → ℕ) (xs : List α) (g : α → List Edge) :
    charge f (xs.flatMap g) = (xs.map fun v => charge f (g v)).sum := by
  simp only [charge, ← List.countP_eq_length_filter, List.countP_flatMap, Function.comp_def]

/-- For any labeling, concatenating the edge lists `g i` in order for `i < n` gives charge equal
to the sum of their charges. -/
theorem charge_range (f : ℕ → ℕ) (n : ℕ) (g : ℕ → List Edge) :
    charge f ((List.range n).flatMap g) = ∑ i ∈ range n, charge f (g i) := by
  rw [charge_flat, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

private def credit (h a u : ℕ) : ℕ := if u = h ∨ u = a then 0 else 128

private def loss (h a u v : ℕ) : ℕ :=
  if (u = h ∨ u = a) ∧ (u = h → v = h) then 0 else 128

private def cost (h a u v d : ℕ) : ℕ :=
  (if u = h then 0 else 512 + d) + (if u = a then 0 else 640) + (if u = v then 0 else 128)

private theorem cost_le (h a b u v d : ℕ) (ha : h ≠ a) (hb : h ≠ b) (hab : a ≠ b) :
    640 + loss h a u v + credit h a u ≤ cost h a u v d + credit h b v := by
  unfold credit cost loss
  split_ifs <;> omega

private theorem chain (P : ℕ → Prop) (a z : ℕ) (xs : List ℕ)
    (h : ∀ e ∈ (a :: xs).zip (xs ++ [z]), P e.1 → P e.2) :
    (P a → P z) ∧ ∀ s ∈ xs, (P a → P s) ∧ (P s → P z) := by
  induction xs generalizing a with
  | nil => exact ⟨h (a, z) (by simp), by simp⟩
  | cons x xs ih =>
    have ht : P a → P x := h (a, x) (by simp)
    obtain ⟨hz, hs⟩ := ih x (fun e he => h e (List.mem_cons_of_mem _ he))
    refine ⟨hz ∘ ht, fun s hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨ht, hz⟩
    · exact ⟨(hs s hm).1 ∘ ht, (hs s hm).2⟩

private theorem no_loss (h : ℕ) (a u : ℕ → ℕ) (xs : List ℕ)
    (hl : ∀ e ∈ xs.zip (xs.rotate 1), loss h (a e.1) (u e.1) (u e.2) = 0) :
    ∃ x : Bool, ∀ s ∈ xs, u s = if x then h else a s := by
  cases xs with
  | nil => exact ⟨false, by simp⟩
  | cons z xs =>
    have good (e) (he : e ∈ (z :: xs).zip ((z :: xs).rotate 1)) :
        (u e.1 = h ∨ u e.1 = a e.1) ∧ (u e.1 = h → u e.2 = h) := by
      by_contra hn
      simpa [loss, hn] using hl e he
    have hh := chain (fun i => u i = h) z z xs (by
      intro e he
      exact (good e (by simpa [List.rotate_cons_succ] using he)).2)
    refine ⟨decide (u z = h), fun s hs => ?_⟩
    have iff : u z = h ↔ u s = h := by
      rcases List.mem_cons.mp hs with rfl | hmem
      · rfl
      · exact ⟨(hh.2 _ hmem).1, (hh.2 _ hmem).2⟩
    have hmem : s ∈ ((z :: xs).zip ((z :: xs).rotate 1)).map Prod.fst := by
      rw [List.map_fst_zip (by simp)]; exact hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    by_cases ht : u z = h
    · simpa [ht] using iff.mp ht
    · simpa [ht] using (good _ he).1.resolve_left (mt iff.mpr ht)

private theorem rim_cost (h : ℕ) (a u d : ℕ → ℕ) (xs : List ℕ)
    (ha : ∀ e ∈ xs.zip (xs.rotate 1), h ≠ a e.1 ∧ h ≠ a e.2 ∧ a e.1 ≠ a e.2) :
    (∃ x : Bool, ∀ s ∈ xs, u s = if x then h else a s) ∨
    xs.length * 640 + 128 ≤ ((xs.zip (xs.rotate 1)).map fun e =>
      cost h (a e.1) (u e.1) (u e.2) (d e.1)).sum := by
  let ps := xs.zip (xs.rotate 1)
  let L := fun e : Edge => loss h (a e.1) (u e.1) (u e.2)
  let C := fun s => credit h (a s) (u s)
  let w := fun e : Edge => cost h (a e.1) (u e.1) (u e.2) (d e.1)
  by_cases hg : ∀ e ∈ ps, L e = 0
  · exact .inl (no_loss h a u xs hg)
  push Not at hg
  obtain ⟨e, he, hne⟩ := hg
  have h₁ : 128 ≤ (ps.map L).sum := by
    have hL : L e = 128 := by unfold L loss at *; split at hne <;> simp_all
    rw [← hL]
    exact List.single_le_sum (by intros; omega) _ (List.mem_map_of_mem he)
  have h₂ : (ps.map fun e => 640 + L e + C e.1).sum ≤ (ps.map fun e => w e + C e.2).sum := by
    apply List.sum_le_sum
    intro t ht
    obtain ⟨hx, hy, hz⟩ := ha t ht
    exact cost_le _ _ _ _ _ _ hx hy hz
  have h₃ : (ps.map fun e => C e.1).sum = (ps.map fun e => C e.2).sum := by
    change (ps.map (C ∘ Prod.fst)).sum = (ps.map (C ∘ Prod.snd)).sum
    rw [← List.map_map, ← List.map_map, List.map_fst_zip (by simp),
      List.map_snd_zip (by simp), List.map_rotate, List.sum_rotate]
  rw [List.sum_map_add, List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul,
    h₃, List.sum_map_add (f := w)] at h₂
  have hlen : ps.length = xs.length := by simp [ps]
  right
  change xs.length * 640 + 128 ≤ (ps.map w).sum
  rw [hlen] at h₂
  exact (Nat.add_le_add_left h₁ _).trans (Nat.le_of_add_le_add_right h₂)

private theorem rim_exact (h : ℕ) (a u : ℕ → ℕ) (xs : List ℕ) (d : ℕ) (x : Bool)
    (ha : ∀ e ∈ xs.zip (xs.rotate 1), h ≠ a e.1 ∧ h ≠ a e.2 ∧ a e.1 ≠ a e.2)
    (hn : xs.Nodup) (hne : xs ≠ [])
    (hu : ∀ s ∈ xs, u s = if x then h else a s) :
    ((xs.zip (xs.rotate 1)).map fun e =>
      cost h (a e.1) (u e.1) (u e.2) (if e.1 = xs.headD 0 then d else 0)).sum =
        xs.length * 640 + (if x then 0 else d) := by
  let ps := xs.zip (xs.rotate 1)
  let f := fun s => if s = xs.headD 0 then (if x then 0 else d) else 0
  have hf : ps.map Prod.fst = xs := List.map_fst_zip (by simp)
  have hg : ps.map Prod.snd = xs.rotate 1 := List.map_snd_zip (by simp)
  have eq : ((xs.zip (xs.rotate 1)).map fun e =>
      cost h (a e.1) (u e.1) (u e.2) (if e.1 = xs.headD 0 then d else 0)) =
      ps.map (fun e => 640 + f e.1) := by
    apply List.map_congr_left
    intro e he
    have h₁ := hu e.1 (hf ▸ (List.mem_map_of_mem (f := Prod.fst) he : e.1 ∈ ps.map Prod.fst))
    have h₂ := hu e.2 (List.mem_rotate.mp (hg ▸
      (List.mem_map_of_mem (f := Prod.snd) he : e.2 ∈ ps.map Prod.snd)))
    obtain ⟨hx, _, hz⟩ := ha e he
    rw [h₁, h₂]
    cases x <;> simp [cost, f, hx, Ne.symm hx, hz]; split <;> omega
  have hhead : xs.headD 0 ∈ xs := by cases xs <;> simp_all
  have hsum : (ps.map fun e => f e.1).sum = if x then 0 else d := by
    change (ps.map (f ∘ Prod.fst)).sum = _
    rw [← List.map_map, hf, ← List.sum_toFinset _ hn]
    simp only [f, Finset.sum_ite_eq', List.mem_toFinset, hhead, ↓reduceIte]
  rw [eq, List.sum_map_add, hsum, List.map_const', List.sum_replicate, smul_eq_mul]
  simp [ps]

/-- The incoming northern satellite can be on one of three layers, depending on the row and
column. The remaining satellite layers are determined by the local gate. -/
private def satLayer (a : Bool) (north p : ℕ) : ℕ :=
  if p = 13 then north
  else if p = 14 then 25
  else if p = 20 then 24
  else if p = 24 then 25
  else
    let k := (List.range 16).findIdx fun l => (ports l).1 == p || (ports l).2 == p
    (if decide (coeff a k < 0) && (ports k).2 == p then 27 else 8) + k

private def northLayer (i j : ℕ) := if i = 0 then if j % 2 = 0 then 26 else 45 else 24

private theorem layer_check : ∀ a : Bool, [24, 26, 45].all (fun z =>
    (List.range 8).all fun v =>
      decide ((rim v).Nodup ∧ rim v ≠ []) &&
      ((rim v).all fun s => decide (8 ≤ s ∧ s < 44 ∧ owner s = v)) &&
      (cyclePairs v).all fun e => decide (satLayer a z e.1 ≠ satLayer a z e.2)) = true := by
  decide +kernel

private theorem layer_spec (a : Bool) (i j : ℕ) {v : ℕ} (hv : v < 8) :
    ((rim v).Nodup ∧ rim v ≠ []) ∧ (∀ s ∈ rim v, 8 ≤ s ∧ s < 44 ∧ owner s = v) ∧
    ∀ e ∈ cyclePairs v, satLayer a (northLayer i j) e.1 ≠ satLayer a (northLayer i j) e.2 := by
  have hz : northLayer i j ∈ [24, 26, 45] := by unfold northLayer; split_ifs <;> simp
  have h := List.all_eq_true.mp (List.all_eq_true.mp (layer_check a) _ hz) v (List.mem_range.mpr hv)
  simpa only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] using h

/-- If `v < 8` and `s` lies on rim `v`, then `8 ≤ s < 44` and `owner s = v`. -/
theorem rim_owner {v s : ℕ} (hv : v < 8) (hs : s ∈ rim v) : 8 ≤ s ∧ s < 44 ∧ owner s = v :=
  (layer_spec false 0 0 hv).2.1 s hs

variable {b : Board} {i j v : ℕ} {f : ℕ → ℕ}

private theorem Board.sat_spec (hi : i < b.m) (hj : j < 2 * b.n) (s : ℕ) :
    b.sat i j s < b.area * 46 ∧ 8 ≤ (b.coords (b.sat i j s)).1 ∧
    (b.coords (b.sat i j s)).1 = satLayer (b.flag i j) (northLayer i j) s := by
  have loc {k r c : ℕ} (hr : r ≤ b.m) (hc : c ≤ 2 * b.n + 1) (hk : 8 ≤ k) (hl : k < 46) :
      b.atPos k r c < b.area * 46 ∧ 8 ≤ (b.coords (b.atPos k r c)).1 ∧
      (b.coords (b.atPos k r c)).1 = k :=
    ⟨b.atPos_lt hr hc hl, by rw [b.coords_atPos hr hc]; exact ⟨hk, rfl⟩⟩
  let k := (List.range 16).findIdx fun l => (ports l).1 == s || (ports l).2 == s
  have hlt : k ≤ 16 := by simpa only [List.length_range] using
    (List.findIdx_le_length (xs := List.range 16)
      (p := fun l => (ports l).1 == s || (ports l).2 == s))
  unfold sat satLayer
  by_cases h : s = 13
  · simp only [h, ↓reduceIte, northLayer]
    split_ifs <;> apply loc <;> omega
  simp only [h, ↓reduceIte]
  split_ifs <;> apply loc <;> omega

/-- For `i < b.m` and `j < 2 * b.n`, the satellite address of any index `s` at tile `(i,j)` is
below `b.area * 46`. -/
theorem Board.sat_lt (hi : i < b.m) (hj : j < 2 * b.n) (s : ℕ) :
    b.sat i j s < b.area * 46 := (Board.sat_spec hi hj s).1

/-- For `i < b.m`, `j < 2 * b.n` and `v < 8`, hub `v` of tile `(i,j)` has address below
`b.area * 46` and decodes to layer `v`, row `i` and column `j + 1`. -/
theorem Board.hub_spec (hi : i < b.m) (hj : j < 2 * b.n) (hv : v < 8) :
    b.point i (j+1) v < b.area * 46 ∧ b.coords (b.point i (j+1) v) = (v, i, j+1) := by
  simp only [point, hv, ↓reduceIte]
  exact ⟨b.atPos_lt hi.le (by omega) (by omega), b.coords_atPos hi.le (by omega) _⟩

/-- For `i < b.m`, `j < 2 * b.n` and `v < 8`, hub `v` of tile `(i,j)` differs from the satellite
at every index `s` of that tile. -/
theorem Board.hub_ne_sat (hi : i < b.m) (hj : j < 2 * b.n) (hv : v < 8) (s : ℕ) :
    b.point i (j+1) v ≠ b.sat i j s := by
  intro eq
  have h := (Board.sat_spec hi hj s).2.1
  rw [← eq, (Board.hub_spec hi hj hv).2] at h
  exact (not_le.mpr hv) h

private theorem Board.wheel_distinct (hi : i < b.m) (hj : j < 2 * b.n) (hv : v < 8)
    (e : Edge) (he : e ∈ cyclePairs v) :
    b.point i (j+1) v ≠ b.sat i j e.1 ∧ b.point i (j+1) v ≠ b.sat i j e.2 ∧
      b.sat i j e.1 ≠ b.sat i j e.2 := by
  refine ⟨Board.hub_ne_sat hi hj hv _, Board.hub_ne_sat hi hj hv _, fun eq => ?_⟩
  apply (layer_spec (b.flag i j) i j hv).2.2 e he
  rw [← (Board.sat_spec hi hj _).2.2, ← (Board.sat_spec hi hj _).2.2, eq]

/-- A single bit determines the labels at every port of a wheel, choosing either the common
hub or the port's own satellite. -/
def Board.uniform (b : Board) (f : ℕ → ℕ) (i j v : ℕ) (x : Bool) : Prop :=
  ∀ s ∈ rim v, f (b.point i (j+1) s) = if x then b.point i (j+1) v else b.sat i j s

private theorem Board.wheel_charge (hi : i < b.m) (hj : j < 2 * b.n) (hv : v < 8)
    (hp : Pinned (b.area * 46) f) :
    charge f (b.wheel i j v) = ((cyclePairs v).map fun e =>
      cost (b.point i (j+1) v) (b.sat i j e.1) (f (b.point i (j+1) e.1))
        (f (b.point i (j+1) e.2))
        (if e.1 = (rim v).headD 0 then bonus (b.flag i j) v else 0)).sum := by
  unfold wheel
  rw [charge_flat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  simp only [charge_append, charge_repeat, hp.2 _ (Board.hub_spec hi hj hv).1,
    hp.2 _ (Board.sat_spec hi hj e.1).1, cost]

/-- For `i < b.m`, `j < 2 * b.n` and `v < 8`, a labeling pinned to the first `b.area * 46`
vertices is uniform for some bit on wheel `v` of tile `(i,j)` or pays at least 640 times the rim
length plus 128 on that wheel. -/
theorem Board.wheel_bound (hi : i < b.m) (hj : j < 2 * b.n) (hv : v < 8)
    (hp : Pinned (b.area * 46) f) :
    (∃ x, b.uniform f i j v x) ∨ (rim v).length * 640 + 128 ≤ charge f (b.wheel i j v) := by
  rw [Board.wheel_charge hi hj hv hp]
  exact rim_cost _ _ (fun s => f (b.point i (j+1) s))
    (fun s => if s = (rim v).headD 0 then bonus (b.flag i j) v else 0) _
    (Board.wheel_distinct hi hj hv)

/-- For `i < b.m`, `j < 2 * b.n` and `v < 8`, a labeling pinned to the first `b.area * 46`
vertices uniform for bit `x` on wheel `v` of tile `(i,j)` pays 640 times the rim length plus the
wheel's flag-dependent bonus if `x` is false, with no bonus if `x` is true. -/
theorem Board.wheel_eq (hi : i < b.m) (hj : j < 2 * b.n) (hv : v < 8)
    (hp : Pinned (b.area * 46) f) {x : Bool} (hu : b.uniform f i j v x) :
    charge f (b.wheel i j v) = (rim v).length * 640 + (if x then 0 else bonus (b.flag i j) v) := by
  rw [Board.wheel_charge hi hj hv hp]
  obtain ⟨hd, hn⟩ := (layer_spec (b.flag i j) i j hv).1
  exact rim_exact _ _ (fun s => f (b.point i (j+1) s)) _ _ _
    (Board.wheel_distinct hi hj hv) hd hn hu

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut
