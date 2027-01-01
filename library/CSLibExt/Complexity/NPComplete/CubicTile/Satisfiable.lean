/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.LogicCell
public import CSLibExt.Complexity.NPComplete.CubicTile.Subdivided
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-!
# Gluing independent sets across the grid

Physical columns are independent of spine order. Horizontal seams and vertical seams
starting in an even row are direct. A seam starting in an odd row uses the two
tail sites of each incident cell. Pairing a boundary cell with itself accounts for
its isolated tail edge by the same counting argument.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile

open Finset

/-- A cell indexed by physical row and column, starting at zero. -/
abbrev Coord (m n : ℕ) := Fin m × Fin n

variable {m n : ℕ} {x y : Coord m n}

/-- Whether the cell lies in an odd row. -/
def oddRow (x : Coord m n) : Bool := decide (x.1.val % 2 = 1)

/-- The immediately adjacent cell to the east. -/
def East (x y : Coord m n) : Prop := x.1 = y.1 ∧ x.2.val + 1 = y.2.val

/-- The immediately adjacent cell to the south. -/
def South (x y : Coord m n) : Prop := x.1.val + 1 = y.1.val ∧ x.2 = y.2

/-- The cell across the vertical seam using the final two sites, or the cell itself
if that seam is absent. Odd rows pair downwards and even rows pair upwards. -/
def mate (x : Coord m n) : Coord m n :=
  if oddRow x then
    if h : x.1.val + 1 < m then (⟨x.1.val + 1, h⟩, x.2) else x
  else if h : 0 < x.1.val then (⟨x.1.val - 1, by omega⟩, x.2) else x

/-- Successive cells in a column starting at an odd row are partners in both
directions. The second cell lies in an even row. -/
theorem South.mates (hs : South x y) (ho : oddRow x = true) :
    mate x = y ∧ mate y = x ∧ oddRow y = false := by
  obtain ⟨h, hj⟩ := hs
  have hp : x.1.val % 2 = 1 := of_decide_eq_true ho
  have he : oddRow y = false := by simp [oddRow]; omega
  have hy : 0 < y.1.val := by omega
  simp [mate, ho, he, hy, Prod.ext_iff, Fin.ext_iff, hj, h]
  omega

private theorem partners (x : Coord m n) :
    mate x = x ∨ (South x (mate x) ∧ oddRow x = true) ∨
      (South (mate x) x ∧ oddRow (mate x) = true) := by
  by_cases ho : oddRow x = true
  · by_cases h : x.1.val + 1 < m
    · exact .inr (.inl ⟨by simp [South, mate, ho, h], ho⟩)
    · exact .inl (by simp [mate, ho, h])
  · by_cases h : 0 < x.1.val
    · right
      right
      simp only [mate, ite_eq_right ho, dite_eq_left h]
      simp [South, oddRow] at *
      omega
    · exact .inl (by simp [mate, ho, h])

/-- Pairing along every other vertical seam is an involution, including at
both boundaries. -/
theorem mate_involutive : Function.Involutive (mate (m := m) (n := n)) := by
  intro x
  rcases partners x with h | ⟨h, ho⟩ | ⟨h, ho⟩
  · rw [h, h]
  · exact (h.mates ho).2.1
  · exact (h.mates ho).1

/-- A selected original site at `u` encodes false, one at `u + 1` encodes true.
Both membership equivalences are required. -/
def Displays (s : Finset ℕ) (u : ℕ) (a : Bool) : Prop :=
  (u ∈ s ↔ a = false) ∧ (u + 1 ∈ s ↔ a = true)

/-- The four pairs of ports display the west, north, south and east wires of a cell. -/
def Ports (s : Finset ℕ) (b : Fin 17 → Bool) : Prop :=
  Displays s 18 (b 0) ∧ Displays s 40 (b 1) ∧ Displays s 176 (b 13) ∧ Displays s 202 (b 16)

/-- Two pairs of ports avoid the edges linking opposite truth values. -/
def Compatible (s : Finset ℕ) (u : ℕ) (t : Finset ℕ) (v : ℕ) : Prop :=
  (u ∈ s → v + 1 ∉ t) ∧ (u + 1 ∈ s → v ∉ t)

/-- Ports displaying two Boolean signals avoid opposite-value conflicts exactly
when those signals agree. -/
theorem compatible_iff {s t : Finset ℕ} {u v : ℕ} {a b : Bool}
    (hs : Displays s u a) (ht : Displays t v b) :
    Compatible s u t v ↔ a = b := by
  cases a <;> cases b <;> simp [Compatible, hs.1, hs.2, ht.1, ht.2]

/-- The first site of the pair extended to the tail. The pair belongs to the
south port in odd rows and the north port in even rows. -/
def tailPort (x : Coord m n) : ℕ := if oddRow x then 176 else 40

/-- Selected site numbers below 469, excluding the two tails of a block. -/
def body (s : Finset ℕ) := s.filter (· < 469)

/-- The two tail sites are matched in reverse order across the paired cells.
Only nontrivial pairs have the extensions to the internal ports. A fixed point
has just the isolated edge between sites 469 and 470. -/
def TailFree (s : Coord m n → Finset ℕ) : Prop :=
  ∀ x, (469 ∈ s x → 470 ∉ s (mate x)) ∧
    (mate x ≠ x → (tailPort x ∈ s x → 470 ∉ s x) ∧ (tailPort x + 1 ∈ s x → 469 ∉ s x))

private def weight (s : Finset ℕ) (k : ℕ) := if k ∈ s then 1 else 0

private theorem card_eq (s : Finset ℕ) (hs : s ⊆ range 471) :
    s.card = (body s).card + weight s 469 + weight s 470 := by
  have he : s = body s ∪ ({469} ∩ s) ∪ ({470} ∩ s) := by
    ext k
    have hk : k ∈ s → k < 471 := fun h => mem_range.mp (hs h)
    simp only [body, mem_union, mem_inter, mem_singleton, mem_filter]
    grind
  have hd : Disjoint (body s) ({469} ∩ s) := by simp [disjoint_left, body]; omega
  have hf : Disjoint (body s ∪ ({469} ∩ s)) ({470} ∩ s) := by
    simp [disjoint_left, body]; omega
  have hw (k : ℕ) : (({k} : Finset ℕ) ∩ s).card = weight s k := by
    by_cases hk : k ∈ s <;> simp [weight, hk]
  exact (congrArg Finset.card he).trans (by
    rw [card_union_of_disjoint hf, card_union_of_disjoint hd, hw, hw])

private def score (s : Coord m n → Finset ℕ) (x : Coord m n) :=
  (body (s x)).card + weight (s x) 469 + weight (s (mate x)) 470

private theorem total_score {s : Coord m n → Finset ℕ} (hs : ∀ x, s x ⊆ range 471) :
    ∑ x, score s x = ∑ x, (s x).card := by
  have h := Equiv.sum_comp (mate_involutive (m := m) (n := n)).toPerm
    (fun x => weight (s x) 470)
  simp only [score, fun x => card_eq (s x) (hs x), sum_add_distrib]
  exact congrArg (_ + ·) h

/-- Suppose a tail-compatible selection uses only sites below 471 and at most 229 sites
below 469 per cell. If its size is at least `m * n * 230`, every cell attains 229 below 469
and every paired tail edge has a selected endpoint. Apply `Finset.sum_eq_sum_iff_of_le`
after reindexing the second tail by the involution. -/
theorem TailFree.saturate {s : Coord m n → Finset ℕ} (h : TailFree s)
    (hs : ∀ x, s x ⊆ range 471) (hb : ∀ x, (body (s x)).card ≤ 229)
    (hc : m * n * 230 ≤ ∑ x, (s x).card) :
    ∀ x, (body (s x)).card = 229 ∧ (469 ∈ s x ∨ 470 ∈ s (mate x)) := by
  have bound (x) : weight (s x) 469 + weight (s (mate x)) 470 ≤ 1 := by
    have := (h x).1
    unfold weight
    split_ifs <;> grind
  have hle (x) (_ : x ∈ univ) : score s x ≤ 230 := by
    unfold score
    have := hb x
    have := bound x
    omega
  have heq : ∑ x, score s x = ∑ _x : Coord m n, 230 := by
    refine le_antisymm (sum_le_sum hle) ?_
    rw [total_score hs]
    simpa [Coord] using hc
  intro x
  have he := (sum_eq_sum_iff_of_le hle).mp heq x (mem_univ x)
  unfold score at he
  have hx := hb x
  have hw := bound x
  refine ⟨by omega, ?_⟩
  by_contra! hn
  simp [weight, hn.1, hn.2] at he
  omega

/-- If a tail-compatible selection hits each edge from site 469 to its paired site 470, it
avoids both opposite-value conflicts across every odd-to-even vertical seam. -/
theorem TailFree.compatible {s : Coord m n → Finset ℕ} (h : TailFree s)
    (hp : ∀ z, 469 ∈ s z ∨ 470 ∈ s (mate z)) (hs : South x y) (ho : oddRow x = true) :
    Compatible (s x) 176 (s y) 40 := by
  obtain ⟨hxy, hyx, he⟩ := hs.mates ho
  have hne : x ≠ y := fun e => by rw [e, he] at ho; contradiction
  have hx := (h x).2 (by rw [hxy]; exact hne.symm)
  have hy := (h y).2 (by rw [hyx]; exact hne)
  have h₁ := hp x
  have h₂ := hp y
  rw [hxy] at h₁
  rw [hyx] at h₂
  simp only [tailPort, ho, he, ite_true, Bool.false_eq_true, ite_false] at hx hy
  exact ⟨fun h₃ h₄ => h₂.elim (hy.2 h₄) (hx.1 h₃), fun h₃ h₄ => h₁.elim (hx.2 h₃) (hy.1 h₄)⟩

/-- Suppose the sites selected below 469 in each cell display a tail signal that agrees
across paired cells. Adding one tail site per cell gives a tail-compatible selection without
changing the choices below 469. -/
theorem extend_tails (t : Coord m n → Finset ℕ) (a : Coord m n → Bool)
    (ht : ∀ x, t x ⊆ range 469) (ha : ∀ x, Displays (t x) (tailPort x) (a x))
    (he : ∀ x, a x = a (mate x)) :
    ∃ s, TailFree s ∧ ∀ x, s x ⊆ range 471 ∧ body (s x) = t x ∧ (s x).card = (t x).card + 1 := by
  let k := fun x => if a x then 470 else 469
  let s := fun x => insert (k x) (t x)
  have hm (x i) (hi : 469 ≤ i) : i ∈ s x ↔ i = k x := by
    have hni : i ∉ t x := fun h => not_lt.mpr hi (mem_range.mp (ht x h))
    simp [s, hni]
  have hk (x) : 469 ≤ k x ∧ k x < 471 := by unfold k; split <;> decide
  refine ⟨s, fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_, ?_⟩⟩
  · rw [hm x 469 le_rfl, hm (mate x) 470 (by decide)]
    simp [k, ← he x]
  · intro _
    have hlt : tailPort x < 468 := by unfold tailPort; split <;> decide
    have hx := (hk x).1
    have h₀ : tailPort x ∈ s x ↔ a x = false := by
      simpa [s, show tailPort x ≠ k x by omega] using (ha x).1
    have h₁ : tailPort x + 1 ∈ s x ↔ a x = true := by
      simpa [s, show tailPort x + 1 ≠ k x by omega] using (ha x).2
    rw [h₀, h₁, hm x 470 (by decide), hm x 469 le_rfl]
    cases h : a x <;> simp [k, h]
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact mem_range.mpr (hk x).2
    · exact mem_range.mpr ((mem_range.mp (ht x hi)).trans (by decide))
  · have h₀ : ¬k x < 469 := not_lt.mpr (hk x).1
    refine (filter_insert (· < 469) _ _).trans ?_
    rw [ite_eq_right h₀, filter_eq_self.mpr]
    exact fun _ hi => mem_range.mp (ht x hi)
  · exact card_insert_of_notMem fun h => not_lt.mpr (hk x).1 (mem_range.mp (ht x h))

/-- A selection on the 471 sites of each cell respects the book conflicts and
tail edges, the east-west seam conflicts, and the direct north-south seam
conflicts from even rows. Coordinates here are physical, before reversing the
spine order in odd rows. -/
def SitePacking (active : Coord m n → ℕ × ℕ → Prop) (s : Coord m n → Finset ℕ) : Prop :=
  (∀ x, s x ⊆ range 471 ∧ Book.Expanded (oddRow x) (active x) (body (s x))) ∧
  TailFree s ∧
  (∀ x y, East x y → Compatible (s x) 202 (s y) 18) ∧
  (∀ x y, South x y → oddRow x = false → Compatible (s x) 176 (s y) 40)

/-- The local gate and pin constraints for a physical cell of the given grid. -/
def CellPins (n : ℕ) {m : ℕ} (bits : List Bool) (x : Coord m n) (b : Fin 17 → Bool) :=
  Pinned (x.2.val = 0) (x.2.val + 1 = n) (flags n bits x.1.val x.2.val) b

/-- The three local obligations on the 311 original sites, before applying either
book layout. A cell contributes at most 150 sites. Each pinned assignment realizes
this bound with the specified ports, and a selection attaining it gives such an
assignment with those ports. -/
structure LocalPacking (bits : List Bool) (active : Coord m n → ℕ × ℕ → Prop) : Prop where
  /-- The upper bound holds for every selection, even when a pin is absent. -/
  bound : ∀ x s, Book.Original (active x) s → s.card ≤ 150
  /-- Realize a given pinned cell by a tight independent set. -/
  write : ∀ x b, CellPins n bits x b →
    ∃ s, Book.Original (active x) s ∧ s.card = 150 ∧ Ports s b
  /-- From 150 independent original sites, recover a pinned assignment
  with the displayed port values. -/
  read : ∀ x s, Book.Original (active x) s → s.card = 150 →
    ∃ b, CellPins n bits x b ∧ Ports s b

private def Joined (bits : List Bool) (b : Coord m n → Fin 17 → Bool) : Prop :=
  (∀ x, CellPins n bits x (b x)) ∧
  (∀ x y, East x y → b x 16 = b y 0) ∧
  (∀ x y, South x y → b x 13 = b y 1)

private theorem wired_iff_joined (m n : ℕ) (bits : List Bool) :
    (∃ b, Wired m n bits b) ↔ ∃ b : Coord m n → Fin 17 → Bool, Joined bits b := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun x => b x.1.val x.2.val, fun x => (hb _ x.1.isLt _ x.2.isLt).1, ?_, ?_⟩
    · intro x y h
      obtain ⟨hi, hj⟩ := h
      change b x.1.val x.2.val 16 = b y.1.val y.2.val 0
      rw [← hi, ← hj]
      exact (hb _ x.1.isLt _ x.2.isLt).2.1 (by omega)
    · intro x y h
      obtain ⟨hi, hj⟩ := h
      change b x.1.val x.2.val 13 = b y.1.val y.2.val 1
      rw [← hi, ← hj]
      exact (hb _ x.1.isLt _ x.2.isLt).2.2 (by omega)
  · rintro ⟨b, hp, he, hs⟩
    let f := fun i j => if hi : i < m then
        if hj : j < n then b (⟨i, hi⟩, ⟨j, hj⟩) else fun _ => false
      else fun _ => false
    refine ⟨f, fun i hi j hj => ?_⟩
    let x : Coord m n := (⟨i, hi⟩, ⟨j, hj⟩)
    simp only [f, dite_eq_left hi, dite_eq_left hj]
    refine ⟨hp x, fun h => ?_, fun h => ?_⟩
    · rw [dite_eq_left h]
      exact he x (⟨i, hi⟩, ⟨j + 1, h⟩) ⟨rfl, rfl⟩
    · rw [dite_eq_left h]
      exact hs x (⟨i + 1, h⟩, ⟨j, hj⟩) ⟨rfl, rfl⟩

private theorem ports_congr {s t : Finset ℕ} {b : Fin 17 → Bool}
    (h : Ports s b) (he : ∀ i < 311, i ∈ t ↔ i ∈ s) : Ports t b := by
  simpa only [Ports, Displays, he 18 (by decide), he 19 (by decide), he 40 (by decide),
    he 41 (by decide), he 176 (by decide), he 177 (by decide), he 202 (by decide),
    he 203 (by decide), Nat.reduceAdd] using h

private theorem compat_subset {s s' t t' : Finset ℕ} {u v : ℕ}
    (h : Compatible s u t v) (hs : s' ⊆ s) (ht : t' ⊆ t) : Compatible s' u t' v :=
  ⟨fun h₁ h₂ => h.1 (hs h₁) (ht h₂), fun h₁ h₂ => h.2 (hs h₁) (ht h₂)⟩

variable {bits : List Bool} {active : Coord m n → ℕ × ℕ → Prop}

private theorem read_sites (hl : LocalPacking bits active) (s : Coord m n → Finset ℕ)
    (hs : SitePacking active s) (hc : m * n * 230 ≤ ∑ x, (s x).card) :
    ∃ b : Coord m n → Fin 17 → Bool, Joined bits b := by
  obtain ⟨hbook, ht, he, hv⟩ := hs
  choose r hr ho hk using fun x => (hbook x).2.prune
  have hb (x) := hl.bound x (r x) (ho x)
  have hsat := ht.saturate (fun x => (hbook x).1)
    (fun x => (hk x).trans (Nat.add_le_add_right (hb x) 79)) hc
  have hr' (x) : (r x).card = 150 := by
    have := (hsat x).1
    have := hk x
    have := hb x
    omega
  choose b hp hd using fun x => hl.read x (r x) (ho x) (hr' x)
  have hsub (x) : r x ⊆ s x := (hr x).trans (filter_subset ..)
  refine ⟨b, hp, fun x y h => ?_, fun x y h => ?_⟩
  · exact (compatible_iff (hd x).2.2.2 (hd y).1).mp
      (compat_subset (he x y h) (hsub x) (hsub y))
  · apply (compatible_iff (hd x).2.2.1 (hd y).2.1).mp
    refine compat_subset ?_ (hsub x) (hsub y)
    cases hx : oddRow x with
    | false => exact hv x y h hx
    | true => exact ht.compatible (fun z => (hsat z).2) h hx

private theorem write_sites (hl : LocalPacking bits active) (b : Coord m n → Fin 17 → Bool)
    (hb : Joined bits b) :
    ∃ s, SitePacking active s ∧ m * n * 230 ≤ ∑ x, (s x).card := by
  choose r hr hk hp using fun x => hl.write x (b x) (hb.1 x)
  choose t ht hc hm using fun x => (hr x).extend (oddRow x)
  have hd (x) := ports_congr (hp x) (hm x)
  let a := fun x => if oddRow x then b x 13 else b x 1
  have ha (x) : Displays (t x) (tailPort x) (a x) := by
    unfold tailPort a
    split
    · exact (hd x).2.2.1
    · exact (hd x).2.1
  have step (x y) (h : South x y) (ho : oddRow x = true) : a x = a y := by
    simpa [a, ho, (h.mates ho).2.2] using hb.2.2 x y h
  have he (x) : a x = a (mate x) := by
    rcases partners x with h | ⟨h, ho⟩ | ⟨h, ho⟩
    · rw [h]
    · exact step _ _ h ho
    · exact (step _ _ h ho).symm
  obtain ⟨s, htail, hs⟩ := extend_tails t a (fun x => (ht x).1) ha he
  have hports (x) : Ports (s x) (b x) := by
    apply ports_congr (hd x)
    intro i hi
    rw [← (hs x).2.1]
    simp [body, show i < 469 by omega]
  refine ⟨s, ⟨fun x => ⟨(hs x).1, ?_⟩, htail, fun x y h => ?_, fun x y h _ => ?_⟩, ?_⟩
  · rw [(hs x).2.1]
    exact ht x
  · exact (compatible_iff (hports x).2.2.2 (hports y).1).mpr (hb.2.1 x y h)
  · exact (compatible_iff (hports x).2.2.1 (hports y).2.1).mpr (hb.2.2 x y h)
  · have hcard (x) : (s x).card = 230 := by rw [(hs x).2.2, hc, hk]
    simp [hcard, Coord]

/-- For positive width and a local packing of the padded signals, the 471-site grid admits
at least `m * n * 230` independent sites exactly when its Boolean signals can satisfy every
row. -/
theorem sitePacking_iff (hn : 0 < n) (hl : LocalPacking bits active) :
    (∃ s, SitePacking active s ∧ m * n * 230 ≤ ∑ x, (s x).card) ↔ GridSat m n bits := by
  rw [gridSat_iff_wired m n hn, wired_iff_joined]
  exact ⟨fun ⟨s, hs, hc⟩ => read_sites hl s hs hc, fun ⟨b, hb⟩ => write_sites hl b hb⟩

end MetaMathlibExt.Complexity.NPComplete.CubicTile
