/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcHardness.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polarizing a block

First give each half its majority color on the long intervals and the opposite color
on its singletons. Charge changes on the links only to vertices that changed color.
If the majorities agree, reversing one half gains an entire complete bipartite cut.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc.Gadget

/-- Give all occurrences the same color. -/
def paint (xs : List Pair) (z : Bool) : List Colored := xs.map fun x => (x, z)

/-- Long intervals on opposite sides have opposite colors. -/
def polarized (q r : ℕ) (z : Bool) : List Colored :=
  paint (List.replicate q (bar q r false)) z ++ paint (List.replicate q (bar q r true)) (!z) ++
    paint (points q r false) (!z) ++ paint (points q r true) z

/-- Number of internal crossings in a polarized block, counted once. -/
def cost (q : ℕ) := q * q + 2 * q * pins q

/-- Number of vertices differing from a proposed uniform color. -/
private def errors (xs : List Colored) (z : Bool) := tally xs fun a => diff a.2 z

private theorem charge {m q h b : ℕ} (hq : q = scale m) (hh : 2 * h ≤ q) (hb : b ≤ pins q) :
    (2 * q + m) * h + m * b ≤ pins q * h + (q - 2 * h) * b := by
  have hm : 4 * m ≤ q := by unfold scale at hq; omega
  have e : q - 2 * h + 2 * h = q := Nat.sub_add_cancel hh
  unfold pins at *
  linarith only [congrArg (· * b) e, Nat.mul_le_mul_left h hb, Nat.mul_le_mul_left b hh,
    Nat.mul_le_mul_left h hm, Nat.mul_le_mul_left b hm, Nat.zero_le (q * h)]

private theorem loss (xs ys : List Colored) (z : Bool) :
    mass xs ys ≤ mass (paint (xs.map Prod.fst) z) ys + errors xs z * ys.length := by
  unfold mass paint errors
  rw [tally_map, tally_map, Nat.mul_comm, ← tally_mul, ← tally_add]
  apply tally_le
  intro x _
  rw [← tally_const]
  rw [← tally_add]
  apply tally_le
  intro y _
  by_cases h : x.2 = z
  · subst z; simp [diff]
  · unfold crossing diff; split_ifs <;> omega

private theorem partition (xs : List Colored) (z : Bool) :
    errors xs z + errors xs (!z) = xs.length := by
  unfold errors
  rw [← tally_add, tally_congr (g := fun _ => 1)]
  · simp
  · intro a _; cases a.2 <;> cases z <;> decide

private theorem majority (xs : List Colored) : ∃ z, 2 * errors xs z ≤ xs.length := by
  have := partition xs false
  change errors xs false + errors xs true = xs.length at this
  by_cases h : 2 * errors xs false ≤ xs.length
  · exact ⟨false, h⟩
  · exact ⟨true, by omega⟩

private theorem full {xs ys : List Colored} (z : Bool)
    (h : ∀ a ∈ xs, ∀ b ∈ ys, meet a.1 b.1 = true) :
    mass xs ys = errors xs z * errors ys (!z) + errors xs (!z) * errors ys z := by
  have row (a : Colored) (ha : a ∈ xs) : tally ys (crossing a) =
      errors ys (!z) * diff a.2 z + errors ys z * diff a.2 (!z) := by
    unfold errors
    rw [Nat.mul_comm, Nat.mul_comm _ (diff a.2 (!z)), ← tally_mul, ← tally_mul, ← tally_add]
    apply tally_congr
    intro b hb
    simp only [crossing, h a ha b hb, ↓reduceIte]
    cases a.2 <;> cases b.2 <;> cases z <;> decide
  unfold mass
  rw [tally_congr row, tally_add, tally_mul, tally_mul]
  unfold errors
  ring

private theorem uniform (xs : List Pair) (z : Bool) : errors (paint xs z) z = 0 := by
  simp [paint, errors, diff]

private theorem same_color (xs ys : List Colored) (z : Bool) :
    mass xs ys ≤ errors xs z * ys.length + errors ys z * xs.length := by
  have e := loss xs ys z
  have f := loss ys (paint (xs.map Prod.fst) z) z
  have hz : mass (paint (ys.map Prod.fst) z) (paint (xs.map Prod.fst) z) = 0 := by
    apply mass_zero
    simp only [paint, List.forall_mem_map, crossing, diff, ↓reduceIte, ite_self, implies_true]
  rw [hz, mass_comm] at f
  simp only [paint, List.length_map] at f e
  omega

private theorem side_bound {q : ℕ} {a c : List Colored} (ys : List Colored)
    (hq : q = scale ys.length) (ha : a.length = q) (hc : c.length = pins q)
    (z : Bool) (hz : 2 * errors a z ≤ q) (h : ∀ x ∈ a, ∀ y ∈ c, meet x.1 y.1 = true) :
    mass a c + 2 * q * errors a z + mass a ys + mass c ys ≤
      q * pins q + mass (paint (a.map Prod.fst) z) ys + mass (paint (c.map Prod.fst) (!z)) ys := by
  have ea := partition a z
  have ec := partition c z
  rw [ha] at ea
  rw [hc] at ec
  have hg := charge hq hz (show errors c (!z) ≤ pins q by omega)
  have eq := Nat.sub_add_cancel hz
  rw [full z h]
  linarith only [hg, loss a ys z, loss c ys (!z), congrArg (· * errors c (!z)) eq,
    congrArg (· * errors c (!z)) ea, congrArg (· * pins q) ea,
    congrArg (· * errors a z) ec, congrArg (· * errors a (!z)) ec]

private theorem bar_eq {q r : ℕ} {side : Bool} {xs : List Colored}
    (h : xs.map Prod.fst = List.replicate q (bar q r side)) {x : Colored} (hx : x ∈ xs) :
    x.1 = bar q r side := by
  have h' : x.1 ∈ xs.map Prod.fst := List.mem_map_of_mem hx
  rw [h] at h'
  exact (List.mem_replicate.mp h').2

private theorem point_pos {q r : ℕ} {side : Bool} {xs : List Colored}
    (h : xs.map Prod.fst = points q r side) {x : Colored} (hx : x ∈ xs) :
    x.1.1 = x.1.2 ∧ (if side then center q r < x.1.1 ∧ x.1.1 ≤ center q r + pins q
      else start q r ≤ x.1.1 ∧ x.1.1 < center q r) := by
  have h' : x.1 ∈ xs.map Prod.fst := List.mem_map_of_mem hx
  rw [h, points] at h'
  obtain ⟨i, hi, he⟩ := List.mem_map.mp h'
  rw [← he]
  rw [List.mem_range] at hi
  cases side <;> simp [center] <;> omega

private theorem pins_mass {q r : ℕ} {side : Bool} {xs : List Colored}
    (h : xs.map Prod.fst = points q r side) : mass xs xs = 0 := by
  have hd : (xs.map Prod.fst).Nodup := by
    rw [h, points]
    apply List.nodup_range.map_on
    intro i _ j _ he
    cases side <;> simpa using he
  apply mass_zero
  intro x hx y hy
  have ex := (point_pos h hx).1
  have ey := (point_pos h hy).1
  rw [crossing]
  split
  · rename_i hm
    simp only [meet, decide_eq_true_eq] at hm
    have he : x.1 = y.1 := Prod.ext (by omega) (by omega)
    have := (List.nodup_map_iff_inj_on (hd.of_map Prod.fst)).mp hd x hx y hy he
    subst y
    simp [diff]
  · rfl

private theorem bar_points {q r : ℕ} {side : Bool} {a c : List Colored}
    (ha : a.map Prod.fst = List.replicate q (bar q r side))
    (hc : c.map Prod.fst = points q r side) :
    ∀ x ∈ a, ∀ y ∈ c, meet x.1 y.1 = true := by
  intro x hx y hy
  have := point_pos hc hy
  rw [bar_eq ha hx]
  cases side <;> simp only [bar, meet, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] at * <;>
    omega

private theorem internal {q r : ℕ} {a b c d : List Colored}
    (ha : a.map Prod.fst = List.replicate q (bar q r false))
    (hb : b.map Prod.fst = List.replicate q (bar q r true))
    (hc : c.map Prod.fst = points q r false) (hd : d.map Prod.fst = points q r true) :
    mass (a ++ b ++ c ++ d) (a ++ b ++ c ++ d) =
      mass (a ++ b) (a ++ b) + 2 * mass a c + 2 * mass b d := by
  have hbc : mass b c = 0 := by
    apply mass_zero
    intro x hx y hy
    have := point_pos hc hy
    rw [crossing, bar_eq hb hx]
    simp only [meet, bar, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at *
    split <;> omega
  have had : mass a d = 0 := by
    apply mass_zero
    intro x hx y hy
    have := point_pos hd hy
    rw [crossing, bar_eq ha hx]
    simp only [meet, bar, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at *
    split <;> omega
  have hcd : mass c d = 0 := by
    apply mass_zero
    intro x hx y hy
    have h1 := point_pos hc hx
    have h2 := point_pos hd hy
    rw [crossing]
    simp only [meet, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at *
    split <;> omega
  rw [mass_union, mass_union, pins_mass hc, pins_mass hd, mass_append a b c,
    mass_append _ c d, mass_append a b d, hbc, had, hcd]
  omega

@[simp] private theorem paint_fst (xs : List Pair) (z : Bool) :
    (paint xs z).map Prod.fst = xs := by simp [paint, Function.comp_def]

theorem polarized_fst (q r : ℕ) (z : Bool) : (polarized q r z).map Prod.fst = block q r := by
  simp [polarized, block]

private theorem paint_mass (xs ys : List Pair) (z w : Bool)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, meet x y = true) :
    mass (paint xs z) (paint ys w) = xs.length * (ys.length * diff z w) := by
  simp only [mass, paint, tally_map]
  rw [tally_congr (g := fun _ => tally ys (fun _ => diff z w))]
  · simp
  · intro x hx
    apply tally_congr
    intro y hy
    simp [crossing, h x hx y hy]

theorem polarized_mass (q r : ℕ) (z : Bool) :
    mass (polarized q r z) (polarized q r z) = 2 * cost q := by
  let a := List.replicate q (bar q r false)
  let b := List.replicate q (bar q r true)
  let c := points q r false
  let d := points q r true
  have ha : (paint a z).map Prod.fst = List.replicate q (bar q r false) := paint_fst _ _
  have hb : (paint b (!z)).map Prod.fst = List.replicate q (bar q r true) := paint_fst _ _
  have hc : (paint c (!z)).map Prod.fst = points q r false := paint_fst _ _
  have hd : (paint d z).map Prod.fst = points q r true := paint_fst _ _
  have hm : ∀ x ∈ a, ∀ y ∈ b, meet x y = true := by
    intro x hx y hy
    rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
    simp [bar, meet, center]
    omega
  have own (s : Bool) : ∀ x ∈ List.replicate q (bar q r s), ∀ y ∈ points q r s,
      meet x y = true := by
    intro x hx y hy
    exact bar_points (paint_fst _ z) (paint_fst _ z) (x, z) (List.mem_map_of_mem hx)
      (y, z) (List.mem_map_of_mem hy)
  have zero (xs : List Pair) (u : Bool) : mass (paint xs u) (paint xs u) = 0 := by
    have := same_color (paint xs u) (paint xs u) u
    simpa [uniform] using this
  rw [polarized, internal ha hb hc hd, mass_union, zero, zero, paint_mass a b _ _ hm,
    paint_mass _ _ _ _ (own false), paint_mass _ _ _ _ (own true)]
  cases z <;> simp [cost, a, b, points, diff] <;> ring

theorem normalize {q r : ℕ} {xs : List Colored} (hx : xs.map Prod.fst = block q r)
    (ys : List Colored) (hq : q = scale ys.length) :
    ∃ z, mass xs xs + 2 * mass xs ys ≤ 2 * (cost q + mass (polarized q r z) ys) := by
  rw [block] at hx
  obtain ⟨abc, d, rfl, habc, hd⟩ := List.map_eq_append_iff.mp hx
  obtain ⟨ab, c, rfl, hab, hc⟩ := List.map_eq_append_iff.mp habc
  obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.mp hab
  have la : a.length = q := by simpa using congrArg List.length ha
  have lb : b.length = q := by simpa using congrArg List.length hb
  have lc : c.length = pins q := by simpa [points] using congrArg List.length hc
  have ld : d.length = pins q := by simpa [points] using congrArg List.length hd
  obtain ⟨z, hz⟩ := majority a
  obtain ⟨w, hw⟩ := majority b
  rw [la] at hz
  rw [lb] at hw
  have left := side_bound ys hq la lc z hz (bar_points ha hc)
  have right := side_bound ys hq lb ld w hw (bar_points hb hd)
  have aa := same_color a a z
  have bb := same_color b b w
  rw [la] at aa
  rw [lb] at bb
  refine ⟨z, ?_⟩
  rw [internal ha hb hc hd, mass_union]
  simp only [cost, polarized, ← ha, ← hb, ← hc, ← hd, mass_append]
  have cross : mass a b + mass (paint (b.map Prod.fst) w) ys +
      mass (paint (d.map Prod.fst) (!w)) ys ≤
      q * (errors a z + errors b w) + q * q + mass (paint (b.map Prod.fst) (!z)) ys +
      mass (paint (d.map Prod.fst) z) ys := by
    by_cases he : w = z
    · subst w
      have h := same_color a b z
      rw [la, lb] at h
      have l := mass_le (paint (b.map Prod.fst) z) ys
      have u := mass_le (paint (d.map Prod.fst) (!z)) ys
      simp only [paint, List.length_map, lb, ld] at l u ⊢
      have big : 9 * ys.length ≤ q := by unfold scale at hq; omega
      have hbig : q * ys.length + pins q * ys.length ≤ q * q := by
        unfold pins
        linarith only [Nat.mul_le_mul_left q big]
      rw [Nat.mul_add, Nat.mul_comm q (errors a z), Nat.mul_comm q (errors b z)]
      omega
    · have e : w = !z := by cases z <;> cases w <;> simp_all
      rw [e, Bool.not_not]
      have h := mass_le a b
      rw [la, lb] at h
      omega
  linarith only [left, right, aa, bb, cross]

/-- Profit of one colored link at a position. -/
def profit (q r : ℕ) (z : Bool) (l : Colored) : ℕ :=
  if r = l.1.1 then q + pins q * diff z l.2
  else if r = l.1.2 then q + pins q * diff (!z) l.2
  else if l.1.1 < r ∧ r < l.1.2 then q + pins q else 0

private theorem one_link (xs : List Pair) (z w : Bool) (e : Pair) (P : Prop) [Decidable P]
    (h : ∀ x ∈ xs, meet x e = true ↔ P) :
    mass (paint xs z) [(e, w)] = if P then xs.length * diff z w else 0 := by
  simp only [mass, paint, tally_map, tally_cons, tally_nil, Nat.add_zero]
  rw [tally_congr (g := fun _ => if P then diff z w else 0)]
  · split <;> simp
  · intro x hx
    simp only [crossing, h x hx]

private theorem order (q i r : ℕ) :
    (i < r → center q i + pins q < start q r) ∧
    (r < i → center q r + pins q < start q i) ∧
    (i = r → center q i = center q r) :=
  ⟨start_mono q, start_mono q, fun e => by rw [e]⟩

private theorem bar_link (q r : ℕ) (s z w : Bool) (a b : ℕ) :
    mass (paint (List.replicate q (bar q r s)) z) [(bridge q (a, b), w)] =
      if a ≤ r ∧ r ≤ b then q * diff z w else 0 := by
  rw [one_link _ _ _ _ (a ≤ r ∧ r ≤ b), List.length_replicate]
  intro x hx
  rw [(List.mem_replicate.mp hx).2]
  have ha := order q a r
  have hb := order q b r
  cases s <;> simp only [bar, bridge, center, meet, decide_eq_true_eq, Bool.false_eq_true,
    ↓reduceIte] at * <;> omega

private theorem point_link (q r : ℕ) (s z w : Bool) (a b : ℕ) :
    mass (paint (points q r s) z) [(bridge q (a, b), w)] =
      if (if s then a ≤ r ∧ r < b else a < r ∧ r ≤ b) then pins q * diff z w else 0 := by
  rw [one_link _ _ _ _ (if s then a ≤ r ∧ r < b else a < r ∧ r ≤ b)]
  · simp [points]
  intro x hx
  have hp := point_pos (xs := paint (points q r s) z) (paint_fst _ _) (x := (x, z))
    (List.mem_map_of_mem hx)
  have ha := order q a r
  have hb := order q b r
  rw [meet, decide_eq_true_eq]
  cases s <;> simp only [bridge, center, Bool.false_eq_true, ↓reduceIte] at * <;> omega

theorem profit_eq (q r : ℕ) (z : Bool) (l : Colored) (h : l.1.1 < l.1.2) :
    mass (polarized q r z) [(bridge q l.1, l.2)] = profit q r z l := by
  obtain ⟨⟨a, b⟩, w⟩ := l
  change a < b at h
  simp only [polarized, mass_append, bar_link, point_link, profit, Bool.false_eq_true, ↓reduceIte]
  have eq : diff z w + diff (!z) w = 1 := by cases z <;> cases w <;> rfl
  have e1 := congrArg (q * ·) eq
  have e2 := congrArg (pins q * ·) eq
  rw [Nat.mul_add, Nat.mul_one] at e1 e2
  split_ifs <;> omega

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc.Gadget
