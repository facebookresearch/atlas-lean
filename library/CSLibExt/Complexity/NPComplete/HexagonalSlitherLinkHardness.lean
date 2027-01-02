/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HexagonalSlitherLinkDefs
import CSLibExt.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.Perm.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Hexagonal Slither Link and exact hitting sets

Color the faces on the two sides of the loop differently. A clue counts the neighbors of the
opposite color. Give each entry of the input family a column and each set a row. Only the
first column of each label represents a choice. At an incidence the two horizontal port
bits and the vertical choice bit must sum to one. Elsewhere only the horizontal bits must
sum to one. Consecutive ports have opposite colors, so the horizontal signal changes exactly
once per row. To turn a satisfying coloring into a single cycle, connect the inside faces
along the top row and the outside faces along the bottom.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HexagonalSlitherLink

/-! ### Clues as equations on face colors -/

/-- The number of neighbors of color one determines the clue given the center color. -/
private def Fits (code : ℕ) (center : Bool) (total : ℕ) : Prop :=
  code = 0 ∨ total + 2 * (code - 1) * center.toNat = code - 1 + 6 * center.toNat

private theorem fits_iff (code : ℕ) (c a b d e f g : Bool) :
    Fits code c (a.toNat + b.toNat + d.toNat + e.toNat + f.toNat + g.toNat) ↔
      (0 < code → (a ^^ c).toNat + (b ^^ c).toNat + (d ^^ c).toNat +
        (e ^^ c).toNat + (f ^^ c).toNat + (g ^^ c).toNat + 1 = code) := by
  have comp (x : Bool) : (x ^^ true).toNat + x.toNat = 1 := by cases x <;> rfl
  have := comp a
  have := comp b
  have := comp d
  have := comp e
  have := comp f
  have := comp g
  cases c <;> simp only [Fits, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one,
    Bool.xor_false] <;> omega

private theorem fits_flip (code : ℕ) (c a b d e f g : Bool) :
    Fits code (!c) ((!a).toNat + (!b).toNat + (!d).toNat + (!e).toNat + (!f).toNat +
      (!g).toNat) ↔ Fits code c (a.toNat + b.toNat + d.toNat + e.toNat + f.toNat + g.toNat) := by
  simp only [fits_iff, Bool.not_xor_not]

/-! ### The two data tiles

The two outside columns have color zero. The three intervening columns, read one row at a
time, have their middle hexagon half a step higher than the other two. In particular, the
clue at the middle looks at both outer entries of the preceding row. Row zero and row twelve
are shared with the next tiles. Only rows one through eleven carry clues.
-/

private abbrev Row (α : Type) := α × α × α

/-- Code zero is blank. In the second array the two horizontal signals pass without a hit. -/
private def tiles (hit : Bool) : List (Row ℕ) :=
  if hit then
    [(0, 0, 0), (3, 0, 5), (0, 4, 5), (4, 0, 5), (4, 0, 0), (0, 2, 0),
      (5, 3, 5), (5, 3, 0), (0, 0, 4), (0, 3, 4), (5, 0, 0), (5, 4, 3)]
  else
    [(0, 0, 0), (3, 0, 5), (0, 4, 5), (4, 0, 4), (4, 0, 0), (0, 0, 4),
      (4, 3, 4), (4, 3, 0), (0, 0, 5), (5, 3, 0), (5, 0, 0), (5, 4, 3)]

private def tileCode (hit : Bool) (r : ℕ) := (tiles hit).getD r (0, 0, 0)

private def fitsB (k : ℕ) (b : Bool) (s : ℕ) : Bool :=
  k == 0 || s + 2 * (k - 1) * b.toNat == k - 1 + 6 * b.toNat

private theorem fitsB_iff (k : ℕ) (b : Bool) (s : ℕ) : fitsB k b s = true ↔ Fits k b s := by
  simp [fitsB, Fits]

private def checkRow (hit : Bool) (r : ℕ) (u v w : Row Bool) : Bool :=
  let k := tileCode hit r
  (r != 1 || (!u.1 && !v.1 && !w.1)) &&
    (r != 11 || (!u.2.2 && !v.2.2 && !w.2.2)) &&
    fitsB k.1 v.1 (u.1.toNat + w.1.toNat + v.2.1.toNat + w.2.1.toNat) &&
    fitsB k.2.1 v.2.1 (u.2.1.toNat + w.2.1.toNat + u.1.toNat + v.1.toNat +
      u.2.2.toNat + v.2.2.toNat) &&
    fitsB k.2.2 v.2.2 (u.2.2.toNat + w.2.2.toNat + v.2.1.toNat + w.2.1.toNat)

private def rows : List (Row Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
    (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

private theorem mem_rows (a : Row Bool) : a ∈ rows := by
  rcases a with ⟨_ | _, _ | _, _ | _⟩ <;> decide

/-- Try the eight choices for the next row, stopping at the first violated clue. Keep the two
horizontal port colors once their rows have been reached. -/
private def scan (hit top : Bool) : ℕ → ℕ → Row Bool → Row Bool → Bool → Bool → Bool
  | 0, _, _, v, left, right =>
    v.1 == top && left.toNat + right.toNat + (hit && !top).toNat == 1
  | n + 1, r, u, v, left, right => rows.all fun w =>
    !checkRow hit r u v w || scan hit top n (r + 1) v w
      (if r < 3 then w.1 else left) (if r < 9 then w.2.2 else right)

-- Evaluate the pruned search over both eleven-row tiles in the kernel.
private theorem scan_tiles (hit : Bool) :
    (rows.all fun u => rows.all fun v => scan hit u.2.2 11 1 u v v.1 v.2.2) = true := by
  cases hit <;> decide +kernel

private theorem tile_sound (hit : Bool) (f : ℕ → Row Bool)
    (hc : ∀ r, 1 ≤ r → r ≤ 11 → checkRow hit r (f (r - 1)) (f r) (f (r + 1)) = true) :
    (f 12).1 = (f 0).2.2 ∧
      (f 3).1.toNat + (f 9).2.2.toNat + (hit && !(f 0).2.2).toNat = 1 := by
  have go (n r : ℕ) (hr : 1 ≤ r) (hn : n + r = 12)
      (h : scan hit (f 0).2.2 n r (f (r - 1)) (f r) (f (min r 3)).1
        (f (min r 9)).2.2 = true) :
      (f 12).1 = (f 0).2.2 ∧
        (f 3).1.toNat + (f 9).2.2.toNat + (hit && !(f 0).2.2).toNat = 1 := by
    induction n generalizing r with
    | zero =>
      have : r = 12 := by omega
      subst r
      simpa [scan] using h
    | succ n ih =>
      rw [scan] at h
      have hw := List.all_eq_true.mp h (f (r + 1)) (mem_rows _)
      simp only [hc r hr (by omega), Bool.not_true, Bool.false_or] at hw
      apply ih (r + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel, show min (r + 1) 3 = (if r < 3 then r + 1 else min r 3) by
        split <;> omega, show min (r + 1) 9 = (if r < 9 then r + 1 else min r 9) by
        split <;> omega]
      split_ifs at hw ⊢ <;> exact hw
  exact go 11 1 (by decide) rfl (List.all_eq_true.mp
    (List.all_eq_true.mp (scan_tiles hit) (f 0) (mem_rows _)) (f 1) (mem_rows _))

/-- A coloring of the tile. Here `x` and `z` are the horizontal port colors in reading order,
and `y` is the vertical choice. At a hit `x + y + z = 1`, otherwise `x + z = 1`. -/
private def paint (hit x y z : Bool) (r : ℕ) : Row Bool :=
  let a := [false, false, false, x, true, !x, if hit then x else y,
    if hit then !x else x, if hit then x else !y, y, !y, y, !y]
  let b := [!y, y, !y, y, if hit then !y else y, if hit then !z else x,
    if hit then z else !y, if hit then !z else z, if hit then true else x, z, false, false, false]
  (a.getD r false, true, b.getD r false)

private theorem tile_complete (hit x y z : Bool)
    (h : x.toNat + z.toNat + (hit && y).toNat = 1) :
    ∀ i : Fin 11, checkRow hit (i.val + 1) (paint hit x y z i.val)
      (paint hit x y z (i.val + 1)) (paint hit x y z (i.val + 2)) = true := by
  revert h x y z hit
  decide +kernel

/-! ### Connecting successive horizontal ports

A connector has two outer columns of one color and a middle column of the opposite color.
The gaps between them change color at the ports. All connectors below are described with
ports high in the strip. Reflection in the horizontal axis gives the other orientation.
-/

private abbrev Col := ℕ → Bool

private def ringB (k : ℕ) (c a b d e f g : Bool) : Bool :=
  fitsB k c (a.toNat + b.toNat + d.toNat + e.toNat + f.toNat + g.toNat)

private def evenAt (k : ℕ) (l c d : Col) (r : ℕ) : Bool :=
  ringB k (c r) (c (r - 1)) (c (r + 1)) (l (r - 1)) (l r) (d (r - 1)) (d r)

private def oddAt (k : ℕ) (l c d : Col) (r : ℕ) : Bool :=
  ringB k (c r) (c (r - 1)) (c (r + 1)) (l r) (l (r + 1)) (d r) (d (r + 1))

private theorem ring_zero (x a b c d e f : Bool) :
    ringB 1 x a b c d e f = true → a = x ∧ b = x ∧ c = x ∧ d = x ∧ e = x ∧ f = x := by
  revert x a b c d e f
  decide +kernel

private theorem ring_swap (k : ℕ) (x a b c d e f : Bool) :
    ringB k x a b c d e f = ringB k x a b e f c d := by
  unfold ringB
  congr 1
  omega

private theorem ring_reverse (k : ℕ) (x a b c d e f : Bool) :
    ringB k x a b c d e f = ringB k x b a d c f e := by
  unfold ringB
  congr 1
  omega

private def outerCode (edge : Bool) (r : ℕ) : ℕ :=
  if r < 3 then 1 else if r = 3 then (if edge then 1 else 2) else 0

private def innerCode (r : ℕ) : ℕ :=
  if r = 1 then 3 else if r = 3 then 4 else if 5 ≤ r ∧ r < 12 then 3 else 0

private def axisCode (r : ℕ) : ℕ :=
  if r = 2 then 5 else if r = 4 then 2 else if 5 ≤ r then 1 else 0

private def Strip (P : ℕ → Bool) : Prop := ∀ r, 1 ≤ r → r ≤ 12 → P r = true

private structure Half (edge : Bool) (a b c d : Col) : Prop where
  outer : Strip fun r => evenAt (outerCode edge r) a b c r
  inner : Strip fun r => oddAt (innerCode r) b c d r

private structure Join (start stop : Bool) (a b c d e f g : Col) : Prop where
  left : Half start a b c d
  axis : Strip fun r => evenAt (axisCode r) c d e r
  right : Half stop g f e d

private theorem pin (x y z : Bool) (h : ringB 3 x x x x x y z = true) :
    y = (!x) ∧ z = (!x) := by
  revert x y z
  decide

private theorem anchor {edge : Bool} {a b c d : Col} (h : Half edge a b c d) :
    b 0 = b 1 ∧ b 2 = b 1 ∧ b 3 = b 1 ∧ a 0 = b 1 ∧ a 1 = b 1 ∧ a 2 = b 1 ∧
    c 0 = b 1 ∧ c 1 = b 1 ∧ c 2 = b 1 ∧ d 1 = (!b 1) ∧ d 2 = (!b 1) := by
  obtain ⟨h0, h2, ha0, ha1, hc0, hc1⟩ := ring_zero (b 1) (b 0) (b 2) (a 0) (a 1) (c 0) (c 1)
    (h.outer 1 (by decide) (by decide))
  have h' := ring_zero (b 2) (b 1) (b 3) (a 1) (a 2) (c 1) (c 2)
    (h.outer 2 (by decide) (by decide))
  rw [h2] at h'
  obtain ⟨_, h3, _, ha2, _, hc2⟩ := h'
  have hi : ringB 3 (c 1) (c 0) (c 2) (b 1) (b 2) (d 1) (d 2) = true :=
    h.inner 1 (by decide) (by decide)
  rw [hc0, hc1, hc2, h2] at hi
  exact ⟨h0, h2, h3, ha0, ha1, ha2, hc0, hc1, hc2, pin _ _ _ hi⟩

private theorem centered {c d e : Col} (h : Strip fun r => evenAt (axisCode r) c d e r)
    (i : ℕ) (hi : 4 ≤ i) (hj : i ≤ 12) : d i = d 4 ∧ c i = d 4 ∧ e i = d 4 := by
  have step (r : ℕ) (h₁ : 5 ≤ r) (h₂ : r ≤ 12) :
      d (r - 1) = d r ∧ d (r + 1) = d r ∧ c (r - 1) = d r ∧ c r = d r ∧
        e (r - 1) = d r ∧ e r = d r := by
    have hh := h r (by omega) h₂
    dsimp only at hh
    rw [show axisCode r = 1 by simp [axisCode, show r ≠ 2 by omega, show r ≠ 4 by omega, h₁]] at hh
    exact ring_zero _ _ _ _ _ _ _ hh
  induction i, hi using Nat.le_induction with
  | base =>
    obtain ⟨hd, _, hc, _, he, _⟩ := step 5 (by decide) (by decide)
    exact ⟨rfl, hc.trans hd.symm, he.trans hd.symm⟩
  | succ i hi ih =>
    obtain ⟨hd, _, _, hc, _, he⟩ := step (i + 1) (by omega) hj
    have eq := hd.symm.trans (ih (by omega)).1
    exact ⟨eq, hc.trans eq, he.trans eq⟩

private def Side (edge : Bool) (a b c : Col) (t : Bool) : Prop :=
  (∀ r, 1 ≤ r → r ≤ 12 → b r = t) ∧ (∀ r, r ≤ 2 → a r = t) ∧
    (if edge then c 3 = t else a 3 = (!c 3))

private theorem side_sound {edge : Bool} {a b c d : Col} (h : Half edge a b c d)
    (hd : d 3 = (!b 1)) (hc : ∀ r, 4 ≤ r → r ≤ 12 → d r = d 4 ∧ c r = d 4) :
    d 4 = (!b 1) ∧ Side edge a b c (b 1) := by
  obtain ⟨_, h2, h3, ha0, ha1, ha2, _, _, hc2, _⟩ := anchor h
  have hi : ringB 4 (c 3) (c 2) (c 4) (b 3) (b 4) (d 3) (d 4) = true :=
    h.inner 3 (by decide) (by decide)
  rw [hc2, h3, hd, (hc 4 (by decide) (by decide)).2] at hi
  have force : ∀ w x y z : Bool, ringB 4 w x y x z (!x) y = true → y = (!x) ∧ z = x := by
    decide
  obtain ⟨h4, hb4⟩ := force _ _ _ _ hi
  refine ⟨h4, ?_, ?_, ?_⟩
  · intro r hr hu
    by_cases hr4 : r ≤ 4
    · obtain rfl | rfl | rfl | rfl : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      exacts [rfl, h2, h3, hb4]
    let i := min r 11
    have lo : 5 ≤ i := by omega
    have hh := h.inner i (by omega) (by omega)
    dsimp only at hh
    rw [show innerCode i = 3 by simp [innerCode, show i ≠ 1 by omega, show i ≠ 3 by omega,
      lo, show i < 12 by omega], oddAt, ring_swap, (hc i (by omega) (by omega)).2,
      (hc (i - 1) (by omega) (by omega)).2, (hc (i + 1) (by omega) (by omega)).2,
      (hc i (by omega) (by omega)).1, (hc (i + 1) (by omega) (by omega)).1] at hh
    have hp := pin _ _ _ hh
    rw [h4, Bool.not_not] at hp
    rcases show r = i ∨ r = i + 1 by omega with he | he <;> rw [he] <;> tauto
  · intro r hr
    obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    exacts [ha0, ha1, ha2]
  · have hp : ringB (if edge then 1 else 2) (b 3) (b 2) (b 4) (a 2) (a 3) (c 2) (c 3) =
        true := h.outer 3 (by decide) (by decide)
    rw [h2, h3, hb4, ha2, hc2] at hp
    have port : ∀ (s x y z : Bool), ringB (if s then 1 else 2) x x x x y x z = true →
        (if s then z = x else y = (!z)) := by decide
    exact port _ _ _ _ hp

private theorem join_sound {start stop : Bool} {a b c d e f g : Col}
    (h : Join start stop a b c d e f g) :
    Side start a b c (b 1) ∧ Side stop g f e (b 1) ∧ c 0 = b 1 ∧ c 12 = (!b 1) ∧
      c 3 = (!e 3) := by
  obtain ⟨_, _, _, _, _, _, hc0, hc1, hc2, hd1, hd2⟩ := anchor h.left
  obtain ⟨_, _, _, _, _, _, _, he1, he2, h₁, _⟩ := anchor h.right
  have hf : f 1 = b 1 := by simpa using congrArg Bool.not (h₁.symm.trans hd1)
  have hh : ringB 5 (d 2) (d 1) (d 3) (c 1) (c 2) (e 1) (e 2) = true :=
    h.axis 2 (by decide) (by decide)
  rw [hd1, hd2, hc1, hc2, he1, he2, hf] at hh
  have force : ∀ (x y : Bool), ringB 5 (!x) (!x) y x x x x = true → y = (!x) := by decide
  have hd3 := force _ _ hh
  have cc := centered h.axis
  obtain ⟨hd4, hl⟩ := side_sound h.left hd3 fun r lo hi =>
    ⟨(cc r lo hi).1, (cc r lo hi).2.1⟩
  have hr := (side_sound h.right (by rw [hf, hd3]) fun r lo hi =>
    ⟨(cc r lo hi).1, (cc r lo hi).2.2⟩).2
  rw [hf] at hr
  refine ⟨hl, hr, hc0, (cc 12 (by decide) (by decide)).2.1.trans hd4, ?_⟩
  have hp : ringB 2 (d 4) (d 3) (d 5) (c 3) (c 4) (e 3) (e 4) = true :=
    h.axis 4 (by decide) (by decide)
  obtain ⟨_, h4, h4'⟩ := cc 4 (by decide) (by decide)
  rw [h4, h4', (cc 5 (by decide) (by decide)).1, hd3, hd4] at hp
  have port : ∀ (t x y : Bool), ringB 2 t t t x t y t = true → x = (!y) := by decide
  exact port _ _ _ hp

private def DataTile (hit : Bool) (a b c d e : Col) : Prop :=
  ∀ r, 1 ≤ r → r ≤ 11 →
    oddAt (tileCode hit r).1 a b c r = true ∧
    evenAt (tileCode hit r).2.1 b c d r = true ∧
    oddAt (tileCode hit r).2.2 c d e r = true

private def Wall (a b : Col) (x : Bool) : Prop :=
  (∀ r, 1 ≤ r → r ≤ 12 → a r = x) ∧ ∀ r, r ≤ 2 → b r = x

private theorem data_align {hit x y : Bool} {a b c d e : Col}
    (h : DataTile hit a b c d e) (l : Wall a b x) (r : ∀ i, 1 ≤ i → i ≤ 12 → e i = y) :
    x = y := by
  have hl : ringB 3 (b 1) (b 0) (b 2) (a 1) (a 2) (c 1) (c 2) = true := by
    cases hit <;> exact (h 1 (by decide) (by decide)).1
  have hr : ringB 5 (d 1) (d 0) (d 2) (c 1) (c 2) (e 1) (e 2) = true := by
    cases hit <;> exact (h 1 (by decide) (by decide)).2.2
  have hm : ringB 4 (c 2) (c 1) (c 3) (b 1) (b 2) (d 1) (d 2) = true := by
    cases hit <;> exact (h 2 (by decide) (by decide)).2.1
  rw [l.2 1 (by decide), l.2 0 (by decide), l.2 2 (by decide),
    l.1 1 (by decide) (by decide), l.1 2 (by decide) (by decide)] at hl
  obtain ⟨h1, h2⟩ := pin _ _ _ hl
  rw [h1, h2, r 1 (by decide) (by decide), r 2 (by decide) (by decide)] at hr
  rw [h1, h2, l.2 1 (by decide), l.2 2 (by decide)] at hm
  have agree : ∀ (s t v w p q : Bool), ringB 5 v w p (!s) (!s) t t = true →
      ringB 4 (!s) (!s) q s s v p = true → s = t := by decide
  exact agree _ _ _ _ _ _ hr hm

private theorem ring_normalize (k : ℕ) (t x a b c d e f : Bool) :
    ringB k (x ^^ t) (a ^^ t) (b ^^ t) (c ^^ t) (d ^^ t) (e ^^ t) (f ^^ t) =
      ringB k x a b c d e f := by
  cases t
  · simp
  · rw [Bool.eq_iff_iff]
    simp only [ringB, fitsB_iff, Bool.xor_true, fits_flip]

private theorem data_sound {hit x : Bool} {a b c d e : Col}
    (h : DataTile hit a b c d e) (l : Wall a b x) (r : Wall (fun i => e (13 - i))
      (fun i => d (12 - i)) x) :
    b 12 = d 0 ∧ (b 3 ^^ x).toNat + (d 9 ^^ x).toNat + (hit && !(d 0 ^^ x)).toNat = 1 := by
  let f (i : ℕ) : Row Bool := (b i ^^ x, c i ^^ x, d i ^^ x)
  suffices hp : ∀ i, 1 ≤ i → i ≤ 11 → checkRow hit i (f (i - 1)) (f i) (f (i + 1)) = true by
    obtain ⟨hv, hh⟩ := tile_sound hit f hp
    exact ⟨Bool.xor_left_inj.mp hv, hh⟩
  intro i lo hi
  obtain ⟨ha, hb, hc⟩ := h i lo hi
  have re (j : ℕ) (hl : 1 ≤ j) (hu : j ≤ 12) : e j = x := by
    simpa only [show 13 - (13 - j) = j by omega] using r.1 (13 - j) (by omega) (by omega)
  have rd (j : ℕ) (hl : 10 ≤ j) (hu : j ≤ 12) : d j = x := by
    simpa only [show 12 - (12 - j) = j by omega] using r.2 (12 - j) (by omega)
  unfold oddAt at ha hc
  unfold evenAt at hb
  rw [← ring_normalize _ x, l.1 i lo (by omega), l.1 (i+1) (by omega) (by omega)] at ha
  rw [← ring_normalize _ x] at hb
  rw [← ring_normalize _ x, re i lo (by omega), re (i+1) (by omega) (by omega)] at hc
  simp only [ringB, Bool.xor_self, Bool.toNat_false, Nat.add_zero] at ha hb hc
  simp only [checkRow, f, Bool.and_eq_true, ha, hb, hc, and_true]
  constructor
  · by_cases he : i = 1
    · subst i
      simp [l.2 0 (by decide), l.2 1 (by decide), l.2 2 (by decide)]
    · simp [he]
  · by_cases he : i = 11
    · subst i
      simp [rd 10 (by decide) (by decide), rd 11 (by decide) (by decide),
        rd 12 (by decide) (by decide)]
    · simp [he]

/-! ### Face colors and closed edge lists

Take parity along the vertical ray from a face towards the top of the board. For a closed
edge list, the two colors at either side of an edge differ exactly when it occurs an odd
number of times. We use the same calculation for a cycle and for the concatenated boundaries
of all the faces colored one; the latter list can have repeated edges.
-/

private abbrev Point := ℕ × ℕ
private abbrev Edge := Sym2 Point
private abbrev Colors := ℕ → Col

private def hor (x y : ℕ) : Edge := s((x, y), (x + 1, y))
private def vert (x y : ℕ) : Edge := s((x, y), (x, y + 1))

private def parity (L : List Edge) (p : Edge → Bool) : Bool :=
  L.foldr (fun e t => p e ^^ t) false

private def used (L : List Edge) (e : Edge) := parity L (fun a => decide (a = e))

private def cut (p : Point → Bool) : Edge → Bool :=
  Sym2.lift ⟨fun a b => p a ^^ p b, fun _ _ => Bool.xor_comm _ _⟩

private def ray (x y : ℕ) : Edge → Bool :=
  Sym2.lift ⟨fun a b => decide (min a.1 b.1 = x ∧ a.1 ≠ b.1 ∧ a.2 ≤ y ∧ b.2 ≤ y), by
    intro a b
    simp only [min_comm a.1 b.1, ne_comm (a := a.1) (b := b.1), and_comm (a := a.2 ≤ y)]⟩

private def color (L : List Edge) (x r : ℕ) := parity L (ray x (2 * r + x % 2))

private def Closed (L : List Edge) := ∀ p, parity L (cut p) = false

private def Grid (L : List Edge) := ∀ e ∈ L,
  (∃ x y, e = hor x y ∧ y % 2 = x % 2) ∨ ∃ x y, e = vert x y

private theorem parity_cons (p : Edge → Bool) (e : Edge) (L : List Edge) :
    parity (e :: L) p = (p e ^^ parity L p) := rfl

private theorem parity_append (p : Edge → Bool) (L M : List Edge) :
    parity (L ++ M) p = (parity L p ^^ parity M p) := by
  induction L with
  | nil => simp [parity]
  | cons e L ih => rw [List.cons_append, parity_cons, ih, parity_cons, Bool.xor_assoc]

private theorem parity_congr {L : List Edge} {p q : Edge → Bool}
    (h : ∀ e ∈ L, p e = q e) : parity L p = parity L q := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [parity_cons, parity_cons, h e (by simp), ih (fun a ha => h a (by simp [ha]))]

private theorem parity_xor (L : List Edge) (p q : Edge → Bool) :
    parity L (fun e => p e ^^ q e) = (parity L p ^^ parity L q) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [parity_cons, ih, parity_cons, parity_cons]
    exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)))
      _ _ _ _

private theorem used_mem {e : Edge} {L : List Edge} (h : used L e = true) : e ∈ L := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    by_cases ha : a = e
    · simp [ha]
    · apply List.mem_cons_of_mem
      exact ih (by simpa [used, parity_cons, ha] using h)

private theorem used_nodup {L : List Edge} (h : L.Nodup) (e : Edge) :
    used L e = decide (e ∈ L) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    change (decide (a = e) ^^ used L e) = _
    rw [ih hl]
    by_cases he : a = e
    · subst e; simp [ha]
    · simp [he, Ne.symm he]

private theorem ray_hor (x y a b : ℕ) :
    ray x y (hor a b) = decide (a = x ∧ b ≤ y) := by
  simp [ray, hor]

private theorem ray_vert (x y a b : ℕ) : ray x y (vert a b) = false := by
  simp [ray, vert]

private theorem grid_sides (x r : ℕ) : Grid (sides x r) := by
  intro e he
  let y := 2 * r + x % 2
  change e ∈ [hor x y, vert (x + 1) y, vert (x + 1) (y + 1), s((x+1,y+2),(x,y+2)),
    s((x,y+2),(x,y+1)), s((x,y+1),(x,y))] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨_, _, rfl, by dsimp [y]; omega⟩
  · exact .inr ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl ⟨x, y + 2, Sym2.eq_swap, by dsimp [y]; omega⟩
  · exact .inr ⟨x, y + 1, Sym2.eq_swap⟩
  · exact .inr ⟨x, y, Sym2.eq_swap⟩

private theorem walk_closed {G : SimpleGraph Point} {u : Point} (w : G.Walk u u) :
    Closed w.edges := by
  intro p
  have eq {v z : Point} (q : G.Walk v z) : parity q.edges (cut p) = (p v ^^ p z) := by
    induction q with
    | nil => simp [parity]
    | @cons a b c h q ih =>
      rw [SimpleGraph.Walk.edges_cons, parity_cons, ih]
      change ((p a ^^ p b) ^^ (p b ^^ p c)) = _
      simp [← Bool.xor_assoc]
  simp [eq]

private theorem walk_grid {i : HexagonalSlitherLinkInstance} {u : Point} (w : (Graph i).Walk u u) :
    Grid w.edges := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨_, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp (w.adj_of_mem_edges he)
    · obtain ⟨x, _, r, _, hs⟩ := h
      exact grid_sides x r _ hs
    · obtain ⟨x, _, r, _, hs⟩ := h
      rw [Sym2.eq_swap]
      exact grid_sides x r _ hs

private theorem xor_true_iff (x y : Bool) : (x ^^ y) = true ↔ (x = true ↔ ¬ y = true) := by
  decide +revert

private theorem horizontal {L : List Edge} (hl : Grid L) (x r : ℕ) :
    used L (hor x (2 * r + x % 2)) =
      (color L x r ^^ (if r = 0 then false else color L x (r - 1))) := by
  unfold color used
  by_cases hr : r = 0
  · subst r
    rw [ite_eq_left rfl, Bool.xor_false]
    apply parity_congr
    intro e he
    rcases hl _ he with ⟨a, b, rfl, hb⟩ | ⟨a, b, rfl⟩
    · rw [ray_hor]
      simp only [hor, Sym2.eq_iff, Prod.mk.injEq, decide_eq_decide]
      omega
    · rw [ray_vert]
      simp only [vert, hor, Sym2.eq_iff, Prod.mk.injEq, decide_eq_false_iff_not]
      omega
  rw [ite_eq_right hr, ← parity_xor]
  apply parity_congr
  intro e he
  rcases hl _ he with ⟨a, b, rfl, hb⟩ | ⟨a, b, rfl⟩
  · rw [ray_hor, ray_hor, Bool.eq_iff_iff]
    simp only [hor, Sym2.eq_iff, Prod.mk.injEq, decide_eq_true_eq, xor_true_iff]
    omega
  · rw [ray_vert, ray_vert]
    simp only [vert, hor, Sym2.eq_iff, Prod.mk.injEq, Bool.xor_false, decide_eq_false_iff_not]
    omega

private theorem ray_color {L : List Edge} (hl : Grid L) {x r y : ℕ}
    (lo : 2 * r + x % 2 ≤ y) (hi : y < 2 * r + x % 2 + 2) :
    parity L (ray x y) = color L x r := by
  apply parity_congr
  intro e he
  rcases hl _ he with ⟨a, b, rfl, hb⟩ | ⟨a, b, rfl⟩
  · rw [ray_hor, ray_hor, decide_eq_decide]; omega
  · rw [ray_vert, ray_vert]

private theorem vertical {L : List Edge} (hl : Grid L) (hc : Closed L) (x y : ℕ) :
    used L (vert (x + 1) y) = (parity L (ray x y) ^^ parity L (ray (x + 1) y)) := by
  let p : Point → Bool := fun a => decide (a.1 = x + 1 ∧ a.2 ≤ y)
  have eq : parity L (cut p) =
      parity L (fun e => decide (e = vert (x + 1) y) ^^ (ray x y e ^^ ray (x + 1) y e)) := by
    apply parity_congr
    intro e he
    rcases hl _ he with ⟨a, b, rfl, _⟩ | ⟨a, b, rfl⟩
    · rw [ray_hor, ray_hor, Bool.eq_iff_iff]
      simp only [hor, vert, cut, Sym2.lift_mk, p, xor_true_iff, decide_eq_true_eq, Sym2.eq_iff,
        Prod.mk.injEq]
      omega
    · rw [ray_vert, ray_vert, Bool.eq_iff_iff]
      simp only [vert, cut, Sym2.lift_mk, p, Bool.xor_false, xor_true_iff, decide_eq_true_eq,
        Sym2.eq_iff, Prod.mk.injEq]
      omega
  rw [hc, parity_xor, parity_xor] at eq
  exact (by decide : ∀ a b : Bool, false = (a ^^ b) → a = b) _ _ eq

private theorem across {L : List Edge} (hl : Grid L) (hc : Closed L) (x r : ℕ) :
    used L (vert (x + 1) (2 * r + 1)) = (color L x r ^^ color L (x + 1) r) := by
  rw [vertical hl hc, ray_color (r := r) hl (by omega) (by omega),
    ray_color (r := r) hl (by omega) (by omega)]

private def faceCheck (f : Colors) (k x r : ℕ) : Bool :=
  if x % 2 = 0 then evenAt k (f (x - 1)) (f x) (f (x + 1)) r
  else oddAt k (f (x - 1)) (f x) (f (x + 1)) r

private theorem sides_form (x r : ℕ) : sides x r =
    let y := 2 * r + x % 2
    [hor x y, vert (x + 1) y, vert (x + 1) (y + 1), hor x (y + 2), vert x (y + 1), vert x y] := by
  simp only [sides, hor, vert]
  rw [Sym2.eq_swap (a := (x + 1, 2 * r + x % 2 + 2)) (b := (x, 2 * r + x % 2 + 2)),
    Sym2.eq_swap (a := (x, 2 * r + x % 2 + 2)) (b := (x, 2 * r + x % 2 + 1)),
    Sym2.eq_swap (a := (x, 2 * r + x % 2 + 1)) (b := (x, 2 * r + x % 2))]

private theorem count_sides {L : List Edge} (hl : Grid L) (hc : Closed L) (hn : L.Nodup)
    (k x r : ℕ) (hx : 0 < x) (hr : 0 < r) :
    faceCheck (color L) k x r = true ↔
      (0 < k → (sides x r).countP (· ∈ L) + 1 = k) := by
  let y := 2 * r + x % 2
  let a := r - 1 + x % 2
  let b := r + x % 2
  have left (j z : ℕ) (lo : 2 * j + (x - 1) % 2 ≤ z) (hi : z < 2 * j + (x - 1) % 2 + 2)
      (lo' : y ≤ z) (hi' : z < y + 2) :
      used L (vert x z) = (color L (x - 1) j ^^ color L x r) := by
    have hv := vertical hl hc (x - 1) z
    rw [Nat.sub_add_cancel hx, ray_color hl lo hi, ray_color hl lo' hi'] at hv
    exact hv
  have right (j z : ℕ) (lo : 2 * j + (x + 1) % 2 ≤ z) (hi : z < 2 * j + (x + 1) % 2 + 2)
      (lo' : y ≤ z) (hi' : z < y + 2) :
      used L (vert (x + 1) z) = (color L (x + 1) j ^^ color L x r) := by
    rw [vertical hl hc, ray_color hl lo' hi', ray_color hl lo hi, Bool.xor_comm]
  have bot : used L (hor x (y + 2)) = (color L x (r + 1) ^^ color L x r) := by
    rw [show y + 2 = 2 * (r + 1) + x % 2 by omega, horizontal hl, ite_eq_right (by omega),
      Nat.add_sub_cancel]
  have top : used L (hor x y) = (color L x (r - 1) ^^ color L x r) := by
    rw [show y = 2 * r + x % 2 from rfl, horizontal hl, ite_eq_right (by omega), Bool.xor_comm]
  have ll := left a y (by omega) (by omega) le_rfl (by omega)
  have lr := left b (y + 1) (by omega) (by omega) (by omega) (by omega)
  have rl := right a y (by omega) (by omega) le_rfl (by omega)
  have rr := right b (y + 1) (by omega) (by omega) (by omega) (by omega)
  rw [sides_form]
  change _ ↔ (0 < k → [hor x y, vert (x + 1) y, vert (x + 1) (y + 1), hor x (y + 2),
    vert x (y + 1), vert x y].countP (fun e => decide (e ∈ L)) + 1 = k)
  have bit (p : Bool) : (if p then 1 else 0) = p.toNat := by cases p <;> rfl
  simp only [List.countP_cons, List.countP_nil, ← used_nodup hn, top, bot, ll, lr, rl, rr, bit]
  unfold faceCheck
  split
  · rw [show a = r - 1 by omega, show b = r by omega]
    simp only [evenAt, ringB, fitsB_iff, fits_iff]
    omega
  · rw [show a = r by omega, show b = r + 1 by omega]
    simp only [oddAt, ringB, fitsB_iff, fits_iff]
    omega

/-- The boundary is first formed with multiplicities. -/
private def boundary (S : List Point) := S.flatMap fun a => sides a.1 a.2

private theorem sides_closed (x r : ℕ) : Closed (sides x r) := by
  intro p
  simp only [sides, parity_cons, cut, Sym2.lift_mk, show parity [] _ = false from rfl]
  simp [← Bool.xor_assoc]

private theorem boundary_closed (S : List Point) : Closed (boundary S) := by
  intro p
  induction S with
  | nil => rfl
  | cons a S ih =>
    change parity (sides a.1 a.2 ++ boundary S) (cut p) = _
    rw [parity_append, ih, sides_closed]; rfl

private theorem side_color (a b x r : ℕ) : color (sides a b) x r = decide ((a,b) = (x,r)) := by
  unfold color
  rw [sides_form]
  simp only [parity_cons, ray_hor, ray_vert, Bool.false_xor, show parity [] _ = false from rfl,
    Bool.xor_false]
  rw [Bool.eq_iff_iff]
  simp only [xor_true_iff, decide_eq_true_eq, Prod.mk.injEq]
  omega

private theorem boundary_color {S : List Point} (h : S.Nodup) (x r : ℕ) :
    color (boundary S) x r = decide ((x,r) ∈ S) := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    obtain ⟨ha, hS⟩ := List.nodup_cons.mp h
    change parity (sides a.1 a.2 ++ boundary S) _ = _
    rw [parity_append]
    change (color (sides a.1 a.2) x r ^^ color (boundary S) x r) = _
    rw [side_color, ih hS, Prod.mk.eta]
    by_cases he : a = (x,r)
    · subst a; simp [ha]
    · simp [he, Ne.symm he]

private theorem reduce_parity (L : List Edge) :
    ∃ M : List Edge, M.Nodup ∧ M ⊆ L ∧ ∀ p, parity M p = parity L p := by
  induction L with
  | nil => exact ⟨[], by simp, List.Subset.refl _, fun _ => rfl⟩
  | cons e L ih =>
    obtain ⟨M, hM, hs, hp⟩ := ih
    by_cases h : e ∈ M
    · refine ⟨M.erase e, hM.erase _, fun _ h' =>
        List.mem_cons_of_mem _ (hs (List.erase_subset h')), ?_⟩
      intro p
      have erase (A : List Edge) (he : e ∈ A) :
          parity A p = (p e ^^ parity (A.erase e) p) := by
        induction A with
        | nil => contradiction
        | cons a A ih =>
          by_cases h' : a = e
          · subst a; simp [parity_cons]
          · rw [List.erase_cons_tail (by simp [h']), parity_cons, parity_cons,
              ih ((List.mem_cons.mp he).resolve_left (Ne.symm h')), Bool.xor_left_comm]
      rw [parity_cons, ← hp, erase M h, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    · exact ⟨e :: M, List.nodup_cons.mpr ⟨h,hM⟩, List.cons_subset_cons _ hs,
        fun p => by rw [parity_cons, parity_cons, hp]⟩

open SimpleGraph in
private theorem extract_cycle {G : SimpleGraph Point} {L : List Edge}
    (hs : ∀ e ∈ L, e ∈ G.edgeSet) (hc : Closed L) {u v : Point}
    (he : used L s(u, v) = true) :
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ s(u, v) ∈ p.edges ∧ ∀ e ∈ p.edges, used L e = true := by
  classical
  obtain ⟨M, hn, hm, hp⟩ := reduce_parity L
  have mem (e : Edge) : used L e = true ↔ e ∈ M := by
    rw [show used L e = used M e from (hp _).symm, used_nodup hn, decide_eq_true_eq]
  let H : SimpleGraph Point := fromRel fun a b => s(a, b) ∈ M
  have adj (a b : Point) : H.Adj a b ↔ s(a, b) ∈ M := by
    rw [show H = _ from rfl, fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · rwa [Sym2.eq_swap]
    · intro h
      exact ⟨(G.mem_edgeSet.mp (hs _ (hm h))).ne, .inl h⟩
  have reach : (H.deleteEdges {s(u, v)}).Reachable u v := by
    by_contra h
    let R := H.deleteEdges {s(u, v)}
    let f (a : Point) := decide (R.Reachable u a)
    have eq : parity M (cut f) = used M s(u, v) := by
      apply parity_congr
      intro e hem
      induction e using Sym2.ind with
      | _ a b =>
        by_cases heq : s(a, b) = s(u, v)
        · rw [heq]
          change (f u ^^ f v) = decide (s(u, v) = s(u, v))
          have hv : ¬R.Reachable u v := h
          simp [f, hv]
        · have hab : R.Adj a b := deleteEdges_adj.mpr ⟨(adj a b).mpr hem, heq⟩
          have iff : R.Reachable u a ↔ R.Reachable u b :=
            ⟨fun ha => ha.trans hab.reachable, fun hb => hb.trans hab.symm.reachable⟩
          change (f a ^^ f b) = decide (s(a, b) = s(u, v))
          rw [show f a = f b by simp [f, iff], Bool.xor_self, decide_eq_false heq]
    rw [hp, hc, show used M s(u, v) = used L s(u, v) from hp _, he] at eq
    contradiction
  obtain ⟨a, p, hcy, hu⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.mp
    ⟨(adj u v).mpr ((mem _).mp he), reach⟩
  have sub (e : Edge) (h : e ∈ p.edges) : used L e = true := by
    induction e using Sym2.ind with
    | _ b c => exact (mem _).mpr ((adj b c).mp (p.adj_of_mem_edges h))
  have hp' (e : Edge) (h : e ∈ p.edges) := hs e (used_mem (sub e h))
  refine ⟨a, p.transfer G hp', (p.isCycle_transfer hp').mpr hcy, ?_, ?_⟩
  · simpa using hu
  · simpa using sub

/-! ### Why there is just one loop

The top row has color one. Below it the even columns alternate between two fixed colors;
each intervening face touches both. Thus each color class is connected, counting the
exterior as color zero. Instead of using a Jordan curve theorem, we show that any cycle
in the boundary containing the first top edge already has all the prescribed colors.
-/

private structure Comb (w h : ℕ) (f : Colors) : Prop where
  last : w % 4 = 1
  pos : 0 < h
  outside : ∀ x r, w ≤ x ∨ h ≤ r → f x r = false
  top : ∀ x, x < w → f x 0 = true
  rail : ∀ x r, x < w → 0 < r → r < h → x % 2 = 0 → f x r = decide (x % 4 = 0)

private theorem comb_rigid {w h : ℕ} {f g : Colors} (hf : Comb w h f)
    (h0 : g 0 0 = true) (he : g w 0 = false)
    (ha : ∀ x r, f x r = f (x + 1) r → g x r = g (x + 1) r)
    (hd : ∀ x r, f x r = f x (r + 1) → g x r = g x (r + 1)) :
    ∀ x r, x < w → r < h → g x r = f x r := by
  have hw := hf.last
  have top (x : ℕ) (hx : x < w) : g x 0 = true := by
    induction x with
    | zero => exact h0
    | succ x ih =>
      rw [← ha x 0 (by rw [hf.top _ (by omega), hf.top _ hx])]
      exact ih (by omega)
  have ext (r : ℕ) : g w r = false := by
    induction r with
    | zero => exact he
    | succ r ih =>
      rw [← hd w r (by rw [hf.outside _ _ (.inl le_rfl), hf.outside _ _ (.inl le_rfl)]), ih]
  have bot (x : ℕ) (hx : x ≤ w) : g x h = false := by
    induction hx using Nat.decreasingInduction with
    | self => exact ext _
    | of_succ x hx ih =>
      rw [ha x h (by rw [hf.outside _ _ (.inr le_rfl), hf.outside _ _ (.inr le_rfl)]), ih]
  have rail (x r : ℕ) (hx : x < w) (hr : r < h) (hx' : x % 2 = 0) : g x r = f x r := by
    by_cases heq : x % 4 = 0
    · have p (i : ℕ) (hi : i < h) : f x i = true := by
        by_cases hi' : i = 0
        · subst i; exact hf.top x hx
        · rw [hf.rail x i hx (by omega) hi hx', decide_eq_true heq]
      rw [p r hr]
      induction r with
      | zero => exact top _ hx
      | succ r ih => rw [← hd x r (by rw [p _ (by omega), p _ hr]), ih (by omega)]
    · by_cases hr' : r = 0
      · subst r; rw [top _ hx, hf.top _ hx]
      have p (i : ℕ) (hi : 0 < i) : f x i = false := by
        by_cases hi' : i < h
        · rw [hf.rail x i hx hi hi' hx', decide_eq_false heq]
        · exact hf.outside _ _ (.inr (by omega))
      rw [p r (by omega)]
      have le := hr.le
      clear hr
      induction le using Nat.decreasingInduction with
      | self => exact bot _ hx.le
      | of_succ r hle ih =>
        rw [hd x r (by rw [p _ (by omega), p _ (by omega)]), ih (by omega)]
  intro x r hx hr
  by_cases hz : r = 0
  · subst r; rw [top _ hx, hf.top _ hx]
  by_cases px : x % 2 = 0
  · exact rail _ _ hx hr px
  have hop : f (x-1) r ≠ f (x+1) r := by
    rw [hf.rail _ _ (by omega) (by omega) hr (by omega),
      hf.rail _ _ (by omega) (by omega) hr (by omega)]
    simp only [ne_eq, decide_eq_decide]
    omega
  rcases (by decide : ∀ a b c : Bool, a ≠ b → c = a ∨ c = b) _ _ (f x r) hop with eq | eq
  · have hl := ha (x-1) r
    rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at hl
    rw [← hl eq.symm, rail _ _ (by omega) hr (by omega), eq]
  · rw [ha _ _ eq, rail _ _ (by omega) hr (by omega), eq]

private theorem color_cycle {i : HexagonalSlitherLinkInstance} {f : Colors}
    (hf : Comb (width i) (height i) f) :
    ∃ u, ∃ p : (Graph i).Walk u u, p.IsCycle ∧
      ∀ x r, x < width i → r < height i → color p.edges x r = f x r := by
  classical
  let S := ((Finset.range (width i) ×ˢ Finset.range (height i)).filter fun a => f a.1 a.2).toList
  have mem (x r : ℕ) : (x,r) ∈ S ↔ x < width i ∧ r < height i ∧ f x r = true := by
    simp [S, and_assoc]
  have co : color (boundary S) = f := by
    funext x r
    rw [boundary_color (show S.Nodup from Finset.nodup_toList _), Bool.eq_iff_iff,
      decide_eq_true_eq, mem]
    by_cases h : width i ≤ x ∨ height i ≤ r
    · simp [hf.outside _ _ h]
    · exact ⟨fun p => p.2.2, fun p => ⟨by omega, by omega, p⟩⟩
  have hs (e : Edge) (he : e ∈ boundary S) : ∃ x < width i, ∃ r < height i, e ∈ sides x r := by
    obtain ⟨⟨x,r⟩, h, h'⟩ := List.mem_flatMap.mp he
    obtain ⟨hx, hr, _⟩ := (mem x r).mp h
    exact ⟨x,hx,r,hr,h'⟩
  have hg : Grid (boundary S) := by
    intro e he
    obtain ⟨x, _, r, _, h⟩ := hs _ he
    exact grid_sides x r e h
  have sub (e : Edge) (he : e ∈ boundary S) : e ∈ (Graph i).edgeSet := by
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, Graph, SimpleGraph.fromRel_adj]
      refine ⟨?_, .inl (hs _ he)⟩
      rcases hg _ he with ⟨x,y,h,_⟩ | ⟨x,y,h⟩ <;>
        simp only [hor, vert, Sym2.eq_iff, ne_eq, Prod.ext_iff] at h ⊢ <;> omega
  have hw := hf.last
  have seed : used (boundary S) (hor 0 0) = true := by
    simpa [co, hf.top 0 (by omega)] using horizontal hg 0 0
  obtain ⟨u,p,hp,hseed,hsub⟩ := extract_cycle sub (boundary_closed S) seed
  have pg := walk_grid p
  have agree (e : Edge) (he : used (boundary S) e = false) : used p.edges e = false := by
    rw [used_nodup hp.isTrail.edges_nodup, decide_eq_false_iff_not]
    intro he'
    exact Bool.false_ne_true (he.symm.trans (hsub _ he'))
  have hx (x : ℕ) : used (boundary S) (hor x (x % 2)) = f x 0 := by
    simpa [co] using horizontal hg x 0
  have px (x : ℕ) : used p.edges (hor x (x % 2)) = color p.edges x 0 := by
    simpa using horizontal pg x 0
  refine ⟨u, p, hp, comb_rigid hf ?_ ?_ ?_ ?_⟩
  · rw [← px 0, used_nodup hp.isTrail.edges_nodup, decide_eq_true_eq]
    exact hseed
  · rw [← px, agree _ ((hx _).trans (hf.outside _ _ (.inl le_rfl)))]
  · intro x r eq
    have h := agree (vert (x+1) (2*r+1)) (by
      rw [across hg (boundary_closed S), co, eq, Bool.xor_self])
    rw [across pg (walk_closed p)] at h
    exact (by decide : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ h
  · intro x r eq
    have h := agree (hor x (2*(r+1)+x%2)) (by
      rw [horizontal hg, co, ite_eq_right (by omega), Nat.add_sub_cancel, eq, Bool.xor_self])
    rw [horizontal pg, ite_eq_right (by omega), Nat.add_sub_cancel] at h
    exact (by decide : ∀ a b : Bool, (a ^^ b) = false → b = a) _ _ h

/-! ### Assembly of a rectangular array

In a strip, columns 0 through 4 belong to a connector, columns 5 through 7 to a data tile.
Column 8, the last rail of the tile, belongs to the following connector. Its orientation
alternates both across the strip and down the board. The last connector has no tile after it.
-/

private abbrev Matrix := ℕ → ℕ → Bool

private def high (i j : ℕ) : Bool := decide ((i+j)%2 = 0)

private def revE (f : Col) : Col := fun r => f (13-r)
private def revO (f : Col) : Col := fun r => f (12-r)

private def connector (s l r : Bool) (a b c d e f g : Col) : Prop :=
  if s then Join l r a b c d e f g
  else Join l r (revO a) (revE b) (revO c) (revE d) (revO e) (revE f) (revO g)

private def box (s hit : Bool) (a b c d e : Col) : Prop :=
  if s then DataTile hit a b c d e else DataTile hit e d c b a

private def mask (s l z hit : Bool) (t r : ℕ) : ℕ :=
  let u := if s then r else 13-r
  let v := if s then r else 12-r
  let tile := tileCode hit r
  match t with
  | 0 => outerCode l u
  | 1 => innerCode v
  | 2 => axisCode u
  | 3 => innerCode v
  | 4 => outerCode z u
  | 5 => if z then 0 else if s then tile.1 else tile.2.2
  | 6 => if z then 0 else tile.2.1
  | _ => if z then 0 else if s then tile.2.2 else tile.1

private def patch (f : Colors) (s l z hit : Bool) : Prop :=
  connector s l z (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ∧
  (z = false → box s hit (f 5) (f 6) (f 7) (f 8) (f 9))

private def checkCol (f : Colors) (t : ℕ) (k : ℕ → ℕ) : Prop :=
  Strip fun r => if t % 2 = 0 then evenAt (k r) (f t) (f (t+1)) (f (t+2)) r
    else oddAt (k r) (f t) (f (t+1)) (f (t+2)) r

private theorem even_swap (k : ℕ) (a b c : Col) (r : ℕ) :
    evenAt k a b c r = evenAt k c b a r := ring_swap _ _ _ _ _ _ _ _

private theorem odd_swap (k : ℕ) (a b c : Col) (r : ℕ) :
    oddAt k a b c r = oddAt k c b a r := ring_swap _ _ _ _ _ _ _ _

private theorem even_reverse (k : ℕ → ℕ) (a b c : Col) :
    Strip (fun r => evenAt (k (13-r)) a b c r) ↔
      Strip (fun r => evenAt (k r) (revO a) (revE b) (revO c) r) := by
  have eq (r : ℕ) (lo : 1 ≤ r) (hi : r ≤ 12) :
      evenAt (k r) (revO a) (revE b) (revO c) r = evenAt (k r) a b c (13-r) := by
    unfold evenAt revO revE
    rw [ring_reverse, show 13-(r+1) = 13-r-1 by omega, show 13-(r-1) = 13-r+1 by omega,
      show 12-r = 13-r-1 by omega, show 12-(r-1) = 13-r by omega]
  constructor
  · intro h r lo hi
    dsimp only
    rw [eq r lo hi]
    simpa only [show 13-(13-r) = r by omega] using h (13-r) (by omega) (by omega)
  · intro h r lo hi
    have hr := h (13-r) (by omega) (by omega)
    dsimp only at hr
    rwa [eq _ (by omega) (by omega), show 13-(13-r) = r by omega] at hr

private theorem odd_reverse (a b c : Col) :
    Strip (fun r => oddAt (innerCode (12-r)) a b c r) ↔
      Strip (fun r => oddAt (innerCode r) (revE a) (revO b) (revE c) r) := by
  have eq (r : ℕ) (lo : 1 ≤ r) (hi : r ≤ 11) :
      oddAt (innerCode r) (revE a) (revO b) (revE c) r = oddAt (innerCode r) a b c (12-r) := by
    unfold oddAt revE revO
    rw [ring_reverse, show 12-(r+1) = 12-r-1 by omega, show 12-(r-1) = 12-r+1 by omega,
      show 13-r = 12-r+1 by omega, show 13-(r+1) = 12-r by omega]
  constructor
  · intro h r lo hi
    by_cases he : r = 12
    · subst r; rfl
    dsimp only
    rw [eq r lo (by omega)]
    simpa only [show 12-(12-r) = r by omega] using h (12-r) (by omega) (by omega)
  · intro h r lo hi
    by_cases he : r = 12
    · subst r; rfl
    have hr := h (12-r) (by omega) (by omega)
    dsimp only at hr
    rwa [eq _ (by omega) (by omega), show 12-(12-r) = r by omega] at hr

private theorem connector_iff (s l z : Bool) (a b c d e f g : Col) :
    connector s l z a b c d e f g ↔
      Strip (fun r => evenAt (outerCode l (if s then r else 13-r)) a b c r) ∧
      Strip (fun r => oddAt (innerCode (if s then r else 12-r)) b c d r) ∧
      Strip (fun r => evenAt (axisCode (if s then r else 13-r)) c d e r) ∧
      Strip (fun r => oddAt (innerCode (if s then r else 12-r)) d e f r) ∧
      Strip (fun r => evenAt (outerCode z (if s then r else 13-r)) e f g r) := by
  simp_rw [odd_swap _ d e f, even_swap _ e f g]
  cases s <;> simp only [connector, Bool.false_eq_true, ↓reduceIte, even_reverse, odd_reverse] <;>
    exact ⟨fun h => ⟨h.left.outer, h.left.inner, h.axis, h.right.inner, h.right.outer⟩,
      fun h => ⟨⟨h.1,h.2.1⟩, h.2.2.1, ⟨h.2.2.2.2,h.2.2.2.1⟩⟩⟩

private theorem data_iff (hit : Bool) (a b c d e : Col) :
    DataTile hit a b c d e ↔
      Strip (fun r => oddAt (tileCode hit r).1 a b c r) ∧
      Strip (fun r => evenAt (tileCode hit r).2.1 b c d r) ∧
      Strip (fun r => oddAt (tileCode hit r).2.2 c d e r) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> intro r lo hi <;> by_cases he : r = 12
    all_goals try subst r; cases hit <;> rfl
    exacts [(h r lo (by omega)).1, (h r lo (by omega)).2.1, (h r lo (by omega)).2.2]
  · rintro ⟨h₁,h₂,h₃⟩ r lo hi
    exact ⟨h₁ r lo (by omega), h₂ r lo (by omega), h₃ r lo (by omega)⟩

private theorem patch_iff (f : Colors) (s l z hit : Bool) :
    patch f s l z hit ↔ ∀ t, t < 8 → checkCol f t (mask s l z hit t) := by
  have eight (P : ℕ → Prop) : (∀ t, t < 8 → P t) ↔
      P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 := by
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_implies, forall_const, true_and,
      and_assoc]
  rw [patch, connector_iff, eight]
  simp only [and_assoc]
  change _ ↔ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    Strip (fun r => oddAt (mask s l z hit 5 r) (f 5) (f 6) (f 7) r) ∧
    Strip (fun r => evenAt (mask s l z hit 6 r) (f 6) (f 7) (f 8) r) ∧
    Strip (fun r => oddAt (mask s l z hit 7 r) (f 7) (f 8) (f 9) r)
  apply and_congr_right'; apply and_congr_right'; apply and_congr_right'
  apply and_congr_right'; apply and_congr_right'
  cases z
  · cases s
    · simp only [box, mask, Bool.false_eq_true, ↓reduceIte, true_implies, data_iff]
      simp_rw [odd_swap _ (f 5) (f 6) (f 7), even_swap _ (f 6) (f 7) (f 8),
        odd_swap _ (f 7) (f 8) (f 9)]
      tauto
    · simp only [box, mask, Bool.false_eq_true, ↓reduceIte, true_implies, data_iff]
  · exact ⟨fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
      fun _ h => by contradiction⟩

private def sample (f : Colors) (i j : ℕ) : Colors :=
  fun t r => f (8*i+1+t) (12*j+1+r)

private def Patches (n m : ℕ) (A : Matrix) (f : Colors) : Prop :=
  ∀ i, i ≤ n → ∀ j, j < m →
    patch (sample f i j) (high i j) (decide (i = 0)) (decide (i = n)) (A i j)

private def ink (n m : ℕ) (A : Matrix) (x y : ℕ) : ℕ :=
  let i := (x-2)/8
  let j := (y-2)/12
  if decide (x < 2) || decide (y < 2) || decide (n < i) || decide (m ≤ j) then 0
  else mask (high i j) (decide (i = 0)) (decide (i = n)) (A i j) ((x-2)%8) ((y-2)%12+1)

private def board (n m : ℕ) (A : Matrix) : HexagonalSlitherLinkInstance :=
  (List.range (8*n+13)).map fun x => (List.range (12*m+3)).map (ink n m A x)

private theorem board_width (n m : ℕ) (A : Matrix) : width (board n m A) = 8*n+13 := by
  simp [width, board]

private theorem board_height (n m : ℕ) (A : Matrix) : height (board n m A) = 12*m+3 := by
  have h : (List.range (8*n+13)).head? = some 0 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp), List.getElem_range]
  simp [height, board, List.headD_eq_head?_getD, h]

private theorem board_wf (n m : ℕ) (A : Matrix) : WellFormed (board n m A) := by
  rw [WellFormed, board_width, board_height]
  refine ⟨by omega, by omega, ?_⟩
  intro c hc
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
  simp

private theorem board_clue {n m x r : ℕ} (A : Matrix)
    (hx : x < 8 * n + 13) (hr : r < 12 * m + 3) :
    clue (board n m A) x r = ink n m A x r := by
  simp only [clue, board, List.getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hx : x < (List.range (8*n+13)).length),
    List.getElem?_eq_getElem (by simpa using hr : r < (List.range (12*m+3)).length),
    List.getElem_range, Option.map_some, Option.getD_some]

private theorem local_clue {n m i j t r : ℕ} (A : Matrix) (hi : i ≤ n) (hj : j < m)
    (ht : t < 8) (lo : 1 ≤ r) (hu : r ≤ 12) :
    clue (board n m A) (8*i+2+t) (12*j+1+r) =
      mask (high i j) (decide (i = 0)) (decide (i = n)) (A i j) t r := by
  rw [board_clue A (by omega) (by omega)]
  simp only [ink, show (8*i+2+t-2)/8 = i by omega, show (12*j+1+r-2)/12 = j by omega,
    show (8*i+2+t-2)%8 = t by omega, show (12*j+1+r-2)%12 + 1 = r by omega,
    decide_eq_false (by omega : ¬8*i+2+t < 2), decide_eq_false (by omega : ¬12*j+1+r < 2),
    decide_eq_false (by omega : ¬n < i), decide_eq_false (by omega : ¬m ≤ j), Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]

private theorem local_check (f : Colors) (i j t r k : ℕ) (hr : 1 ≤ r) :
    faceCheck f k (8*i+2+t) (12*j+1+r) =
      (if t % 2 = 0 then evenAt k (sample f i j t) (sample f i j (t+1)) (sample f i j (t+2)) r
      else oddAt k (sample f i j t) (sample f i j (t+1)) (sample f i j (t+2)) r) := by
  rw [faceCheck, show (8*i+2+t)%2 = t%2 by omega]
  split <;> simp only [evenAt, oddAt, sample] <;> congr 2 <;> omega

private theorem feasible_patches {n m : ℕ} {A : Matrix}
    (h : HexagonalSlitherLinkFeasible (board n m A)) : ∃ f, Patches n m A f := by
  obtain ⟨u, p, hp, hc⟩ := h
  refine ⟨color p.edges, ?_⟩
  intro i hi j hj
  apply (patch_iff _ _ _ _ _).mpr
  intro t ht r lo hu
  have eq := (count_sides (walk_grid p) (walk_closed p) hp.isTrail.edges_nodup _ _ _
    (by omega : 0 < 8*i+2+t) (by omega : 0 < 12*j+1+r)).mpr
    (hc _ (by rw [board_width]; omega) _ (by rw [board_height]; omega))
  rw [local_clue A hi hj ht lo hu, local_check _ _ _ _ _ _ lo] at eq
  exact eq

private theorem patches_feasible {n m : ℕ} {A : Matrix} {f : Colors}
    (h : Patches n m A f) (hf : Comb (8 * n + 13) (12 * m + 3) f) :
    HexagonalSlitherLinkFeasible (board n m A) := by
  obtain ⟨u,p,hp,he⟩ := color_cycle (i := board n m A) (f := f)
    (by rwa [board_width, board_height])
  refine ⟨u,p,hp,?_⟩
  rw [board_width, board_height] at he ⊢
  intro x hx y hy hk
  let i := (x-2)/8
  let j := (y-2)/12
  let t := (x-2)%8
  let r := (y-2)%12+1
  have mid : 2 ≤ x ∧ 2 ≤ y ∧ i ≤ n ∧ j < m := by
    rw [board_clue A hx hy, ink] at hk
    split at hk
    · omega
    · rename_i h'
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
      omega
  have ht : t < 8 := by omega
  have lo : 1 ≤ r := by omega
  have hu : r ≤ 12 := by omega
  have eq := (patch_iff _ _ _ _ _).mp (h i mid.2.2.1 j mid.2.2.2) t ht r lo hu
  have ep : faceCheck f (clue (board n m A) x y) x y = true := by
    rw [show x = 8*i+2+t by omega, show y = 12*j+1+r by omega,
      local_clue A mid.2.2.1 mid.2.2.2 ht lo hu, local_check _ _ _ _ _ _ lo]
    exact eq
  apply (count_sides (walk_grid p) (walk_closed p) hp.isTrail.edges_nodup _ _ _
    (by omega : 0 < x) (by omega : 0 < y)).mp _ hk
  have agree (a b : ℕ) (ha : a ≤ x+1) (hb : b ≤ y+1) : color p.edges a b = f a b :=
    he a b (by omega) (by omega)
  simpa only [faceCheck, evenAt, oddAt, agree x y (by omega) (by omega),
    agree x (y-1) (by omega) (by omega), agree x (y+1) (by omega) (by omega),
    agree (x-1) (y-1) (by omega) (by omega), agree (x-1) y (by omega) (by omega),
    agree (x-1) (y+1) (by omega) (by omega), agree (x+1) (y-1) (by omega) (by omega),
    agree (x+1) y (by omega) (by omega), agree (x+1) (y+1) (by omega) (by omega)] using ep

/-! ### Reading an assignment from a solution -/

private def baseBit (s : Bool) (f : Colors) := f 1 (if s then 1 else 12)

private def pulse (s : Bool) (f : Colors) := f 2 (if s then 3 else 9) ^^ baseBit s f

private def facing (s : Bool) (a b c : Col) (t : Bool) : Prop :=
  if s then Side false a b c t else Side false (revO a) (revE b) (revO c) t

private structure Ports (s l z : Bool) (f : Colors) : Prop where
  start : l = true → pulse s f = false
  stop : z = true → pulse s f = true
  left : l = false → facing s (f 0) (f 1) (f 2) (baseBit s f)
  right : z = false → facing s (f 6) (f 5) (f 4) (baseBit s f)
  pair : f 2 (if s then 3 else 9) = (!f 4 (if s then 3 else 9))
  upper : f 2 0 = (baseBit s f ^^ !s)
  lower : f 2 12 = (baseBit s f ^^ s)

private theorem ports_of_join {s l z : Bool} {f : Colors}
    (h : connector s l z (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)) : Ports s l z f := by
  have start {a b c t} (h : Side true a b c t) : (c 3 ^^ t) = false := by
    rw [show c 3 = t from h.2.2, Bool.xor_self]
  have stop {a b c t} (h : Side true a b c t) {y : Bool} (he : y = (!c 3)) :
      (y ^^ t) = true := by rw [he, show c 3 = t from h.2.2, Bool.not_xor_self]
  cases s <;> simp only [connector, Bool.false_eq_true, ↓reduceIte] at h
  · obtain ⟨hl, hr, h0, h12, hp⟩ := join_sound h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, hp, ?_, ?_⟩
    · subst l; exact start hl
    · subst z; exact stop hr hp
    · subst l; exact hl
    · subst z; exact hr
    · simpa [baseBit, revE, revO] using h12
    · simpa [baseBit, revE, revO] using h0
  · obtain ⟨hl, hr, h0, h12, hp⟩ := join_sound h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, hp, ?_, ?_⟩
    · subst l; exact start hl
    · subst z; exact stop hr hp
    · subst l; exact hl
    · subst z; exact hr
    · simpa [baseBit] using h0
    · simpa [baseBit] using h12

private def topBit (s : Bool) (f : Colors) := f (if s then 8 else 6) 0
private def endBit (s : Bool) (f : Colors) := f (if s then 6 else 8) 12

private theorem between_ports {hit x y : Bool} {a b c d e u v : Col}
    (h : DataTile hit a b c d e) (hl : Side false b a u x)
    (hr : Side false (revO d) (revE e) (revO v) y) :
    x = y ∧ b 12 = d 0 ∧
    ((!u 3) ^^ x).toNat + ((!v 9) ^^ x).toNat + (hit && !(d 0 ^^ x)).toNat = 1 := by
  have hxy := data_align h ⟨hl.1, hl.2.1⟩ (y := y) (by
    intro i lo hi
    have he := hr.1 (13-i) (by omega) (by omega)
    simpa only [revE, show 13-(13-i) = i by omega] using he)
  subst y
  have hh := data_sound h ⟨hl.1, hl.2.1⟩ ⟨hr.1, hr.2.1⟩
  rw [show b 3 = (!u 3) from hl.2.2, show d 9 = (!v 9) from hr.2.2] at hh
  exact ⟨rfl, hh⟩

private theorem box_sound {s hit l z : Bool} {f g : Colors}
    (hl : Ports s l false f) (hr : Ports (!s) false z g)
    (hg : g 0 = f 8) (h : box s hit (f 5) (f 6) (f 7) (g 0) (g 1)) :
    endBit s f = topBit s f ∧ (pulse s f).toNat +
      (hit && !(topBit s f ^^ baseBit s f)).toNat = (pulse (!s) g).toNat := by
  have left := hl.right rfl
  have right := hr.left rfl
  have pair := hl.pair
  cases s <;> simp only [facing, box, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte] at left right pair h
  · obtain ⟨he, hv, heq⟩ := between_ports h right left
    change baseBit true g = baseBit false f at he
    rw [he] at heq
    simp only [pulse, topBit, endBit, ← hg, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, pair, he]
    refine ⟨hv, ?_⟩
    have eq (a b : Bool) : ((!a) ^^ b).toNat + (a ^^ b).toNat = 1 := by decide +revert
    have := eq (g 2 3) (baseBit false f)
    omega
  · obtain ⟨he, hv, heq⟩ := between_ports h left right
    change baseBit true f = baseBit false g at he
    simp only [pulse, topBit, endBit, ← hg, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, pair, ← he]
    refine ⟨hv, ?_⟩
    have eq (a b : Bool) : ((!a) ^^ b).toNat + (a ^^ b).toNat = 1 := by decide +revert
    have := eq (g 2 9) (baseBit true f)
    omega

private theorem high_next (i j : ℕ) : high (i+1) j = (!high i j) := by
  rw [high, high, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

private theorem high_down (i j : ℕ) : high i (j+1) = (!high i j) := by
  rw [← high_next]
  unfold high
  rw [show i+(j+1) = i+1+j by omega]

private theorem next_col (f : Colors) (i j t : ℕ) :
    sample f (i+1) j t = sample f i j (8+t) := by
  unfold sample
  rw [show 8*(i+1)+1+t = 8*i+1+(8+t) by omega]

private theorem next_row (f : Colors) (i j t : ℕ) :
    sample f i (j+1) t 0 = sample f i j t 12 := by
  unfold sample
  rw [show 12*(j+1)+1+0 = 12*j+1+12 by omega]

private def Reads (n m : ℕ) (A : Matrix) (v : ℕ → Bool) (p : Matrix) : Prop :=
  ∀ j, j < m → p 0 j = false ∧ p n j = true ∧
    ∀ i, i < n → (p i j).toNat + (A i j && v i).toNat = (p (i+1) j).toNat

private theorem read_patches {n m : ℕ} {A : Matrix} {f : Colors} (h : Patches n m A f) :
    ∃ v p, Reads n m A v p := by
  let T (i j : ℕ) := sample f i j
  let t (i j : ℕ) := baseBit (high i j) (T i j)
  let p (i j : ℕ) := pulse (high i j) (T i j)
  let y (i j : ℕ) := !(topBit (high i j) (T i j) ^^ t i j)
  have ports (i j : ℕ) (hi : i ≤ n) (hj : j < m) :
      Ports (high i j) (decide (i = 0)) (decide (i = n)) (T i j) :=
    ports_of_join (h i hi j hj).1
  have step (i j : ℕ) (hi : i < n) (hj : j < m) :
      endBit (high i j) (T i j) = topBit (high i j) (T i j) ∧
      (p i j).toNat + (A i j && y i j).toNat = (p (i+1) j).toNat := by
    have hl := ports i j hi.le hj
    have hr := ports (i+1) j hi hj
    have hne := decide_eq_false (by omega : ¬i = n)
    rw [hne] at hl
    rw [high_next, decide_eq_false (by omega : ¬i+1 = 0)] at hr
    unfold p y t
    rw [high_next]
    apply box_sound hl hr (next_col f i j 0)
    have hb := (h i hi.le j hj).2 hne
    unfold T
    rw [next_col f i j 0, next_col f i j 1]
    exact hb
  refine ⟨fun i => y i 0, p, ?_⟩
  intro j hj
  refine ⟨(ports 0 j (by omega) hj).start rfl, (ports n j le_rfl hj).stop (by simp), ?_⟩
  intro i hi
  have eq : y i j = y i 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h₁ := (ports i (j+1) hi.le hj).upper
      have h₂ := (ports i j hi.le (by omega)).lower
      have ht : t i (j+1) = t i j := by
        change sample f i (j+1) 2 0 = (t i (j+1) ^^ !high i (j+1)) at h₁
        rw [next_row, high_down, Bool.not_not] at h₁
        exact Bool.xor_left_inj.mp (h₁.symm.trans h₂)
      rw [← ih (by omega)]
      unfold y
      rw [ht, high_down, ← (step i j hi (by omega)).1]
      simp only [T, topBit, endBit, next_row]
      cases high i j <;> rfl
  simpa only [eq] using (step i j hi hj).2

/-! ### Drawing a solution from the row counts -/

private def SameTo (k : ℕ) (a b : Col) := ∀ r, r ≤ k → a r = b r
private def Solid (a : Col) (v : Bool) := SameTo 13 a (fun _ => v)
private def arm (p : Bool) (r : ℕ) := if r < 3 then false else if r = 3 then p else true
private def tip (edge p : Bool) (r : ℕ) := decide (r = 3) && !edge && !p

private theorem half_full {edge p : Bool} {a b c d : Col} (ha : SameTo 3 a (tip edge p))
    (hb : Solid b false) (hc : SameTo 12 c (arm p)) (hd : Solid d true)
    (he : edge = true → p = false) : Half edge a b c d := by
  have out : ∀ (e q : Bool), (e = true → q = false) → ∀ i : Fin 3,
      evenAt (outerCode e (i.val+1)) (tip e q) (fun _ => false) (arm q) (i.val+1) = true := by
    decide +kernel
  have inn : ∀ (q : Bool) (i : Fin 11),
      oddAt (innerCode (i.val+1)) (fun _ => false) (arm q) (fun _ => true) (i.val+1) = true := by
    decide +kernel
  constructor
  · intro r lo hi
    dsimp only
    by_cases hr : r ≤ 3
    · have hp := out edge p he ⟨r-1, by omega⟩
      simp only [Nat.sub_add_cancel lo, evenAt] at hp
      rw [evenAt, hb r (by omega), hb (r-1) (by omega), hb (r+1) (by omega),
        ha (r-1) (by omega), ha r hr, hc (r-1) (by omega), hc r hi]
      exact hp
    · rw [show outerCode edge r = 0 by simp [outerCode, show ¬r < 3 by omega,
        show r ≠ 3 by omega]]
      rfl
  · intro r lo hi
    by_cases hr : r = 12
    · subst r; rfl
    have hp := inn p ⟨r-1, by omega⟩
    simp only [Nat.sub_add_cancel lo, oddAt] at hp
    dsimp only
    rw [oddAt, hc r hi, hc (r-1) (by omega), hc (r+1) (by omega), hb r (by omega),
      hb (r+1) (by omega), hd r (by omega), hd (r+1) (by omega)]
    exact hp

private theorem join_full {l z p : Bool} {a b c d e f g : Col}
    (ha : SameTo 3 a (tip l p)) (hb : Solid b false) (hc : SameTo 12 c (arm p))
    (hd : Solid d true) (he : SameTo 12 e (arm (!p))) (hf : Solid f false)
    (hg : SameTo 3 g (tip z (!p))) (hl : l = true → p = false) (hz : z = true → p = true) :
    Join l z a b c d e f g := by
  refine ⟨half_full ha hb hc hd hl, ?_, half_full hg hf he hd (fun h => by rw [hz h]; rfl)⟩
  have axis : ∀ (q : Bool) (i : Fin 12),
      evenAt (axisCode (i.val+1)) (arm q) (fun _ => true) (arm (!q)) (i.val+1) = true := by
    decide +kernel
  intro r lo hi
  have hp := axis p ⟨r-1, by omega⟩
  simp only [Nat.sub_add_cancel lo, evenAt] at hp
  dsimp only
  rw [evenAt, hd r (by omega), hd (r-1) (by omega), hd (r+1) (by omega),
    hc (r-1) (by omega), hc r hi, he (r-1) (by omega), he r hi]
  exact hp

private def gapL (s hit x y z : Bool) (r : ℕ) :=
  if s then (paint hit x y z r).1 else (paint hit z y x r).2.2

private def gapR (s hit x y z : Bool) (r : ℕ) :=
  if s then (paint hit x y z r).2.2 else (paint hit z y x r).1

private theorem data_full {hit x y z : Bool} {a b c d e : Col}
    (ha : Solid a false) (hb : SameTo 12 b fun r => (paint hit x y z r).1)
    (hc : Solid c true) (hd : SameTo 12 d fun r => (paint hit x y z r).2.2)
    (he : Solid e false) (hh : x.toNat + z.toNat + (hit && y).toNat = 1) :
    DataTile hit a b c d e := by
  intro r lo hi
  have h := tile_complete hit x y z hh ⟨r-1, by omega⟩
  have eq (i : ℕ) : (paint hit x y z i).2.1 = true := rfl
  simp only [checkRow, Nat.sub_add_cancel lo, show r-1+2 = r+1 by omega, eq,
    Bool.and_eq_true] at h
  simp only [oddAt, evenAt, ringB, hb r (by omega), hb (r-1) (by omega), hb (r+1) (by omega),
    hd r (by omega), hd (r-1) (by omega), hd (r+1) (by omega), ha r (by omega),
    ha (r+1) (by omega), he r (by omega), he (r+1) (by omega), hc r (by omega),
    hc (r-1) (by omega), hc (r+1) (by omega), Bool.toNat_false, Nat.add_zero]
  exact ⟨h.1.1.2, h.1.2, h.2⟩

private theorem box_full {s hit x y z : Bool} {a b c d e : Col}
    (ha : Solid a false) (hb : SameTo 12 b (gapL s hit x y z)) (hc : Solid c true)
    (hd : SameTo 12 d (gapR s hit x y z)) (he : Solid e false)
    (hh : x.toNat + z.toNat + (hit && y).toNat = 1) : box s hit a b c d e := by
  cases s
  · exact data_full (x := z) (z := x) (y := y) (hit := hit) he hd hc hb ha (by omega)
  · exact data_full ha hb hc hd he hh

private def stripe (s p : Bool) (r : ℕ) := arm p (if s then r else 12-r)

private def pigment (n : ℕ) (A : Matrix) (v : ℕ → Bool) (p : Matrix) (x j r : ℕ) : Bool :=
  if x % 2 = 0 then decide (x % 4 = 0)
  else if x % 8 = 3 then stripe (high (x/8) j) (p (x/8) j) r
  else if x % 8 = 5 then stripe (high (x/8) j) (!p (x/8) j) r
  else if x < 7 ∨ 8*n+7 ≤ x then false
  else
    let i := (x-7)/8
    let gap := if x % 8 = 7 then gapL else gapR
    gap (high i j) (A i j) (p i j) (v i) (!p (i+1) j) r

private def drawing (n m : ℕ) (A : Matrix) (v : ℕ → Bool) (p : Matrix) : Colors := fun x y =>
  if 8*n+13 ≤ x ∨ 12*m+3 ≤ y then false
  else if y = 0 then true else pigment n A v p x ((y-1)/12) ((y-1)%12)

private theorem drawing_comb (n m : ℕ) (A : Matrix) (v : ℕ → Bool) (p : Matrix) :
    Comb (8*n+13) (12*m+3) (drawing n m A v p) := by
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · intro x r h
    simp [drawing, h]
  · intro x h
    simp [drawing, Nat.not_le_of_gt h]
  · intro x r hx lo hi he
    simp [drawing, Nat.not_le_of_gt hx, Nat.not_le_of_gt hi, Nat.ne_of_gt lo, pigment, he]

private theorem pigment_next (n : ℕ) (A : Matrix) (v : ℕ → Bool) (p : Matrix) (x j : ℕ) :
    pigment n A v p x (j+1) 0 = pigment n A v p x j 12 := by
  have eq (s a b : Bool) : stripe (!s) a 0 = stripe s b 12 := by decide +revert
  have gl : ∀ s h x y z h' x' z' : Bool,
      gapL (!s) h x y z 0 = gapL s h' x' y z' 12 := by decide +kernel
  have gr : ∀ s h x y z h' x' z' : Bool,
      gapR (!s) h x y z 0 = gapR s h' x' y z' 12 := by decide +kernel
  simp only [pigment, high_down]
  split_ifs <;> first | rfl | apply eq | apply gl | apply gr

private theorem drawing_get {n m x j r : ℕ} (A : Matrix) (v : ℕ → Bool) (p : Matrix)
    (hx : x < 8 * n + 13) (hj : j < m) (hr : r ≤ 12 ∨ r ≤ 13 ∧ x % 2 = 0) :
    drawing n m A v p x (12*j+1+r) = pigment n A v p x j r := by
  rw [drawing, ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases h : r < 12
  · rw [show (12*j+1+r-1)/12 = j by omega, show (12*j+1+r-1)%12 = r by omega]
  by_cases h' : r = 12
  · subst r
    rw [show (12*j+1+12-1)/12 = j+1 by omega, show (12*j+1+12-1)%12 = 0 by omega, pigment_next]
  simp [pigment, show x%2 = 0 by omega]

private def isTip (s edge q : Bool) (a : Col) : Prop :=
  SameTo 3 (if s then a else revO a) (tip edge q)

private theorem connector_full {s l z q : Bool} {a b c d e f g : Col}
    (ha : isTip s l q a) (hb : Solid b false) (hc : SameTo 12 c (stripe s q))
    (hd : Solid d true) (he : SameTo 12 e (stripe s (!q))) (hf : Solid f false)
    (hg : isTip s z (!q) g) (hl : l = true → q = false) (hz : z = true → q = true) :
    connector s l z a b c d e f g := by
  cases s
  · apply join_full ha (fun r h => hb (13-r) (by omega)) _ (fun r h => hd (13-r) (by omega)) _
      (fun r h => hf (13-r) (by omega)) hg hl hz
    · intro r h
      rw [revO, hc (12-r) (by omega)]
      simp [stripe, Nat.sub_sub_self h]
    · intro r h
      rw [revO, he (12-r) (by omega)]
      simp [stripe, Nat.sub_sub_self h]
  · exact join_full ha hb hc hd he hf hg hl hz

private theorem left_tip {s hit x y z : Bool} {a : Col}
    (h : SameTo 12 a (gapL s hit x y z)) : isTip s false (!x) a := by
  have check : ∀ (s hit x y z : Bool) (i : Fin 4),
      gapL s hit x y z (if s then i.val else 12-i.val) = tip false (!x) i.val := by
    decide +kernel
  intro r hr
  have ht := check s hit x y z ⟨r,by omega⟩
  cases s
  · exact (h (12-r) (by omega)).trans ht
  · exact (h r (by omega)).trans ht

private theorem right_tip {s hit x y z : Bool} {a : Col}
    (h : SameTo 12 a (gapR s hit x y (!z))) : isTip (!s) false z a := by
  have check : ∀ (s hit x y z : Bool) (i : Fin 4),
      gapR s hit x y (!z) (if !s then i.val else 12-i.val) = tip false z i.val := by
    decide +kernel
  intro r hr
  have ht := check s hit x y z ⟨r,by omega⟩
  cases s
  · exact (h r (by omega)).trans ht
  · exact (h (12-r) (by omega)).trans ht

private theorem blank_tip {a : Col} {s q : Bool} (h : SameTo 12 a (fun _ => false)) :
    isTip s true q a := by
  intro r hr
  cases s
  · exact (h (12-r) (by omega)).trans (by simp [tip])
  · exact (h r (by omega)).trans (by simp [tip])

private theorem drawing_patches {n m : ℕ} {A : Matrix} {v : ℕ → Bool} {p : Matrix}
    (h : Reads n m A v p) : Patches n m A (drawing n m A v p) := by
  let F := drawing n m A v p
  have gaps (i j : ℕ) (hi : i < n) (hj : j < m) :
      SameTo 12 (sample F i j 6) (gapL (high i j) (A i j) (p i j) (v i) (!p (i+1) j)) ∧
      SameTo 12 (sample F i j 8) (gapR (high i j) (A i j) (p i j) (v i) (!p (i+1) j)) := by
    constructor <;> intro r hr <;> unfold sample F <;>
      rw [drawing_get A v p (by omega) hj (.inl hr)]
    · simp only [pigment, show (8*i+1+6)%2 = 1 by omega, show (8*i+1+6)%8 = 7 by omega,
        show ¬(8*i+1+6 < 7 ∨ 8*n+7 ≤ 8*i+1+6) by omega, show (8*i+1+6-7)/8 = i by omega]
      rfl
    · simp only [pigment, show (8*i+1+8)%2 = 1 by omega, show (8*i+1+8)%8 = 1 by omega,
        show ¬(8*i+1+8 < 7 ∨ 8*n+7 ≤ 8*i+1+8) by omega, show (8*i+1+8-7)/8 = i by omega]
      rfl
  intro i hi j hj
  have rail (t : ℕ) (ht : t ≤ 9) (ho : t%2 = 1) :
      Solid (sample F i j t) (decide ((1+t)%4 = 0)) := by
    intro r hr
    unfold sample F
    rw [drawing_get A v p (by omega) hj (.inr ⟨hr, by omega⟩)]
    simp [pigment, show (8*i+1+t)%2 = 0 by omega, show (8*i+1+t)%4 = (1+t)%4 by omega]
  constructor
  · refine connector_full (q := p i j) ?_ (rail 1 (by decide) (by decide)) ?_
      (rail 3 (by decide) (by decide)) ?_ (rail 5 (by decide) (by decide)) ?_ ?_ ?_
    · by_cases hi' : i = 0
      · subst i
        apply blank_tip
        intro r hr
        unfold sample
        rw [drawing_get A v p (by omega) hj (.inl hr)]
        simp [pigment]
      · rw [decide_eq_false hi']
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi'
        rw [high_next, next_col]
        exact right_tip (gaps k j hi hj).2
    · intro r hr
      unfold sample
      rw [drawing_get A v p (by omega) hj (.inl hr)]
      simp [pigment, show (8*i+1+2)%2 = 1 by omega, show (8*i+1+2)%8 = 3 by omega,
        show (8*i+1+2)/8 = i by omega]
    · intro r hr
      unfold sample
      rw [drawing_get A v p (by omega) hj (.inl hr)]
      simp [pigment, show (8*i+1+4)%2 = 1 by omega, show (8*i+1+4)%8 = 5 by omega,
        show (8*i+1+4)/8 = i by omega]
    · by_cases hi' : i = n
      · subst i
        rw [decide_eq_true rfl]
        apply blank_tip
        intro r hr
        unfold sample
        rw [drawing_get A v p (by omega) hj (.inl hr)]
        simp [pigment, show (8*n+1+6)%2 = 1 by omega, show (8*n+1+6)%8 = 7 by omega]
      · rw [decide_eq_false hi']
        exact left_tip (gaps i j (by omega) hj).1
    · intro h0; rw [of_decide_eq_true h0]; exact (h j hj).1
    · intro hn; rw [of_decide_eq_true hn]; exact (h j hj).2.1
  · intro hz
    have hi' : i < n := by have := of_decide_eq_false hz; omega
    obtain ⟨l, r⟩ := gaps i j hi' hj
    apply box_full (rail 5 (by decide) (by decide)) l (rail 7 (by decide) (by decide)) r
      (rail 9 (by decide) (by decide))
    have hh := (h j hj).2.2 i hi'
    have flip (b : Bool) : b.toNat + (!b).toNat = 1 := by cases b <;> rfl
    have := flip (p (i+1) j)
    omega

private theorem board_iff (n m : ℕ) (A : Matrix) :
    HexagonalSlitherLinkFeasible (board n m A) ↔ ∃ v p, Reads n m A v p := by
  constructor
  · intro h
    obtain ⟨_, hp⟩ := feasible_patches h
    exact read_patches hp
  · rintro ⟨v,p,h⟩
    exact patches_feasible (drawing_patches h) (drawing_comb _ _ _ _ _)

/-! ### First occurrences and exact hitting sets

Give each entry of the flattened list a column. Only the first occurrence of a label has
incidences. This bounds the number of columns by the input length even for large binary labels.
-/

open ExactHittingSet (ExactHittingSetInstance ExactHittingSetFeasible exactHittingSetDec)

private def seen (xs : List ℕ) (a i : ℕ) : Bool :=
  xs.zipIdx.any fun q => decide (q.1 = a) && decide (q.2 < i)

private theorem seen_iff {xs : List ℕ} {a : ℕ} (ha : a ∈ xs) (i : ℕ) :
    seen xs a i = true ↔ xs.idxOf a < i := by
  rw [seen, List.any_eq_true, ← List.mem_take_iff_idxOf_lt ha]
  constructor
  · rintro ⟨⟨x,k⟩, h, e⟩
    obtain ⟨rfl, hk⟩ : x = a ∧ k < i := by simpa using e
    have he : xs[k]? = some x := List.mem_zipIdx_iff_getElem?.mp h
    exact List.mem_iff_getElem?.mpr ⟨k, by simp [hk, he]⟩
  · intro hm
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
    rw [List.getElem?_take] at hk
    split at hk
    · rename_i hki
      exact ⟨(a,k), List.mem_zipIdx_iff_getElem?.mpr hk, by simp [hki]⟩
    · contradiction

private def incidence (rows : List (List ℕ)) (i j : ℕ) : Bool :=
  (rows.getD j []).any fun x => seen rows.flatten x (i+1) && !seen rows.flatten x i

private def prefixCount (A : Matrix) (v : ℕ → Bool) (i j : ℕ) :=
  ((List.range i).filter fun k => A k j && v k).length

private theorem prefix_next (A : Matrix) (v : ℕ → Bool) (i j : ℕ) :
    prefixCount A v (i+1) j = prefixCount A v i j + (A i j && v i).toNat := by
  simp only [prefixCount, List.range_succ, List.filter_append, List.length_append]
  cases h : A i j && v i <;> simp [h]

private theorem reads_iff {n m : ℕ} {A : Matrix} {v : ℕ → Bool} :
    (∃ p, Reads n m A v p) ↔ ∀ j, j < m → prefixCount A v n j = 1 := by
  constructor
  · rintro ⟨p,h⟩ j hj
    obtain ⟨h0,hn,hs⟩ := h j hj
    have counts (i : ℕ) (hi : i ≤ n) : prefixCount A v i j = (p i j).toNat := by
      induction i with
      | zero => rw [h0]; rfl
      | succ i ih => rw [prefix_next, ih (by omega), hs _ hi]
    rw [counts _ le_rfl, hn]; rfl
  · intro h
    refine ⟨fun i j => decide (prefixCount A v i j = 1), ?_⟩
    intro j hj
    refine ⟨by simp [prefixCount], by simp [h j hj], ?_⟩
    intro i hi
    have eq (k : ℕ) (hk : k ≤ n) :
        (decide (prefixCount A v k j = 1)).toNat = prefixCount A v k j := by
      have le : prefixCount A v k j ≤ prefixCount A v n j :=
        (List.Sublist.filter (fun t => A t j && v t) (List.range_sublist.mpr hk)).length_le
      rw [h j hj] at le
      rcases Nat.eq_zero_or_pos (prefixCount A v k j) with hz | hp
      · simp [hz]
      · rw [show prefixCount A v k j = 1 by omega]; rfl
    dsimp only
    rw [eq i hi.le, eq (i+1) hi, prefix_next]

private theorem prefix_eq {L : List (List ℕ)} {j : ℕ} (hj : j < L.length)
    (hn : L[j].Nodup) (v : ℕ → Bool) :
    prefixCount (incidence L) v L.flatten.length j =
      (L[j].filter (fun a => v (L.flatten.idxOf a))).length := by
  let xs := L.flatten
  have inside (a : ℕ) (ha : a ∈ L[j]) : a ∈ xs :=
    List.mem_flatten.mpr ⟨_, List.getElem_mem hj, ha⟩
  have iff (i : ℕ) : incidence L i j = true ↔ ∃ a ∈ L[j], xs.idxOf a = i := by
    rw [incidence, List.getD_eq_getElem _ _ hj, List.any_eq_true]
    refine exists_congr fun a => and_congr_right fun ha => ?_
    have hi := inside a ha
    change (seen xs a (i+1) && !seen xs a i) = true ↔ _
    rw [Bool.and_eq_true, seen_iff hi, Bool.not_eq_true', ← Bool.not_eq_true, seen_iff hi]
    omega
  let sel := L[j].filter fun a => v (xs.idxOf a)
  have nd : (sel.map xs.idxOf).Nodup := List.Nodup.map_on
    (fun a ha b _ => (List.idxOf_inj (inside a (List.mem_filter.mp ha).1)).mp) (hn.filter _)
  have perm : ((List.range xs.length).filter fun i => incidence L i j && v i).Perm
      (sel.map xs.idxOf) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) nd).mpr
    intro i
    simp only [sel, List.mem_filter, List.mem_range, Bool.and_eq_true, iff, List.mem_map]
    constructor
    · rintro ⟨_, ⟨a,ha,rfl⟩,hv⟩
      exact ⟨a, ⟨ha,hv⟩, rfl⟩
    · rintro ⟨a, ⟨ha,hv⟩, rfl⟩
      exact ⟨List.idxOf_lt_length_of_mem (inside a ha), ⟨a,ha,rfl⟩,hv⟩
  exact perm.length_eq.trans (List.length_map _)

private def translate (I : ExactHittingSetInstance) :=
  board I.2.flatten.length I.2.length (incidence I.2)

private theorem translate_iff {I : ExactHittingSetInstance} (hw : ExactHittingSet.WellFormed I) :
    HexagonalSlitherLinkFeasible (translate I) ↔ ExactHittingSetFeasible I := by
  rw [translate, board_iff]
  let xs := I.2.flatten
  have row (j : ℕ) (hj : j < I.2.length) := hw _ (List.getElem_mem hj)
  constructor
  · rintro ⟨v,p,h⟩
    let W := (Finset.range I.1).filter fun a => v (xs.idxOf a)
    refine ⟨W, fun a ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1, ?_⟩
    intro s hs
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hs
    have hp := reads_iff.mp ⟨p,h⟩ j hj
    rw [prefix_eq hj (row j hj).1] at hp
    rw [← hp]
    congr 1
    apply List.filter_congr
    intro a ha
    simp [W, xs, (row j hj).2 a ha]
  · rintro ⟨W,_,hW⟩
    let v := fun i => decide (xs.getD i 0 ∈ W)
    refine ⟨v, reads_iff.mpr ?_⟩
    intro j hj
    rw [prefix_eq hj (row j hj).1, ← hW _ (List.getElem_mem hj)]
    congr 1
    apply List.filter_congr
    intro a ha
    have hx : a ∈ xs := List.mem_flatten.mpr ⟨_, List.getElem_mem hj, ha⟩
    change decide (xs.getD (xs.idxOf a) 0 ∈ W) = decide (a ∈ W)
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hx), List.getElem_idxOf]

/-! ### Polynomial time on the binary input

A marker for each successful test suffices for counting and for bounded quantification.
The two ranges used to emit the picture have lengths linear in list lengths. In particular,
there is no loop up to the (binary) size of the ground set.
-/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop PolyRaw
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private def valid (I : ExactHittingSetInstance) : Bool :=
  I.2.all fun s => s.all fun a => decide (a < I.1) && decide ((s.count a) = 1)

private theorem valid_iff (I : ExactHittingSetInstance) :
    valid I = true ↔ ExactHittingSet.WellFormed I := by
  simp only [valid, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    ExactHittingSet.WellFormed, List.nodup_iff_count_eq_one]
  grind

section Raw

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawGet (d : β) : PolyRaw fun z : List β × ℕ => z.1.getD z.2 d := by
  obtain ⟨F, hF, h⟩ := (dropTakeOne (β := β)).append (const [d])
  refine ⟨_, hF.comp polyFirstFrame, fun z => ?_⟩
  simp only [Function.comp_apply, h, List.take_one, List.head?_drop, List.getD_eq_getElem?_getD]
  cases z.1[z.2]? <;> simp only [Option.toList_none, Option.toList_some, List.nil_append,
    List.cons_append, encode_cons, firstFrame_delimit, Option.getD_none, Option.getD_some]

private theorem rawEq {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun q => decide (a q = b q) := (ha.pair hb).comp natEq

private theorem rawLt {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun q => decide (a q < b q) := (ha.pair hb).comp natLt

private theorem rawMod {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun q => a q % b q :=
  (ha.pair hb).comp (show PolyRaw (fun z : ℕ × ℕ => z.1 % z.2) from BinaryNatArith.natMod_raw)

private theorem rawNot {a : α → Bool} (ha : PolyRaw a) : PolyRaw fun q => !a q :=
  boolOp (fun t _ => !t) ha (const false)

private theorem rawCount {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun z : α × β => p z.1 z.2) : PolyRaw fun a => (l a).countP (p a) := by
  have marks := listFlatMap (f := fun a x => if p a x then [true] else []) hl
    (hp.ite (const [true]) nil)
  refine (marks.comp length).congr fun a => ?_
  generalize l a = xs
  induction xs with
  | nil => rfl
  | cons b xs ih => cases h : p a b <;> simp [h, ih]

private theorem rawAll {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun z : α × β => p z.1 z.2) : PolyRaw fun a => (l a).all (p a) := by
  refine (rawEq (rawCount hl hp) (hl.comp length)).congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.countP_eq_length, List.all_eq_true]

private theorem rawAny {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun z : α × β => p z.1 z.2) : PolyRaw fun a => (l a).any (p a) := by
  refine (rawLt (const 0) (rawCount hl hp)).congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.countP_pos_iff, List.any_eq_true]

private theorem rawRange (a b : ℕ) {l : α → List β} (hl : PolyRaw l) :
    PolyRaw fun x => List.range (a * (l x).length + b) := by
  have h := listFlatMap (f := fun _ _ => List.replicate a true) hl (const _)
  refine ((h.append (const (List.replicate b true))).comp rangeLength).congr fun x => ?_
  rw [List.length_append, List.length_replicate]
  generalize l x = xs
  suffices (xs.flatMap fun _ => List.replicate a true).length = a * xs.length by rw [this]
  induction xs with
  | nil => simp
  | cons y ys ih => simp [ih, Nat.mul_succ, Nat.add_comm]

/-- A bounded natural argument acts as an index into a fixed table. -/
private theorem rawTable {k : α → ℕ} (hk : PolyRaw k) (n : ℕ) (h : ∀ a, k a ≤ n)
    (f : ℕ → α → β) (hf : ∀ i, PolyRaw (f i)) : PolyRaw fun a => f (k a) a := by
  suffices ∀ b, PolyRaw fun a => f (min (k a) b) a from
    (this n).congr fun a => by rw [min_eq_left (h a)]
  intro b
  induction b with
  | zero => simpa using hf 0
  | succ b ih =>
    refine ((rawLt (const b) hk).ite (hf (b+1)) ih).congr fun a => ?_
    simp only [decide_eq_true_eq]
    split
    · rw [min_eq_right (by omega : b+1 ≤ k a)]
    · rw [min_eq_left (by omega : k a ≤ b), min_eq_left (by omega : k a ≤ b+1)]

private theorem rawBool {k : α → Bool} (hk : PolyRaw k) (f : Bool → α → β)
    (hf : ∀ i, PolyRaw (f i)) : PolyRaw fun a => f (k a) a := by
  refine (hk.ite (hf true) (hf false)).congr fun a => ?_
  cases k a <;> rfl

end Raw

private theorem rawValid : PolyRaw valid := by
  have ct : PolyRaw (fun z : (ExactHittingSetInstance × List ℕ) × ℕ => z.1.2.count z.2) := by
    simp only [List.count_eq_countP]
    apply rawCount (fst.comp snd)
    exact (rawEq snd (fst.comp snd)).congr fun a => by rw [Bool.eq_iff_iff]; simp
  unfold valid
  apply rawAll snd
  apply rawAll snd
  exact boolOp Bool.and (rawLt snd (fst.comp (fst.comp fst))) (rawEq ct (const 1))

private theorem rawSeen {α : Type} [BitstringEncoding α] {l : α → List ℕ} {x i : α → ℕ}
    (hl : PolyRaw l) (hx : PolyRaw x) (hi : PolyRaw i) :
    PolyRaw fun a => seen (l a) (x a) (i a) := by
  unfold seen
  apply rawAny (hl.comp zipIdx)
  exact boolOp Bool.and (rawEq (snd.comp fst) (fst.comp hx)) (rawLt (snd.comp snd) (fst.comp hi))

private theorem rawIncidence {α : Type} [BitstringEncoding α] {l : α → List (List ℕ)}
    {i j : α → ℕ} (hl : PolyRaw l) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw fun a => incidence (l a) (i a) (j a) := by
  unfold incidence
  apply rawAny ((hl.pair hj).comp (rawGet []))
  exact boolOp Bool.and (rawSeen (fst.comp (hl.comp flatten)) snd (fst.comp (hi.comp succ)))
    (rawNot (rawSeen (fst.comp (hl.comp flatten)) snd (fst.comp hi)))

private theorem rawInk {α : Type} [BitstringEncoding α] {l : α → List (List ℕ)}
    {x y : α → ℕ} (hl : PolyRaw l) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw fun a => ink (l a).flatten.length (l a).length (incidence (l a)) (x a) (y a) := by
  let i := fun a => (x a - 2) / 8
  let j := fun a => (y a - 2) / 12
  have hi : PolyRaw i := (hx.natSub (const 2)).natDiv (const 8)
  have hj : PolyRaw j := (hy.natSub (const 2)).natDiv (const 12)
  have hn := (hl.comp flatten).comp length
  have hm := hl.comp length
  have ht := rawMod (hx.natSub (const 2)) (const 8)
  have hr := (rawMod (hy.natSub (const 2)) (const 12)).comp succ
  have hs : PolyRaw fun a => high (i a) (j a) := rawEq (rawMod (hi.natAdd hj) (const 2)) (const 0)
  have hz : PolyRaw fun a => decide ((l a).length ≤ j a) := by
    refine (rawNot (rawLt hj hm)).congr fun a => ?_
    rw [Bool.eq_iff_iff]; simp
  have test := boolOp Bool.or (boolOp Bool.or (boolOp Bool.or (rawLt hx (const 2))
    (rawLt hy (const 2))) (rawLt hn hi)) hz
  unfold ink
  apply PolyRaw.ite test (const 0)
  apply rawTable ht 7 (by intro; omega) (fun t a =>
    mask (high (i a) (j a)) (decide (i a = 0)) (decide (i a = (l a).flatten.length))
      (incidence (l a) (i a) (j a)) t ((y a - 2) % 12 + 1))
  intro t
  apply rawTable hr 12 (by intro; omega) (fun r a =>
    mask (high (i a) (j a)) (decide (i a = 0)) (decide (i a = (l a).flatten.length))
      (incidence (l a) (i a) (j a)) t r)
  intro r
  apply rawBool hs (fun s a => mask s (decide (i a = 0)) (decide (i a = (l a).flatten.length))
    (incidence (l a) (i a) (j a)) t r)
  intro s
  apply rawBool (rawEq hi (const 0)) (fun b a => mask s b (decide (i a = (l a).flatten.length))
    (incidence (l a) (i a) (j a)) t r)
  intro b
  apply rawBool (rawEq hi hn) (fun z a => mask s b z (incidence (l a) (i a) (j a)) t r)
  intro z
  exact rawBool (rawIncidence hl hi hj) (fun h _ => mask s b z h t r) (fun _ => const _)

private theorem rawTranslate : PolyRaw translate := by
  unfold translate board
  apply listMap (rawRange 8 13 (snd.comp flatten))
  apply listMap (rawRange 12 3 (fst.comp snd))
  exact rawInk (fst.comp (fst.comp snd)) (fst.comp snd) snd

private def reduce (I : ExactHittingSetInstance) : HexagonalSlitherLinkInstance :=
  if valid I then translate I else []

private theorem reduce_poly : IsPolyTime fun x : List Bool =>
    bitEncode ((bitDecode (α := ExactHittingSetInstance) x).elim [] reduce) := by
  have hc : PolyCanonical ExactHittingSetInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  have hd : PolyDecodable ExactHittingSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have h : PolyRaw reduce := rawValid.ite rawTranslate nil
  exact (decodeElim hc hd h []).comp polyEncode

/-- **SAT reduces to HEXAGONAL SLITHER LINK.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Kölker (2012), Theorem 3. -/
public theorem satDec_polyManyOneRed_hexagonalSlitherLink :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hexagonalSlitherLinkDec := by
  classical
  apply ExactHittingSet.satDec_polyManyOneRed_exactHittingSet.trans
  refine ⟨_, reduce_poly, ?_⟩
  intro x
  rw [Bool.eq_iff_iff, exactHittingSetDec, hexagonalSlitherLinkDec, bitDecode_bitEncode]
  have bad : ¬WellFormed [] := by simp [WellFormed, width]
  cases h : bitDecode (α := ExactHittingSetInstance) x with
  | none => simp [bad]
  | some I =>
    by_cases hw : ExactHittingSet.WellFormed I
    · simp only [Option.elim_some, reduce, valid_iff, hw, ↓reduceIte, decide_eq_true_eq,
        true_and, translate_iff hw, show WellFormed (translate I) from board_wf _ _ _]
    · simp [reduce, valid_iff, hw, bad]

end MetaMathlibExt.Complexity.NPComplete.HexagonalSlitherLink
