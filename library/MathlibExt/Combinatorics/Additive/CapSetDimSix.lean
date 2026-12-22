/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`SqueezeBench/Problems/CapSet/README.md` (leansolving/SqueezeBench):
The source file and the applicable license files name no copyright holder.
Authors: P. Manrique, H. Xia, S. Szeider.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The dimension-six statement uses Mathlib's additive Roth number for the value tabulated at
commit e2e19eef093a77882da57f348def029533ec2d5e (not read; unverified).
-/
module

public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.CapSetDimFive
import MathlibExt.Combinatorics.Additive.CapSetDimFive.Basic
import MathlibExt.Combinatorics.Additive.CapSetDimFive.DimFourSections

/-!
# Largest cap set in dimension six

A subset of `𝔽₃⁶` with no nontrivial three-term arithmetic progression has at most 112 points,
and a cap of that size exists.

## References

* [A. Potechin, *Maximal caps in AG(6, 3)* (abstract)][potechin2008maximal].
* [Y. Edel, S. Ferret, I. Landjev and L. Storme, *The classification of the largest caps in
  AG(5, 3)* (Lemma 4.2)][edel2002largestcaps].
* [OEIS Foundation, *The On-Line Encyclopedia of Integer Sequences*
  (A090245)][oeisA090245] (not read; unverified).
* [P. Manrique, H. Xia and S. Szeider, *SqueezeBench*
  (CapSet README, Known values)][squeezebenchCapSet] (not read; unverified).
-/

namespace MathlibExt.Combinatorics.Additive.ThreeAPFreeValuesWanted
namespace CapSetDimSix

open Finset CapSetDimFive.Internal

private abbrev Space := Fin 6 → ZMod 3

-- Read the six coordinates as the digits of a base-three integer, most significant first.
private def index (x : Space) : ℕ :=
  (((((x 0).val * 3 + (x 1).val) * 3 + (x 2).val) * 3 + (x 3).val) * 3 + (x 4).val) * 3 +
    (x 5).val

private def point (k : ℕ) : Space := fun j => ((k / 3 ^ (5 - j.val) : ℕ) : ZMod 3)

-- Prepend a zero coordinate, cycle the seven coordinates, then subtract the new first
-- coordinate from all of them. The six remaining differences give the next point.
private def rotate (x : Space) : Space :=
  ![-x 5, x 0 - x 5, x 1 - x 5, x 2 - x 5, x 3 - x 5, x 4 - x 5]

private def indices : List ℕ := [1, 14, 32, 37, 89, 149, 151, 302].flatMap fun k =>
  (List.range 7).flatMap fun i =>
    let p := rotate^[i] (point k)
    [index p, index (-p)]

private def mask : ℕ := indices.foldl (fun acc k => acc ||| (1 <<< k)) 0

-- Enumerating the set bits gives the sorted indices for the shared base-three cap checker.
private def sortedIndices : List ℕ := (List.range (3 ^ 6)).filter mask.testBit

private lemma lowerBound_six : LowerBound 6 112 :=
  lowerBound_of_pts 6 112 mask.testBit sortedIndices (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private def score (w a b c : ℤ) : ℤ := w * (a ^ 2 + b ^ 2 + c ^ 2) + phi3 a b c

private def totalScore (w m : ℤ) : ℤ := w * (242 * m ^ 2 + 486 * m) + 2 * (729 * m - m ^ 3)

-- The direction and its negative are both included: this sum has 728 terms, not 364.
private lemma score_sum {s : Finset Space} (hs : IsCap s) (w : ℤ) :
    ∑ α ∈ univ.erase (0 : Space), score w (fiberZ s α 0) (fiberZ s α 1) (fiberZ s α 2) =
      totalScore w s.card := by
  unfold score totalScore
  rw [sum_add_distrib, ← mul_sum, hyperplane_quadratic_sum (n := 5),
    hyperplane_cubic_sum (n := 5) hs]
  rfl

private lemma exists_light_pencil {s : Finset Space} (hs : IsCap s) (w : ℤ) :
    ∃ α : Space, α ≠ 0 ∧ 728 * score w (fiberZ s α 0) (fiberZ s α 1) (fiberZ s α 2) ≤
      totalScore w s.card := by
  let D := univ.erase (0 : Space)
  let f (α : Space) := score w (fiberZ s α 0) (fiberZ s α 1) (fiberZ s α 2)
  have hd : D.card = 728 := by simp [D, Fintype.card_pi, card_erase_of_mem]
  have hn : D.Nonempty := card_pos.mp (by omega)
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty hn (fun α hα => h α (mem_erase.mp hα).1)
  change ∑ _ ∈ D, totalScore w s.card < ∑ α ∈ D, 728 * f α at hlt
  rw [sum_const, hd, ← mul_sum, nsmul_eq_mul] at hlt
  simp [D, f, score_sum hs] at hlt

private lemma pencil_bound {s : Finset Space} (hs : IsCap s) {α : Space} (hα : α ≠ 0)
    (t : ZMod 3) : (fiber s α t).card ≤ 45 := by
  apply fiber_upperBound (n := 5) _ hs hα t
  intro u hu
  have h := ((isCap_iff_threeAPFree u).mp hu).le_addRothNumber (subset_univ u)
  exact h.trans capSet_dim_five.le

-- One parallel class scores at most the mean. Its first two sizes determine the third.
private lemma exists_pencil_of_score {s : Finset Space} (hs : IsCap s) {m : ℕ} (hm : s.card = m)
    (w : ℤ) (P : ℕ × ℕ × ℕ → Prop) (check : ∀ a b : Fin 46, let c := m - (a.val + b.val)
      c ≤ 45 → 728 * score w a.val b.val c ≤ totalScore w m → P (sort3 a.val b.val c)) :
    ∃ α : Space, α ≠ 0 ∧ P (sort3 (fiber s α 0).card (fiber s α 1).card (fiber s α 2).card) := by
  obtain ⟨α, hα, h⟩ := exists_light_pencil hs w
  let n (t : ZMod 3) : Fin 46 := ⟨_, Nat.lt_succ_of_le (pencil_bound hs hα t)⟩
  have hsum := (fiber_card_sum s α).trans hm
  have hc : m - ((n 0).val + (n 1).val) = (fiber s α 2).card := by dsimp [n]; omega
  have ht := check (n 0) (n 1)
  dsimp only at ht
  rw [hc] at ht
  exact ⟨α, hα, ht (pencil_bound hs hα 2) (hm ▸ h)⟩

private lemma pencil_of_card_113 {s : Finset Space} (hs : IsCap s) (hm : s.card = 113) :
    ∃ α : Space, α ≠ 0 ∧
      sort3 (fiber s α 0).card (fiber s α 1).card (fiber s α 2).card ∈
        [(23, 45, 45), (24, 44, 45)] := by
  apply exists_pencil_of_score hs hm 58 (· ∈ [(23, 45, 45), (24, 44, 45)])
  decide +kernel

-- Record sections at levels 0, 1 and 2, in that order.
private abbrev Row := ℕ × ℕ × ℕ

private abbrev Rule := ℕ → ℕ → ℕ → Bool

private def size (r : Row) := r.1 + r.2.1 + r.2.2

private def line (v : Rule) (r : Row) := v r.1 r.2.1 r.2.2

private def pencil {n : ℕ} (s : Finset (Point n)) (α : Point n) : Row :=
  ((fiber s α 0).card, (fiber s α 1).card, (fiber s α 2).card)

private def row {n : ℕ} (s : Finset (Point n)) (α β : Point n) (i : ZMod 3) : Row :=
  ((cell s α β i 0).card, (cell s α β i 1).card, (cell s α β i 2).card)

private def Symm (v : Rule) := ∀ a b c, v a b c = v a c b ∧ v a b c = v b a c ∧
  v a b c = v b c a ∧ v a b c = v c a b ∧ v a b c = v c b a

private def Holds (n : ℕ) (v : Rule) := ∀ (s : Finset (Point n)), IsCap s →
  ∀ α : Point n, α ≠ 0 → line v (pencil s α) = true

private def admissible (v u : Rule) (a b c : Row) :=
  line v a && line v b && line v c && u (size a) (size b) (size c)

private lemma direction_ok {n : ℕ} {v u : Rule} (hv : Symm v) (hv' : Holds (n + 1) v)
    {s : Finset (Point (n + 2))} (hs : IsCap s) (hu : ∀ γ ≠ 0, line u (pencil s γ) = true)
    {α β : Point (n + 2)} (hind : IsIndepPair α β) :
    admissible v u (row s α β 0) (row s α β 1) (row s α β 2) = true := by
  have hr (i : ZMod 3) := row_inherits_subcap_predicate v hv hv' hs hind i
  simpa [admissible, row, size, line, pencil, hr, cell_row_sum] using hu α hind.1

private abbrev Grid := Row × Row × Row

private def columns (a b c : Row) : Grid :=
  ((a.1, b.1, c.1), (a.2.1, b.2.1, c.2.1), (a.2.2, b.2.2, c.2.2))

private def falling (a b c : Row) : Grid :=
  ((a.1, c.2.1, b.2.2), (b.1, a.2.1, c.2.2), (c.1, b.2.1, a.2.2))

private def rising (a b c : Row) : Grid :=
  ((a.1, b.2.1, c.2.2), (b.1, c.2.1, a.2.2), (c.1, a.2.1, b.2.2))

private def gridOK (v u : Rule) (g : Grid) := admissible v u g.1 g.2.1 g.2.2

private lemma sides_ok {n : ℕ} {v u : Rule} (hv : Symm v) (hv' : Holds (n + 1) v)
    {s : Finset (Point (n + 2))} (hs : IsCap s) (hu : ∀ γ ≠ 0, line u (pencil s γ) = true)
    {α β : Point (n + 2)} (hind : IsIndepPair α β) :
    let a := row s α β 0; let b := row s α β 1; let c := row s α β 2
    gridOK v u (columns a b c) = true ∧ gridOK v u (falling a b c) = true ∧
      gridOK v u (rising a b c) = true := by
  dsimp only
  have h₁ := direction_ok hv hv' hs hu (isIndepPair_swap hind)
  have h₂ := direction_ok hv hv' hs hu (isIndepPair_shear hind)
  have h₃ := direction_ok hv hv' hs hu (isIndepPair_shear2 hind)
  simp only [row, cell_swap s α β] at h₁
  simp only [row, cell_shear] at h₂
  simp only [row, cell_shear2] at h₃
  exact ⟨h₁, h₂, h₃⟩

-- A certificate combines the count of directions, the mixed cubic moment, and the quadratic
-- and cubic moments in each row. Rows of equal size receive equal weights.
private structure Weights where
  k : ℤ
  mixed : ℤ
  quad : ℕ → ℤ
  cubic : ℕ → ℤ

private def value (w : Weights) (a b c : Row) :=
  pencilDualValFast (fun _ => w.k) (fun _ => w.mixed) (fun _ => w.quad) (fun _ => w.cubic)
    a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2

private def total (n : ℕ) (w : Weights) (r : Row) : ℤ :=
  let q (x : ℕ) := (3 ^ n - 1 : ℤ) * (x : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * x
  let c (x : ℕ) := 2 * ((3 ^ (n + 1) : ℤ) * x - (x : ℤ) ^ 3)
  (3 ^ (n + 1) - 1 : ℤ) * w.k + (3 ^ n - 1 : ℤ) * r.1 * r.2.1 * r.2.2 * w.mixed +
    w.quad r.1 * q r.1 + w.cubic r.1 * c r.1 + w.quad r.2.1 * q r.2.1 +
    w.cubic r.2.1 * c r.2.1 + w.quad r.2.2 * q r.2.2 + w.cubic r.2.2 * c r.2.2

private lemma total_eq {n : ℕ} {s : Finset (Point (n + 2))} (hs : IsCap s)
    {α : Point (n + 2)} (hα : α ≠ 0) (w : Weights) :
    ∑ β ∈ extDuals α, value w (row s α β 0) (row s α β 1) (row s α β 2) =
      3 * total n w (pencil s α) := by
  simp only [value, row, pencilDualValFast_eq]
  exact sum_extDuals_pencilDualVal hs _ _ _ _ hα

private def rows (v : Rule) (n : ℕ) : List Row :=
  (List.range (n + 1)).flatMap fun i =>
    ((List.range (n - i + 1)).map fun j => (i, j, n - (i + j))).filter (line v)

private lemma mem_rows {v : Rule} {r : Row} (h : line v r = true) : r ∈ rows v (size r) := by
  rcases r with ⟨i, j, k⟩
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by dsimp [size]; omega), ?_⟩
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j, List.mem_range.mpr ?_, ?_⟩, h⟩
  · dsimp [size]; omega
  · simp [size]

private def valid0 (v : Rule) (a b : Row) (x : ℕ) :=
  v a.1 b.1 x && v x b.2.1 a.2.2 && v x a.2.1 b.2.2

private def valid1 (v : Rule) (a b : Row) (x : ℕ) :=
  v a.2.1 b.2.1 x && v a.1 x b.2.2 && v b.1 x a.2.2

private def valid2 (v : Rule) (a b : Row) (x : ℕ) :=
  v a.2.2 b.2.2 x && v b.1 a.2.1 x && v a.1 b.2.1 x

private def pencilOK (u : Rule) (g : Grid) := u (size g.1) (size g.2.1) (size g.2.2)

-- The first two rows determine the three transverse lines through each entry of the last row.
private def checkPair (v u : Rule) (w : Weights) (a b : Row) (m : ℕ) :=
  let xs := (List.range (m + 1)).filter (valid0 v a b)
  let ys := (List.range (m + 1)).filter (valid1 v a b)
  xs.all fun x => ys.all fun y =>
    let z := m - (x + y)
    let c : Row := (x, y, z)
    !(valid2 v a b z && v x y z && pencilOK u (columns a b c) && pencilOK u (falling a b c) &&
      pencilOK u (rising a b c)) || decide (0 ≤ value w a b c)

private def leastFirst (r : Row) := Nat.ble r.1 r.2.1 && Nat.ble r.1 r.2.2

private def checkGrids (v u : Rule) (w : Weights) (r : Row) : Bool :=
  (rows v r.1).all fun a => ((rows v r.2.1).filter leastFirst).all fun b =>
    checkPair v u w a b r.2.2

private lemma pair_sound {v u : Rule} {w : Weights} {a b c : Row}
    (hc : line v c = true) (h₁ : gridOK v u (columns a b c) = true)
    (h₂ : gridOK v u (falling a b c) = true) (h₃ : gridOK v u (rising a b c) = true)
    (hp : checkPair v u w a b (size c) = true) : 0 ≤ value w a b c := by
  obtain ⟨x, y, z⟩ := c
  simp only [gridOK, admissible, Bool.and_eq_true] at h₁ h₂ h₃
  have hx : valid0 v a b x = true := by
    simp only [valid0, Bool.and_eq_true]; exact ⟨⟨h₁.1.1.1, h₂.1.2⟩, h₃.1.2⟩
  have hy : valid1 v a b y = true := by
    simp only [valid1, Bool.and_eq_true]; exact ⟨⟨h₁.1.1.2, h₂.1.1.1⟩, h₃.1.1.2⟩
  have hz : valid2 v a b z = true := by
    simp only [valid2, Bool.and_eq_true]; exact ⟨⟨h₁.1.2, h₂.1.1.2⟩, h₃.1.1.1⟩
  have hm : size (x, y, z) - (x + y) = z := by simp [size]
  have h := List.all_eq_true.mp (List.all_eq_true.mp hp x
    (List.mem_filter.mpr ⟨List.mem_range.mpr (by dsimp [size]; omega), hx⟩)) y
    (List.mem_filter.mpr ⟨List.mem_range.mpr (by dsimp [size]; omega), hy⟩)
  change v x y z = true at hc
  simpa only [hm, hz, hc, pencilOK, h₁.2, h₂.2, h₃.2, Bool.and_self, Bool.not_true,
    Bool.false_or, decide_eq_true_eq] using h

-- A cyclic column permutation preserves the moments and all three transverse pencils.
private def rot (a : Row) : Row := (a.2.1, a.2.2, a.1)

private def Cyclic (v : Rule) := ∀ a b c, v b c a = v a b c

private lemma rot_size (a : Row) : size (rot a) = size a := by simp [rot, size]; omega

private lemma rot_line {v : Rule} (hv : Cyclic v) (a : Row) : line v (rot a) = line v a := hv ..

private lemma rot_adm {v u : Rule} (hv : Cyclic v) (a b c : Row) :
    admissible v u (rot a) (rot b) (rot c) = admissible v u a b c := by
  simp only [admissible, rot_line hv, rot_size]

private lemma cycled_adm {v u : Rule} (hu : Cyclic u) (a b c : Row) :
    admissible v u b c a = admissible v u a b c := by
  simp only [admissible, hu (size a) (size b) (size c)]
  ac_rfl

private lemma rot_value (w : Weights) (a b c : Row) :
    value w (rot a) (rot b) (rot c) = value w a b c := by
  simp only [value, rot, pencilDualValFast_eq, pencilDualVal, crossCubic3x3, phi3,
    Nat.add_left_comm, Nat.add_comm]
  ring

private def Fits (v u : Rule) (a b c : Row) :=
  line v a = true ∧ line v b = true ∧ line v c = true ∧ gridOK v u (columns a b c) = true ∧
    gridOK v u (falling a b c) = true ∧ gridOK v u (rising a b c) = true

private lemma rotate_fits {v u : Rule} (hv : Cyclic v) (hu : Cyclic u) {a b c : Row}
    (h : Fits v u a b c) : Fits v u (rot a) (rot b) (rot c) := by
  obtain ⟨ha, hb, hc, h₁, h₂, h₃⟩ := h
  refine ⟨(rot_line hv _).trans ha, (rot_line hv _).trans hb, (rot_line hv _).trans hc, ?_, ?_, ?_⟩
  · let g := columns a b c
    exact (cycled_adm hu g.1 g.2.1 g.2.2).trans h₁
  · let g := falling a b c
    exact (rot_adm hv g.2.1 g.2.2 g.1).trans ((cycled_adm hu g.1 g.2.1 g.2.2).trans h₂)
  · let g := rising a b c
    exact (rot_adm hv g.2.2 g.1 g.2.1).trans
      ((cycled_adm hu g.2.1 g.2.2 g.1).trans ((cycled_adm hu g.1 g.2.1 g.2.2).trans h₃))

private lemma grid_sound {v u : Rule} (hv : Cyclic v) (hu : Cyclic u) {w : Weights}
    {a b c : Row} (h : Fits v u a b c)
    (hc : checkGrids v u w (size a, size b, size c) = true) : 0 ≤ value w a b c := by
  have go {x y z : Row} (g : Fits v u x y z) (ex : size x = size a) (ey : size y = size b)
      (ez : size z = size c) (hle : leastFirst y = true) : 0 ≤ value w x y z := by
    have hp := List.all_eq_true.mp (List.all_eq_true.mp hc x (ex ▸ mem_rows g.1)) y
      (List.mem_filter.mpr ⟨ey ▸ mem_rows g.2.1, hle⟩)
    exact pair_sound g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2 (ez ▸ hp)
  by_cases h0 : leastFirst b = true
  · exact go h rfl rfl rfl h0
  have hr := rotate_fits hv hu h
  by_cases h1 : leastFirst (rot b) = true
  · rw [← rot_value w a b c]; exact go hr (rot_size _) (rot_size _) (rot_size _) h1
  have h2 : leastFirst (rot (rot b)) = true := by
    simp [leastFirst, rot, Nat.ble_eq] at h0 h1 ⊢; omega
  rw [← rot_value w a b c, ← rot_value w (rot a) (rot b) (rot c)]
  apply go (rotate_fits hv hu hr) _ _ _ h2 <;> simp only [rot_size]

private lemma exclude {n : ℕ} {v u : Rule} (hv : Symm v) (hv' : Holds (n + 1) v)
    (hcy : Cyclic u) {s : Finset (Point (n + 2))} (hs : IsCap s)
    (hu : ∀ γ ≠ 0, line u (pencil s γ) = true)
    {α : Point (n + 2)} (hα : α ≠ 0) {r : Row} (w : Weights)
    (hc : checkGrids v u w r = true) (ht : total n w r < 0) : pencil s α ≠ r := by
  rintro rfl
  have h := total_eq hs hα w
  have nonneg : 0 ≤ ∑ β ∈ extDuals α, value w (row s α β 0) (row s α β 1) (row s α β 2) := by
    refine sum_nonneg fun β hβ => ?_
    have hi : IsIndepPair α β := ⟨hα, mem_extDuals.mp hβ⟩
    have hr (i : ZMod 3) := row_inherits_subcap_predicate v hv hv' hs hi i
    obtain ⟨h₁, h₂, h₃⟩ := sides_ok hv hv' hs hu hi
    apply grid_sound (fun a b c => (hv a b c).2.2.1.symm) hcy
      (⟨hr 0, hr 1, hr 2, h₁, h₂, h₃⟩ : Fits v u (row s α β 0) (row s α β 1) (row s α β 2))
    simpa only [size, row, cell_row_sum, pencil] using hc
  omega

-- Changing the sign of the normal or translating the cap realizes any ordering of a pencil.
private def Occurs (n m : ℕ) (r : Row) := ∃ (s : Finset (Point n)) (α : Point n),
  IsCap s ∧ s.card = m ∧ α ≠ 0 ∧ pencil s α = r

private lemma occurs_swap {n m a b c : ℕ} (h : Occurs n m (a, b, c)) : Occurs n m (a, c, b) := by
  obtain ⟨s, α, hs, hm, hα, he⟩ := h
  refine ⟨s, α + α, hs, hm, point_double_ne_zero hα, ?_⟩
  simpa [pencil, fiber_double_zero, fiber_double_one, fiber_double_two] using
    congrArg (fun t : Row => (t.1, t.2.2, t.2.1)) he

private lemma occurs_cycle {n m a b c : ℕ} (h : Occurs n m (a, b, c)) : Occurs n m (c, a, b) := by
  obtain ⟨s, α, hs, hm, hα, he⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by simpa [funext_iff] using hα
  let v : Point n := Pi.single i (α i)
  have hv : dot α v = 1 := by
    rw [dot, sum_eq_single i]
    · simpa [v] using (by decide : ∀ x : ZMod 3, x ≠ 0 → x * x=1) _ hi
    · intro j _ hj; simp [v, Pi.single_eq_of_ne hj]
    · simp
  let t := s.image (· + v)
  have hcard : t.card = s.card := card_image_of_injective _ (add_left_injective v)
  have hf (j : ZMod 3) : (fiber t α (j + 1)).card = (fiber s α j).card := by
    have e : fiber t α (j + 1) = (fiber s α j).image (· + v) := by
      ext x
      simp only [fiber, t, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hd⟩
        exact ⟨y, ⟨hy, by simpa [dot_add_right, hv] using hd⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hd⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, by rw [dot_add_right, hd, hv]⟩
    rw [e, card_image_of_injective _ (add_left_injective v)]
  have ht : ThreeAPFree (t : Set (Point n)) := by
    change ThreeAPFree (↑(s.image (· + v)) : Set (Point n))
    rw [coe_image, show (· + v) = (v +ᵥ ·) from funext fun x => add_comm x v, Set.image_vadd]
    exact ((isCap_iff_threeAPFree s).mp hs).vadd_set
  refine ⟨t, α, (isCap_iff_threeAPFree t).mpr ht, hcard.trans hm, hα, ?_⟩
  change ((fiber t α (2 + 1)).card, (fiber t α (0 + 1)).card, (fiber t α (1 + 1)).card) = _
  rw [hf, hf, hf]
  exact congrArg (fun r : Row => (r.2.2, r.1, r.2.1)) he

private lemma occurs_sort {n m a b c : ℕ} (h : Occurs n m (a, b, c)) :
    Occurs n m (sort3 a b c) := by
  unfold sort3
  split <;> split <;> (try split)
  all_goals first
    | exact h
    | exact occurs_swap h
    | exact occurs_cycle h
    | exact occurs_cycle (occurs_cycle h)
    | exact occurs_swap (occurs_cycle h)
    | exact occurs_cycle (occurs_swap h)

private def trivialRule : Rule := fun _ _ _ => true

-- Exclude these four profiles first; they then restrict the transverse pencils in the fifth check.
private def firstFour : List Row := [(5, 20, 20), (6, 19, 20), (7, 18, 20), (7, 19, 19)]

private def avoidFour (a b c : ℕ) : Bool := !(firstFour.contains (sort3Fast a b c))

private lemma avoidFour_cyclic : Cyclic avoidFour := by
  intro a b c
  have e : sort3 b c a = sort3 a b c := (sort3_comm23 b a c).trans (sort3_comm12 a b c)
  simpa only [sort3, sort3Fast, Nat.ble_eq, avoidFour] using
    congrArg (fun x => !(firstFour.contains x)) e

private def fiveLine (a b c : ℕ) : Bool :=
  Nat.ble a 20 && Nat.ble b 20 && Nat.ble c 20 && Nat.ble (a + b + c) 45 &&
  (!(Nat.beq (a + b + c) 45) || (Nat.beq a 15 && Nat.beq b 15 && Nat.beq c 15) ||
    ((Nat.beq a 9 || Nat.beq a 18) && (Nat.beq b 9 || Nat.beq b 18) &&
      (Nat.beq c 9 || Nat.beq c 18)))

-- These integer separating forms were found by solving a linear feasibility problem on grids.
-- For each one, Lean checks nonnegativity on every admissible refinement and a negative total.
private def weights20_20_5 : Weights := ⟨-4238685, 1733454,
  fun x => if x = 20 then -4238685 else 1444545,
  fun x => if x = 20 then -218180 else -64202⟩

private def weights19_20_6 : Weights := ⟨-112682034, 18267606,
  fun x => if x = 19 then 11888442 else if x = 20 then -112682034 else 18267606,
  fun x => if x = 19 then 257744 else if x = 20 then -5205805 else -451052⟩

private def weights20_18_7 : Weights := ⟨-4310579673, 563686128,
  fun x => if x = 20 then -4310579673 else if x = 18 then 1028205252 else 535994757,
  fun x => if x = 20 then -197248705 else if x = 18 then 33442284 else 25484438⟩

private def weights19_19_7 : Weights := ⟨-2295494, 1944,
  fun x => if x = 19 then 2637 else 1188,
  fun x => if x = 19 then 62 else 24⟩

private def weights19_18_8 : Weights := ⟨-103594063, 87156,
  fun x => if x = 19 then 4095 else if x = 18 then 187110 else 155466,
  fun x => if x = 19 then -910 else if x = 18 then 6520 else 7008⟩

private def weights45_45_23 : Weights := ⟨-419175, 36477,
  fun x => if x = 45 then -419175 else 0,
  fun x => if x = 45 then -18227 else 0⟩

private def weights45_44_24 : Weights := ⟨-3984842304, 141562512,
  fun x => if x = 45 then -3984842304 else if x = 44 then 672677460 else 87924447,
  fun x => if x = 45 then -157689065 else if x = 44 then 13962780 else -617526⟩

private lemma check20_20_5 :
    checkGrids validLine4Clean trivialRule weights20_20_5 (20, 20, 5) = true ∧
      total 3 weights20_20_5 (20, 20, 5) < 0 := by decide +kernel

private lemma check19_20_6 :
    checkGrids validLine4Clean trivialRule weights19_20_6 (19, 20, 6) = true ∧
      total 3 weights19_20_6 (19, 20, 6) < 0 := by decide +kernel

private lemma check20_18_7 :
    checkGrids validLine4Clean trivialRule weights20_18_7 (20, 18, 7) = true ∧
      total 3 weights20_18_7 (20, 18, 7) < 0 := by decide +kernel

private lemma check19_19_7 :
    checkGrids validLine4Clean trivialRule weights19_19_7 (19, 19, 7) = true ∧
      total 3 weights19_19_7 (19, 19, 7) < 0 := by decide +kernel

private lemma check19_18_8 :
    checkGrids validLine4Clean avoidFour weights19_18_8 (19, 18, 8) = true ∧
      total 3 weights19_18_8 (19, 18, 8) < 0 := by decide +kernel

-- In dimension six it suffices to constrain the sections of the full 45 - point slices.
private lemma check45_45_23 :
    checkGrids fiveLine trivialRule weights45_45_23 (45, 45, 23) = true ∧
      total 4 weights45_45_23 (45, 45, 23) < 0 := by decide +kernel

private lemma check45_44_24 :
    checkGrids fiveLine trivialRule weights45_44_24 (45, 44, 24) = true ∧
      total 4 weights45_44_24 (45, 44, 24) < 0 := by decide +kernel

private lemma reject {n m : ℕ} {v u : Rule} (hv : Symm v) (hv' : Holds (n + 1) v)
    (hcy : Cyclic u)
    (hu : ∀ (s : Finset (Point (n + 2))), IsCap s → s.card = m →
      ∀ γ ≠ 0, line u (pencil s γ) = true) {r : Row} (w : Weights)
    (check : checkGrids v u w r = true ∧ total n w r < 0) : ¬ Occurs (n + 2) m r := by
  rintro ⟨s, α, hs, hm, hα, he⟩
  exact exclude hv hv' hcy hs (hu s hs hm) hα w check.1 check.2 he

private lemma first_four_absent {a b c : ℕ} (h : Occurs 5 45 (a, b, c)) :
    sort3 a b c ∉ firstFour := by
  have occ := occurs_sort h
  intro hin
  simp only [firstFour, List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with e | e | e | e <;> rw [e] at occ
  · exact reject validLine4Clean_sym validLine4Clean_holds (fun _ _ _ => rfl) (by intros; rfl)
      weights20_20_5 check20_20_5
      (occurs_cycle (occurs_cycle occ))
  · exact reject validLine4Clean_sym validLine4Clean_holds (fun _ _ _ => rfl) (by intros; rfl)
      weights19_20_6 check19_20_6
      (occurs_cycle (occurs_cycle occ))
  · exact reject validLine4Clean_sym validLine4Clean_holds (fun _ _ _ => rfl) (by intros; rfl)
      weights20_18_7 check20_18_7
      (occurs_swap (occurs_cycle occ))
  · exact reject validLine4Clean_sym validLine4Clean_holds (fun _ _ _ => rfl) (by intros; rfl)
      weights19_19_7 check19_19_7
      (occurs_cycle (occurs_cycle occ))

private lemma five_absent {a b c : ℕ} (h : Occurs 5 45 (a, b, c)) :
    sort3 a b c ∉ (8, 18, 19) :: firstFour := by
  simp only [List.mem_cons, not_or]
  refine ⟨?_, first_four_absent h⟩
  intro e
  have occ := occurs_sort h
  rw [e] at occ
  apply reject validLine4Clean_sym validLine4Clean_holds avoidFour_cyclic _ weights19_18_8
    check19_18_8 (occurs_swap (occurs_cycle occ))
  intro s hs hm γ hγ
  have ho : Occurs 5 45 (pencil s γ) := ⟨s, γ, hs, hm, hγ, rfl⟩
  simpa [line, pencil, avoidFour, sort3Fast, sort3, Nat.ble_eq] using first_four_absent ho

-- Subtract the common score of the two extremal profiles. The remaining scores sum to zero;
-- after the five negative profiles are excluded, each individual score must vanish.
private lemma spectrum45 {s : Finset (Point 5)} (hs : IsCap s) (hm : s.card = 45) {α : Point 5}
    (hα : α ≠ 0) : sort3 (fiber s α 0).card (fiber s α 1).card (fiber s α 2).card ∈
      [(9, 18, 18), (15, 15, 15)] := by
  let D := univ.erase (0 : Point 5)
  let h (β : Point 5) (i : ZMod 3) := fiberZ s β i
  let f (β : Point 5) := 27 * (h β 0 ^ 2 + h β 1 ^ 2 + h β 2 ^ 2) +
    phi3 (h β 0) (h β 1) (h β 2) - 18225
  have hsum : ∑ β ∈ D, f β = 0 := by
    simp only [D, f, h, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      hyperplane_quadratic_sum (n := 4), hyperplane_cubic_sum (n := 4) hs, hm, sum_const]
    have hd : (univ.erase (0 : Point 5)).card = 242 := by
      simp [Fintype.card_pi, card_erase_of_mem]
    rw [hd]; decide
  have each (β : Point 5) (hb : β ≠ 0) : 0 ≤ f β ∧
      (f β = 0 → sort3 (fiber s β 0).card (fiber s β 1).card (fiber s β 2).card ∈
        [(9, 18, 18), (15, 15, 15)]) := by
    have check : ∀ a b : Fin 21, let c := 45 - (a.val + b.val)
      let w := 27 * ((a.val : ℤ) ^ 2 + (b.val : ℤ) ^ 2 + (c : ℤ) ^ 2) + phi3 a.val b.val c - 18225
      c ≤ 20 → sort3 a.val b.val c ∉ (8, 18, 19) :: firstFour →
        0 ≤ w ∧ (w = 0 → sort3 a.val b.val c ∈ [(9, 18, 18), (15, 15, 15)]) := by decide +kernel
    let sz (i : ZMod 3) : Fin 21 := ⟨_, Nat.lt_succ_of_le (fiber_upperBound upperBound_4 hs hb i)⟩
    have hu := (fiber_card_sum s β).trans hm
    have hc : 45 - ((sz 0).val + (sz 1).val) = (fiber s β 2).card := by dsimp [sz]; omega
    have hc' := check (sz 0) (sz 1)
    dsimp only at hc'
    rw [hc] at hc'
    exact hc' (fiber_upperBound upperBound_4 hs hb 2) (five_absent ⟨s, β, hs, hm, hb, rfl⟩)
  have h0 := (sum_eq_zero_iff_of_nonneg fun β hβ => (each β (mem_erase.mp hβ).1).1).mp hsum
  exact (each α hα).2 (h0 α (mem_erase.mpr ⟨hα, mem_univ _⟩))

private lemma fiveLine_sym : Symm fiveLine := by
  intro a b c
  simp [fiveLine, Nat.add_left_comm, Nat.add_comm, Bool.and_assoc,
    Bool.and_left_comm, Bool.and_comm]

private lemma fiveLine_holds : Holds 5 fiveLine := by
  intro s hs α hα
  have hc := fiber_card_sum s α
  have hb := (((isCap_iff_threeAPFree s).mp hs).le_addRothNumber (subset_univ s)).trans
    capSet_dim_five.le
  have h20 (i : ZMod 3) := fiber_upperBound upperBound_4 hs hα i
  let a : Fin 21 := ⟨_, Nat.lt_succ_of_le (h20 0)⟩
  let b : Fin 21 := ⟨_, Nat.lt_succ_of_le (h20 1)⟩
  let c : Fin 21 := ⟨_, Nat.lt_succ_of_le (h20 2)⟩
  have chk : ∀ a b c : Fin 21, a.val + b.val + c.val ≤ 45 →
      (a.val + b.val + c.val = 45 → sort3 a.val b.val c.val ∈ [(9, 18, 18), (15, 15, 15)]) →
      fiveLine a.val b.val c.val = true := by decide +kernel
  exact chk a b c (hc.trans_le hb) (fun hm => spectrum45 hs (hc.symm.trans hm) hα)

private lemma no_cap_113 {s : Finset (Point 6)} (hs : IsCap s) (hm : s.card = 113)
    (hp : ∃ α : Point 6, α ≠ 0 ∧
      sort3 (fiber s α 0).card (fiber s α 1).card (fiber s α 2).card ∈
        [(23, 45, 45), (24, 44, 45)]) : False := by
  obtain ⟨α, hα, he⟩ := hp
  have occ : Occurs 6 113 (pencil s α) := ⟨s, α, hs, hm, hα, rfl⟩
  have h := occurs_sort occ
  change Occurs 6 113 (sort3 (fiber s α 0).card (fiber s α 1).card (fiber s α 2).card) at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with e | e <;> rw [e] at h
  · exact reject fiveLine_sym fiveLine_holds (fun _ _ _ => rfl) (by intros; rfl)
      weights45_45_23 check45_45_23 (occurs_swap (occurs_cycle h))
  · exact reject fiveLine_sym fiveLine_holds (fun _ _ _ => rfl) (by intros; rfl)
      weights45_44_24 check45_44_24 (occurs_swap (occurs_cycle h))

end CapSetDimSix

open CapSetDimSix

/-- **Largest cap set in dimension six.** Let $\mathbb{F}_3$ be the field with three elements.
The largest subset of $\mathbb{F}_3^6$ containing no three-term arithmetic progression, that is,
no elements $a, b, c$ of the subset with $a + c = 2b$ and $a \neq b$, has exactly $112$ elements.

Over $\mathbb{F}_3$ these subsets are exactly the caps: sets with no three distinct collinear
points.

Source: A. Potechin, *Maximal caps in AG(6,3)*, Des. Codes Cryptogr. 46
(2008), 243–259; OEIS A090245; listed in SqueezeBench
`SqueezeBench/Problems/CapSet/README.md`. -/
public theorem capSet_dim_six :
    addRothNumber (Finset.univ : Finset (Fin 6 → ZMod 3)) = 112 := by
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply addRothNumber_lt_of_forall_not_threeAPFree
    intro s hs hf
    have hcap := (CapSetDimFive.Internal.isCap_iff_threeAPFree s).mpr hf
    have hcard := (Finset.mem_powersetCard.mp hs).2
    exact no_cap_113 hcap hcard (pencil_of_card_113 hcap hcard)
  · obtain ⟨s, hs, hc⟩ := lowerBound_six
    exact hc.trans (((CapSetDimFive.Internal.isCap_iff_threeAPFree s).mp hs).le_addRothNumber
      (Finset.subset_univ s))

end MathlibExt.Combinatorics.Additive.ThreeAPFreeValuesWanted
