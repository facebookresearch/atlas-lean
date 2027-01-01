/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.Carleson.Grid

/-!
# Time-frequency tiles

A top specifies a time cell and one integer frequency. Its tree contains the tiles
whose time cell lies in that cell and whose frequency interval contains that frequency.
-/

@[expose] public section

noncomputable section

open Finset

namespace MathlibExt.Analysis.HarmonicAnalysis.Carleson

/-- A level, time-cell index and integer frequency. For tiles the frequency is the left
endpoint, and for a tree top it is any frequency common to the tree. -/
structure Tile where
  l : ℕ
  j : ℕ
  b : ℤ
  deriving DecidableEq

/-- Left endpoint of the interval in the shifted frequency grid containing `n`. -/
def base (τ : ℤ) (l : ℕ) (n : ℤ) : ℤ := n - (n - τ) % width l

/-- Frequency membership. -/
def Tile.contains (p : Tile) (n : ℤ) : Prop := p.b ≤ n ∧ n < p.b + width p.l

/-- Membership in the right half of the frequency interval. -/
def Tile.right (p : Tile) (n : ℤ) : Prop :=
  (width p.l : ℤ) ≤ 2 * (n - p.b) ∧ n < p.b + width p.l

/-- Time containment in a dyadic cell, including equality. -/
def Tile.inside (p t : Tile) : Prop := t.l ≤ p.l ∧ p.j / width (p.l - t.l) = t.j

/-- Membership in the tree below `t`. -/
def Tile.below (p t : Tile) : Prop := p.inside t ∧ p.contains t.b

/-- At levels `12` through `D`, take each shifted frequency cell meeting `[-B,B+1]`
with all time indices `j < 2^l`. -/
def tiles (B D : ℕ) (τ : ℤ) : Finset Tile :=
  (Icc 12 D).biUnion fun l =>
    ((Icc (-(B : ℤ)) (B + 1 : ℤ)).image (base τ l)).biUnion fun b =>
      (range (width l)).image fun j => ⟨l, j, b⟩

/-- A frequency lies in the interval starting at its rounded-down endpoint. -/
theorem base_bounds (τ : ℤ) (l : ℕ) (n : ℤ) :
    base τ l n ≤ n ∧ n < base τ l n + width l := by
  have hw : 0 < (width l : ℤ) := by unfold width; positivity
  have h₁ := Int.emod_nonneg (n - τ) hw.ne'
  have h₂ := Int.emod_lt_of_pos (n - τ) hw
  unfold base; omega

/-- All endpoints at a level have the same residue as the shift. -/
theorem base_modEq (τ : ℤ) (l : ℕ) (n : ℤ) : base τ l n ≡ τ [ZMOD width l] := by
  have h := Int.mod_modEq (n - τ) (width l)
  simpa [base] using (Int.ModEq.refl n).sub h

/-- The aligned interval which contains a frequency is unique. -/
theorem base_eq {τ b n : ℤ} {l : ℕ} (hb : b ≡ τ [ZMOD width l])
    (hn : b ≤ n) (hn' : n < b + width l) : base τ l n = b := by
  have he : (n - τ) % (width l : ℤ) = n - b :=
    ((Int.ModEq.refl n).sub hb.symm).eq.trans (Int.emod_eq_of_lt (by omega) (by omega))
  unfold base; rw [he]; ring

/-- The level, time index and frequency index ranges in the tile collection. -/
theorem mem_tiles {B D : ℕ} {τ : ℤ} {p : Tile} : p ∈ tiles B D τ ↔
    (12 ≤ p.l ∧ p.l ≤ D) ∧ p.j < width p.l ∧
      ∃ n ∈ Icc (-(B : ℤ)) ((B : ℤ) + 1), base τ p.l n = p.b := by
  rcases p with ⟨l, j, b⟩
  simp [tiles, mem_biUnion, mem_image, and_assoc, and_left_comm, and_comm]

/-- Alignment of a tile's frequency endpoint. -/
private theorem aligned {B D : ℕ} {τ : ℤ} {p : Tile} (hp : p ∈ tiles B D τ) :
    p.b ≡ τ [ZMOD width p.l] := by
  obtain ⟨n, _, hn⟩ := (mem_tiles.mp hp).2.2
  exact hn ▸ base_modEq τ p.l n

/-- A frequency in the right half belongs to the full interval. -/
theorem Tile.right_contains {p : Tile} {n : ℤ} (h : p.right n) : p.contains n := by
  unfold Tile.right at h; unfold Tile.contains; omega

/-- In the same shifted grid, two intervals of equal level sharing a frequency
have the same left endpoint. -/
theorem same_base {B D : ℕ} {τ ξ : ℤ} {p r : Tile} (hp : p ∈ tiles B D τ) (hr : r ∈ tiles B D τ)
    (he : p.l = r.l) (h₁ : p.contains ξ) (h₂ : r.contains ξ) : p.b = r.b := by
  rw [← base_eq (aligned hp) h₁.1 h₁.2, ← base_eq (aligned hr) h₂.1 h₂.2, he]

private theorem same_side {p : Tile} {τ c : ℤ} (hp : p.b ≡ τ [ZMOD width p.l])
    (hc : c ≡ τ [ZMOD width p.l]) {x y : ℤ} (hx : p.contains x) (hy : p.contains y) :
    c ≤ x ↔ c ≤ y := by
  have hw : (0 : ℤ) < width p.l := by unfold width; positivity
  have hn : ¬(p.b < c ∧ c < p.b + width p.l) := by
    rintro ⟨h₁, h₂⟩
    have he := (base_eq hp h₁.le h₂).symm.trans (base_eq hc le_rfl (by omega))
    omega
  unfold Tile.contains at hx hy
  omega

/-- An aligned shorter frequency interval lies in one half of the longer interval
whenever they overlap. -/
theorem nested {B D : ℕ} {τ ξ n : ℤ} {p r : Tile} (hp : p ∈ tiles B D τ) (hr : r ∈ tiles B D τ)
    (hl : p.l < r.l) (h₁ : p.contains ξ) (h₂ : r.contains ξ) (hn : p.contains n) :
    r.contains n ∧ (r.right n ↔ r.right ξ) := by
  have hd : (width p.l : ℤ) ∣ (width r.l : ℤ) := by exact_mod_cast Nat.pow_dvd_pow 2 hl.le
  have hh : (width p.l : ℤ) ∣ (width (r.l - 1) : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow 2 (show p.l ≤ r.l - 1 by omega)
  have hw : width r.l = width (r.l - 1) * 2 := by
    rw [width, width, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hb := (aligned hr).of_dvd hd
  have hstart := same_side (aligned hp) hb hn h₁
  have hend := same_side (aligned hp) (hb.add hd.modEq_zero_int |>.trans (by simp)) hn h₁
  have hmid := same_side (aligned hp) (hb.add hh.modEq_zero_int |>.trans (by simp)) hn h₁
  unfold Tile.contains at h₂
  unfold Tile.contains Tile.right
  omega

/-- Rounding to a finer frequency grid before a coarser grid gives the same endpoint. -/
theorem base_base (τ : ℤ) {i j : ℕ} (hij : i ≤ j) (n : ℤ) :
    base τ j (base τ i n) = base τ j n := by
  let p : Tile := ⟨i, 0, base τ i n⟩
  have hp : p.b ≡ τ [ZMOD width p.l] := base_modEq _ _ _
  have hd : (width i : ℤ) ∣ (width j : ℤ) := by exact_mod_cast Nat.pow_dvd_pow 2 hij
  have hb := (base_modEq τ j n).of_dvd hd
  have hn : p.contains n := base_bounds τ i n
  have hw : 0 < (width p.l : ℤ) := by unfold width; positivity
  have hm : p.contains (base τ i n) := ⟨le_rfl, lt_add_of_pos_right _ hw⟩
  have he := same_side hp hb hm hn
  have he' := same_side hp (hb.add hd.modEq_zero_int |>.trans (by simp)) hm hn
  exact base_eq (base_modEq _ _ _) (he.mpr (base_bounds τ j n).1)
    (lt_of_not_ge fun hu => (base_bounds τ j n).2.not_ge (he'.mp hu))

/-- Membership in a frequency interval in terms of its unique endpoint. -/
theorem contains_iff {B D : ℕ} {τ n : ℤ} {p : Tile} (hp : p ∈ tiles B D τ) :
    p.contains n ↔ base τ p.l n = p.b := by
  exact ⟨fun h => base_eq (aligned hp) h.1 h.2, fun h => by
    unfold Tile.contains; rw [← h]; exact base_bounds _ _ _⟩

/-- For `t.l ≤ p.l ≤ D + 6`, each point of the time cell of `p` has index
`p.j / 2^(p.l - t.l)` at level `t.l`, by `Nat.div_div_eq_div_mul`. -/
theorem ancestor_index {D : ℕ} {p t : Tile} (hl : p.l ≤ D + 6) (ht : t.l ≤ p.l)
    {x : Point D} (hx : x ∈ cell D p.l p.j) :
    x.val / width (D + 6 - t.l) = p.j / width (p.l - t.l) := by
  have he := (mem_filter.mp hx).2
  rw [← he, Nat.div_div_eq_div_mul]
  congr 1
  rw [width, width, width, ← pow_add, show D + 6 - p.l + (p.l - t.l) = D + 6 - t.l by omega]

/-- For `p.l ≤ D + 6`, `p.inside t` implies inclusion of the corresponding sample sets. -/
theorem cell_subset {D : ℕ} {p t : Tile} (hl : p.l ≤ D + 6) (ht : p.inside t) :
    cell D p.l p.j ⊆ cell D t.l t.j := fun _ hx =>
  mem_filter.mpr ⟨mem_univ _, (ancestor_index hl ht.1 hx).trans ht.2⟩

/-- For `t.l ≤ p.l ≤ D + 6`, if the time cells share a sample then `p.inside t`. -/
theorem inside_of_meet {D : ℕ} {p t : Tile} (hl : p.l ≤ D + 6) (ht : t.l ≤ p.l)
    {x : Point D} (hx : x ∈ cell D p.l p.j) (hy : x ∈ cell D t.l t.j) : p.inside t :=
  ⟨ht, (ancestor_index hl ht hx).symm.trans (mem_filter.mp hy).2⟩

/-- The finite set of all tops whose trees meet the collection. -/
def tops (P : Finset Tile) : Finset Tile :=
  P.biUnion fun p => (range (p.l + 1)).biUnion fun l =>
    (Ico p.b (p.b + width p.l)).image fun b => ⟨l, p.j / width (p.l - l), b⟩

/-- Membership of the finite set of candidate tops. -/
theorem mem_tops {P : Finset Tile} {t : Tile} : t ∈ tops P ↔ ∃ p ∈ P, p.below t := by
  constructor
  · rintro ht
    obtain ⟨p, hp, h⟩ := mem_biUnion.mp ht
    obtain ⟨l, hl, h⟩ := mem_biUnion.mp h
    obtain ⟨b, hb, rfl⟩ := mem_image.mp h
    exact ⟨p, hp, ⟨Nat.le_of_lt_succ (mem_range.mp hl), rfl⟩, mem_Ico.mp hb⟩
  · rintro ⟨p, hp, ⟨hl, hj⟩, hb⟩
    exact mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr ⟨t.l, mem_range.mpr (Nat.lt_succ_of_le hl),
      mem_image.mpr ⟨t.b, mem_Ico.mpr hb, by rw [hj]⟩⟩⟩

/-- Sum of squares on the upper part of a tree. -/
def upperEnergy (a : Tile → ℂ) (P : Finset Tile) (t : Tile) : ℝ := by
  classical
  exact ∑ p ∈ P with p.below t ∧ p.right t.b, ‖a p‖ ^ 2

/-- Uniform bound on the energy of all upper trees. -/
def Size (a : Tile → ℂ) (P : Finset Tile) (s : ℝ) : Prop :=
  ∀ t : Tile, upperEnergy a P t ≤ s ^ 2 * len t.l

/-- Selector mass around a cell on the shifted frequency grid. -/
def densityAt {D : ℕ} (τ : ℤ) (m : Point D → ℤ) (t : Tile) : ℝ :=
  mass univ fun x => if base τ t.l (m x) = base τ t.l t.b then
    weight t.l x (center D t.l t.j) ^ 4 else 0

/-- Mass bound at all ancestors of tiles of the collection. -/
def Density {D : ℕ} (τ : ℤ) (m : Point D → ℤ) (P : Finset Tile) (δ : ℝ) : Prop :=
  ∀ t : Tile, (∃ p ∈ P, p.below t) → densityAt τ m t ≤ δ * len t.l

/-- In a grid subcollection of size at most `s ≥ 0`, each coefficient has modulus at
most `s` times the square root of its time length. -/
theorem coeff_le {B D : ℕ} {τ : ℤ} {a : Tile → ℂ} {P : Finset Tile} {s : ℝ}
    (hP : P ⊆ tiles B D τ) (hs : 0 ≤ s) (ha : Size a P s) {p : Tile} (hp : p ∈ P) :
    ‖a p‖ ≤ s * Real.sqrt (len p.l) := by
  have hl := (mem_tiles.mp (hP hp)).1.1
  have hw : 2 ≤ width p.l := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 1 ≤ p.l)
  let t : Tile := ⟨p.l, p.j, p.b + width p.l - 1⟩
  have hb : p.below t := by
    refine ⟨⟨le_rfl, by simp [t, width]⟩, ?_⟩
    simp only [Tile.contains, t]; omega
  have hr : p.right t.b := by simp only [Tile.right, t]; omega
  have he : ‖a p‖ ^ 2 ≤ s ^ 2 * len p.l := by
    classical
    refine le_trans ?_ (ha t)
    unfold upperEnergy
    exact single_le_sum (fun i _ => sq_nonneg ‖a i‖) (mem_filter.mpr ⟨hp, hb, hr⟩)
  have hn : 0 ≤ len p.l := by unfold len; positivity
  exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hn]; exact he) (by positivity)

/-- A selector has bounded density independently of the number of levels. -/
theorem density_le : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} (τ : ℤ) (m : Point D → ℤ),
    Density τ m (tiles B D τ) C := by
  obtain ⟨C, hC, hmass⟩ := mass_weight_le
  refine ⟨C, hC, ?_⟩
  rintro B D τ m t ⟨p, hp, hpt⟩
  have hl := hpt.1.1.trans (mem_tiles.mp hp).1.2
  apply le_trans _ (hmass (show t.l ≤ D + 6 by omega) (center D t.l t.j))
  apply mul_le_mul_of_nonneg_left _ (by unfold len; positivity)
  apply sum_le_sum
  intro x _
  split
  · apply pow_le_pow_of_le_one (by unfold weight gap len; positivity) _ (by decide : 2 ≤ 4)
    unfold weight
    apply inv_le_one_of_one_le₀
    unfold gap len
    exact le_add_of_nonneg_right (by positivity)
  · exact sq_nonneg _

end MathlibExt.Analysis.HarmonicAnalysis.Carleson
