/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShakashakaDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Nat.Count
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# SAT reduces to SHAKASHAKA

This module proves `satDec_polyManyOneRed_shakashaka`: SAT reduces to SHAKASHAKA. The theorem
`shakashaka_mem_NP` in `CSLibExt.Complexity.NPComplete.ShakashakaMemNP` proves membership in NP.

Source of the NP-hardness result: E. D. Demaine, Y. Okamoto, R. Uehara and Y. Uno, *Computational
complexity and an integer programming model of Shakashaka*, IEICE Transactions on Fundamentals of
Electronics, Communications and Computer Sciences E97-A(6) (2014), 1213-1219,
doi:10.1587/transfun.E97.A.1213 (conference version: 25th Canadian Conference on Computational
Geometry, CCCG 2013), Theorem 1.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Shakashaka

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)

-- The reduction starts from EXACT COVER BY 3-SETS, to which SAT reduces by
-- `ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets`. An instance is read as a matrix with
-- a row for every element and a column for every listed set. A column *covers* the rows in which
-- it has an entry `1`, and an exact cover is a choice of columns that covers every row once.
--
-- The white squares of the board of a matrix form horizontal *strips* two squares high. From every
-- solution, `dominoes_of_tiled` extracts a set of disjoint *dominoes*, pairs of adjacent columns of
-- a strip, such that the b/w squares are the squares of the columns in a domino. Conversely, the
-- `options` of a set of dominoes inscribe a tilted square in every domino. By `tiled` the
-- components of the white area are then rectangles as the rules ask, namely these squares and
-- rectangles along the strips. So the board is feasible exactly when some set of dominoes meets the
-- clues, which is `feasible_iff`.
--
-- Every entry of the matrix becomes a tile of `6 × 6` squares with a piece of an upper and of a
-- lower strip. The dominoes of the upper strip tell whether a chosen column before the tile covers
-- the row, and those of the lower strip whether the column of the tile is chosen.

/-! ### Components of the white area -/

private abbrev Plane := ℝ × ℝ

-- An open rectangle with sides parallel to the axes.
private def Boxed (K : Set Plane) : Prop :=
  ∃ a₁ a₂ b₁ b₂ : ℝ, K = {q | a₁ < q.1 ∧ q.1 < a₂ ∧ b₁ < q.2 ∧ q.2 < b₂}

-- An open rectangle with sides at `45°` to the axes.
private def Tilted (K : Set Plane) : Prop :=
  ∃ a₁ a₂ b₁ b₂ : ℝ, K = {q | a₁ < q.1 + q.2 ∧ q.1 + q.2 < a₂ ∧ b₁ < q.1 - q.2 ∧ q.1 - q.2 < b₂}

private noncomputable abbrev part (W : Set Plane) (p : Plane) : Set Plane :=
  connectedComponentIn (interior W) p

-- Every component of the interior of `W` is an open rectangle, parallel to the axes or at `45°`.
private def Tiled (W : Set Plane) : Prop := ∀ p ∈ interior W, Boxed (part W p) ∨ Tilted (part W p)

-- The point `p` lies inside `W`, in a component that is no rectangle parallel to the axes.
private def Slant (W : Set Plane) (p : Plane) : Prop := p ∈ interior W ∧ ¬Boxed (part W p)

variable {W : Set Plane} {x y : ℝ}

-- A small square around an inner point of `W` lies in `W`.
private theorem around {p : Plane} (hp : p ∈ interior W) :
    ∃ e : ℝ, 0 < e ∧ e < 1 / 4 ∧ ∀ s t, |s| ≤ e → |t| ≤ e → (p.1 + s, p.2 + t) ∈ W := by
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  refine ⟨min (d / 2) (1 / 8), by positivity, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro s t hs ht
  apply hb
  have hm : min (d / 2) (1 / 8) < d := (min_le_left _ _).trans_lt (by linarith)
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  simpa using ⟨hs.trans_lt hm, ht.trans_lt hm⟩

-- The part of the unit square with center `(x, y)` in an open half-plane.
private def piece (x y a b c : ℝ) : Set Plane :=
  {p | |p.1 - x| < 1 / 2 ∧ |p.2 - y| < 1 / 2 ∧ c < a * (p.1 - x) + b * (p.2 - y)}

private theorem piece_part {a b c : ℝ} (h : piece x y a b c ⊆ W) {p : Plane}
    (hp : p ∈ piece x y a b c) : piece x y a b c ⊆ part W p := by
  have ho : IsOpen (piece x y a b c) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).and
      ((isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop)))
  have hc : Convex ℝ (piece x y a b c) := by
    refine convex_iff_forall_pos.mpr fun p hp q hq s t hs ht hst => ?_
    simp only [piece, abs_lt, Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
      Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    obtain rfl : t = 1 - s := by linarith
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> nlinarith
  exact hc.isPreconnected.subset_connectedComponentIn hp (interior_maximal h ho)

private theorem slant_of_mem {p q : Plane} (hp : ¬Boxed (part W p)) (hq : q ∈ part W p) :
    Slant W q :=
  ⟨connectedComponentIn_subset _ _ hq, by rwa [part, ← connectedComponentIn_eq hq]⟩

-- The next three theorems are about the unit square with center `(x, y)`. A side is *tilted* when
-- its midpoint satisfies `Slant`. If no inner point of the square is in `W`, no side is tilted.
private theorem sides_black (h : ∀ s t, |s| < 1 / 2 → |t| < 1 / 2 → (x + s, y + t) ∉ W) :
    (¬Slant W (x - 1 / 2, y) ∧ ¬Slant W (x + 1 / 2, y)) ∧
      ¬Slant W (x, y - 1 / 2) ∧ ¬Slant W (x, y + 1 / 2) := by
  have key (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : ¬Slant W (x + a / 2, y + b / 2) := by
    rintro ⟨hz, -⟩
    obtain ⟨e, h₀, h₁, he⟩ := around hz
    have h₂ : |-(a * e)| ≤ e := by
      rw [abs_neg, abs_mul, abs_of_pos h₀]
      nlinarith
    have h₃ : |-(b * e)| ≤ e := by
      rw [abs_neg, abs_mul, abs_of_pos h₀]
      nlinarith
    have := he _ _ h₂ h₃
    rw [abs_le] at ha hb
    refine h (a / 2 - a * e) (b / 2 - b * e) ?_ ?_ (by convert this using 2 <;> ring) <;>
      rw [abs_lt] <;> constructor <;> nlinarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [sub_eq_add_neg, neg_div] using key (-1) 0 (by simp) (by simp)
  · simpa using key 1 0 (by simp) (by simp)
  · simpa [sub_eq_add_neg, neg_div] using key 0 (-1) (by simp) (by simp)
  · simpa using key 0 1 (by simp) (by simp)

-- Assuming `Tiled W`, if exactly the half of the square on one side of a diagonal is in `W`, then
-- exactly one of two opposite sides is tilted.
private theorem sides_half (hT : Tiled W) {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (h : ∀ s t, |s| < 1 / 2 → |t| < 1 / 2 → ((x + s, y + t) ∈ W ↔ 0 ≤ a * s + b * t)) :
    (Slant W (x - 1 / 2, y) ↔ ¬Slant W (x + 1 / 2, y)) ∧
      (Slant W (x, y - 1 / 2) ↔ ¬Slant W (x, y + 1 / 2)) := by
  have hs : piece x y a b 0 ⊆ W := fun p ⟨h₁, h₂, h₃⟩ => by
    simpa using (h (p.1 - x) (p.2 - y) h₁ h₂).2 h₃.le
  have ha₁ : |a| = 1 := by rcases ha with rfl | rfl <;> simp
  have hb₁ : |b| = 1 := by rcases hb with rfl | rfl <;> simp
  have ha₂ : a * a = 1 := by rcases ha with rfl | rfl <;> simp
  have hb₂ : b * b = 1 := by rcases hb with rfl | rfl <;> simp
  have mem (s t : ℝ) (h₁ : |s| < 1 / 2) (h₂ : |t| < 1 / 2) (h₃ : 0 < s + t) :
      (x + a * s, y + b * t) ∈ piece x y a b 0 := by
    simp only [piece, Set.mem_ofPred_eq, add_sub_cancel_left, abs_mul, ha₁, hb₁, one_mul]
    exact ⟨h₁, h₂, by linear_combination h₃ - s * ha₂ - t * hb₂⟩
  have h₀ := mem (3 / 8) (3 / 8) (by norm_num) (by norm_num) (by norm_num)
  have hK := piece_part hs h₀
  have h₁ := hK h₀
  have h₂ := hK (mem (3 / 8) (-1 / 4) (by norm_num) (by norm_num [abs_div]) (by norm_num))
  have h₃ := hK (mem (-1 / 4) (3 / 8) (by norm_num [abs_div]) (by norm_num) (by norm_num))
  have hB : ¬Boxed (part W (x + a * (3 / 8), y + b * (3 / 8))) := by
    rintro ⟨a₁, a₂, b₁, b₂, e⟩
    have h₄ : (x + a * (-1 / 4), y + b * (-1 / 4)) ∈ part W (x + a * (3 / 8), y + b * (3 / 8)) := by
      rw [e] at h₂ h₃ ⊢
      exact ⟨h₃.1, h₃.2.1, h₂.2.2.1, h₂.2.2.2⟩
    have := (h _ _ (by norm_num [abs_mul, ha₁]) (by norm_num [abs_mul, hb₁])).1
      (interior_subset (connectedComponentIn_subset _ _ h₄))
    linarith
  have hz : Slant W (x + a / 2, y) ∧ Slant W (x, y + b / 2) := by
    obtain ⟨a₁, a₂, b₁, b₂, e⟩ := (hT _ (connectedComponentIn_subset _ _ h₁)).resolve_left hB
    constructor <;> refine slant_of_mem hB ?_ <;> rw [e] at h₁ h₂ h₃ ⊢ <;>
      simp only [Set.mem_ofPred_eq] at h₁ h₂ h₃ ⊢ <;>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hd : ¬Slant W (x - a / 2, y) ∧ ¬Slant W (x, y - b / 2) := by
    constructor <;> rintro ⟨hz, -⟩ <;> obtain ⟨e, he₀, he₁, he⟩ := around hz
    · have := (h (a * (e - 1 / 2)) 0
        (by rw [abs_mul, ha₁, one_mul, abs_lt]; constructor <;> linarith) (by norm_num)).1 (by
          convert he (a * e) 0 (by simp [abs_mul, ha₁, abs_of_pos he₀]) (by simpa using he₀.le)
            using 2
          ring)
      rw [← mul_assoc, ha₂] at this
      linarith
    · have := (h 0 (b * (e - 1 / 2)) (by norm_num)
        (by rw [abs_mul, hb₁, one_mul, abs_lt]; constructor <;> linarith)).1 (by
          convert he 0 (b * e) (by simpa using he₀.le) (by simp [abs_mul, hb₁, abs_of_pos he₀])
            using 2
          ring)
      rw [← mul_assoc, hb₂] at this
      linarith
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    (try simp only [neg_div, sub_neg_eq_add, ← sub_eq_add_neg] at hz hd) <;> tauto

-- Assuming `Tiled W`, if the inner points of the square are in `W`, then all sides are tilted or
-- none is.
private theorem sides_white (hT : Tiled W)
    (h : ∀ s t, |s| < 1 / 2 → |t| < 1 / 2 → (x + s, y + t) ∈ W) :
    (Slant W (x - 1 / 2, y) ↔ Slant W (x + 1 / 2, y)) ∧
      (Slant W (x, y - 1 / 2) ↔ Slant W (x, y + 1 / 2)) ∧
      (Slant W (x - 1 / 2, y) ↔ Slant W (x, y - 1 / 2)) := by
  have hs : piece x y 0 0 (-1) ⊆ W := fun p ⟨h₁, h₂, _⟩ => by
    simpa using h (p.1 - x) (p.2 - y) h₁ h₂
  have mem (s t : ℝ) (h₁ : |s| < 1 / 2) (h₂ : |t| < 1 / 2) :
      (x + s, y + t) ∈ piece x y 0 0 (-1) := by
    simp only [piece, Set.mem_ofPred_eq, add_sub_cancel_left]
    exact ⟨h₁, h₂, by norm_num⟩
  have h₀ := mem 0 0 (by norm_num) (by norm_num)
  have hK := piece_part hs h₀
  by_cases hB : Boxed (part W (x + 0, y + 0))
  · have key (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : ¬Slant W (x + a / 2, y + b / 2) := by
      rintro ⟨hz, hn⟩
      have seg : segment ℝ ((x + 0, y + 0) : Plane) (x + a / 2, y + b / 2) ⊆ interior W := by
        rw [← insert_endpoints_openSegment]
        refine Set.insert_subset (connectedComponentIn_subset _ _ (hK h₀))
          (Set.insert_subset hz ?_)
        rintro _ ⟨s, t, hs₁, ht₁, hst, rfl⟩
        have := mem (t * (a / 2)) (t * (b / 2))
          (by rw [abs_mul, abs_div, abs_of_pos ht₁, abs_two]; nlinarith)
          (by rw [abs_mul, abs_div, abs_of_pos ht₁, abs_two]; nlinarith)
        convert connectedComponentIn_subset _ _ (hK this) using 1
        refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul]
        · linear_combination x * hst
        · linear_combination y * hst
      have := (convex_segment _ _).isPreconnected.subset_connectedComponentIn
        (left_mem_segment ℝ _ _) seg (right_mem_segment ℝ _ _)
      exact hn (by rwa [part, ← connectedComponentIn_eq this])
    have h₁ := key (-1) 0 (by simp) (by simp)
    have h₂ := key 1 0 (by simp) (by simp)
    have h₃ := key 0 (-1) (by simp) (by simp)
    have h₄ := key 0 1 (by simp) (by simp)
    simp only [neg_div, ← sub_eq_add_neg, zero_div, add_zero] at h₁ h₂ h₃ h₄
    tauto
  · obtain ⟨a₁, a₂, b₁, b₂, e⟩ :=
      (hT _ (connectedComponentIn_subset _ _ (hK h₀))).resolve_left hB
    have h₁ := hK (mem (3 / 8) (3 / 8) (by norm_num) (by norm_num))
    have h₂ := hK (mem (-3 / 8) (-3 / 8) (by norm_num [abs_div]) (by norm_num [abs_div]))
    have h₃ := hK (mem (3 / 8) (-3 / 8) (by norm_num) (by norm_num [abs_div]))
    have h₄ := hK (mem (-3 / 8) (3 / 8) (by norm_num [abs_div]) (by norm_num))
    have key : (Slant W (x - 1 / 2, y) ∧ Slant W (x + 1 / 2, y)) ∧
        Slant W (x, y - 1 / 2) ∧ Slant W (x, y + 1 / 2) := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> refine slant_of_mem hB ?_ <;> rw [e] at h₁ h₂ h₃ h₄ ⊢ <;>
        simp only [Set.mem_ofPred_eq] at h₁ h₂ h₃ h₄ ⊢ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    tauto

/-! ### The sides of a square -/

section Squares

variable {i : ShakashakaInstance} {sol : ℕ → ℕ → Fin 5} {r c : ℕ}

-- The square `(r, c)` lies on the board and is white.
private def White (i : ShakashakaInstance) (r c : ℕ) : Prop :=
  r < i.length ∧ c < (i.getD 0 []).length ∧ cell i r c = 0

-- An interior point of a cell belongs to `whiteSet` exactly when the cell is white and the point
-- belongs to its `whitePart`.
private theorem mem_cell {s t : ℝ} (hs : |s| < 1 / 2) (ht : |t| < 1 / 2) :
    ((r + 1 / 2 : ℝ) + s, (c + 1 / 2 : ℝ) + t) ∈ whiteSet i sol ↔
      White i r c ∧ ((r + 1 / 2 : ℝ) + s, (c + 1 / 2 : ℝ) + t) ∈ whitePart r c (sol r c) := by
  rw [abs_lt] at hs ht
  constructor
  · rintro ⟨r', hr, c', hc, hw, hp⟩
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := id hp
    dsimp only at h₁ h₂ h₃ h₄
    have e₁ : r' = r := by
      have : (r' : ℝ) < r + 1 := by linarith
      have : (r : ℝ) < r' + 1 := by linarith
      norm_cast at *
      omega
    have e₂ : c' = c := by
      have : (c' : ℝ) < c + 1 := by linarith
      have : (c : ℝ) < c' + 1 := by linarith
      norm_cast at *
      omega
    subst e₁ e₂
    exact ⟨⟨hr, hc, hw⟩, hp⟩
  · rintro ⟨⟨hr, hc, hw⟩, hp⟩
    exact ⟨r, hr, c, hc, hw, hp⟩

-- The sides of the square `(r, c)` have the midpoints `(r, c + 1 / 2)`, `(r + 1, c + 1 / 2)`,
-- `(r + 1 / 2, c)` and `(r + 1 / 2, c + 1)`.
private theorem not_slant (h : ¬White i r c) :
    let W := whiteSet i sol
    (¬Slant W ((r : ℝ), c + 1 / 2) ∧ ¬Slant W ((r + 1 : ℝ), c + 1 / 2)) ∧
      ¬Slant W ((r + 1 / 2 : ℝ), c) ∧ ¬Slant W ((r + 1 / 2 : ℝ), c + 1) := by
  simpa only [add_sub_cancel_right, add_assoc, add_halves] using
    sides_black (W := whiteSet i sol) (x := r + 1 / 2) (y := c + 1 / 2)
      fun s t hs ht hp => h ((mem_cell hs ht).1 hp).1

-- Within a b/w square, membership in its white part is given by a half-plane inequality.
private theorem part_sign (r c : ℕ) {o : Fin 5} (ho : o ≠ 0) : ∃ a b : ℝ,
    (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ ∀ s t : ℝ, |s| < 1 / 2 → |t| < 1 / 2 →
      (((r + 1 / 2 : ℝ) + s, (c + 1 / 2 : ℝ) + t) ∈ whitePart r c o ↔ 0 ≤ a * s + b * t) := by
  have key (a b : ℝ) (P : ℝ × ℝ → Prop) (hp : ∀ p, p ∈ whitePart r c o ↔ (r : ℝ) ≤ p.1 ∧
      p.1 ≤ r + 1 ∧ (c : ℝ) ≤ p.2 ∧ p.2 ≤ c + 1 ∧ P p)
      (hP : ∀ s t, P ((r + 1 / 2 : ℝ) + s, (c + 1 / 2 : ℝ) + t) ↔ 0 ≤ a * s + b * t) (s t : ℝ)
      (hs : |s| < 1 / 2) (ht : |t| < 1 / 2) :
      ((r + 1 / 2 : ℝ) + s, (c + 1 / 2 : ℝ) + t) ∈ whitePart r c o ↔ 0 ≤ a * s + b * t := by
    rw [abs_lt] at hs ht
    rw [hp, hP]
    exact ⟨fun h => h.2.2.2.2, fun h => ⟨by linarith, by linarith, by linarith, by linarith, h⟩⟩
  fin_cases o
  · exact absurd rfl ho
  · exact ⟨1, 1, .inl rfl, .inl rfl, key _ _ (fun p => 1 ≤ p.1 - r + (p.2 - c)) (fun _ => Iff.rfl)
      fun s t => by constructor <;> intro <;> linarith⟩
  · exact ⟨1, -1, .inl rfl, .inr rfl, key _ _ (fun p => p.2 - c ≤ p.1 - r) (fun _ => Iff.rfl)
      fun s t => by constructor <;> intro <;> linarith⟩
  · exact ⟨-1, 1, .inr rfl, .inl rfl, key _ _ (fun p => p.1 - r ≤ p.2 - c) (fun _ => Iff.rfl)
      fun s t => by constructor <;> intro <;> linarith⟩
  · exact ⟨-1, -1, .inr rfl, .inr rfl, key _ _ (fun p => p.1 - r + (p.2 - c) ≤ 1) (fun _ => Iff.rfl)
      fun s t => by constructor <;> intro <;> linarith⟩

private theorem sides (hT : Tiled (whiteSet i sol)) (h : White i r c) :
    let W := whiteSet i sol
    sol r c = 0 ∧ (Slant W ((r : ℝ), c + 1 / 2) ↔ Slant W ((r + 1 : ℝ), c + 1 / 2)) ∧
      (Slant W ((r + 1 / 2 : ℝ), c) ↔ Slant W ((r + 1 / 2 : ℝ), c + 1)) ∧
      (Slant W ((r : ℝ), c + 1 / 2) ↔ Slant W ((r + 1 / 2 : ℝ), c)) ∨
    sol r c ≠ 0 ∧ (Slant W ((r : ℝ), c + 1 / 2) ↔ ¬Slant W ((r + 1 : ℝ), c + 1 / 2)) ∧
      (Slant W ((r + 1 / 2 : ℝ), c) ↔ ¬Slant W ((r + 1 / 2 : ℝ), c + 1)) := by
  by_cases ho : sol r c = 0
  · refine .inl ⟨ho, ?_⟩
    simpa only [add_sub_cancel_right, add_assoc, add_halves] using
      sides_white hT (x := r + 1 / 2) (y := c + 1 / 2) fun s t hs ht => by
        refine (mem_cell hs ht).2 ⟨h, ?_⟩
        rw [abs_lt] at hs ht
        rw [ho]
        exact ⟨by linarith, by linarith, by linarith, by linarith, trivial⟩
  · refine .inr ⟨ho, ?_⟩
    obtain ⟨a, b, ha, hb, hab⟩ := part_sign r c ho
    simpa only [add_sub_cancel_right, add_assoc, add_halves] using
      sides_half hT (x := r + 1 / 2) (y := c + 1 / 2) ha hb fun s t hs ht =>
        (mem_cell hs ht).trans ((and_iff_right h).trans (hab s t hs ht))

-- The sides of the two squares of a column are `A`, `B` and `C` from top to bottom, `L` and `R` to
-- the left and right of the upper square, and `L'` and `R'` to the left and right of the lower one.
-- `p` and `q` say that the option of the upper and of the lower square is `0`.
private theorem column_marks {A B C L R L' R' p q : Prop} (hA : ¬A) (hC : ¬C)
    (hp : p ∧ (A ↔ B) ∧ (L ↔ R) ∧ (A ↔ L) ∨ ¬p ∧ (A ↔ ¬B) ∧ (L ↔ ¬R))
    (hq : q ∧ (B ↔ C) ∧ (L' ↔ R') ∧ (B ↔ L') ∨ ¬q ∧ (B ↔ ¬C) ∧ (L' ↔ ¬R')) :
    (¬p ↔ L ∨ R) ∧ (¬q ↔ L ∨ R) ∧ ¬(L ∧ R) := by
  grind

-- In a solution, take a column of a strip two squares high. Each of its two squares is b/w exactly
-- when the left or the right side of the upper square is tilted, and never are both sides tilted.
private theorem strip_column (hT : Tiled (whiteSet i sol)) (h₀ : White i r c)
    (h₁ : White i (r + 1) c) (h₂ : ¬White i (r + 2) c) (hr : ∀ r', r = r' + 1 → ¬White i r' c) :
    let L := Slant (whiteSet i sol) ((r + 1 / 2 : ℝ), c)
    let R := Slant (whiteSet i sol) ((r + 1 / 2 : ℝ), c + 1)
    (sol r c ≠ 0 ↔ L ∨ R) ∧ (sol (r + 1) c ≠ 0 ↔ L ∨ R) ∧ ¬(L ∧ R) := by
  intro L R
  have top : ¬Slant (whiteSet i sol) ((r : ℝ), c + 1 / 2) := by
    rcases r with _ | r
    · have := (sides_black (W := whiteSet i sol) (x := -1 / 2) (y := c + 1 / 2) ?_).1.2
      · rwa [show (-1 / 2 : ℝ) + 1 / 2 = ((0 : ℕ) : ℝ) by norm_num] at this
      · rintro s t hs ht ⟨r', -, c', -, -, h, -⟩
        rw [abs_lt] at hs
        have : (0 : ℝ) ≤ r' := Nat.cast_nonneg r'
        dsimp only at h
        linarith
    · simpa using (not_slant (sol := sol) (hr r rfl)).1.2
  have bot := (not_slant (sol := sol) h₂).1.1
  rw [show ((r + 2 : ℕ) : ℝ) = (r + 1 : ℕ) + 1 by push_cast; ring] at bot
  have t₀ := sides hT h₀
  rw [← Nat.cast_add_one] at t₀
  have t₁ := sides hT h₁
  exact column_marks top bot t₀ t₁

end Squares

/-! ### Strips and dominoes -/

variable {i : ShakashakaInstance} {sol : ℕ → ℕ → Fin 5} {d : ℕ → ℕ → Bool}

-- The white squares form strips two squares high, in the rows `3 k` and `3 k + 1`, and no clue
-- lies in a row `3 k + 1`.
private structure Striped (i : ShakashakaInstance) : Prop where
  gap : ∀ k c, ¬White i (3 * k + 2) c
  pair : ∀ k c, White i (3 * k) c ↔ White i (3 * k + 1) c
  clue : ∀ k, 3 * k + 1 < i.length → ∀ c < (i.getD 0 []).length, cell i (3 * k + 1) c < 2

-- Disjoint pairs of adjacent white columns: `d k c` says that the columns `c - 1` and `c` of the
-- strip `k` form a domino.
private structure Dominoes (i : ShakashakaInstance) (d : ℕ → ℕ → Bool) : Prop where
  zero : ∀ k, d k 0 = false
  white : ∀ k c, d k (c + 1) = true → White i (3 * k) c ∧ White i (3 * k) (c + 1)
  apart : ∀ k c, d k c = true → d k (c + 1) = false

-- The column `c` of the strip `k` lies in a domino.
private def marked (d : ℕ → ℕ → Bool) (k c : ℕ) : Bool := d k c || d k (c + 1)

-- In a solution, let two adjacent columns form a domino when the side between their upper squares
-- is tilted. Then the b/w squares are the squares of the columns in a domino.
private theorem dominoes_of_tiled (hi : Striped i) (hT : Tiled (whiteSet i sol)) :
    ∃ d, Dominoes i d ∧
      ∀ r c, White i r c → (sol r c ≠ 0 ↔ marked d (r / 3) c = true) := by
  classical
  let d (k c : ℕ) : Bool := decide (Slant (whiteSet i sol) ((3 * k : ℕ) + 1 / 2, (c : ℝ)))
  have col (k c : ℕ) (h : White i (3 * k) c) :
      (sol (3 * k) c ≠ 0 ↔ marked d k c = true) ∧ (sol (3 * k + 1) c ≠ 0 ↔ marked d k c = true) ∧
        ¬(d k c = true ∧ d k (c + 1) = true) := by
    have := strip_column hT h ((hi.pair k c).1 h) (hi.gap k c) fun r' hr => by
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain rfl : r' = 3 * k + 2 := by omega
      exact hi.gap k c
    simpa only [marked, Bool.or_eq_true, d, decide_eq_true_eq, Nat.cast_add_one] using this
  have white (k c : ℕ) (h : d k (c + 1) = true) :
      White i (3 * k) c ∧ White i (3 * k) (c + 1) := by
    have h := of_decide_eq_true h
    constructor <;> by_contra hn
    · rw [Nat.cast_succ] at h
      exact (not_slant (sol := sol) hn).2.2 h
    · exact (not_slant (sol := sol) hn).2.1 h
  refine ⟨d, ⟨fun k => ?_, white, fun k c h => ?_⟩, fun r c hw => ?_⟩
  · have := (sides_black (W := whiteSet i sol) (x := (3 * k : ℕ) + 1 / 2) (y := -1 / 2) ?_).2.2
    · rw [show (-1 / 2 : ℝ) + 1 / 2 = ((0 : ℕ) : ℝ) by norm_num] at this
      exact decide_eq_false this
    · rintro s t - ht ⟨r', -, c', -, -, -, -, h, -⟩
      rw [abs_lt] at ht
      have : (0 : ℝ) ≤ c' := Nat.cast_nonneg c'
      dsimp only at h
      linarith
  · by_contra h'
    rw [Bool.not_eq_false] at h'
    exact (col k c (white k c h').1).2.2 ⟨h, h'⟩
  · obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, r = 3 * k ∨ r = 3 * k + 1 ∨ r = 3 * k + 2 :=
      ⟨r / 3, by omega⟩
    · rw [show 3 * k / 3 = k by omega]
      exact (col k c hw).1
    · rw [show (3 * k + 1) / 3 = k by omega]
      exact (col k c ((hi.pair k c).2 hw)).2.1
    · exact absurd hw (hi.gap k c)

/-! ### The solution of a set of dominoes -/

-- The options that inscribe a tilted square in the two columns of every domino.
private def options (d : ℕ → ℕ → Bool) (r c : ℕ) : Fin 5 :=
  if d (r / 3) c then (if r % 3 = 0 then 2 else 4)
  else if d (r / 3) (c + 1) then (if r % 3 = 0 then 1 else 3) else 0

-- The white part of the column `c` of the strip `k`, whose axis is the line `x = 3 k + 1`.
private def Col (d : ℕ → ℕ → Bool) (k c : ℕ) (p : Plane) : Prop :=
  (c : ℝ) ≤ p.2 ∧ p.2 ≤ c + 1 ∧
    |p.1 - (3 * k + 1)| ≤ if d k c then c + 1 - p.2 else if d k (c + 1) then p.2 - c else 1

private theorem Col.width {k c : ℕ} {p : Plane} (h : Col d k c p) : |p.1 - (3 * k + 1)| ≤ 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact h₃.trans (by split_ifs <;> linarith)

private theorem Col.strip_eq {k k' c : ℕ} {p : Plane} (h : Col d k' c p)
    (hp : |p.1 - (3 * k + 1)| < 2) : k' = k := by
  have h := h.width
  rw [abs_lt] at hp
  rw [abs_le] at h
  have : (k' : ℝ) < k + 1 := by linarith
  have : (k : ℝ) < k' + 1 := by linarith
  norm_cast at *
  omega

private theorem mem_strips (hi : Striped i) (p : Plane) : p ∈ whiteSet i (options d) ↔
    ∃ k c, White i (3 * k) c ∧ Col d k c p := by
  have top (k c : ℕ) : p ∈ whitePart (3 * k) c (options d (3 * k) c) ↔
      Col d k c p ∧ (3 * k : ℝ) ≤ p.1 ∧ p.1 ≤ 3 * k + 1 := by
    simp only [options, Col, whitePart, show 3 * k / 3 = k by omega, show 3 * k % 3 = 0 by omega,
      ↓reduceIte, Set.mem_ofPred_eq, abs_le]
    push_cast
    split_ifs <;> constructor
    · rintro ⟨h₁, h₂, h₃, h₄, h₅ : p.2 - c ≤ p.1 - 3 * k⟩
      refine ⟨⟨h₃, h₄, ?_, ?_⟩, h₁, h₂⟩ <;> linarith
    · rintro ⟨⟨h₃, h₄, h₅, h₆⟩, h₁, h₂⟩
      exact ⟨h₁, h₂, h₃, h₄, show p.2 - c ≤ p.1 - 3 * k by linarith⟩
    · rintro ⟨h₁, h₂, h₃, h₄, h₅ : 1 ≤ p.1 - 3 * k + (p.2 - c)⟩
      refine ⟨⟨h₃, h₄, ?_, ?_⟩, h₁, h₂⟩ <;> linarith
    · rintro ⟨⟨h₃, h₄, h₅, h₆⟩, h₁, h₂⟩
      exact ⟨h₁, h₂, h₃, h₄, show 1 ≤ p.1 - 3 * k + (p.2 - c) by linarith⟩
    · rintro ⟨h₁, h₂, h₃, h₄, -⟩
      refine ⟨⟨h₃, h₄, ?_, ?_⟩, h₁, h₂⟩ <;> linarith
    · rintro ⟨⟨h₃, h₄, h₅, h₆⟩, h₁, h₂⟩
      exact ⟨h₁, h₂, h₃, h₄, trivial⟩
  have bot (k c : ℕ) : p ∈ whitePart (3 * k + 1) c (options d (3 * k + 1) c) ↔
      Col d k c p ∧ (3 * k + 1 : ℝ) ≤ p.1 ∧ p.1 ≤ 3 * k + 2 := by
    simp only [options, Col, whitePart, show (3 * k + 1) / 3 = k by omega,
      show (3 * k + 1) % 3 = 1 by omega, one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq, abs_le]
    push_cast
    split_ifs <;> constructor
    · rintro ⟨h₁, h₂, h₃, h₄, h₅ : p.1 - (3 * k + 1) + (p.2 - c) ≤ 1⟩
      refine ⟨⟨h₃, h₄, ?_, ?_⟩, h₁, ?_⟩ <;> linarith
    · rintro ⟨⟨h₃, h₄, h₅, h₆⟩, h₁, h₂⟩
      exact ⟨h₁, by linarith, h₃, h₄, show p.1 - (3 * k + 1) + (p.2 - c) ≤ 1 by linarith⟩
    · rintro ⟨h₁, h₂, h₃, h₄, h₅ : p.1 - (3 * k + 1) ≤ p.2 - c⟩
      refine ⟨⟨h₃, h₄, ?_, ?_⟩, h₁, ?_⟩ <;> linarith
    · rintro ⟨⟨h₃, h₄, h₅, h₆⟩, h₁, h₂⟩
      exact ⟨h₁, by linarith, h₃, h₄, show p.1 - (3 * k + 1) ≤ p.2 - c by linarith⟩
    · rintro ⟨h₁, h₂, h₃, h₄, -⟩
      refine ⟨⟨h₃, h₄, ?_, ?_⟩, h₁, ?_⟩ <;> linarith
    · rintro ⟨⟨h₃, h₄, h₅, h₆⟩, h₁, h₂⟩
      exact ⟨h₁, by linarith, h₃, h₄, trivial⟩
  constructor
  · rintro ⟨r, hr, c, hc, hw, hp⟩
    obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, r = 3 * k ∨ r = 3 * k + 1 ∨ r = 3 * k + 2 :=
      ⟨r / 3, by omega⟩
    · exact ⟨k, c, ⟨hr, hc, hw⟩, ((top k c).1 hp).1⟩
    · exact ⟨k, c, (hi.pair k c).2 ⟨hr, hc, hw⟩, ((bot k c).1 hp).1⟩
    · exact absurd ⟨hr, hc, hw⟩ (hi.gap k c)
  · rintro ⟨k, c, hw, hc⟩
    have h := abs_le.1 hc.width
    rcases le_total p.1 (3 * k + 1) with hp | hp
    · exact ⟨_, hw.1, c, hw.2.1, hw.2.2, (top k c).2 ⟨hc, by linarith, hp⟩⟩
    · obtain ⟨h₁, h₂, h₃⟩ := (hi.pair k c).1 hw
      exact ⟨_, h₁, c, h₂, h₃, (bot k c).2 ⟨hc, hp, by linarith⟩⟩

-- An open convex `K ⊆ W` is the component of each of its points when it contains all inner points
-- of `W` in some closed set `L ⊇ K`.
private theorem part_eq {K L : Set Plane} (ho : IsOpen K) (hc : Convex ℝ K) (hK : K ⊆ W)
    (hL : IsClosed L) (hKL : K ⊆ L) (h : ∀ q ∈ interior W, q ∈ L → q ∈ K) {p : Plane}
    (hp : p ∈ K) : part W p = K := by
  refine Set.Subset.antisymm ?_
    (hc.isPreconnected.subset_connectedComponentIn hp (interior_maximal hK ho))
  have hs := connectedComponentIn_subset (interior W) p
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union ho hL.isOpen_compl
    (Set.disjoint_left.2 fun q hq hq' => hq' (hKL hq)) (fun q hq => ?_)
    ⟨p, mem_connectedComponentIn (interior_maximal hK ho hp), hp⟩
  by_cases hq' : q ∈ L
  · exact .inl (h q (hs hq) hq')
  · exact .inr hq'

-- Near an inner point of `W` there are points of `W` farther from the line `x = a`.
private theorem outward {q : Plane} (hq : q ∈ interior W) (a : ℝ) : ∃ e : ℝ, 0 < e ∧ e < 1 / 4 ∧
    ∀ t, |t| ≤ e → ∃ x, |x - a| = |q.1 - a| + e ∧ (x, q.2 + t) ∈ W := by
  obtain ⟨e, h₀, h₁, h⟩ := around hq
  refine ⟨e, h₀, h₁, fun t ht => ?_⟩
  rcases le_total a q.1 with ha | ha
  · refine ⟨q.1 + e, ?_, h e t (by rw [abs_of_pos h₀]) ht⟩
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring
  · refine ⟨q.1 + -e, ?_, h (-e) t (by rw [abs_neg, abs_of_pos h₀]) ht⟩
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring

private theorem region (f g : Plane →L[ℝ] ℝ) (a₁ a₂ b₁ b₂ : ℝ) :
    IsOpen {q | a₁ < f q ∧ f q < a₂ ∧ b₁ < g q ∧ g q < b₂} ∧
      Convex ℝ {q | a₁ < f q ∧ f q < a₂ ∧ b₁ < g q ∧ g q < b₂} := by
  rw [show {q | a₁ < f q ∧ f q < a₂ ∧ b₁ < g q ∧ g q < b₂} =
    f ⁻¹' Set.Ioo a₁ a₂ ∩ g ⁻¹' Set.Ioo b₁ b₂ from Set.ext fun q => and_assoc.symm]
  exact ⟨(isOpen_Ioo.preimage f.continuous).inter (isOpen_Ioo.preimage g.continuous),
    ((convex_Ioo a₁ a₂).linear_preimage f.toLinearMap).inter
      ((convex_Ioo b₁ b₂).linear_preimage g.toLinearMap)⟩

-- Let `W` be the white area of the dominoes `d`. An inner point of `W` in the tilted square
-- inscribed in a domino has a tilted component.
private theorem diamond (hW : ∀ p, p ∈ W ↔ ∃ k c, White i (3 * k) c ∧ Col d k c p)
    (hd : Dominoes i d) {k c : ℕ} (h : d k (c + 1) = true) {p : Plane} (hp : p ∈ interior W)
    (hp' : |p.1 - (3 * k + 1)| + |p.2 - (c + 1)| ≤ 1) : Tilted (part W p) := by
  have h₀ : d k c = false := by
    by_contra h₀
    rw [Bool.not_eq_false] at h₀
    exact absurd h (by simp [hd.apart k c h₀])
  -- Between the outer sides of the two columns, `W` is the closed tilted square.
  have key (q : Plane) (hq : |q.1 - (3 * k + 1)| < 2) (h₁ : c < q.2) (h₂ : q.2 < c + 2) :
      q ∈ W ↔ |q.1 - (3 * k + 1)| + |q.2 - (c + 1)| ≤ 1 := by
    rw [hW]
    constructor
    · rintro ⟨k', c', -, hc⟩
      obtain rfl := hc.strip_eq hq
      obtain ⟨h₃, h₄, h₅⟩ := hc
      have : c' = c ∨ c' = c + 1 := by
        have : (c' : ℝ) < c + 2 := by linarith
        have : (c : ℝ) < c' + 1 := by linarith
        norm_cast at *
        omega
      rcases this with rfl | rfl
      · simp only [h, h₀, Bool.false_eq_true, ↓reduceIte] at h₅
        rw [abs_of_nonpos (by linarith : q.2 - (c' + 1) ≤ 0)]
        linarith
      · simp only [h, ↓reduceIte] at h₅
        push_cast at h₃ h₅
        rw [abs_of_nonneg (by linarith : 0 ≤ q.2 - (c + 1))]
        linarith
    · intro hq'
      rcases le_total q.2 (c + 1) with h₃ | h₃
      · refine ⟨k, c, (hd.white k c h).1, h₁.le, h₃, ?_⟩
        simp only [h, h₀, Bool.false_eq_true, ↓reduceIte]
        rw [abs_of_nonpos (by linarith : q.2 - (c + 1) ≤ 0)] at hq'
        linarith
      · refine ⟨k, c + 1, (hd.white k c h).2, by push_cast; exact h₃, by push_cast; linarith, ?_⟩
        simp only [h, ↓reduceIte]
        push_cast
        rw [abs_of_nonneg (by linarith : 0 ≤ q.2 - (c + 1))] at hq'
        linarith
  have lin (u v : ℝ) : |u| + |v| < 1 ↔ -1 < u + v ∧ u + v < 1 ∧ -1 < u - v ∧ u - v < 1 := by
    constructor
    · intro h
      have := le_abs_self u
      have := neg_abs_le u
      have := le_abs_self v
      have := neg_abs_le v
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      rcases abs_cases u with hu | hu <;> rcases abs_cases v with hv | hv <;> linarith
  let K : Set Plane := {q | (3 * k + 1 + (c + 1) - 1 : ℝ) < q.1 + q.2 ∧
    q.1 + q.2 < 3 * k + 1 + (c + 1) + 1 ∧ (3 * k + 1 - (c + 1) - 1 : ℝ) < q.1 - q.2 ∧
    q.1 - q.2 < 3 * k + 1 - (c + 1) + 1}
  have hK (q : Plane) : q ∈ K ↔ |q.1 - (3 * k + 1)| + |q.2 - (c + 1)| < 1 := by
    rw [lin]
    constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have strict (q : Plane) (hq : q ∈ interior W) (hq' : |q.1 - (3 * k + 1)| + |q.2 - (c + 1)| ≤ 1) :
      q ∈ K := by
    rw [hK]
    by_contra hn
    obtain ⟨e, he₀, he₁, he⟩ := outward hq (3 * k + 1)
    have := abs_nonneg (q.1 - (3 * k + 1))
    have h₁ := abs_nonneg (q.2 - (c + 1))
    have hy : |q.2 - (c + 1)| ≤ 1 := by linarith
    rw [abs_le] at hy
    rcases le_total (c + 1 : ℝ) q.2 with hc | hc
    · obtain ⟨x, hx, hxW⟩ := he (-(e / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith)
      have := (key _ (by dsimp only; linarith) (by dsimp only; linarith)
        (by dsimp only; linarith)).1 hxW
      dsimp only at this
      rw [abs_of_nonneg (by linarith : 0 ≤ q.2 - (c + 1))] at hn hq'
      have := le_abs_self (q.2 + -(e / 2) - (c + 1))
      linarith
    · obtain ⟨x, hx, hxW⟩ := he (e / 2) (by rw [abs_of_pos] <;> linarith)
      have := (key _ (by dsimp only; linarith) (by dsimp only; linarith)
        (by dsimp only; linarith)).1 hxW
      dsimp only at this
      rw [abs_of_nonpos (by linarith : q.2 - (c + 1) ≤ 0)] at hn hq'
      have := neg_abs_le (q.2 + e / 2 - (c + 1))
      linarith
  have hr := region (.fst ℝ ℝ ℝ + .snd ℝ ℝ ℝ) (.fst ℝ ℝ ℝ - .snd ℝ ℝ ℝ) (3 * k + 1 + (c + 1) - 1)
    (3 * k + 1 + (c + 1) + 1) (3 * k + 1 - (c + 1) - 1) (3 * k + 1 - (c + 1) + 1)
  refine ⟨_, _, _, _, part_eq (K := K) (L := {q | |q.1 - (3 * k + 1)| + |q.2 - (c + 1)| ≤ 1})
    hr.1 hr.2 (fun q hq => ?_) (isClosed_le (by fun_prop) (by fun_prop))
    (fun q hq => ((hK q).1 hq).le) strict (strict p hp hp')⟩
  rw [hK] at hq
  have := abs_nonneg (q.1 - (3 * k + 1))
  have := abs_nonneg (q.2 - (c + 1))
  have hy : |q.2 - (c + 1)| < 1 := by linarith
  rw [abs_lt] at hy
  exact (key q (by linarith) (by linarith) (by linarith)).2 hq.le

-- Let `W` be the white area of the dominoes `d`. An inner point of `W` in a white column outside
-- the dominoes has a component parallel to the axes.
private theorem oblong (hW : ∀ p, p ∈ W ↔ ∃ k c, White i (3 * k) c ∧ Col d k c p) {k c : ℕ}
    (h : White i (3 * k) c) (h₀ : d k c = false) (h₁ : d k (c + 1) = false) {p : Plane}
    (hp : p ∈ interior W) (hc : c ≤ p.2 ∧ p.2 ≤ c + 1) (hp' : |p.1 - (3 * k + 1)| ≤ 1) :
    Boxed (part W p) := by
  classical
  -- The longest run of columns without dominoes around the column `c`.
  let plain (j : ℕ) : Prop := White i (3 * k) j ∧ d k j = false ∧ d k (j + 1) = false
  have hlo : ∃ l, l ≤ c ∧ ∀ j, l ≤ j → j ≤ c → plain j :=
    ⟨c, le_rfl, fun j hj hj' => by obtain rfl := le_antisymm hj' hj; exact ⟨h, h₀, h₁⟩⟩
  have hhi : ∃ l, c < l ∧ ¬plain l := ⟨_, h.2.1, fun hn => lt_irrefl _ hn.1.2.1⟩
  obtain ⟨lo, ⟨hlo₁, hlo₂⟩, hlo₃⟩ : ∃ l, (l ≤ c ∧ ∀ j, l ≤ j → j ≤ c → plain j) ∧
      ∀ j, j + 1 = l → ¬plain j := by
    refine ⟨Nat.find hlo, Nat.find_spec hlo, fun j hj hp => Nat.find_min hlo (m := j) (by omega) ?_⟩
    have hs := Nat.find_spec hlo
    refine ⟨by omega, fun j' h₁ h₂ => ?_⟩
    rcases h₁.eq_or_lt with rfl | h₁
    · exact hp
    · exact hs.2 j' (by omega) h₂
  obtain ⟨hi, ⟨hhi₁, hhi₂⟩, hhi₃⟩ : ∃ l, (c < l ∧ ¬plain l) ∧ ∀ j, c < j → j < l → plain j :=
    ⟨Nat.find hhi, Nat.find_spec hhi, fun j h₁ h₂ => by
      by_contra hn
      exact Nat.find_min hhi h₂ ⟨h₁, hn⟩⟩
  have hrun (j : ℕ) (h₁ : lo ≤ j) (h₂ : j < hi) : plain j := by
    rcases Nat.lt_or_ge c j with h₃ | h₃
    · exact hhi₃ j h₃ h₂
    · exact hlo₂ j h₁ h₃
  have col {q : Plane} (hq : q ∈ W) (hq' : |q.1 - (3 * k + 1)| < 2) :
      ∃ c', White i (3 * k) c' ∧ Col d k c' q := by
    obtain ⟨k', c', hw, hc⟩ := (hW q).1 hq
    obtain rfl := hc.strip_eq hq'
    exact ⟨c', hw, hc⟩
  have strict (q : Plane) (hq : q ∈ interior W)
      (hq' : |q.1 - (3 * k + 1)| ≤ 1 ∧ (lo : ℝ) ≤ q.2 ∧ q.2 ≤ hi) :
      |q.1 - (3 * k + 1)| < 1 ∧ (lo : ℝ) < q.2 ∧ q.2 < hi := by
    obtain ⟨e, he₀, he₁, he⟩ := outward hq (3 * k + 1)
    have hq₀ := abs_nonneg (q.1 - (3 * k + 1))
    obtain ⟨hq₁, hq₂, hq₃⟩ := hq'
    refine ⟨?_, lt_of_le_of_ne hq₂ fun hl => ?_, lt_of_le_of_ne hq₃ fun hl => ?_⟩
    · obtain ⟨x, hx, hxW⟩ := he 0 (by simpa using he₀.le)
      obtain ⟨c', -, h'⟩ := col hxW (by dsimp only; linarith)
      have := h'.width
      dsimp only at this
      linarith
    · obtain ⟨x, hx, hxW⟩ := he (-(e / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith)
      obtain ⟨c', hw, h₁, h₂, h₃⟩ := col hxW (by dsimp only; linarith)
      dsimp only at h₁ h₂ h₃
      obtain rfl : c' + 1 = lo := by
        have : (c' : ℝ) < lo := by linarith
        have : (lo : ℝ) < c' + 2 := by linarith
        norm_cast at *
        omega
      have hlo' := hlo₃ c' rfl
      have := (hrun (c' + 1) le_rfl (by omega)).2.1
      have hc' : d k c' = true := by
        by_contra hn
        exact hlo' ⟨hw, by simpa using hn, this⟩
      simp only [hc', ↓reduceIte] at h₃
      push_cast at hl
      linarith
    · obtain ⟨x, hx, hxW⟩ := he (e / 2) (by rw [abs_of_pos] <;> linarith)
      obtain ⟨c', hw, h₁, h₂, h₃⟩ := col hxW (by dsimp only; linarith)
      dsimp only at h₁ h₂ h₃
      obtain rfl : c' = hi := by
        have : (c' : ℝ) < hi + 1 := by linarith
        have : (hi : ℝ) < c' + 1 := by linarith
        norm_cast at *
        omega
      have hd' : d k c' = false := by
        have := (hrun (c' - 1) (by omega) (by omega)).2.2
        rwa [Nat.sub_add_cancel (by omega)] at this
      have hc' : d k (c' + 1) = true := by
        by_contra hn
        exact hhi₂ ⟨hw, hd', by simpa using hn⟩
      simp only [hc', hd', Bool.false_eq_true, ↓reduceIte] at h₃
      linarith
  let K : Set Plane := {q | (3 * k : ℝ) < q.1 ∧ q.1 < 3 * k + 2 ∧ (lo : ℝ) < q.2 ∧ q.2 < hi}
  have hK (q : Plane) : q ∈ K ↔ |q.1 - (3 * k + 1)| < 1 ∧ (lo : ℝ) < q.2 ∧ q.2 < hi := by
    rw [abs_lt]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨by linarith, by linarith⟩, h₃⟩,
      fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨by linarith, by linarith, h₃⟩⟩
  have hr := region (.fst ℝ ℝ ℝ) (.snd ℝ ℝ ℝ) (3 * k) (3 * k + 2) lo hi
  have hlc : (lo : ℝ) ≤ c := by exact_mod_cast hlo₁
  have hch : (c : ℝ) + 1 ≤ hi := by exact_mod_cast hhi₁
  refine ⟨_, _, _, _, part_eq (K := K)
    (L := {q | |q.1 - (3 * k + 1)| ≤ 1 ∧ (lo : ℝ) ≤ q.2 ∧ q.2 ≤ hi}) hr.1 hr.2 (fun q hq => ?_)
    ((isClosed_le (by fun_prop) (by fun_prop)).and ((isClosed_le (by fun_prop) (by fun_prop)).and
      (isClosed_le (by fun_prop) (by fun_prop))))
    (fun q hq => ((hK q).1 hq).imp le_of_lt (.imp le_of_lt le_of_lt))
    (fun q h₁ h₂ => (hK q).2 (strict q h₁ h₂))
    ((hK p).2 (strict p hp ⟨hp', by linarith, by linarith⟩))⟩
  obtain ⟨h₁, h₂, h₃⟩ := (hK q).1 hq
  have h₄ : (0 : ℝ) ≤ q.2 := (Nat.cast_nonneg lo).trans h₂.le
  have h₅ := Nat.floor_le h₄
  have h₆ := Nat.lt_floor_add_one q.2
  obtain ⟨hw, hd₀, hd₁⟩ := hrun ⌊q.2⌋₊ (Nat.le_floor h₂.le) (by
    have := h₅.trans_lt h₃
    exact_mod_cast this)
  refine (hW q).2 ⟨k, _, hw, h₅, h₆.le, ?_⟩
  simpa only [hd₀, hd₁, Bool.false_eq_true, ↓reduceIte] using h₁.le

private theorem tiled (hi : Striped i) (hd : Dominoes i d) : Tiled (whiteSet i (options d)) := by
  intro p hp
  have hW := mem_strips (d := d) hi
  obtain ⟨k, c, hw, h₁, h₂, h₃⟩ := (hW p).1 (interior_subset hp)
  cases hc : d k c with
  | true =>
    obtain _ | c := c
    · simp [hd.zero] at hc
    refine .inr (diamond hW hd hc hp ?_)
    rw [hc] at h₃
    push_cast at h₁ h₂ h₃
    rw [abs_of_nonneg (by linarith : 0 ≤ p.2 - (c + 1))]
    simp only [↓reduceIte] at h₃
    linarith
  | false =>
    cases hc' : d k (c + 1) with
    | true =>
      refine .inr (diamond hW hd hc' hp ?_)
      simp only [hc, hc', Bool.false_eq_true, ↓reduceIte] at h₃
      rw [abs_of_nonpos (by linarith : p.2 - (c + 1) ≤ 0)]
      linarith
    | false =>
      simp only [hc, hc', Bool.false_eq_true, ↓reduceIte] at h₃
      exact .inl (oblong hW hw hc hc' hp ⟨h₁, h₂⟩ h₃)

/-! ### Clues -/

-- The dominoes meet the clues. A clue in a row `3 k + 2` lies between two strips, and one in a row
-- `3 k` between two columns of a strip.
private def Meets (i : ShakashakaInstance) (d : ℕ → ℕ → Bool) : Prop :=
  ∀ k, ∀ c < (i.getD 0 []).length,
    (3 * k + 2 < i.length → 2 ≤ cell i (3 * k + 2) c →
      (marked d k c).toNat + (marked d (k + 1) c).toNat = cell i (3 * k + 2) c - 2) ∧
    (3 * k < i.length → 2 ≤ cell i (3 * k) c →
      (c != 0 && marked d k (c - 1)).toNat + (marked d k (c + 1)).toNat = cell i (3 * k) c - 2)

private theorem card_pair {S : Finset (ℕ × ℕ)} {Q : ℕ × ℕ → Prop} [DecidablePred Q] {a b : ℕ × ℕ}
    {A B : Bool} (hab : a ≠ b)
    (h : ∀ q, q ∈ S ∧ Q q ↔ q = a ∧ A = true ∨ q = b ∧ B = true) :
    (S.filter Q).card = A.toNat + B.toNat := by
  have : S.filter Q = (if A then {a} else ∅) ∪ if B then {b} else ∅ := by
    ext q
    rw [Finset.mem_filter, h, Finset.mem_union]
    cases A <;> cases B <;> simp
  rw [this]
  cases A <;> cases B <;> simp [Finset.card_pair hab]

private theorem marked_white (hd : Dominoes i d) {k c : ℕ} (h : marked d k c = true) :
    White i (3 * k) c := by
  rw [marked, Bool.or_eq_true] at h
  rcases h with h | h
  · cases c with
    | zero => simp [hd.zero] at h
    | succ c => exact (hd.white k c h).2
  · exact (hd.white k c h).1

private theorem clues_iff (hi : Striped i) (hd : Dominoes i d)
    (hs : ∀ r c, White i r c → (sol r c ≠ 0 ↔ marked d (r / 3) c = true)) :
    (∀ r < i.length, ∀ c < (i.getD 0 []).length, 2 ≤ cell i r c →
      ((Finset.range i.length ×ˢ Finset.range (i.getD 0 []).length).filter fun q =>
          (q.1 + 1 = r ∧ q.2 = c ∨ q.1 = r + 1 ∧ q.2 = c ∨
            q.1 = r ∧ q.2 + 1 = c ∨ q.1 = r ∧ q.2 = c + 1) ∧
          cell i q.1 q.2 = 0 ∧ sol q.1 q.2 ≠ 0).card = cell i r c - 2) ↔ Meets i d := by
  have mem (q : ℕ × ℕ) (P : Prop) :
      (q ∈ Finset.range i.length ×ˢ Finset.range (i.getD 0 []).length ∧
        P ∧ cell i q.1 q.2 = 0 ∧ sol q.1 q.2 ≠ 0) ↔
      P ∧ White i q.1 q.2 ∧ marked d (q.1 / 3) q.2 = true := by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h, h₃, h₄⟩
      exact ⟨h, ⟨h₁, h₂, h₃⟩, (hs _ _ ⟨h₁, h₂, h₃⟩).1 h₄⟩
    · rintro ⟨h, hw, hm⟩
      exact ⟨⟨hw.1, hw.2.1⟩, h, hw.2.2, (hs _ _ hw).2 hm⟩
  have gap (k c : ℕ) := card_pair (S := Finset.range i.length ×ˢ Finset.range (i.getD 0 []).length)
    (Q := fun q => (q.1 + 1 = 3 * k + 2 ∧ q.2 = c ∨ q.1 = 3 * k + 2 + 1 ∧ q.2 = c ∨
      q.1 = 3 * k + 2 ∧ q.2 + 1 = c ∨ q.1 = 3 * k + 2 ∧ q.2 = c + 1) ∧
      cell i q.1 q.2 = 0 ∧ sol q.1 q.2 ≠ 0) (a := (3 * k + 1, c)) (b := (3 * (k + 1), c))
    (A := marked d k c) (B := marked d (k + 1) c) (by simp; omega) fun q => by
      rw [mem]
      obtain ⟨r, c'⟩ := q
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩, hw, hm⟩
        · obtain rfl : r = 3 * k + 1 := by omega
          rw [show (3 * k + 1) / 3 = k by omega] at hm
          exact .inl ⟨⟨rfl, rfl⟩, hm⟩
        · rw [show (3 * k + 2 + 1) / 3 = k + 1 by omega] at hm
          exact .inr ⟨⟨by omega, rfl⟩, hm⟩
        · exact absurd hw (hi.gap k _)
        · exact absurd hw (hi.gap k _)
      · rintro (⟨⟨rfl, rfl⟩, hm⟩ | ⟨⟨rfl, rfl⟩, hm⟩)
        · rw [show (3 * k + 1) / 3 = k by omega]
          exact ⟨.inl ⟨rfl, rfl⟩, (hi.pair k _).1 (marked_white hd hm), hm⟩
        · rw [show 3 * (k + 1) / 3 = k + 1 by omega]
          exact ⟨.inr (.inl ⟨by omega, rfl⟩), marked_white hd hm, hm⟩
  have side (k c : ℕ) (hk : 2 ≤ cell i (3 * k) c) :=
    card_pair (S := Finset.range i.length ×ˢ Finset.range (i.getD 0 []).length)
    (Q := fun q => (q.1 + 1 = 3 * k ∧ q.2 = c ∨ q.1 = 3 * k + 1 ∧ q.2 = c ∨
      q.1 = 3 * k ∧ q.2 + 1 = c ∨ q.1 = 3 * k ∧ q.2 = c + 1) ∧
      cell i q.1 q.2 = 0 ∧ sol q.1 q.2 ≠ 0) (a := (3 * k, c - 1)) (b := (3 * k, c + 1))
    (A := c != 0 && marked d k (c - 1)) (B := marked d k (c + 1)) (by simp) fun q => by
      rw [mem]
      obtain ⟨r, c'⟩ := q
      simp only [Prod.mk.injEq, Bool.and_eq_true, bne_iff_ne]
      constructor
      · rintro ⟨⟨h, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hw, hm⟩
        · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          obtain rfl : r = 3 * k + 2 := by omega
          exact absurd hw (hi.gap k _)
        · have := ((hi.pair k _).2 hw).2.2
          omega
        · rw [show 3 * k / 3 = k by omega] at hm
          exact .inl ⟨⟨rfl, rfl⟩, by omega, hm⟩
        · rw [show 3 * k / 3 = k by omega] at hm
          exact .inr ⟨⟨rfl, rfl⟩, hm⟩
      · rintro (⟨⟨rfl, rfl⟩, h, hm⟩ | ⟨⟨rfl, rfl⟩, hm⟩) <;> rw [show 3 * k / 3 = k by omega]
        · exact ⟨.inr (.inr (.inl ⟨rfl, by omega⟩)), marked_white hd hm, hm⟩
        · exact ⟨.inr (.inr (.inr ⟨rfl, rfl⟩)), marked_white hd hm, hm⟩
  constructor
  · intro h k c hc'
    exact ⟨fun h₁ h₂ => (gap k c).symm.trans (h _ h₁ c hc' h₂),
      fun h₁ h₂ => (side k c h₂).symm.trans (h _ h₁ c hc' h₂)⟩
  · intro h r hr c hc' h₂
    obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, r = 3 * k ∨ r = 3 * k + 1 ∨ r = 3 * k + 2 :=
      ⟨r / 3, by omega⟩
    · exact (side k c h₂).trans ((h k c hc').2 hr h₂)
    · have := hi.clue k hr c hc'
      omega
    · exact (gap k c).trans ((h k c hc').1 hr h₂)

private theorem feasible_iff (hi : Striped i) :
    ShakashakaFeasible i ↔ ∃ d, Dominoes i d ∧ Meets i d := by
  constructor
  · rintro ⟨sol, h, hT⟩
    obtain ⟨d, hd, hs⟩ := dominoes_of_tiled (sol := sol) hi fun p hp => by
      obtain ⟨a₁, a₂, b₁, b₂, h | h⟩ := hT p hp
      · exact .inl ⟨a₁, a₂, b₁, b₂, h⟩
      · exact .inr ⟨a₁, a₂, b₁, b₂, h⟩
    exact ⟨d, hd, (clues_iff hi hd hs).1 h⟩
  · rintro ⟨d, hd, h⟩
    refine ⟨options d, (clues_iff hi hd fun r c _ => ?_).2 h, fun p hp => ?_⟩
    · unfold options marked
      split_ifs <;> simp_all
    · rcases tiled hi hd p hp with ⟨a₁, a₂, b₁, b₂, h⟩ | ⟨a₁, a₂, b₁, b₂, h⟩
      · exact ⟨a₁, a₂, b₁, b₂, .inl h⟩
      · exact ⟨a₁, a₂, b₁, b₂, .inr h⟩

/-! ### The board of a matrix -/

-- The tiles of the entries `0` and `1` of a matrix. As in the instances, `0` is a white square, `1`
-- a black square without a clue and `2 + k` the clue `k`.
private def tile : Bool → List (List ℕ)
  | false =>
    [[3, 0, 0, 0, 0, 0],
     [1, 0, 0, 0, 0, 0],
     [1, 1, 3, 3, 3, 1],
     [1, 1, 0, 0, 0, 1],
     [1, 1, 0, 0, 0, 1],
     [1, 1, 1, 3, 1, 1]]
  | true =>
    [[3, 0, 0, 0, 0, 0],
     [1, 0, 0, 0, 0, 0],
     [1, 1, 3, 3, 4, 1],
     [1, 1, 1, 0, 0, 0],
     [1, 1, 1, 0, 0, 0],
     [1, 1, 1, 3, 1, 1]]

-- The square in the row `a` and the column `b` of the tile of the entry `h`.
private def pic (h : Bool) (a b : ℕ) : ℕ := cell (tile h) a b

-- The square `(r, c)` of the board of the matrix `A`, in the tile of the entry `A (r / 6) (c / 6)`.
private def entry (A : ℕ → ℕ → Bool) (r c : ℕ) : ℕ := pic (A (r / 6) (c / 6)) (r % 6) (c % 6)

-- The last row of a tile links its lower strip to the tile below, so the last one is left out. One
-- more column at the right repeats the first one.
private def board (m n : ℕ) (A : ℕ → ℕ → Bool) : ShakashakaInstance :=
  (List.range (6 * m - 1)).map fun r => (List.range (6 * n + 1)).map (entry A r)

variable {m n : ℕ} {A : ℕ → ℕ → Bool}

private theorem entry_eq (A : ℕ → ℕ → Bool) (i j : ℕ) {a b : ℕ} (ha : a < 6) (hb : b < 6) :
    entry A (6 * i + a) (6 * j + b) = pic (A i j) a b := by
  rw [entry, show (6 * i + a) / 6 = i by omega, show (6 * i + a) % 6 = a by omega,
    show (6 * j + b) / 6 = j by omega, show (6 * j + b) % 6 = b by omega]

private theorem board_length : (board m n A).length = 6 * m - 1 := by simp [board]

private theorem board_width (hm : 0 < m) : ((board m n A).getD 0 []).length = 6 * n + 1 := by
  rw [board, List.getD_eq_getElem _ _ (by simp; omega)]
  simp

private theorem cell_board {r c : ℕ} (hr : r < 6 * m - 1) (hc : c < 6 * n + 1) :
    cell (board m n A) r c = entry A r c := by
  simp [cell, board, List.getD_eq_getElem?_getD, hr, hc]

private theorem white_board {r c : ℕ} :
    White (board m n A) r c ↔ (r < 6 * m - 1 ∧ c < 6 * n + 1) ∧ entry A r c = 0 := by
  rw [White, board_length, and_assoc]
  refine and_congr_right fun hr => ?_
  rw [board_width (by omega)]
  exact and_congr_right fun hc => by rw [cell_board hr hc]

private theorem exists_tile (k c : ℕ) :
    ∃ i a j b, a < 2 ∧ b < 6 ∧ k = 2 * i + a ∧ c = 6 * j + b :=
  ⟨k / 2, k % 2, c / 6, c % 6, by omega⟩

private theorem striped_board : Striped (board m n A) := by
  have key : ∀ h : Bool, ∀ a < 2, ∀ b < 6, pic h (3 * a + 2) b ≠ 0 ∧
      (pic h (3 * a) b = 0 ↔ pic h (3 * a + 1) b = 0) ∧ pic h (3 * a + 1) b < 2 := by decide
  refine ⟨fun k c => ?_, fun k c => ?_, fun k hr c hc => ?_⟩ <;>
    obtain ⟨i, a, j, b, ha, hb, rfl, rfl⟩ := exists_tile k c
  · rw [white_board, show 3 * (2 * i + a) + 2 = 6 * i + (3 * a + 2) by ring,
      entry_eq A i j (by omega) hb]
    exact fun h => (key _ a ha b hb).1 h.2
  · rw [white_board, white_board, show 3 * (2 * i + a) + 1 = 6 * i + (3 * a + 1) by ring,
      show 3 * (2 * i + a) = 6 * i + 3 * a by ring, entry_eq A i j (by omega) hb,
      entry_eq A i j (by omega) hb, (key _ a ha b hb).2.1]
    exact and_congr_left' (and_congr_left' (by omega))
  · rw [board_length] at hr
    rw [board_width (by omega)] at hc
    rw [cell_board hr hc, show 3 * (2 * i + a) + 1 = 6 * i + (3 * a + 1) by ring,
      entry_eq A i j (by omega) hb]
    exact (key _ a ha b hb).2.2

/-! ### A solution of the board chooses columns -/

private theorem exists_choice (h : ShakashakaFeasible (board m n A)) :
    ∃ x : ℕ → Bool, ∀ i < m, Nat.count (fun j => (A i j && x j) = true) n = 1 := by
  obtain ⟨d, hd, h⟩ := (feasible_iff striped_board).1 h
  -- `T i j a b` is `1` when the columns `b - 1` and `b` of the tile `(i, j)` form a domino, of its
  -- upper strip for `a = 0` and of its lower strip for `a = 1`.
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℕ → ℕ → ℕ,
      ∀ i j a b, T i j a b = (d (2 * i + a) (6 * j + b)).toNat := ⟨_, fun _ _ _ _ => rfl⟩
  have val (i j a b : ℕ) :
      (marked d (2 * i + a) (6 * j + b)).toNat = T i j a b + T i j a (b + 1) := by
    have := hd.apart (2 * i + a) (6 * j + b)
    rw [hT, hT, marked, ← Nat.add_assoc]
    revert this
    cases d (2 * i + a) (6 * j + b) <;> cases d (2 * i + a) (6 * j + b + 1) <;> simp
  have le (i j a b : ℕ) : T i j a b + T i j a (b + 1) ≤ 1 := val i j a b ▸ Bool.toNat_le _
  have right (i j a : ℕ) : T i j a 6 = T i (j + 1) a 0 := by rw [hT, hT, Nat.mul_add_one]
  have down (i j b : ℕ) : T i j 2 b = T (i + 1) j 0 b := by rw [hT, hT, Nat.mul_add_one]
  -- No black column lies in a domino.
  have off (i j a b : ℕ) (ha : a < 2) (hb : b < 6) (h : pic (A i j) (3 * a) b ≠ 0) :
      T i j a b = 0 ∧ T i j a (b + 1) = 0 := by
    suffices marked d (2 * i + a) (6 * j + b) = false by
      have hv := val i j a b
      rw [this, Bool.toNat_false] at hv
      omega
    by_contra hn
    rw [Bool.not_eq_false] at hn
    have hw := (white_board.1 (marked_white hd hn)).2
    rw [show 3 * (2 * i + a) = 6 * i + 3 * a by ring, entry_eq A i j (by omega) hb] at hw
    exact h hw
  -- The clues between two strips, and the clues `1` in the first column of a tile.
  have clue (i j a b v : ℕ) (hi : 6 * i + (3 * a + 2) < 6 * m - 1) (hj : 6 * j + b < 6 * n + 1)
      (ha : a < 2) (hb : b < 6) (hv : pic (A i j) (3 * a + 2) b = v + 2) :
      T i j a b + T i j a (b + 1) + (T i j (a + 1) b + T i j (a + 1) (b + 1)) = v := by
    have := (h (2 * i + a) (6 * j + b) (by rwa [board_width (by omega)])).1
    rw [board_length, show 3 * (2 * i + a) + 2 = 6 * i + (3 * a + 2) by ring, cell_board hi hj,
      entry_eq A i j (by omega) hb, hv, val, Nat.add_assoc (2 * i), val] at this
    exact this hi (by omega)
  have link (i j : ℕ) (hi : i < m) (hj : j ≤ n) :
      (6 * j + 0 != 0 && marked d (2 * i + 0) (6 * j + 0 - 1)).toNat +
        (T i j 0 1 + T i j 0 2) = 1 := by
    have := (h (2 * i + 0) (6 * j + 0) (by rw [board_width (by omega)]; omega)).2
    rw [board_length, show 3 * (2 * i + 0) = 6 * i + 0 by ring, cell_board (by omega) (by omega),
      entry_eq A i j (by omega) (by omega), Nat.add_assoc (6 * j) 0 1, val,
      show pic (A i j) 0 0 = 1 + 2 by cases A i j <;> rfl] at this
    exact this (by omega) (by omega)
  have rel (i j : ℕ) (hi : i < m) (hj : j < n) :
      T i j 0 2 + T i j 0 5 = 1 + (if A i j then T i j 1 3 + T i j 1 4 else 0) ∧
        T i j 0 3 + T i j 0 4 + (T i j 1 3 + T i j 1 4) = 1 := by
    have l₁ := le i j 0 4
    have l₂ := le i j 1 4
    have c₂ := clue i j 0 2 1 (by omega) (by omega) (by omega) (by omega)
      (by cases A i j <;> rfl)
    have c₃ := clue i j 0 3 1 (by omega) (by omega) (by omega) (by omega)
      (by cases A i j <;> rfl)
    have o₁ := off i j 1 1 (by omega) (by omega) (by cases A i j <;> decide)
    cases hA : A i j with
    | false =>
      have c₄ := clue i j 0 4 1 (by omega) (by omega) (by omega) (by omega) (by rw [hA]; rfl)
      have o₅ := off i j 1 5 (by omega) (by omega) (by rw [hA]; decide)
      simp only [Nat.reduceAdd, Bool.false_eq_true, ↓reduceIte] at *
      omega
    | true =>
      have c₄ := clue i j 0 4 2 (by omega) (by omega) (by omega) (by omega) (by rw [hA]; rfl)
      have o₂ := off i j 1 2 (by omega) (by omega) (by rw [hA]; decide)
      simp only [Nat.reduceAdd, ↓reduceIte] at *
      omega
  -- All lower strips of a column of tiles tell the same, namely whether the column is chosen.
  have same (i j : ℕ) (hi : i < m) (hj : j < n) :
      T i j 1 3 + T i j 1 4 = T 0 j 1 3 + T 0 j 1 4 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have := ih (by omega)
      have r := (rel (i + 1) j hi hj).2
      have c := clue i j 1 3 1 (by omega) (by omega) (by omega) (by omega)
        (by cases A i j <;> rfl)
      simp only [Nat.reduceAdd, down] at c
      omega
  obtain ⟨x, hx⟩ : ∃ x : ℕ → Bool, ∀ j, (x j).toNat = T 0 j 1 3 + T 0 j 1 4 :=
    ⟨fun j => marked d (2 * 0 + 1) (6 * j + 3), fun j => val 0 j 1 3⟩
  refine ⟨x, fun i hi => ?_⟩
  -- The upper strip tells whether the row is still uncovered, and it is covered in the end.
  have run (j : ℕ) (hj : j ≤ n) :
      T i j 0 2 + Nat.count (fun j => (A i j && x j) = true) j = 1 := by
    induction j with
    | zero =>
      have l := link i 0 hi (by omega)
      have o := (off i 0 0 0 (by omega) (by omega) (by cases A i 0 <;> decide)).2
      simp only [Nat.mul_zero, Nat.zero_add, bne_self_eq_false, Bool.false_and, Bool.toNat_false,
        Nat.count_zero] at *
      omega
    | succ j ih =>
      have := ih (by omega)
      have r := (rel i j hi (by omega)).1
      have l := link i (j + 1) hi hj
      have o := off i (j + 1) 0 0 (by omega) (by omega) (by cases A i (j + 1) <;> decide)
      rw [show 6 * (j + 1) + 0 - 1 = 6 * j + 5 by omega, bne_iff_ne.2 (by omega), Bool.true_and,
        val, right, o.1] at l
      rw [same i j hi (by omega), ← hx] at r
      rw [Nat.count_succ]
      cases hA : A i j <;> cases hj : x j <;>
        simp only [hA, hj, Nat.reduceAdd, Bool.and_true, Bool.and_false, Bool.false_eq_true,
          Bool.toNat_true, Bool.toNat_false, ↓reduceIte] at * <;> omega
  have last : T i n 0 2 = 0 := by
    rw [hT, Bool.toNat_eq_zero]
    by_contra hn
    rw [Bool.not_eq_false] at hn
    have := (white_board.1 (hd.white _ (6 * n + 1) hn).1).1.2
    omega
  have := run n le_rfl
  omega

/-! ### A choice of columns solves the board -/

-- The dominoes of the tile of an entry `h`. Here `t` says that no chosen column before the tile
-- covers the row, `u` that this is still so after the tile, and `x` that the column of the tile is
-- chosen.
private def pick (h t u x : Bool) : ℕ → ℕ → Bool
  | 0, 2 => t
  | 0, 3 => !t && !x
  | 0, 4 => t && !x
  | 0, 5 => !u
  | 1, 3 => x && !t
  | 1, 4 => x && t
  | 1, 5 => h && !x
  | _, _ => false

private theorem pick_ok : ∀ h t x : Bool, ((h && x) = true → t = true) →
    let p := pick h t (t && !(h && x)) x
    (∀ a < 2, ∀ b < 6, p a b = true →
      1 ≤ b ∧ pic h (3 * a) (b - 1) = 0 ∧ pic h (3 * a) b = 0 ∧ p a (b + 1) = false) ∧
    (∀ b < 6, 2 ≤ pic h 2 b →
      (p 0 b || p 0 (b + 1)).toNat + (p 1 b || p 1 (b + 1)).toNat = pic h 2 b - 2) := by
  decide

private theorem feasible_of_choice {x : ℕ → Bool}
    (hx : ∀ i < m, Nat.count (fun j => (A i j && x j) = true) n = 1) :
    ShakashakaFeasible (board m n A) := by
  let t (i j : ℕ) : Bool := decide (Nat.count (fun j => (A i j && x j) = true) j = 0)
  have t_succ (i j : ℕ) : t i (j + 1) = (t i j && !(A i j && x j)) := by
    simp only [t, Nat.count_succ]
    cases A i j && x j <;> simp
  have t_hit (i j : ℕ) (hi : i < m) (hj : j < n) (h : (A i j && x j) = true) : t i j = true := by
    have h₁ := Nat.count_monotone (fun j => (A i j && x j) = true) (Nat.succ_le_of_lt hj)
    rw [hx i hi, Nat.count_succ, h] at h₁
    simp only [↓reduceIte] at h₁
    exact decide_eq_true (by omega)
  let p (i j a b : ℕ) : Bool :=
    decide (i < m ∧ j < n) && pick (A i j) (t i j) (t i (j + 1)) (x j) a b
  let d (k c : ℕ) : Bool := p (k / 2) (c / 6) (k % 2) (c % 6)
  have hd (i j a b : ℕ) (ha : a < 2) (hb : b < 6) : d (2 * i + a) (6 * j + b) = p i j a b := by
    simp only [d]
    rw [show (2 * i + a) / 2 = i by omega, show (2 * i + a) % 2 = a by omega,
      show (6 * j + b) / 6 = j by omega, show (6 * j + b) % 6 = b by omega]
  have hs (i j a b : ℕ) (ha : a < 2) (hb : b < 6) :
      d (2 * i + a) (6 * j + b + 1) = p i j a (b + 1) := by
    rcases Nat.lt_or_ge b 5 with hb' | hb'
    · exact hd i j a (b + 1) ha (by omega)
    · obtain rfl : b = 5 := by omega
      rw [show 6 * j + 5 + 1 = 6 * (j + 1) + 0 by ring, hd i (j + 1) a 0 ha (by omega)]
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl <;> simp [p, pick]
  have hm (i j a b : ℕ) (hi : i < m) (hj : j < n) (ha : a < 2) (hb : b < 6) :
      marked d (2 * i + a) (6 * j + b) =
        (pick (A i j) (t i j) (t i (j + 1)) (x j) a b ||
          pick (A i j) (t i j) (t i (j + 1)) (x j) a (b + 1)) := by
    rw [marked, hd i j a b ha hb, hs i j a b ha hb]
    simp [p, hi, hj]
  have ok (i j : ℕ) (hi : i < m) (hj : j < n) :=
    t_succ i j ▸ pick_ok (A i j) (t i j) (x j) (t_hit i j hi hj)
  refine (feasible_iff striped_board).2 ⟨d, ⟨fun k => ?_, fun k c h => ?_, fun k c h => ?_⟩,
    fun k c hc => ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩⟩
  · obtain ⟨i, a, -, -, ha, -, rfl, -⟩ := exists_tile k 0
    rw [show d (2 * i + a) 0 = p i 0 a 0 from hd i 0 a 0 ha (by omega)]
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> simp [p, pick]
  · obtain ⟨i, a, j, b, ha, hb, rfl, rfl⟩ := exists_tile k c
    rw [hs i j a b ha hb] at h
    simp only [p, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi, hj⟩, h⟩ := h
    obtain hb' | rfl : b < 5 ∨ b = 5 := by omega
    · obtain ⟨-, h₁, h₂, -⟩ := (ok i j hi hj).1 a ha (b + 1) (by omega) h
      constructor <;> refine white_board.2 ⟨⟨by omega, by omega⟩, ?_⟩ <;>
        rw [show 3 * (2 * i + a) = 6 * i + 3 * a by ring]
      · rwa [entry_eq A i j (by omega) hb]
      · rwa [Nat.add_assoc, entry_eq A i j (by omega) (by omega)]
    · have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl <;> simp [pick] at h
  · obtain ⟨i, a, j, b, ha, hb, rfl, rfl⟩ := exists_tile k c
    rw [hd i j a b ha hb] at h
    simp only [p, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi, hj⟩, h⟩ := h
    rw [hs i j a b ha hb]
    simp only [p, ((ok i j hi hj).1 a ha b hb h).2.2.2, Bool.and_false]
  · obtain ⟨i, a, j, b, ha, hb, rfl, rfl⟩ := exists_tile k c
    rw [board_length] at h₁
    rw [board_width (by omega)] at hc
    rw [cell_board h₁ hc, show 3 * (2 * i + a) + 2 = 6 * i + (3 * a + 2) by ring,
      entry_eq A i j (by omega) hb] at h₂ ⊢
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · have hj : j < n := by
        by_contra hj
        obtain rfl : b = 0 := by omega
        exact absurd h₂ (by cases A i j <;> decide)
      rw [hm i j 0 b (by omega) hj (by omega) hb, Nat.add_zero,
        hm i j 1 b (by omega) hj (by omega) hb]
      exact (ok i j (by omega) hj).2 b hb h₂
    · obtain rfl : b = 3 := (by decide : ∀ h : Bool, ∀ b < 6, 2 ≤ pic h 5 b → b = 3) _ b hb h₂
      rw [hm i j 1 3 (by omega) (by omega) (by omega) hb,
        show 2 * i + 1 + 1 = 2 * (i + 1) + 0 by ring,
        hm (i + 1) j 0 3 (by omega) (by omega) (by omega) hb]
      simp only [pick]
      cases A i j <;> cases x j <;> cases t i j <;> cases t (i + 1) j <;> rfl
  · obtain ⟨i, a, j, b, ha, hb, rfl, rfl⟩ := exists_tile k c
    rw [board_length] at h₁
    rw [board_width (by omega)] at hc
    rw [cell_board h₁ hc, show 3 * (2 * i + a) = 6 * i + 3 * a by ring,
      entry_eq A i j (by omega) hb] at h₂ ⊢
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := (by decide : ∀ h : Bool, ∀ a < 2, ∀ b < 6,
      2 ≤ pic h (3 * a) b → a = 0 ∧ b = 0) _ a ha b hb h₂
    have hi : i < m := by omega
    have right : marked d (2 * i + 0) (6 * j + 0 + 1) = t i j := by
      rw [marked, show 6 * j + 0 + 1 = 6 * j + 1 by ring, hd i j 0 1 (by omega) (by omega),
        hs i j 0 1 (by omega) (by omega)]
      rcases Nat.lt_or_ge j n with hj | hj
      · simp [p, pick, hi, hj]
      · obtain rfl : j = n := by omega
        have ht : t i j = false := decide_eq_false (by rw [hx i hi]; exact one_ne_zero)
        simp [p, ht]
    rw [right]
    cases j with
    | zero => simp [t]; cases A i 0 <;> rfl
    | succ j =>
      rw [bne_iff_ne.2 (by omega), Bool.true_and, show 6 * (j + 1) + 0 - 1 = 6 * j + 5 by omega,
        hm i j 0 5 hi (by omega) (by omega) (by omega)]
      simp only [pick, Bool.or_false]
      cases A i (j + 1) <;> cases t i (j + 1) <;> rfl

/-! ### Exact covers as choices of columns -/

-- The entry in the row `i` and the column `j` is `1` when `i` is in the list at position `j`.
private def matrix (C : List (List ℕ)) (i j : ℕ) : Bool := decide (i ∈ C.getD j [])

private theorem cover_iff {q : ℕ} {C : List (List ℕ)} : ExactCoverBy3SetsFeasible (q, C) ↔
    ∃ x : ℕ → Bool, ∀ i < 3 * q,
      Nat.count (fun j => (matrix C i j && x j) = true) C.length = 1 := by
  simp only [ExactCoverBy3SetsFeasible, Nat.count_eq_card_filter_range,
    Finset.card_eq_one_iff_existsUnique, Finset.mem_filter, Finset.mem_range, matrix,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨S, hS, h⟩
    -- For each chosen list, select its first occurrence in `C`.
    refine ⟨fun j => decide (C.getD j [] ∈ S ∧ C.idxOf (C.getD j []) = j), fun i hi => ?_⟩
    obtain ⟨s, ⟨hs, his⟩, hu⟩ := h i hi
    have hj := List.idxOf_lt_length_iff.2 (hS.subset hs)
    have hjs : C.getD (C.idxOf s) [] = s := by rw [List.getD_eq_getElem _ _ hj, List.getElem_idxOf]
    refine ⟨C.idxOf s, ⟨hj, by rwa [hjs], decide_eq_true ⟨by rwa [hjs], by rw [hjs]⟩⟩, ?_⟩
    rintro j ⟨-, hij, hx⟩
    obtain ⟨h₁, h₂⟩ := of_decide_eq_true hx
    rw [← h₂, hu _ ⟨h₁, hij⟩]
  · rintro ⟨x, h⟩
    refine ⟨((List.range C.length).filter x).map (C.getD · []), ?_, fun i hi => ?_⟩
    · have := (List.filter_sublist (p := x) (l := List.range C.length)).map (C.getD · [])
      rwa [show (List.range C.length).map (C.getD · []) = C from
        List.ext_getElem (by simp) fun j _ h => by simp [List.getElem?_eq_getElem h]] at this
    · obtain ⟨j, ⟨hj, hij, hx⟩, hu⟩ := h i hi
      refine ⟨C.getD j [], ⟨List.mem_map.2 ⟨j, by simp [hj, hx], rfl⟩, hij⟩, ?_⟩
      rintro s ⟨hs, his⟩
      obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hs
      simp only [List.mem_filter, List.mem_range] at hj'
      rw [hu j' ⟨hj'.1, his, hj'.2⟩]

private theorem le_length {q : ℕ} {C : List (List ℕ)} (hC : ∀ s ∈ C, s.length = 3)
    (h : ExactCoverBy3SetsFeasible (q, C)) : q ≤ C.length := by
  obtain ⟨S, hS, h⟩ := h
  have h₁ : Finset.range (3 * q) ⊆ S.toFinset.biUnion List.toFinset := fun i hi => by
    obtain ⟨s, hs, -⟩ := h i (Finset.mem_range.1 hi)
    simpa using ⟨s, hs⟩
  have h₂ := (Finset.card_le_card h₁).trans (Finset.card_biUnion_le_card_mul _ _ 3 fun s hs =>
    s.toFinset_card_le.trans (hC s (hS.subset (List.mem_toFinset.1 hs))).le)
  have h₃ : S.toFinset.card ≤ C.length := S.toFinset_card_le.trans hS.length_le
  rw [Finset.card_range] at h₂
  omega

/-! ### The reduction -/

-- A well-formed instance with at least as many sets as a cover needs. This also bounds the number
-- of elements, which is written in binary.
private def valid (I : ExactCoverBy3SetsInstance) : Bool :=
  decide (I.1 < I.2.length + 1) && I.2.all fun s =>
    decide (s.length = 3) && decide (s.dedup = s) && s.all fun x => decide (x < 3 * I.1)

private theorem valid_iff {I : ExactCoverBy3SetsInstance} :
    valid I = true ↔ I.1 ≤ I.2.length ∧ ExactCoverBy3Sets.WellFormed I := by
  simp only [valid, ExactCoverBy3Sets.WellFormed, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.dedup_eq_self, Nat.lt_succ_iff, and_assoc]

-- An isolated clue `1` has no solution, so it is the image of the invalid instances.
private def reduce (I : ExactCoverBy3SetsInstance) : ShakashakaInstance :=
  if valid I = true then board (3 * I.1) I.2.length (matrix I.2) else [[3]]

private theorem not_feasible_clue : ¬ShakashakaFeasible [[3]] := fun ⟨_, h, _⟩ => by
  simpa [cell, Finset.filter_singleton] using h 0 zero_lt_one 0 zero_lt_one (by decide)

private theorem board_wellFormed : WellFormed (board m n A) := by
  have key : ∀ h : Bool, ∀ a < 6, ∀ b < 6, pic h a b ≤ 6 := by decide
  constructor
  · intro row hrow
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hrow
    rw [List.mem_range] at hr
    rw [board_width (by omega)]
    simp
  · intro row hrow v hv
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hrow
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hv
    exact key _ _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega))

private theorem reduce_correct (I : ExactCoverBy3SetsInstance) :
    WellFormed (reduce I) ∧ ShakashakaFeasible (reduce I) ↔
      ExactCoverBy3Sets.WellFormed I ∧ ExactCoverBy3SetsFeasible I := by
  unfold reduce
  split_ifs with h
  · have hw := (valid_iff.1 h).2
    rw [and_iff_right board_wellFormed, and_iff_right hw]
    exact ⟨fun h => cover_iff.2 (exists_choice h), fun h =>
      let ⟨_, hx⟩ := cover_iff.1 h; feasible_of_choice hx⟩
  · refine iff_of_false (fun h' => not_feasible_clue h'.2) fun ⟨hw, hf⟩ => h ?_
    exact valid_iff.2 ⟨le_length (fun s hs => (hw s hs).1) hf, hw⟩

/-! ### The reduction is polynomial-time -/

private theorem poly_entry : PolyRaw fun p : (ExactCoverBy3SetsInstance × ℕ) × ℕ =>
    entry (matrix p.1.1.2) p.1.2 p.2 := by
  have ht : PolyRaw tile := (PolyRaw.ite .id (.const (tile true)) (.const (tile false))).congr
    fun h => by cases h <;> rfl
  simp only [entry, pic, cell, matrix, Nat.mod_def]
  have ht' {f : (ExactCoverBy3SetsInstance × ℕ) × ℕ → Bool} (hf : PolyRaw f) :
    PolyRaw fun p => tile (f p) := .comp hf ht
  exact .getD_comp (.getD_comp (ht' (by fun_prop)) (by fun_prop) _) (by fun_prop) _

private theorem poly_valid : PolyRaw valid := by
  unfold valid
  fun_prop

private theorem length_le (I : ExactCoverBy3SetsInstance) : I.2.length ≤ (bitEncode I).length :=
  (PolyRaw.length_le_encode_list I.2).trans (PolyRaw.length_encode_snd_le I)

private theorem poly_rows : PolyRaw fun I : ExactCoverBy3SetsInstance =>
    List.range (if valid I = true then 6 * (3 * I.1) - 1 else 0) := by
  refine .range ((PolyRaw.ite poly_valid (by fun_prop) (.const 0)).congr fun _ => rfl)
    (Polynomial.C 18 * Polynomial.X) fun I => ?_
  have := length_le I
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  split_ifs with h
  · have := (valid_iff.1 h).1
    omega
  · omega

private theorem poly_cols : PolyRaw fun I : ExactCoverBy3SetsInstance =>
    List.range (6 * I.2.length + 1) := by
  refine .range (by fun_prop) (Polynomial.C 6 * Polynomial.X + Polynomial.C 1) fun I => ?_
  have := length_le I
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

-- Comparing two boards must not unfold their entries.
attribute [local irreducible] entry

private theorem poly_rowCells : PolyRaw fun p : ExactCoverBy3SetsInstance × ℕ =>
    (List.range (6 * p.1.2.length + 1)).map (entry (matrix p.1.2) p.2) := by
  have hc : PolyRaw fun p : ExactCoverBy3SetsInstance × ℕ => List.range (6 * p.1.2.length + 1) :=
    .comp (g := fun I : ExactCoverBy3SetsInstance => List.range (6 * I.2.length + 1)) .fst poly_cols
  exact PolyRaw.listMap (f := fun p c => entry (matrix p.1.2) p.2 c) hc poly_entry

private theorem poly_board : PolyRaw fun I : ExactCoverBy3SetsInstance =>
    (List.range (if valid I = true then 6 * (3 * I.1) - 1 else 0)).map fun r =>
      (List.range (6 * I.2.length + 1)).map (entry (matrix I.2) r) :=
  PolyRaw.listMap (f := fun I r =>
    (List.range (6 * I.2.length + 1)).map (entry (matrix I.2) r)) poly_rows poly_rowCells

private theorem poly_reduce : PolyRaw reduce := by
  refine (PolyRaw.ite poly_valid poly_board (.const [[3]])).congr fun I => ?_
  cases h : valid I with
  | false => simp only [reduce, h, Bool.false_eq_true, ↓reduceIte]
  | true => simp only [reduce, h, board, ↓reduceIte]

/-- **SAT reduces to SHAKASHAKA.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Demaine, Okamoto, Uehara and Uno (2014), Theorem 1. -/
public theorem satDec_polyManyOneRed_shakashaka :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec shakashakaDec := by
  have hc : PolyCanonical ExactCoverBy3SetsInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  have hd : FrameLoop.PolyDecodable ExactCoverBy3SetsInstance :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat))
  refine ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets.trans
    ⟨_, (PolyRaw.decodeElim hc hd poly_reduce [[3]]).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [exactCoverBy3SetsDec, shakashakaDec, Function.comp_apply, bitDecode_bitEncode]
  cases bitDecode (α := ExactCoverBy3SetsInstance) x with
  | none => simp [not_feasible_clue]
  | some I => exact decide_eq_decide.2 (reduce_correct I).symm

end MetaMathlibExt.Complexity.NPComplete.Shakashaka
