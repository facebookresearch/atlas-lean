/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import MathlibExt.Algebra.Order.Floor.DivStep
import MathlibExt.Combinatorics.ContinuousTuranAvoidance
import MathlibExt.Combinatorics.ContinuousTuranRectangleAlteration
import MathlibExt.Combinatorics.ContinuousTuranDiscreteLowerBound


/-!
# Rational points of open patterns have quadratic continuous Turán number

For a nonempty open set `P ⊆ ℝ²`, the set of points of `P` with rational coordinates
satisfies `opx(n, Q_P) = Θ(n²)` as the real number `n` tends to infinity. The upper bound
is the area of the ambient square. For the lower bound, a rational closed square inside
`P` carries rational `r × r` grids; open squares on the cells of a large `r × r`-free
0-1 matrix give competitors whose area, optimized over `r`, is quadratic in `n`.

## References

Statements from Sections 2-6 of Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24
(2024), Article A1 (primary text: arXiv:2105.04864); this module proves Theorem 4.6.
* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Theorem 4.6
  (`integers-2024-A1-thm-4-6`).
-/

namespace MetaMathlibExt

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

-- A nonempty open set contains a closed square of rational side below one, with rational
-- lower corner.
private theorem exists_rat_square_subset {P : Set (ℝ × ℝ)} (hP : IsOpen P)
    (hne : P.Nonempty) :
    ∃ a b c : ℚ, 0 < (c : ℝ) ∧ (c : ℝ) < 1 ∧
      Icc (a : ℝ) ((a : ℝ) + c) ×ˢ Icc (b : ℝ) ((b : ℝ) + c) ⊆ P := by
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hP p₀ hp₀
  have hB : (0 : ℝ) < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  obtain ⟨c, hc0, hcB⟩ := exists_rat_btwn hB
  have hcε : (c : ℝ) < ε / 2 := lt_of_lt_of_le hcB (min_le_left _ _)
  have hc1 : (c : ℝ) < 1 :=
    lt_of_lt_of_le hcB (min_le_right _ _) |>.trans (by norm_num)
  obtain ⟨a, ha0, ha1⟩ :=
    exists_rat_btwn (show p₀.1 - ε / 2 < p₀.1 + ε / 2 - (c : ℝ) by linarith)
  obtain ⟨b, hb0, hb1⟩ :=
    exists_rat_btwn (show p₀.2 - ε / 2 < p₀.2 + ε / 2 - (c : ℝ) by linarith)
  refine ⟨a, b, c, hc0, hc1, fun q hq => ?_⟩
  obtain ⟨hq1, hq2⟩ := mem_prod.mp hq
  have h1 : |q.1 - p₀.1| ≤ ε / 2 := by
    rw [abs_le]
    constructor <;> linarith [hq1.1, hq1.2, ha0.le, ha1.le]
  have h2 : |q.2 - p₀.2| ≤ ε / 2 := by
    rw [abs_le]
    constructor <;> linarith [hq2.1, hq2.2, hb0.le, hb1.le]
  apply hball
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt_iff.mpr
    ⟨lt_of_le_of_lt h1 (by linarith), lt_of_le_of_lt h2 (by linarith)⟩

-- The rational `r × r` grid of spacing `c / r` based at `(a, b)`.
private def ratGrid (a b c : ℚ) (r : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ i ∈ Finset.Icc 1 r, ∃ j ∈ Finset.Icc 1 r,
    p = ((a : ℝ) + i * ((c : ℝ) / r), (b : ℝ) + j * ((c : ℝ) / r))}

-- Grid points lie in the rational square, hence among the rational points of `P`.
private theorem ratGrid_mem_square {a b c : ℚ} {r : ℕ} (hc0 : 0 < (c : ℝ))
    (hr : 1 ≤ r) {p : ℝ × ℝ} (hp : p ∈ ratGrid a b c r) :
    p ∈ Icc (a : ℝ) ((a : ℝ) + c) ×ˢ Icc (b : ℝ) ((b : ℝ) + c) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := hp
  have hi1 : (i : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hi).2
  have hj1 : (j : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hj).2
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hr
  have hgi : (i : ℝ) * ((c : ℝ) / r) ≤ (c : ℝ) := by
    have h1 : (i : ℝ) / (r : ℝ) ≤ 1 := by rw [div_le_one hr0]; exact hi1
    have h2 : (i : ℝ) * ((c : ℝ) / r) = ((i : ℝ) / (r : ℝ)) * (c : ℝ) := by ring
    rw [h2]
    calc ((i : ℝ) / (r : ℝ)) * (c : ℝ) ≤ 1 * (c : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hc0.le
      _ = (c : ℝ) := one_mul _
  have hgj : (j : ℝ) * ((c : ℝ) / r) ≤ (c : ℝ) := by
    have h1 : (j : ℝ) / (r : ℝ) ≤ 1 := by rw [div_le_one hr0]; exact hj1
    have h2 : (j : ℝ) * ((c : ℝ) / r) = ((j : ℝ) / (r : ℝ)) * (c : ℝ) := by ring
    rw [h2]
    calc ((j : ℝ) / (r : ℝ)) * (c : ℝ) ≤ 1 * (c : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hc0.le
      _ = (c : ℝ) := one_mul _
  have hnn : (0 : ℝ) ≤ (c : ℝ) / r := div_nonneg hc0.le (Nat.cast_nonneg r)
  have hpi : (0 : ℝ) ≤ (i : ℝ) * ((c : ℝ) / r) :=
    mul_nonneg (Nat.cast_nonneg i) hnn
  have hpj : (0 : ℝ) ≤ (j : ℝ) * ((c : ℝ) / r) :=
    mul_nonneg (Nat.cast_nonneg j) hnn
  refine mem_prod.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hpi, hpj, hgi, hgj]

-- The grid sits among the rational points of `P`.
private theorem ratGrid_subset_rationalPoints {P : Set (ℝ × ℝ)} {a b c : ℚ} {r : ℕ}
    (hc0 : 0 < (c : ℝ)) (hr : 1 ≤ r)
    (hsq : Icc (a : ℝ) ((a : ℝ) + c) ×ˢ Icc (b : ℝ) ((b : ℝ) + c) ⊆ P) :
    ratGrid a b c r ⊆ {p ∈ P | ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))} := by
  intro p hp
  obtain ⟨i, hi, j, hj, rfl⟩ := hp
  have hx : ((a + (i : ℚ) * (c / (r : ℚ)) : ℚ) : ℝ)
      = (a : ℝ) + (i : ℝ) * ((c : ℝ) / (r : ℝ)) := by push_cast; ring
  have hy : ((b + (j : ℚ) * (c / (r : ℚ)) : ℚ) : ℝ)
      = (b : ℝ) + (j : ℝ) * ((c : ℝ) / (r : ℝ)) := by push_cast; ring
  refine ⟨hsq (ratGrid_mem_square hc0 hr ⟨i, hi, j, hj, rfl⟩),
    a + (i : ℚ) * (c / (r : ℚ)), b + (j : ℚ) * (c / (r : ℚ)), by rw [hx, hy]⟩

-- Distinct grid `x`-coordinates differ by at least the spacing.
private theorem ratGrid_fst_gap {a b c : ℚ} {r : ℕ} (hc0 : 0 < (c : ℝ))
    (hr : 1 ≤ r) {p q : ℝ × ℝ} (hp : p ∈ ratGrid a b c r)
    (hq : q ∈ ratGrid a b c r) (hlt : p.1 < q.1) :
    (c : ℝ) / (r : ℝ) ≤ q.1 - p.1 := by
  obtain ⟨i, hi, j, hj, rfl⟩ := hp
  obtain ⟨i', hi', j', hj', rfl⟩ := hq
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hr
  have hgr0 : (0 : ℝ) < (c : ℝ) / (r : ℝ) := div_pos hc0 hr0
  have hlt' : (a : ℝ) + (i : ℝ) * ((c : ℝ) / r)
      < (a : ℝ) + (i' : ℝ) * ((c : ℝ) / r) := hlt
  have hii : i < i' := by
    have h2 : (i : ℝ) * ((c : ℝ) / r) < (i' : ℝ) * ((c : ℝ) / r) := by linarith
    have h3 : (i : ℝ) < (i' : ℝ) := (mul_lt_mul_iff_of_pos_right hgr0).mp h2
    exact_mod_cast h3
  have h21 : (1 : ℝ) ≤ (i' : ℝ) - (i : ℝ) := by
    have h4 : i + 1 ≤ i' := hii
    have h5 : ((i : ℝ) + 1) ≤ (i' : ℝ) := by exact_mod_cast h4
    linarith
  have hle : (1 : ℝ) * ((c : ℝ) / (r : ℝ))
      ≤ ((i' : ℝ) - (i : ℝ)) * ((c : ℝ) / (r : ℝ)) :=
    mul_le_mul_of_nonneg_right h21 hgr0.le
  calc (c : ℝ) / (r : ℝ) = 1 * ((c : ℝ) / (r : ℝ)) := (one_mul _).symm
    _ ≤ ((i' : ℝ) - (i : ℝ)) * ((c : ℝ) / (r : ℝ)) := hle
    _ = ((a : ℝ) + (i' : ℝ) * ((c : ℝ) / r))
        - ((a : ℝ) + (i : ℝ) * ((c : ℝ) / r)) := by ring

-- Distinct grid `y`-coordinates differ by at least the spacing.
private theorem ratGrid_snd_gap {a b c : ℚ} {r : ℕ} (hc0 : 0 < (c : ℝ))
    (hr : 1 ≤ r) {p q : ℝ × ℝ} (hp : p ∈ ratGrid a b c r)
    (hq : q ∈ ratGrid a b c r) (hlt : p.2 < q.2) :
    (c : ℝ) / (r : ℝ) ≤ q.2 - p.2 := by
  obtain ⟨i, hi, j, hj, rfl⟩ := hp
  obtain ⟨i', hi', j', hj', rfl⟩ := hq
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hr
  have hgr0 : (0 : ℝ) < (c : ℝ) / (r : ℝ) := div_pos hc0 hr0
  have hlt' : (b : ℝ) + (j : ℝ) * ((c : ℝ) / r)
      < (b : ℝ) + (j' : ℝ) * ((c : ℝ) / r) := hlt
  have hjj : j < j' := by
    have h2 : (j : ℝ) * ((c : ℝ) / r) < (j' : ℝ) * ((c : ℝ) / r) := by linarith
    have h3 : (j : ℝ) < (j' : ℝ) := (mul_lt_mul_iff_of_pos_right hgr0).mp h2
    exact_mod_cast h3
  have h21 : (1 : ℝ) ≤ (j' : ℝ) - (j : ℝ) := by
    have h4 : j + 1 ≤ j' := hjj
    have h5 : ((j : ℝ) + 1) ≤ (j' : ℝ) := by exact_mod_cast h4
    linarith
  have hle : (1 : ℝ) * ((c : ℝ) / (r : ℝ))
      ≤ ((j' : ℝ) - (j : ℝ)) * ((c : ℝ) / (r : ℝ)) :=
    mul_le_mul_of_nonneg_right h21 hgr0.le
  calc (c : ℝ) / (r : ℝ) = 1 * ((c : ℝ) / (r : ℝ)) := (one_mul _).symm
    _ ≤ ((j' : ℝ) - (j : ℝ)) * ((c : ℝ) / (r : ℝ)) := hle
    _ = ((b : ℝ) + (j' : ℝ) * ((c : ℝ) / r))
        - ((b : ℝ) + (j : ℝ) * ((c : ℝ) / r)) := by ring

-- The rational points contain every rational grid, so their number dominates the grid's.
private theorem opx_mono_ratGrid {P : Set (ℝ × ℝ)} {a b c : ℚ} {r : ℕ}
    (hsub : ratGrid a b c r ⊆ {p ∈ P | ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))})
    (n : ℝ) :
    opx n (ratGrid a b c r)
      ≤ opx n {p ∈ P | ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))} := by
  refine opx_mono_of_containsPattern n ⟨id, id, ?_, ?_, ?_⟩
  · intro p _ q _ _
    exact le_rfl
  · intro p _ q _ _
    exact le_rfl
  · intro p hp
    exact hsub hp

-- Open squares on grid-avoiding cells give a competitor for the grid's number. The
-- argument follows the private discrete-to-continuous transfer in
-- `MathlibExt/Combinatorics/ContinuousTuranDiscreteLowerBound.lean`, with the side
-- length scaled by the square side.
private theorem card_mul_sq_le_opx_of_avoids_grid {a b c : ℚ} {r N : ℕ} {u : ℝ}
    (hc0 : 0 < (c : ℝ)) (hr : 1 ≤ r) (hu : 0 < u) (hug : u ≤ (c : ℝ) / (r : ℝ))
    {A : Finset (ℕ × ℕ)} (hA : A ⊆ Finset.range N ×ˢ Finset.range N)
    (hfree : ¬ CellsContainPattern (A : Set (ℕ × ℕ)) (ratGrid a b c r)) :
    (A.card : ℝ) * u ^ 2 ≤ opx ((N : ℝ) * u) (ratGrid a b c r) := by
  let I (k : ℕ) := Ioo ((k : ℝ) * u) ((k + 1 : ℝ) * u)
  let box (a : ℕ × ℕ) := I a.1 ×ˢ I a.2
  let U := ⋃ a ∈ A, box a
  have hopen (a : ℕ × ℕ) : IsOpen (box a) := isOpen_Ioo.prod isOpen_Ioo
  have hI {k : ℕ} (hk : k ∈ Finset.range N) : I k ⊆ Icc 0 ((N : ℝ) * u) := by
    have hkn : k + 1 ≤ N := Finset.mem_range.mp hk
    have hkn' : ((k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hkn
    intro x hx
    exact ⟨(mul_nonneg (Nat.cast_nonneg k) hu.le).trans hx.1.le,
      hx.2.le.trans (mul_le_mul_of_nonneg_right hkn' hu.le)⟩
  have hUn : U ⊆ Icc 0 ((N : ℝ) * u) ×ˢ Icc 0 ((N : ℝ) * u) := by
    intro z hz
    obtain ⟨a, ha, hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp (hA ha)
    exact ⟨hI ha₁ hz.1, hI ha₂ hz.2⟩
  let index (x : ℝ) := ⌊x / u⌋₊
  have hindex {k : ℕ} {x : ℝ} (h : x ∈ I k) : index x = k :=
    Nat.floor_eq_on_Ico k _ ⟨(le_div_iff₀ hu).mpr h.1.le, (div_lt_iff₀ hu).mpr h.2⟩
  have hdisj : (A : Set (ℕ × ℕ)).PairwiseDisjoint box := by
    intro a _ b _ hab
    exact disjoint_left.mpr fun z hz hz' => hab
      (Prod.ext ((hindex hz.1).symm.trans (hindex hz'.1))
        ((hindex hz.2).symm.trans (hindex hz'.2)))
  have hbox (a : ℕ × ℕ) : volume (box a) = ENNReal.ofReal u ^ 2 := by
    have hvolI (k : ℕ) : volume (I k) = ENNReal.ofReal u := by
      rw [Real.volume_Ioo]
      congr 1
      ring
    change volume (I a.1 ×ˢ I a.2) = _
    rw [Measure.volume_eq_prod, Measure.prod_prod, hvolI, hvolI, sq]
  have hvol : volume.real U = (A.card : ℝ) * u ^ 2 := by
    rw [measureReal_biUnion_finset hdisj (fun a _ => (hopen a).measurableSet)
      (fun a _ => by simp [hbox])]
    simp [measureReal_def, hbox, ENNReal.toReal_pow, hu.le]
  have havoids : ¬ PointSetContainsPattern U (ratGrid a b c r) := by
    rintro ⟨f, g, hf, hg, hmem⟩
    apply hfree
    refine ⟨index ∘ f, index ∘ g, ?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
      have hgap := hug.trans ((ratGrid_fst_gap hc0 hr hp hq hpq).trans (hf q hq p hp hpq))
      exact Nat.floor_div_lt_floor_div_of_add_le hu
        (hUn (hmem p hp)).1.1 (by linarith)
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
      have hgap := hug.trans ((ratGrid_snd_gap hc0 hr hp hq hpq).trans (hg q hq p hp hpq))
      exact Nat.floor_div_lt_floor_div_of_add_le hu
        (hUn (hmem p hp)).2.1 (by linarith)
    · intro p hp
      obtain ⟨a, ha, hmem⟩ := mem_iUnion₂.mp (hmem p hp)
      change (index (f p.1), index (g p.2)) ∈ (A : Set (ℕ × ℕ))
      rwa [hindex hmem.1, hindex hmem.2]
  rw [← hvol]
  exact volume_real_le_opx_of_avoids
    (isOpen_biUnion fun a _ => hopen a) hUn havoids

-- The alteration bound gives large cell sets avoiding the grid: a discrete copy of the
-- full grid would be an `r × r` all-ones submatrix.
private theorem exists_large_grid_free_cells {a b c : ℚ} {r N : ℕ} (hr : 2 ≤ r)
    (hN : 1 ≤ N) (hc0 : 0 < (c : ℝ)) :
    ∃ A : Finset (ℕ × ℕ), A ⊆ Finset.range N ×ˢ Finset.range N ∧
      ¬ CellsContainPattern (A : Set (ℕ × ℕ)) (ratGrid a b c r) ∧
      (1 / 2 : ℝ) * (N : ℝ) ^ ((2 : ℝ) - 2 / (r + 1)) ≤ (A.card : ℝ) := by
  obtain ⟨S, hSfree, hSsize⟩ := exists_large_Jrr_free_cells hr hN
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hgr0 : (0 : ℝ) < (c : ℝ) / (r : ℝ) := div_pos hc0 hr0
  have hr1 : 1 ≤ r := by omega
  let e : (Fin N × Fin N) ↪ (ℕ × ℕ) :=
    ⟨fun p => (p.1.val, p.2.val), fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)⟩
  have he : ∀ q : Fin N × Fin N, e q = (q.1.val, q.2.val) := fun q => rfl
  refine ⟨S.map e, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    rw [he]
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨q.1.isLt, q.2.isLt⟩
  · rintro ⟨fX, fY, hfX, hfY, hmem⟩
    have hmem_grid : ∀ i ∈ Finset.Icc 1 r, ∀ j ∈ Finset.Icc 1 r,
        ((a : ℝ) + i * ((c : ℝ) / r), (b : ℝ) + j * ((c : ℝ) / r))
          ∈ ratGrid a b c r := fun i hi j hj => ⟨i, hi, j, hj, rfl⟩
    have h1mem : 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩
    have hInjX : Set.InjOn (fun i : ℕ => fX ((a : ℝ) + i * ((c : ℝ) / r)))
        (↑(Finset.Icc 1 r)) := by
      intro i hi j hj hij
      have hi' : i ∈ Finset.Icc 1 r := Finset.mem_coe.mp hi
      have hj' : j ∈ Finset.Icc 1 r := Finset.mem_coe.mp hj
      have hij' : fX ((a : ℝ) + i * ((c : ℝ) / r))
          = fX ((a : ℝ) + j * ((c : ℝ) / r)) := hij
      have hmi : (a : ℝ) + i * ((c : ℝ) / r)
          ∈ Prod.fst '' ratGrid a b c r :=
        mem_image_of_mem _ (hmem_grid i hi' 1 h1mem)
      have hmj : (a : ℝ) + j * ((c : ℝ) / r)
          ∈ Prod.fst '' ratGrid a b c r :=
        mem_image_of_mem _ (hmem_grid j hj' 1 h1mem)
      have heq := hfX.injOn hmi hmj hij'
      have h2 : (i : ℝ) * ((c : ℝ) / r) = (j : ℝ) * ((c : ℝ) / r) := by linarith
      have h3 : (i : ℝ) = (j : ℝ) := mul_right_cancel₀ hgr0.ne' h2
      exact_mod_cast h3
    have hInjY : Set.InjOn (fun j : ℕ => fY ((b : ℝ) + j * ((c : ℝ) / r)))
        (↑(Finset.Icc 1 r)) := by
      intro i hi j hj hij
      have hi' : i ∈ Finset.Icc 1 r := Finset.mem_coe.mp hi
      have hj' : j ∈ Finset.Icc 1 r := Finset.mem_coe.mp hj
      have hij' : fY ((b : ℝ) + i * ((c : ℝ) / r))
          = fY ((b : ℝ) + j * ((c : ℝ) / r)) := hij
      have hmi : (b : ℝ) + i * ((c : ℝ) / r)
          ∈ Prod.snd '' ratGrid a b c r :=
        mem_image_of_mem _ (hmem_grid 1 h1mem i hi')
      have hmj : (b : ℝ) + j * ((c : ℝ) / r)
          ∈ Prod.snd '' ratGrid a b c r :=
        mem_image_of_mem _ (hmem_grid 1 h1mem j hj')
      have heq := hfY.injOn hmi hmj hij'
      have h2 : (i : ℝ) * ((c : ℝ) / r) = (j : ℝ) * ((c : ℝ) / r) := by linarith
      have h3 : (i : ℝ) = (j : ℝ) := mul_right_cancel₀ hgr0.ne' h2
      exact_mod_cast h3
    set R : Finset ℕ := (Finset.Icc 1 r).image
      (fun i : ℕ => fX ((a : ℝ) + i * ((c : ℝ) / r))) with hRdef
    set C : Finset ℕ := (Finset.Icc 1 r).image
      (fun j : ℕ => fY ((b : ℝ) + j * ((c : ℝ) / r))) with hCdef
    have hRcard : R.card = r := by
      rw [hRdef, Finset.card_image_of_injOn hInjX, Nat.card_Icc]
      omega
    have hCcard : C.card = r := by
      rw [hCdef, Finset.card_image_of_injOn hInjY, Nat.card_Icc]
      omega
    have hRsub : R ⊆ Finset.range N := by
      intro u huR
      rw [hRdef, Finset.mem_image] at huR
      obtain ⟨i, hiIcc, rfl⟩ := huR
      have hpt := hmem _ (hmem_grid i hiIcc 1 h1mem)
      rw [Finset.mem_coe, Finset.mem_map] at hpt
      obtain ⟨q, hqS, hqeq⟩ := hpt
      have hqeq1 : q.1.val = fX ((a : ℝ) + i * ((c : ℝ) / r)) := by
        have h := congrArg Prod.fst hqeq
        rwa [he] at h
      have hgoal : fX ((a : ℝ) + i * ((c : ℝ) / r)) ∈ Finset.range N := by
        rw [← hqeq1]
        exact Finset.mem_range.mpr q.1.isLt
      exact hgoal
    have hCsub : C ⊆ Finset.range N := by
      intro v hvC
      rw [hCdef, Finset.mem_image] at hvC
      obtain ⟨j, hjIcc, rfl⟩ := hvC
      have hpt := hmem _ (hmem_grid 1 h1mem j hjIcc)
      rw [Finset.mem_coe, Finset.mem_map] at hpt
      obtain ⟨q, hqS, hqeq⟩ := hpt
      have hqeq2 : q.2.val = fY ((b : ℝ) + j * ((c : ℝ) / r)) := by
        have h := congrArg Prod.snd hqeq
        rwa [he] at h
      have hgoal : fY ((b : ℝ) + j * ((c : ℝ) / r)) ∈ Finset.range N := by
        rw [← hqeq2]
        exact Finset.mem_range.mpr q.2.isLt
      exact hgoal
    have hRC : ∀ u ∈ R, ∀ v ∈ C, (u, v) ∈ S.map e := by
      intro u huR v hvC
      rw [hRdef, Finset.mem_image] at huR
      rw [hCdef, Finset.mem_image] at hvC
      obtain ⟨i, hiIcc, rfl⟩ := huR
      obtain ⟨j, hjIcc, rfl⟩ := hvC
      have hpt := hmem _ (hmem_grid i hiIcc j hjIcc)
      rw [Finset.mem_coe] at hpt
      exact hpt
    set R' : Finset (Fin N) :=
      Finset.univ.filter (fun i : Fin N => i.val ∈ R) with hR'def
    set C' : Finset (Fin N) :=
      Finset.univ.filter (fun j : Fin N => j.val ∈ C) with hC'def
    have hR'im : R'.image Fin.val = R := by
      rw [hR'def]
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hiR, rfl⟩
        exact hiR
      · intro huR
        have huN : u < N := Finset.mem_range.mp (hRsub huR)
        exact ⟨⟨u, huN⟩, huR, rfl⟩
    have hC'im : C'.image Fin.val = C := by
      rw [hC'def]
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hiR, rfl⟩
        exact hiR
      · intro huR
        have huN : u < N := Finset.mem_range.mp (hCsub huR)
        exact ⟨⟨u, huN⟩, huR, rfl⟩
    have hR'card : R'.card = r := by
      have h1 : (R'.image Fin.val).card = R'.card :=
        Finset.card_image_of_injective _ Fin.val_injective
      rw [hR'im] at h1
      exact h1.symm.trans hRcard
    have hC'card : C'.card = r := by
      have h1 : (C'.image Fin.val).card = C'.card :=
        Finset.card_image_of_injective _ Fin.val_injective
      rw [hC'im] at h1
      exact h1.symm.trans hCcard
    have hsub : R' ×ˢ C' ⊆ S := by
      intro q hq
      simp only [hR'def, hC'def, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and] at hq
      obtain ⟨hq1, hq2⟩ := hq
      have hmem2 := hRC _ hq1 _ hq2
      rw [Finset.mem_map] at hmem2
      obtain ⟨t, htS, hteq⟩ := hmem2
      have h1 : t.1.val = q.1.val := by
        have h := congrArg Prod.fst hteq
        rwa [he] at h
      have h2 : t.2.val = q.2.val := by
        have h := congrArg Prod.snd hteq
        rwa [he] at h
      have hte : t = q := Prod.ext (Fin.ext h1) (Fin.ext h2)
      rw [hte] at htS
      exact htS
    exact hSfree ⟨R', C', hR'card, hC'card, hsub⟩
  · rw [Finset.card_map]
    exact hSsize

/-- For every planar pattern $Q$ and every real $n$, its continuous Turán number
$\operatorname{opx}(n,Q)$ is at most $n^2$. -/
public theorem opx_le_sq (Q : Set (ℝ × ℝ)) (n : ℝ) : opx n Q ≤ n ^ 2 := by
  refine (opx_le_iff (sq_nonneg n)).mpr fun S hS hSn _ => ?_
  have hfin : volume (Icc (0 : ℝ) n ×ˢ Icc (0 : ℝ) n) ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have hsq : volume.real (Icc (0 : ℝ) n ×ˢ Icc (0 : ℝ) n) ≤ n ^ 2 := by
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      sub_zero, ENNReal.toReal_mul]
    rcases le_total 0 n with hn | hn
    · rw [ENNReal.toReal_ofReal hn]
      exact le_of_eq (by ring)
    · have h0 : ENNReal.ofReal n = 0 := ENNReal.ofReal_eq_zero.mpr hn
      rw [h0, ENNReal.toReal_zero, zero_mul]
      exact sq_nonneg n
  exact (measureReal_mono hSn hfin).trans hsq

-- Optimizing the grid size against the side length gives the quadratic lower bound.
private theorem opx_sq_le_mul_opx {P : Set (ℝ × ℝ)} {a b c : ℚ}
    (hc0 : 0 < (c : ℝ)) (hc1 : (c : ℝ) < 1)
    (hsq : Icc (a : ℝ) ((a : ℝ) + c) ×ˢ Icc (b : ℝ) ((b : ℝ) + c) ⊆ P)
    {n : ℝ} (hn : ((c : ℝ) ^ 2)⁻¹ ≤ n) :
    n ^ 2 ≤ 8 * Real.exp 6 * opx n {p ∈ P | ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))} := by
  have hc0' : (c : ℝ) ≠ 0 := ne_of_gt hc0
  have hc2 : (c : ℝ) ^ 2 < 1 := by
    have h1 : (0 : ℝ) < 1 - (c : ℝ) := sub_pos.mpr hc1
    have h2 : (0 : ℝ) < 1 + (c : ℝ) := by linarith
    have h3 : (0 : ℝ) < (1 - (c : ℝ)) * (1 + (c : ℝ)) := mul_pos h1 h2
    linarith
  have hT1 : (1 : ℝ) < ((c : ℝ) ^ 2)⁻¹ := by
    rw [← one_div]
    exact one_lt_one_div (pow_pos hc0 2) hc2
  have hn1 : (1 : ℝ) ≤ n := hT1.le.trans hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have hln : 2 * Real.log ((c : ℝ)⁻¹) ≤ Real.log n := by
    have hT0 : (0 : ℝ) < ((c : ℝ) ^ 2)⁻¹ := inv_pos.mpr (pow_pos hc0 2)
    have hle : Real.log (((c : ℝ) ^ 2)⁻¹) ≤ Real.log n := Real.log_le_log hT0 hn
    have heq : Real.log (((c : ℝ) ^ 2)⁻¹) = 2 * Real.log ((c : ℝ)⁻¹) := by
      rw [Real.log_inv, Real.log_pow, Real.log_inv]
      ring
    rwa [heq] at hle
  have hL : (0 : ℝ) < Real.log ((c : ℝ)⁻¹) := by
    apply Real.log_pos
    rw [← one_div]
    exact one_lt_one_div hc0 hc1
  set r : ℕ := ⌊Real.log n⌋₊ + 2 with hrdef
  have hr2 : 2 ≤ r := by
    rw [hrdef]
    omega
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    have hr2' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  have hr0' : (r : ℝ) ≠ 0 := ne_of_gt hrpos
  have hr_le : (r : ℝ) ≤ Real.log n + 2 := by
    rw [hrdef]
    push_cast
    have h := Nat.floor_le (Real.log_nonneg hn1)
    linarith
  have hr_le2n : (r : ℝ) ≤ 2 * n := by
    have hln' : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos hn0
    linarith [hr_le, hln', hn1]
  have hr1' : Real.log n + 2 ≤ (r : ℝ) + 1 := by
    rw [hrdef]
    push_cast
    have h := Nat.lt_floor_add_one (Real.log n)
    linarith
  set N : ℕ := ⌊2 * (r : ℝ) * n / (c : ℝ)⌋₊ with hNdef
  have hx0 : (0 : ℝ) ≤ 2 * (r : ℝ) * n / (c : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg r)) hn0.le) hc0.le
  have hrn : (c : ℝ) ≤ (r : ℝ) * n := by
    have hr2' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have h2 : (2 : ℝ) ≤ (r : ℝ) * n := by
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ (r : ℝ) * n := mul_le_mul hr2' hn1 (by norm_num) (Nat.cast_nonneg r)
    linarith [hc1]
  have hx2 : (2 : ℝ) ≤ 2 * (r : ℝ) * n / (c : ℝ) := by
    rw [le_div_iff₀ hc0]
    linarith [hrn]
  have hN1 : 1 ≤ N := by
    have h := Nat.lt_floor_add_one (2 * (r : ℝ) * n / (c : ℝ))
    have h2 : (1 : ℝ) ≤ (N : ℝ) := by
      rw [hNdef]
      linarith [hx2, h]
    exact_mod_cast h2
  have hNle : (N : ℝ) ≤ 2 * (r : ℝ) * n / (c : ℝ) := by
    rw [hNdef]
    exact Nat.floor_le hx0
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h : 0 < N := lt_of_lt_of_le zero_lt_one hN1
    exact_mod_cast h
  have hNge : (r : ℝ) * n / (c : ℝ) ≤ (N : ℝ) := by
    rw [hNdef]
    have h := Nat.lt_floor_add_one (2 * (r : ℝ) * n / (c : ℝ))
    have hx_half : 2 * (r : ℝ) * n / (c : ℝ) / 2 = (r : ℝ) * n / (c : ℝ) := by
      field_simp
    linarith [hx2, h, hx_half]
  have hu : (0 : ℝ) < (c : ℝ) / (2 * (r : ℝ)) := div_pos hc0 (by linarith [hrpos])
  have hug : (c : ℝ) / (2 * (r : ℝ)) ≤ (c : ℝ) / (r : ℝ) := by
    have hnn : (0 : ℝ) ≤ (c : ℝ) / (r : ℝ) := div_nonneg hc0.le hrpos.le
    have h2r : (2 : ℝ) * (r : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hr0'
    have heq : (c : ℝ) / (2 * (r : ℝ)) = ((c : ℝ) / (r : ℝ)) / 2 := by
      field_simp
    rw [heq]
    linarith [hnn]
  have hside : (N : ℝ) * ((c : ℝ) / (2 * (r : ℝ))) ≤ n := by
    have hu0 : (0 : ℝ) ≤ (c : ℝ) / (2 * (r : ℝ)) := hu.le
    have h2r : (2 : ℝ) * (r : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hr0'
    calc (N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)))
        ≤ (2 * (r : ℝ) * n / (c : ℝ)) * ((c : ℝ) / (2 * (r : ℝ))) :=
          mul_le_mul_of_nonneg_right hNle hu0
      _ = n := by
          field_simp
  have hNle4 : (N : ℝ) ≤ 4 * n ^ 2 / (c : ℝ) := by
    have h1 : 2 * (r : ℝ) * n ≤ 4 * n ^ 2 := by
      have h2n : (0 : ℝ) ≤ 2 * n := by linarith [hn0.le]
      have h := mul_le_mul_of_nonneg_right hr_le2n h2n
      have e1 : 2 * (r : ℝ) * n = (r : ℝ) * (2 * n) := by ring
      have e2 : 4 * n ^ 2 = (2 * n) * (2 * n) := by ring
      rw [e1, e2]
      exact h
    have h1' : 2 * (r : ℝ) * n / (c : ℝ) ≤ 4 * n ^ 2 / (c : ℝ) := by
      rw [div_le_div_iff_of_pos_right hc0]
      exact h1
    exact hNle.trans h1'
  have hlnN : Real.log (N : ℝ) ≤ 3 * Real.log n + 6 := by
    have hle : Real.log (N : ℝ) ≤ Real.log (4 * n ^ 2 / (c : ℝ)) :=
      Real.log_le_log hNpos hNle4
    have hexpand : Real.log (4 * n ^ 2 / (c : ℝ))
        = Real.log 4 + (2 * Real.log n + Real.log ((c : ℝ)⁻¹)) := by
      have hn0' : n ≠ 0 := ne_of_gt hn0
      have hnpos2 : (0 : ℝ) < n ^ 2 := pow_pos hn0 2
      have h42pos : (0 : ℝ) < 4 * n ^ 2 := by linarith [hnpos2]
      have h42 : (4 : ℝ) * n ^ 2 ≠ 0 := ne_of_gt h42pos
      have hci : (c : ℝ)⁻¹ ≠ 0 := inv_ne_zero hc0'
      have hn2 : n ^ 2 ≠ 0 := ne_of_gt hnpos2
      rw [div_eq_mul_inv, Real.log_mul h42 hci, Real.log_mul (by norm_num) hn2,
        Real.log_pow]
      ring
    rw [hexpand] at hle
    have hln4 : Real.log 4 ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    linarith [hle, hln, hL, hln4]
  have hr1pos : (0 : ℝ) < (r : ℝ) + 1 := by
    have hr2' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  have hexp6 : (N : ℝ) ^ (2 / ((r : ℝ) + 1)) ≤ Real.exp 6 := by
    rw [Real.rpow_def_of_pos hNpos, Real.exp_le_exp]
    have hmain : Real.log (N : ℝ) * 2 ≤ 6 * ((r : ℝ) + 1) := by
      linarith [hlnN, hr1']
    have heq : Real.log (N : ℝ) * (2 / ((r : ℝ) + 1))
        = (Real.log (N : ℝ) * 2) / ((r : ℝ) + 1) := by ring
    rw [heq, div_le_iff₀ hr1pos]
    exact hmain
  have hexp : (2 : ℝ) - 2 / (r + 1) = 2 - 2 / ((r : ℝ) + 1) := by ring
  obtain ⟨A, hA, hAfree, hAsize⟩ :=
    exists_large_grid_free_cells (a := a) (b := b) (c := c) (r := r) (N := N) hr2 hN1
      hc0
  rw [hexp] at hAsize
  have htrans := card_mul_sq_le_opx_of_avoids_grid (a := a) (b := b) (c := c) (r := r)
    (N := N) (u := (c : ℝ) / (2 * (r : ℝ))) hc0 (by omega : 1 ≤ r) hu hug hA hAfree
  have hmono1 : opx ((N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)))) (ratGrid a b c r)
      ≤ opx n (ratGrid a b c r) :=
    opx_mono_left _ hside
  have hsub :=
    ratGrid_subset_rationalPoints (P := P) (r := r) hc0 (by omega : 1 ≤ r) hsq
  have hmono2 : opx n (ratGrid a b c r)
      ≤ opx n {p ∈ P | ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))} :=
    opx_mono_ratGrid hsub n
  have hrpow2 : (N : ℝ) ^ ((2 : ℝ)) = (N : ℝ) ^ 2 := Real.rpow_two _
  have hNe : (N : ℝ) ^ 2 * (Real.exp 6)⁻¹
      ≤ (N : ℝ) ^ ((2 : ℝ) - 2 / ((r : ℝ) + 1)) := by
    rw [Real.rpow_sub hNpos, hrpow2, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg (N : ℝ))
    rw [inv_le_inv₀ (Real.exp_pos 6) (Real.rpow_pos_of_pos hNpos _)]
    exact hexp6
  have hNsq : ((r : ℝ) * n / (c : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 :=
    pow_le_pow_left₀
      (div_nonneg (mul_nonneg (Nat.cast_nonneg r) hn0.le) hc0.le) hNge 2
  have hid : (1 / 2 : ℝ) * (((r : ℝ) * n / (c : ℝ)) ^ 2 * (Real.exp 6)⁻¹)
      * ((c : ℝ) / (2 * (r : ℝ))) ^ 2 = n ^ 2 * (Real.exp 6)⁻¹ / 8 := by
    have h2r : (2 : ℝ) * (r : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hr0'
    field_simp
    ring
  have hchain : (1 / 2 : ℝ) * (((r : ℝ) * n / (c : ℝ)) ^ 2 * (Real.exp 6)⁻¹)
      * ((c : ℝ) / (2 * (r : ℝ))) ^ 2
      ≤ opx n {p ∈ P | ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))} := by
    have h1 : (1 / 2 : ℝ) * ((N : ℝ) ^ 2 * (Real.exp 6)⁻¹)
        * ((c : ℝ) / (2 * (r : ℝ))) ^ 2
        ≤ (A.card : ℝ) * ((c : ℝ) / (2 * (r : ℝ))) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc (1 / 2 : ℝ) * ((N : ℝ) ^ 2 * (Real.exp 6)⁻¹)
          ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ ((2 : ℝ) - 2 / ((r : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hNe (by norm_num)
        _ ≤ (A.card : ℝ) := hAsize
    have h2 : (1 / 2 : ℝ) * (((r : ℝ) * n / (c : ℝ)) ^ 2 * (Real.exp 6)⁻¹)
        * ((c : ℝ) / (2 * (r : ℝ))) ^ 2
        ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ 2 * (Real.exp 6)⁻¹)
          * ((c : ℝ) / (2 * (r : ℝ))) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have he6 : (0 : ℝ) ≤ (Real.exp 6)⁻¹ := by positivity
      exact mul_le_mul_of_nonneg_right hNsq he6
    exact (h2.trans h1).trans (htrans.trans (hmono1.trans hmono2))
  have hfin : n ^ 2 * (Real.exp 6)⁻¹ / 8
      ≤ opx n {p ∈ P | ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))} := by
    rwa [hid] at hchain
  have hC : (0 : ℝ) ≤ 8 * Real.exp 6 := by positivity
  calc n ^ 2 = 8 * Real.exp 6 * (n ^ 2 * (Real.exp 6)⁻¹ / 8) := by
          have he6 : Real.exp 6 ≠ 0 := Real.exp_ne_zero 6
          field_simp
    _ ≤ 8 * Real.exp 6 * opx n {p ∈ P | ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))} :=
          mul_le_mul_of_nonneg_left hfin hC

/-- **Rational points of open patterns have quadratic continuous Turán number.** Let
$P \subseteq \mathbb{R}^2$ be a nonempty open set and let $Q_P$ be the set of points of $P$ both
of whose coordinates are rational. Then $\operatorname{opx}(n, Q_P) = \Theta(n^2)$ as the real
number $n$ tends to infinity.

The paper does not assume that $P$ is nonempty. The assumption is needed, since
$Q_\emptyset = \emptyset$ and $\operatorname{opx}(n, \emptyset) = 0$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Theorem 4.6
(`integers-2024-A1-thm-4-6`). -/
public theorem opx_rational_points_isTheta {P : Set (ℝ × ℝ)} (hP : IsOpen P) (hne :
P.Nonempty) :
    (fun n : ℝ => opx n {p ∈ P | ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))}) =Θ[Filter.atTop]
      (fun n : ℝ => n ^ 2)
    := by
  obtain ⟨a, b, c, hc0, hc1, hsq⟩ := exists_rat_square_subset hP hne
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (opx_nonneg _ _), Real.norm_of_nonneg (sq_nonneg n), one_mul]
    exact opx_le_sq _ n
  · refine Asymptotics.IsBigO.of_bound (8 * Real.exp 6) ?_
    filter_upwards [Filter.eventually_ge_atTop (((c : ℝ) ^ 2)⁻¹)] with n hn
    rw [Real.norm_of_nonneg (sq_nonneg n), Real.norm_of_nonneg (opx_nonneg _ _)]
    exact opx_sq_le_mul_opx hc0 hc1 hsq hn


end

end MetaMathlibExt
