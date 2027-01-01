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
    {p : ℝ × ℝ} (hp : p ∈ ratGrid a b c r) :
    p ∈ Icc (a : ℝ) ((a : ℝ) + c) ×ˢ Icc (b : ℝ) ((b : ℝ) + c) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := hp
  have coord (x : ℝ) {k : ℕ} (hk : k ∈ Finset.Icc 1 r) :
      x + k * ((c : ℝ) / r) ∈ Icc x (x + c) := by
    have hkr : (k : ℝ) / r ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (Finset.mem_Icc.mp hk).2) (Nat.cast_nonneg r)
    rw [mul_div_left_comm]
    exact ⟨le_add_of_nonneg_right (by positivity),
      add_le_add_right (mul_le_of_le_one_right hc0.le hkr) x⟩
  exact ⟨coord a hi, coord b hj⟩

-- The grid sits among the rational points of `P`.
private theorem ratGrid_subset_rationalPoints {P : Set (ℝ × ℝ)} {a b c : ℚ} {r : ℕ}
    (hc0 : 0 < (c : ℝ))
    (hsq : Icc (a : ℝ) ((a : ℝ) + c) ×ˢ Icc (b : ℝ) ((b : ℝ) + c) ⊆ P) :
    ratGrid a b c r ⊆ {p ∈ P | ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))} := by
  intro p hp
  obtain ⟨i, hi, j, hj, rfl⟩ := hp
  have hx : ((a + (i : ℚ) * (c / (r : ℚ)) : ℚ) : ℝ)
      = (a : ℝ) + (i : ℝ) * ((c : ℝ) / (r : ℝ)) := by push_cast; ring
  have hy : ((b + (j : ℚ) * (c / (r : ℚ)) : ℚ) : ℝ)
      = (b : ℝ) + (j : ℝ) * ((c : ℝ) / (r : ℝ)) := by push_cast; ring
  refine ⟨hsq (ratGrid_mem_square hc0 ⟨i, hi, j, hj, rfl⟩),
    a + (i : ℚ) * (c / (r : ℚ)), b + (j : ℚ) * (c / (r : ℚ)), by rw [hx, hy]⟩

-- Along either axis, distinct grid coordinates differ by at least the spacing.
private theorem ratGrid_gaps {a b c : ℚ} {r : ℕ} (hc0 : 0 < (c : ℝ))
    (hr : 1 ≤ r) {p q : ℝ × ℝ} (hp : p ∈ ratGrid a b c r) (hq : q ∈ ratGrid a b c r) :
    (p.1 < q.1 → (c : ℝ) / r ≤ q.1 - p.1) ∧ (p.2 < q.2 → (c : ℝ) / r ≤ q.2 - p.2) := by
  obtain ⟨i, _, j, _, rfl⟩ := hp
  obtain ⟨i', _, j', _, rfl⟩ := hq
  let d := (c : ℝ) / r
  have hd : 0 < d := div_pos hc0 (by exact_mod_cast (show 0 < r from hr))
  have gap (x : ℝ) (m n : ℕ) (h : x + m * d < x + n * d) :
      d ≤ (x + n * d) - (x + m * d) := by
    rw [add_lt_add_iff_left, mul_lt_mul_iff_of_pos_right hd, Nat.cast_lt] at h
    rw [add_sub_add_left_eq_sub, ← sub_mul]
    apply le_mul_of_one_le_left hd.le
    rw [le_sub_iff_add_le']
    exact_mod_cast (show m + 1 ≤ n from h)
  exact ⟨gap a i i', gap b j j'⟩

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
      have hgap := hug.trans (((ratGrid_gaps hc0 hr hp hq).1 hpq).trans (hf q hq p hp hpq))
      exact Nat.floor_div_lt_floor_div_of_add_le hu
        (hUn (hmem p hp)).1.1 (le_sub_iff_add_le'.mp hgap)
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
      have hgap := hug.trans (((ratGrid_gaps hc0 hr hp hq).2 hpq).trans (hg q hq p hp hpq))
      exact Nat.floor_div_lt_floor_div_of_add_le hu
        (hUn (hmem p hp)).2.1 (le_sub_iff_add_le'.mp hgap)
    · intro p hp
      obtain ⟨a, ha, hmem⟩ := mem_iUnion₂.mp (hmem p hp)
      change (index (f p.1), index (g p.2)) ∈ (A : Set (ℕ × ℕ))
      rwa [hindex hmem.1, hindex hmem.2]
  rw [← hvol]
  exact volume_real_le_opx_of_avoids
    (isOpen_biUnion fun a _ => hopen a) hUn havoids

-- A strictly increasing coordinate map sends the `r` equally spaced levels to `r` indices.
private theorem ratGrid_coord_card {r : ℕ} {s : Set ℝ} {f : ℝ → ℕ} (hf : StrictMonoOn f s)
    (x : ℝ) {d : ℝ} (hd : 0 < d) (hmem : ∀ i ∈ Finset.Icc 1 r, x + i * d ∈ s) :
    ((Finset.Icc 1 r).image fun i : ℕ => f (x + i * d)).card = r := by
  have hmono : StrictMonoOn (fun i : ℕ => f (x + i * d)) ↑(Finset.Icc 1 r) := by
    intro i hi j hj hij
    apply hf (hmem i hi) (hmem j hj)
    gcongr
  rw [Finset.card_image_of_injOn hmono.injOn, Nat.card_Icc, Nat.add_sub_cancel]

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
  let e : (Fin N × Fin N) ↪ (ℕ × ℕ) := Fin.valEmbedding.prodMap Fin.valEmbedding
  have hA : S.map e ⊆ Finset.range N ×ˢ Finset.range N := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr q.1.isLt, Finset.mem_range.mpr q.2.isLt⟩
  refine ⟨S.map e, hA, ?_, by rwa [Finset.card_map]⟩
  rintro ⟨fX, fY, hfX, hfY, hmem⟩
  have hmem_grid : ∀ i ∈ Finset.Icc 1 r, ∀ j ∈ Finset.Icc 1 r,
      ((a : ℝ) + i * ((c : ℝ) / r), (b : ℝ) + j * ((c : ℝ) / r))
        ∈ ratGrid a b c r := fun i hi j hj => ⟨i, hi, j, hj, rfl⟩
  have h1mem : 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩
  let R := (Finset.Icc 1 r).image fun i : ℕ => fX ((a : ℝ) + i * ((c : ℝ) / r))
  let C := (Finset.Icc 1 r).image fun j : ℕ => fY ((b : ℝ) + j * ((c : ℝ) / r))
  have hRC : ∀ u ∈ R, ∀ v ∈ C, (u, v) ∈ S.map e := by
    intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact hmem _ (hmem_grid i hi j hj)
  -- Fix one level on the opposite axis to bound each row and column index.
  have hbounds (u) (hu : u ∈ R) (v) (hv : v ∈ C) : u < N ∧ v < N := by
    simpa only [Finset.mem_product, Finset.mem_range] using hA (hRC u hu v hv)
  have hRsub : ∀ u ∈ R, u < N := fun u hu =>
    (hbounds u hu _ (Finset.mem_image_of_mem _ h1mem)).1
  have hCsub : ∀ v ∈ C, v < N := fun v hv =>
    (hbounds _ (Finset.mem_image_of_mem _ h1mem) v hv).2
  refine hSfree ⟨R.attachFin hRsub, C.attachFin hCsub, ?_, ?_, ?_⟩
  · rw [Finset.card_attachFin]
    exact ratGrid_coord_card hfX a hgr0 fun i hi => mem_image_of_mem _ (hmem_grid i hi 1 h1mem)
  · rw [Finset.card_attachFin]
    exact ratGrid_coord_card hfY b hgr0 fun j hj => mem_image_of_mem _ (hmem_grid 1 h1mem j hj)
  · intro q hq
    rw [Finset.mem_product, Finset.mem_attachFin, Finset.mem_attachFin] at hq
    exact (Finset.mem_map' e).mp (hRC _ hq.1 _ hq.2)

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
  have hn1 : 1 ≤ n := ((one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hc0.le hc1.le)).trans hn
  have hn0 : 0 < n := by linarith
  have hlogn : -(2 * Real.log c) ≤ Real.log n := by
    simpa [Real.log_inv, Real.log_pow] using Real.log_le_log (by positivity) hn
  -- Take a grid size `r ≥ 2` with `r ≥ log n + 1`, and cells of side `u = c / (2 r)`.
  obtain ⟨r, hr⟩ := exists_nat_ge (max 2 (Real.log n + 1))
  obtain ⟨hr2, hrlog⟩ := max_le_iff.mp hr
  have hr2' : 2 ≤ r := by exact_mod_cast hr2
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = c / (2 * r) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hug : u ≤ c / r := by rw [hu]; gcongr; linarith
  have hu1 : u ≤ 1 / 2 := by rw [hu, div_le_iff₀ (by positivity)]; linarith
  -- The `N` cells along each side cover between half and all of the length `n`.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊n / u⌋₊ := ⟨_, rfl⟩
  have hNle : (N : ℝ) ≤ n / u := hN ▸ Nat.floor_le (by positivity)
  have hside : N * u ≤ n := (le_div_iff₀ hu0).mp hNle
  have hhalf : n / 2 ≤ N * u := by
    have h := (div_lt_iff₀ hu0).mp (hN ▸ Nat.lt_floor_add_one (n / u))
    linarith
  have hN0 : (0 : ℝ) < N := pos_of_mul_pos_left (by linarith) hu0.le
  have hexp : (N : ℝ) ^ (2 / ((r : ℝ) + 1)) ≤ Real.exp 6 := by
    have hlogN := Real.log_le_log hN0 hNle
    rw [Real.log_div hn0.ne' hu0.ne', hu, Real.log_div hc0.ne' (by positivity),
      Real.log_mul two_ne_zero hr0.ne'] at hlogN
    rw [Real.rpow_def_of_pos hN0, Real.exp_le_exp, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith [Real.log_le_sub_one_of_pos two_pos, Real.log_le_sub_one_of_pos hr0]
  obtain ⟨A, hA, hAfree, hAsize⟩ :=
    exists_large_grid_free_cells (a := a) (b := b) hr2' (Nat.cast_pos.mp hN0) hc0
  rw [Real.rpow_sub hN0, Real.rpow_two] at hAsize
  have hopx := (card_mul_sq_le_opx_of_avoids_grid hc0 (by omega) hu0 hug hA hAfree).trans
    ((opx_mono_left _ hside).trans
      (opx_mono_ratGrid (ratGrid_subset_rationalPoints hc0 hsq) n))
  calc n ^ 2 = 8 * Real.exp 6 * (1 / 2 * ((n / 2) ^ 2 / Real.exp 6)) := by field_simp; norm_num
    _ ≤ 8 * Real.exp 6 * (1 / 2 * ((N * u) ^ 2 / (N : ℝ) ^ (2 / ((r : ℝ) + 1)))) := by gcongr
    _ = 8 * Real.exp 6 * (1 / 2 * ((N : ℝ) ^ 2 / (N : ℝ) ^ (2 / ((r : ℝ) + 1))) * u ^ 2) := by
      ring
    _ ≤ 8 * Real.exp 6 * (A.card * u ^ 2) := by gcongr
    _ ≤ _ := by gcongr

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
