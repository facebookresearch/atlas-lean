/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.Combinatorics.CleanLatticeParallelogram
import Mathlib.Analysis.Convex.Measure
import MathlibExt.Combinatorics.CleanLatticeParallelogram.InteriorPoints
import MathlibExt.Combinatorics.CleanLatticeParallelogram.LastPartialQuotient
import MathlibExt.Geometry.Convex.PickTheorem

/-!
# Vertices and area of the interior hull of a standard clean parallelogram

Let `1 ≤ a < n` be coprime natural numbers, let `n / a = [q_0; q_1, …, q_m]`, and let `H` be the
convex hull of the lattice points in the interior of `P_{a,n}`.
`interiorHull_stdCleanParallelogram_vertices_area` shows that if `H` has positive area, then `H`
has `2 (m + 1)` vertices when `q_0 > 1` and `2 m` when `q_0 = 1`, and
`q_0 + ⋯ + q_m = area P_{a,n} - area H`.

## Proof outline

Let `A_k / B_k` be the convergents of `n / a` and `v_k = (B_k, A_k)` its convergent vectors, with
`v_{-2} = (1, 0)` and `v_{-1} = (0, 1)`; the proof works with the integer continuants `A_k` and
`B_k`, so that `A_m = n` and `B_m = a`, and uses `q_m ≥ 2` (`partialQuotient_last_ge_two`). For
`i ≥ 0` let `c_i` be `(1, 0)` for odd `i` and `0` for even `i`, and let `S p = (a + 1, n) - p` be
the point reflection of `P_{a,n}`.

* For `0 ≤ i ≤ m`, the integer `(-1)^(i+1) det(v_{i-1}, p - c_i)` and its value at `S p` are
  positive at every interior lattice point `p` of `P_{a,n}`, so `H` lies in the `2 (m + 1)`
  half-planes where they are at least `1`.
* The points `c_k + v_{k-2}` for `1 ≤ k ≤ m + 1` and their images under `S` are interior lattice
  points, and a column-by-column covering shows that every point of the half-planes lies in their
  convex hull, so `H` is that hull. At each of these points the boundary lines of two half-planes
  meet, so each is a vertex. They are distinct, except that `c_1 + v_{-1} = c_2 + v_0 = (1, 1)`
  when `q_0 = 1`.
* The lattice points on the boundary of `H` are those on the boundary lines. They form two chains
  of segments with `q_0 - 1, q_1, …, q_{m-1}, q_m - 1` steps that meet only at `(1, 1)` and
  `(a, n - 1)` (this uses that `H` has interior points), so there are `2 (q_0 + ⋯ + q_m) - 4`.
  With the `n - 1` interior lattice points of `P_{a,n}`
  (`interior_stdCleanParallelogram_latticePoints`), Pick's theorem
  (`pick_convex_lattice_polygon`) gives `area H = n - (q_0 + ⋯ + q_m)`, and `area P_{a,n} = n`.

For `m = 0` we have `a = 1`, and `H` lies on the line `x = 1`, so it has area zero. The first two
steps prove, for every `m ≥ 1`, what the count needs of Theorem 6 of the source.

## References

* [G. Khan, M. R. Khan, R. R. Khan, and P. Zhao, *A Geometric Relationship between Continued
  Fractions and Clean Lattice Parallelograms* (Theorem 6, pp. 13–16; Lemma 11,
  pp. 17–19)][khan2026clean], INTEGERS 26 (2026), Article A10.
-/

open MeasureTheory

namespace MetaMathlibExt

namespace interiorHull_stdCleanParallelogram_vertices_area

/-! ### Continuants of an integer sequence

For integers `q 0, q 1, …`, `cnum q (k + 2)` and `cden q (k + 2)` are the numerator `A_k` and the
denominator `B_k` of `[q 0; q 1, …, q k]`, starting from `A_{-2} = 0`, `A_{-1} = 1`, `B_{-2} = 1`
and `B_{-1} = 0`. When `n = A_m` and `a = B_m`, the values `rem q m 0, rem q m 1, …` are `n`, `a`
and the remainders of Euclid's algorithm on `n` and `a`, down to `rem q m (m + 1) = 1` and
`rem q m (m + 2) = 0`. -/

private def cnum (q : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => q k * cnum q (k + 1) + cnum q k

private def cden (q : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | k + 2 => q k * cden q (k + 1) + cden q k

private theorem cnum_add_two (q : ℕ → ℤ) (k : ℕ) :
    cnum q (k + 2) = q k * cnum q (k + 1) + cnum q k := rfl

private theorem cden_add_two (q : ℕ → ℤ) (k : ℕ) :
    cden q (k + 2) = q k * cden q (k + 1) + cden q k := rfl

private theorem det_succ (q : ℕ → ℤ) (k : ℕ) :
    cden q k * cnum q (k + 1) - cnum q k * cden q (k + 1) = (-1) ^ k := by
  induction k with
  | zero => simp [cnum, cden]
  | succ k ih => rw [cnum_add_two, cden_add_two, pow_succ]; linear_combination -ih

private theorem rec_mono (q : ℕ → ℤ) (m : ℕ) (hq : ∀ i ≤ m, 1 ≤ q i) (f : ℕ → ℤ)
    (hf : ∀ k, f (k + 2) = q k * f (k + 1) + f k) (h0 : 0 ≤ f 0) (h1 : 0 ≤ f 1) :
    ∀ k ≤ m, 0 ≤ f (k + 1) ∧ f (k + 1) ≤ f (k + 2) := by
  intro k hk
  induction k with
  | zero => rw [hf]; exact ⟨h1, by nlinarith [hq 0 (by omega)]⟩
  | succ k ih =>
    obtain ⟨i0, i1⟩ := ih (by omega)
    rw [hf (k + 1)]; exact ⟨by linarith, by nlinarith [hq (k + 1) hk]⟩

private theorem rec_strict (q : ℕ → ℤ) (m : ℕ) (hq : ∀ i ≤ m, 1 ≤ q i) (f : ℕ → ℤ)
    (hf : ∀ k, f (k + 2) = q k * f (k + 1) + f k) (h0 : 0 ≤ f 0) (h1 : 0 ≤ f 1)
    (k : ℕ) (hk : k ≤ m) (hfk : 1 ≤ f k) : f (k + 1) < f (k + 2) := by
  have hk1 : 0 ≤ f (k + 1) := by
    rcases k with _ | k
    · exact h1
    · exact (rec_mono q m hq f hf h0 h1 k (by omega)).1.trans (rec_mono q m hq f hf h0 h1 k
        (by omega)).2
  rw [hf]; nlinarith [hq k hk]

private theorem cnum_ge_one (q : ℕ → ℤ) (m : ℕ) (hq : ∀ i ≤ m, 1 ≤ q i) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : k ≤ m + 2) : 1 ≤ cnum q k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp [cnum]
    · exact (ih (by omega) (by omega)).trans
        (rec_mono q m hq (cnum q) (cnum_add_two q) le_rfl zero_le_one k (by omega)).2

private theorem cnum_lt (q : ℕ → ℤ) (m : ℕ) (hq : ∀ i ≤ m, 1 ≤ q i) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : k ≤ m) : cnum q (k + 1) < cnum q (k + 2) :=
  rec_strict q m hq (cnum q) (cnum_add_two q) le_rfl zero_le_one k hk
    (cnum_ge_one q m hq k hk1 (by omega))

private theorem cnum_le (q : ℕ → ℤ) (m : ℕ) (hq : ∀ i ≤ m, 1 ≤ q i) (k : ℕ) (hk : k ≤ m) :
    cnum q (k + 1) ≤ cnum q (k + 2) :=
  (rec_mono q m hq (cnum q) (cnum_add_two q) le_rfl zero_le_one k hk).2

private theorem cden_ge_one (q : ℕ → ℤ) (m : ℕ) (hq : ∀ i ≤ m, 1 ≤ q i) (k : ℕ) (hk1 : 2 ≤ k)
    (hk : k ≤ m + 2) : 1 ≤ cden q k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | _ | k
    · omega
    · simp [cden]
    · exact (ih (by omega) (by omega)).trans
        (rec_mono q m hq (cden q) (cden_add_two q) zero_le_one le_rfl (k + 1) (by omega)).2

private theorem cden_nonneg (q : ℕ → ℤ) (m : ℕ) (hq : ∀ i ≤ m, 1 ≤ q i) (k : ℕ)
    (hk : k ≤ m + 2) : 0 ≤ cden q k := by
  rcases k with _ | _ | k
  · simp [cden]
  · simp [cden]
  · linarith [cden_ge_one q m hq (k + 2) (by omega) hk]

/-- The signed error `a A_{k-2} - n B_{k-2}`, where `n = A_m` and `a = B_m`. -/
private def err (q : ℕ → ℤ) (m k : ℕ) : ℤ := cden q (m + 2) * cnum q k - cnum q (m + 2) * cden q k

/-- The remainders of Euclid's algorithm. -/
private def rem (q : ℕ → ℤ) (m k : ℕ) : ℤ := (-1) ^ (k + 1) * err q m k

private theorem err_add_two (q : ℕ → ℤ) (m k : ℕ) :
    err q m (k + 2) = q k * err q m (k + 1) + err q m k := by
  simp only [err, cnum_add_two q k, cden_add_two q k]; ring

private theorem rem_add_two (q : ℕ → ℤ) (m k : ℕ) :
    rem q m k = rem q m (k + 2) + q k * rem q m (k + 1) := by
  simp only [rem, err_add_two]; ring

private theorem rem_self (q : ℕ → ℤ) (m : ℕ) : rem q m (m + 2) = 0 := by
  simp only [rem, err]; ring

private theorem rem_pred (q : ℕ → ℤ) (m : ℕ) : rem q m (m + 1) = 1 := by
  have h2 : ((-1 : ℤ) ^ (m + 1 + 1)) * (-1) ^ (m + 1) = -1 := by
    rw [← pow_add]; exact Odd.neg_one_pow ⟨m + 1, by ring⟩
  simp only [rem, err]; linear_combination (-(-1 : ℤ) ^ (m + 1 + 1)) * det_succ q (m + 1) - h2

private theorem rem_zero (q : ℕ → ℤ) (m : ℕ) : rem q m 0 = cnum q (m + 2) := by
  simp [rem, err, cnum, cden]

private theorem rem_one (q : ℕ → ℤ) (m : ℕ) : rem q m 1 = cden q (m + 2) := by
  simp [rem, err, cnum, cden]

private theorem rem_facts (q : ℕ → ℤ) (m : ℕ) (hq : ∀ i ≤ m, 1 ≤ q i) (hqm : 2 ≤ q m) :
    ∀ k ≤ m + 1, 1 ≤ rem q m k ∧ rem q m (k + 1) < rem q m k := by
  have key : ∀ d ≤ m, 1 ≤ rem q m (m - d) ∧ rem q m (m - d + 1) < rem q m (m - d) ∧
      1 ≤ rem q m (m - d + 1) := by
    intro d hd
    induction d with
    | zero => have h := rem_add_two q m m; rw [rem_self, rem_pred] at h; simp [rem_pred]; omega
    | succ d ih =>
      obtain ⟨i0, -, i2⟩ := ih (by omega)
      have h := rem_add_two q m (m - (d + 1))
      rw [show m - (d + 1) + 1 = m - d by omega, show m - (d + 1) + 2 = m - d + 1 by omega] at h
      rw [show m - (d + 1) + 1 = m - d by omega]
      exact ⟨by nlinarith [hq (m - (d + 1)) (by omega)],
        by nlinarith [hq (m - (d + 1)) (by omega)], i0⟩
  intro k hk
  rcases Nat.lt_or_ge m k with h | h
  · obtain rfl : k = m + 1 := by omega
    rw [rem_pred, rem_self]; omega
  · have := key (m - k) (by omega)
    rw [show m - (m - k) = k by omega] at this
    exact ⟨this.1, this.2.1⟩

/-! ### Plane geometry -/

private def det2 (u w : ℝ × ℝ) : ℝ := u.1 * w.2 - u.2 * w.1

private theorem mem_P {a n : ℕ} (hn : 0 < n) (x y : ℝ) :
    (x, y) ∈ stdCleanParallelogram a n ↔
      0 ≤ y ∧ y ≤ n ∧ (a : ℝ) * y ≤ n * x ∧ (n : ℝ) * x ≤ a * y + n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rintro ⟨s, t, hs0, hs1, ht0, ht1, h⟩
    simp only [Prod.ext_iff, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h
    rw [h.1, h.2]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨x - a * y / n, y / n, ?_, ?_, by positivity, (div_le_one hn').mpr h2, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ hn']; linarith
    · have : x - 1 ≤ a * y / n := by rw [le_div_iff₀ hn']; linarith
      linarith
    · ext <;> simp <;> field_simp
      ring_nf

private theorem mem_interior_P {a n : ℕ} (hn : 0 < n) (x y : ℝ) :
    (x, y) ∈ interior (stdCleanParallelogram a n) ↔
      0 < y ∧ y < n ∧ (a : ℝ) * y < n * x ∧ (n : ℝ) * x < a * y + n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p => (n * p.1 - a * p.2, p.2)
      invFun := fun p => ((p.1 + a * p.2) / n, p.2)
      left_inv := fun p => by ext <;> simp; field_simp
      right_inv := fun p => by ext <;> simp; field_simp; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hP : stdCleanParallelogram a n = e ⁻¹' (Set.Icc (0 : ℝ) n ×ˢ Set.Icc (0 : ℝ) n) := by
    ext ⟨x, y⟩
    rw [mem_P hn]
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
    change _ ↔ (0 ≤ n * x - a * y ∧ n * x - a * y ≤ n) ∧ 0 ≤ y ∧ y ≤ n
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h3, h4, by linarith, by linarith⟩
  rw [hP, ← e.preimage_interior, interior_prod_eq, interior_Icc]
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo]
  change (0 < n * x - a * y ∧ n * x - a * y < n) ∧ 0 < y ∧ y < n ↔ _
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h3, h4, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩

private theorem volume_P {a n : ℕ} (hn : 0 < n) : volume (stdCleanParallelogram a n) = n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hclosed : IsClosed (stdCleanParallelogram a n) := by
    have : stdCleanParallelogram a n = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ n ∧
        (a : ℝ) * p.2 ≤ n * p.1 ∧ (n : ℝ) * p.1 ≤ a * p.2 + n} := by
      ext ⟨x, y⟩; exact mem_P hn x y
    rw [this]
    exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_const).inter
        ((isClosed_le (continuous_const.mul continuous_snd)
          (continuous_const.mul continuous_fst)).inter
          (isClosed_le (continuous_const.mul continuous_fst)
            ((continuous_const.mul continuous_snd).add continuous_const))))
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hclosed.measurableSet]
  have hslice (y : ℝ) : volume ((fun x : ℝ => (x, y)) ⁻¹' stdCleanParallelogram a n) =
      Set.indicator (Set.Icc 0 (n : ℝ)) 1 y := by
    by_cases hy : y ∈ Set.Icc 0 (n : ℝ)
    · rw [Set.indicator_of_mem hy]
      have : (fun x : ℝ => (x, y)) ⁻¹' stdCleanParallelogram a n =
          Set.Icc (a * y / n) (a * y / n + 1) := by
        ext x
        simp only [Set.mem_preimage, mem_P hn, Set.mem_Icc]
        constructor
        · rintro ⟨-, -, h3, h4⟩
          constructor
          · rw [div_le_iff₀ hn']; linarith
          · have : x - 1 ≤ a * y / n := by rw [le_div_iff₀ hn']; linarith
            linarith
        · rintro ⟨h3, h4⟩
          refine ⟨hy.1, hy.2, ?_, ?_⟩
          · rw [div_le_iff₀ hn'] at h3; linarith
          · have : x - 1 ≤ a * y / n := by linarith
            rw [le_div_iff₀ hn'] at this; linarith
      rw [this, Real.volume_Icc]; simp
    · rw [Set.indicator_of_notMem hy]
      have : (fun x : ℝ => (x, y)) ⁻¹' stdCleanParallelogram a n = ∅ := by
        ext x
        simp only [Set.mem_preimage, mem_P hn, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, -, -⟩; exact hy ⟨h1, h2⟩
      rw [this, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
  simp

private theorem hull_ge (S : Set (ℝ × ℝ)) (s : ℝ) (d c : ℝ × ℝ)
    (h : ∀ p ∈ S, 1 ≤ s * det2 d (p - c)) :
    ∀ p ∈ convexHull ℝ S, 1 ≤ s * det2 d (p - c) := by
  refine fun p hp => convexHull_min (t := {p : ℝ × ℝ | 1 ≤ s * det2 d (p - c)}) h ?_ hp
  intro x hx y hy t u ht hu htu
  simp only [Set.mem_ofPred_eq, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  have : u = 1 - t := by linarith
  subst this; nlinarith

private theorem not_interior_of_tight (H : Set (ℝ × ℝ)) (s : ℝ) (d c w : ℝ × ℝ) (hs : s ≠ 0)
    (hd : d ≠ 0) (h : ∀ p ∈ H, 1 ≤ s * det2 d (p - c)) (hw : s * det2 d (w - c) = 1) :
    w ∉ interior H := by
  intro hint
  let e : ℝ × ℝ := (s * d.2, -(s * d.1))
  have hopen : IsOpen ((fun t : ℝ => w + t • e) ⁻¹' interior H) :=
    isOpen_interior.preimage (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen 0 (by simpa using hint)
  have hmem := h _ (interior_subset (hsub (show δ / 2 ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)))
  have hd2 : 0 < s ^ 2 * (d.1 ^ 2 + d.2 ^ 2) := by
    rcases d with ⟨d1, d2⟩
    have : d1 ≠ 0 ∨ d2 ≠ 0 := by by_contra! h'; exact hd (by simp [h'.1, h'.2])
    rcases this with h' | h' <;> positivity
  simp only [det2, e, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at hmem hw
  nlinarith

private theorem extreme_of_two (H : Set (ℝ × ℝ)) (s s' : ℝ) (d d' c c' w : ℝ × ℝ)
    (hdd : det2 d d' ≠ 0) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hf : ∀ p ∈ H, 1 ≤ s * det2 d (p - c)) (hg : ∀ p ∈ H, 1 ≤ s' * det2 d' (p - c'))
    (hw : w ∈ H) (hfw : s * det2 d (w - c) = 1) (hgw : s' * det2 d' (w - c') = 1) :
    w ∈ Set.extremePoints ℝ H := by
  refine mem_extremePoints.mpr ⟨hw, fun x hx y hy hseg => ?_⟩
  obtain ⟨t, u, ht, hu, htu, rfl⟩ := hseg
  have fx := hf x hx; have fy := hf y hy; have gx := hg x hx; have gy := hg y hy
  simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at fx fy gx gy hfw hgw hdd
  obtain rfl : u = 1 - t := by linarith
  -- both constraints are tight at `x` and `y`, which therefore coincide
  have e1 : s * (d.1 * (x.2 - y.2) - d.2 * (x.1 - y.1)) = 0 := by nlinarith
  have e2 : s' * (d'.1 * (x.2 - y.2) - d'.2 * (x.1 - y.1)) = 0 := by nlinarith
  have e1' := (mul_eq_zero.mp e1).resolve_left hs
  have e2' := (mul_eq_zero.mp e2).resolve_left hs'
  have h1 : (x.1 - y.1) * (d.1 * d'.2 - d.2 * d'.1) = 0 := by
    linear_combination d'.1 * e1' - d.1 * e2'
  have h2 : (x.2 - y.2) * (d.1 * d'.2 - d.2 * d'.1) = 0 := by
    linear_combination d'.2 * e1' - d.2 * e2'
  have hx : x = y := Prod.ext (by linarith [(mul_eq_zero.mp h1).resolve_right hdd])
    (by linarith [(mul_eq_zero.mp h2).resolve_right hdd])
  subst hx
  have : t • x + (1 - t) • x = x := by rw [← add_smul]; simp
  exact ⟨this.symm, this.symm⟩

/-! ### The half-planes and the vertices

`Data` holds the partial quotients `q i` of `n / a` as integers, with `q i ≥ 1` for `i ≤ m`,
`q m ≥ 2`, `a = B_m` and `n = A_m`. `D.v k` is the convergent vector `v_{k-2}`; `D.phi i` and
`D.phiS i` give the two half-planes `D.phi i ≥ 1` and `D.phiS i ≥ 1` of index `i ≤ m`, exchanged by
the reflection `p ↦ D.um - p`; the points `D.w k` for `1 ≤ k ≤ m + 1` and their reflections are
the vertices. -/

private structure Data where
  q : ℕ → ℤ
  m : ℕ
  a : ℕ
  n : ℕ
  hq : ∀ i ≤ m, 1 ≤ q i
  hqm : 2 ≤ q m
  ha : cden q (m + 2) = a
  hn : cnum q (m + 2) = n

namespace Data

private theorem rem_ge (D : Data) {k : ℕ} (hk : k ≤ D.m + 1) : 1 ≤ rem D.q D.m k :=
  (rem_facts D.q D.m D.hq D.hqm k hk).1

private theorem rem_anti (D : Data) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ D.m + 2) :
    rem D.q D.m k ≤ rem D.q D.m j := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with h | h
    · rw [h]
    · exact ((rem_facts D.q D.m D.hq D.hqm k (by omega)).2.le).trans (ih (by omega) (by omega))

private theorem a_pos (D : Data) : 1 ≤ (D.a : ℤ) := by
  rw [← D.ha, ← rem_one]; exact D.rem_ge (by omega)

private theorem a_lt_n (D : Data) : (D.a : ℤ) < D.n := by
  rw [← D.ha, ← D.hn, ← rem_one, ← rem_zero]
  exact (rem_facts D.q D.m D.hq D.hqm 0 (by omega)).2

private theorem err_eq (D : Data) (k : ℕ) :
    err D.q D.m k = D.a * cnum D.q k - D.n * cden D.q k := by
  simp [err, D.ha, D.hn]

private theorem err_even (D : Data) {k : ℕ} (hk : Even k) : err D.q D.m k = -rem D.q D.m k := by
  have h : (-1 : ℤ) ^ (k + 1) = -1 := hk.add_one.neg_one_pow
  simp only [rem, h]; ring

private theorem err_odd (D : Data) {k : ℕ} (hk : Odd k) : err D.q D.m k = rem D.q D.m k := by
  have h : (-1 : ℤ) ^ (k + 1) = 1 := hk.add_one.neg_one_pow
  simp only [rem, h]; ring

private def v (D : Data) (k : ℕ) : ℝ × ℝ := ((cden D.q k : ℝ), (cnum D.q k : ℝ))

private def um (D : Data) : ℝ × ℝ := ((D.a : ℝ) + 1, (D.n : ℝ))

private def inI (D : Data) (x y : ℤ) : Prop :=
  -(D.n : ℤ) < D.a * y - D.n * x ∧ D.a * y - D.n * x < 0 ∧ 0 < y ∧ y < D.n

private def phiZ (D : Data) (i : ℕ) (x y : ℤ) : ℤ :=
  (-1) ^ (i + 1) * (cden D.q (i + 1) * y - cnum D.q (i + 1) * (x - (i % 2 : ℕ)))

private theorem corner (D : Data) {i : ℕ} (hi : i ≤ D.m) {x y : ℤ} (h : D.inI x y) :
    1 ≤ D.phiZ i x y := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hr := D.rem_ge (k := i + 1) (by omega)
  have hA := cnum_ge_one D.q D.m D.hq (i + 1) (by omega) (by omega)
  have hn : (0 : ℤ) < D.n := by linarith [D.a_pos, D.a_lt_n]
  suffices 0 < D.n * D.phiZ i x y by have := pos_of_mul_pos_right this hn.le; omega
  have he := D.err_eq (i + 1)
  rcases Nat.even_or_odd i with h' | h'
  · rw [D.err_odd h'.add_one] at he
    simp only [phiZ, h'.add_one.neg_one_pow, Nat.even_iff.mp h']
    push_cast; nlinarith
  · rw [D.err_even h'.add_one] at he
    simp only [phiZ, h'.add_one.neg_one_pow, Nat.odd_iff.mp h']
    push_cast; nlinarith

private theorem inI_reflect (D : Data) {x y : ℤ} (h : D.inI x y) :
    D.inI (D.a + 1 - x) (D.n - y) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, by omega, by omega⟩ <;> nlinarith

private def pt (x y : ℤ) : ℝ × ℝ := ((x : ℝ), (y : ℝ))

private def cc (k : ℕ) : ℝ × ℝ := (((k % 2 : ℕ) : ℝ), 0)

private def phi (D : Data) (i : ℕ) (p : ℝ × ℝ) : ℝ :=
  (-1 : ℝ) ^ (i + 1) * det2 (D.v (i + 1)) (p - cc i)

private def phiS (D : Data) (i : ℕ) (p : ℝ × ℝ) : ℝ :=
  (-1 : ℝ) ^ i * det2 (D.v (i + 1)) (p - (D.um - cc i))

private def intPts (D : Data) : Set (ℝ × ℝ) :=
  interior (stdCleanParallelogram D.a D.n) ∩ latticePoints

private theorem n_pos (D : Data) : 0 < D.n := by
  have := D.a_pos; have := D.a_lt_n; omega

private theorem phiS_eq (D : Data) (i : ℕ) (p : ℝ × ℝ) : D.phiS i p = D.phi i (D.um - p) := by
  simp only [phiS, phi, det2, Prod.fst_sub, Prod.snd_sub, pow_succ]; ring

private theorem phi_pt (D : Data) (i : ℕ) (x y : ℤ) : D.phi i (pt x y) = (D.phiZ i x y : ℝ) := by
  simp only [phi, phiZ, det2, pt, cc, v, Prod.fst_sub, Prod.snd_sub]
  generalize (i % 2 : ℕ) = r
  push_cast; ring

private theorem um_sub_pt (D : Data) (x y : ℤ) : D.um - pt x y = pt (D.a + 1 - x) (D.n - y) := by
  simp [um, pt]

private theorem phiS_pt (D : Data) (i : ℕ) (x y : ℤ) :
    D.phiS i (pt x y) = (D.phiZ i (D.a + 1 - x) (D.n - y) : ℝ) := by
  rw [phiS_eq, um_sub_pt, phi_pt]

private theorem mem_intPts (D : Data) (p : ℝ × ℝ) :
    p ∈ D.intPts ↔ ∃ x y : ℤ, p = pt x y ∧ D.inI x y := by
  have key (x y : ℤ) : pt x y ∈ interior (stdCleanParallelogram D.a D.n) ↔ D.inI x y := by
    rw [pt, mem_interior_P D.n_pos]; norm_cast; simp only [inI]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  constructor
  · rintro ⟨hp, ⟨⟨x, y⟩, rfl⟩⟩; exact ⟨x, y, rfl, (key x y).mp hp⟩
  · rintro ⟨x, y, rfl, h⟩; exact ⟨(key x y).mpr h, ⟨(x, y), rfl⟩⟩

private theorem phi_ge_intPts (D : Data) {i : ℕ} (hi : i ≤ D.m) {p : ℝ × ℝ} (hp : p ∈ D.intPts) :
    1 ≤ D.phi i p ∧ 1 ≤ D.phiS i p := by
  obtain ⟨x, y, rfl, h⟩ := (D.mem_intPts p).mp hp
  rw [phi_pt, phiS_pt]
  constructor
  · exact_mod_cast D.corner hi h
  · exact_mod_cast D.corner hi (D.inI_reflect h)

private def hull (D : Data) : Set (ℝ × ℝ) := convexHull ℝ D.intPts

private theorem phi_ge_hull (D : Data) {i : ℕ} (hi : i ≤ D.m) {p : ℝ × ℝ} (hp : p ∈ D.hull) :
    1 ≤ D.phi i p ∧ 1 ≤ D.phiS i p :=
  ⟨hull_ge D.intPts _ _ _ (fun _ hq => (D.phi_ge_intPts hi hq).1) p hp,
    hull_ge D.intPts _ _ _ (fun _ hq => (D.phi_ge_intPts hi hq).2) p hp⟩

private theorem cnum_mono (D : Data) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ D.m + 2) :
    cnum D.q j ≤ cnum D.q k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with h | h
    · rw [h]
    · have := cnum_le D.q D.m D.hq (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at this
      exact (ih (by omega) (by omega)).trans this

private theorem cnum_lt_n (D : Data) {k : ℕ} (hk : k ≤ D.m + 1) : cnum D.q k < D.n := by
  rw [← D.hn]
  have h1 : cnum D.q (D.m + 1) < cnum D.q (D.m + 2) := by
    have h := cnum_add_two D.q D.m
    have := cnum_ge_one D.q D.m D.hq (D.m + 1) (by omega) (by omega)
    have := D.hqm
    have : 0 ≤ cnum D.q D.m := by
      rcases Nat.eq_zero_or_pos D.m with h | h
      · rw [h]; simp [cnum]
      · linarith [cnum_ge_one D.q D.m D.hq D.m h (by omega)]
    nlinarith
  rcases k with _ | k
  · change (0 : ℤ) < _
    linarith [cnum_ge_one D.q D.m D.hq (D.m + 1) (by omega) (by omega)]
  · exact lt_of_le_of_lt (D.cnum_mono (by omega) hk (by omega)) h1

private def w (D : Data) (k : ℕ) : ℝ × ℝ := cc k + D.v k

private theorem w_eq_pt (D : Data) (k : ℕ) :
    D.w k = pt ((k % 2 : ℕ) + cden D.q k) (cnum D.q k) := by
  simp only [w, cc, v, pt, Prod.mk_add_mk, Int.cast_add, Int.cast_natCast, zero_add]

private theorem w_inI (D : Data) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ D.m + 1) :
    D.inI ((k % 2 : ℕ) + cden D.q k) (cnum D.q k) := by
  have hr := D.rem_ge hk
  have hra : rem D.q D.m k ≤ D.a := by
    rw [← D.ha, ← rem_one]; exact D.rem_anti hk1 (by omega)
  have han := D.a_lt_n
  have hy1 := cnum_ge_one D.q D.m D.hq k hk1 (by omega)
  have hy2 := D.cnum_lt_n hk
  rcases Nat.even_or_odd k with he | ho
  · have herr := D.err_even he
    rw [D.err_eq] at herr
    rw [Nat.even_iff.mp he]
    refine ⟨?_, ?_, hy1, hy2⟩ <;> push_cast <;> linarith
  · have herr := D.err_odd ho
    rw [D.err_eq] at herr
    rw [Nat.odd_iff.mp ho]
    refine ⟨?_, ?_, hy1, hy2⟩ <;> push_cast <;> linarith

private theorem w_mem_intPts (D : Data) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ D.m + 1) :
    D.w k ∈ D.intPts :=
  (D.mem_intPts _).mpr ⟨_, _, D.w_eq_pt k, D.w_inI hk1 hk⟩

private theorem det_v (D : Data) (k : ℕ) : det2 (D.v k) (D.v (k + 1)) = (-1) ^ k := by
  have := det_succ D.q k
  simp only [det2, v]
  exact_mod_cast this

private theorem v_add_two (D : Data) (k : ℕ) :
    D.v (k + 2) = D.v k + (D.q k : ℝ) • D.v (k + 1) := by
  simp only [v, cnum_add_two, cden_add_two, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast; constructor <;> ring

private theorem cc_add_two (k : ℕ) : cc (k + 2) = cc k := by
  simp [cc, Nat.add_mod_right]

private theorem phi_line (D : Data) (i : ℕ) (t : ℝ) :
    D.phi i (cc i + D.v i + t • D.v (i + 1)) = 1 := by
  have h := D.det_v i
  simp only [phi, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at h ⊢
  have h2 : ((-1 : ℝ) ^ (i + 1)) * (-1) ^ i = -1 := by
    rw [← pow_add]; exact Odd.neg_one_pow ⟨i, by ring⟩
  linear_combination (-(-1 : ℝ) ^ (i + 1)) * h - h2

private theorem phi_w (D : Data) (k : ℕ) : D.phi k (D.w k) = 1 := by
  simpa [w] using D.phi_line k 0

private theorem phi_w_add_two (D : Data) (i : ℕ) : D.phi i (D.w (i + 2)) = 1 := by
  rw [w, cc_add_two, v_add_two, ← add_assoc]
  exact D.phi_line i _

private theorem phi_zero (D : Data) (p : ℝ × ℝ) : D.phi 0 p = p.1 := by
  simp [phi, det2, v, cc, cnum, cden]

private theorem phi_zero_w_one (D : Data) : D.phi 0 (D.w 1) = 1 := by
  simp [phi_zero, w, cc, v, cden]

private def len (D : Data) (i : ℕ) : ℤ := if i < D.m then D.q i else D.q D.m - 1

private def e (D : Data) (i : ℕ) : ℝ × ℝ := D.w i + (D.len i : ℝ) • D.v (i + 1)

private theorem len_pos (D : Data) {i : ℕ} (hi : i ≤ D.m) : 1 ≤ D.len i := by
  unfold len
  split_ifs with h
  · exact D.hq i hi
  · have := D.hqm; omega

private theorem e_eq_w (D : Data) {i : ℕ} (hi : i < D.m) : D.e i = D.w (i + 2) := by
  simp only [e, len, hi, ↓reduceIte, w, cc_add_two, v_add_two, add_assoc]

private theorem cc_add_cc (k : ℕ) : cc k + cc (k + 1) = (1, 0) := by
  simp only [cc, Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [h, Nat.succ_mod_two_eq_one_iff.mpr h]; simp
  · rw [h, Nat.succ_mod_two_eq_zero_iff.mpr h]; simp

private theorem v_top (D : Data) : D.v (D.m + 2) = ((D.a : ℝ), (D.n : ℝ)) := by
  simp [v, D.ha, D.hn]

private theorem e_top (D : Data) : D.e D.m = D.um - D.w (D.m + 1) := by
  have h1 := cc_add_cc D.m
  have h2 := D.v_add_two D.m
  rw [v_top] at h2
  simp only [e, len, lt_irrefl, ↓reduceIte, w, um] at *
  ext
  · have := congrArg Prod.fst h1; have := congrArg Prod.fst h2
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub] at *
    push_cast; linarith
  · have := congrArg Prod.snd h1; have := congrArg Prod.snd h2
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub] at *
    push_cast; linarith

private theorem w_fst (D : Data) (k : ℕ) : (D.w k).1 = (k % 2 : ℕ) + (cden D.q k : ℝ) := by
  simp [w, cc, v]

private theorem e_fst (D : Data) (k : ℕ) :
    (D.e k).1 = (k % 2 : ℕ) + (cden D.q k : ℝ) + D.len k * cden D.q (k + 1) := by
  simp [e, w, cc, v]

private theorem piece_point (D : Data) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ D.m) {p : ℝ × ℝ}
    (hp : 1 ≤ D.phi i p) (h1 : (D.w i).1 ≤ p.1) (h2 : p.1 ≤ (D.e i).1) :
    ∃ r ∈ segment ℝ (D.w i) (D.e i), r.1 = p.1 ∧ 0 ≤ (-1 : ℝ) ^ (i + 1) * (p.2 - r.2) := by
  have hB : (1 : ℝ) ≤ cden D.q (i + 1) := by
    exact_mod_cast cden_ge_one D.q D.m D.hq (i + 1) (by omega) (by omega)
  have hL : (1 : ℝ) ≤ D.len i := by exact_mod_cast D.len_pos hi
  have hLB : 0 < (D.len i : ℝ) * cden D.q (i + 1) := by positivity
  rw [e_fst, ← w_fst] at h2
  set lam := (p.1 - (D.w i).1) / ((D.len i : ℝ) * cden D.q (i + 1)) with hlam
  have hl0 : 0 ≤ lam := div_nonneg (by linarith) hLB.le
  have hl1 : lam ≤ 1 := (div_le_one hLB).mpr (by linarith)
  have hlx : lam * ((D.len i : ℝ) * cden D.q (i + 1)) = p.1 - (D.w i).1 := by
    rw [hlam]; field_simp
  refine ⟨D.w i + (lam * D.len i) • D.v (i + 1), ⟨1 - lam, lam, by linarith, hl0, by ring, ?_⟩,
    ?_, ?_⟩
  · simp only [e, smul_add, smul_smul]
    rw [← add_assoc, ← add_smul]; simp
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, v]
    linarith
  · have hr := D.phi_line i (lam * D.len i)
    rw [← w] at hr
    have hdiff : D.phi i p - D.phi i (D.w i + (lam * D.len i) • D.v (i + 1)) =
        (-1 : ℝ) ^ (i + 1) * (cden D.q (i + 1) * (p.2 - (D.w i + (lam * D.len i) •
          D.v (i + 1)).2) - cnum D.q (i + 1) * (p.1 - (D.w i + (lam * D.len i) •
          D.v (i + 1)).1)) := by
      simp only [phi, det2, Prod.fst_sub, Prod.snd_sub, v]; ring
    have hx : p.1 - (D.w i + (lam * D.len i) • D.v (i + 1)).1 = 0 := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, v]; linarith
    rw [hx, mul_zero, sub_zero, hr] at hdiff
    have h3 : 0 ≤ (-1 : ℝ) ^ (i + 1) * (cden D.q (i + 1) *
        (p.2 - (D.w i + (lam * D.len i) • D.v (i + 1)).2)) := by linarith
    rw [mul_left_comm] at h3
    exact (mul_nonneg_iff_of_pos_left (by linarith)).mp h3

private def lowVerts (D : Data) : Set (ℝ × ℝ) := D.w '' Set.Icc 1 (D.m + 1)

private def verts (D : Data) : Set (ℝ × ℝ) := D.lowVerts ∪ (fun p => D.um - p) '' D.lowVerts

private theorem reflect_hull (D : Data) {r : ℝ × ℝ} (hr : r ∈ convexHull ℝ D.verts) :
    D.um - r ∈ convexHull ℝ D.verts := by
  have himg := (AffineEquiv.constVSub ℝ D.um).toAffineMap.image_convexHull D.verts
  have hsub : (AffineEquiv.constVSub ℝ D.um).toAffineMap '' D.verts ⊆ D.verts := by
    rintro _ ⟨x, hx, rfl⟩
    change D.um - x ∈ D.verts
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
    · exact Or.inl (by simpa using hy)
  have : D.um - r ∈ (AffineEquiv.constVSub ℝ D.um).toAffineMap '' convexHull ℝ D.verts :=
    ⟨r, hr, rfl⟩
  rw [himg] at this
  exact convexHull_mono hsub this

private theorem seg_sub_hull (D : Data) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ D.m) :
    segment ℝ (D.w i) (D.e i) ⊆ convexHull ℝ D.verts := by
  apply segment_subset_convexHull
  · exact Or.inl ⟨i, ⟨hi1, by omega⟩, rfl⟩
  · rcases Nat.lt_or_ge i D.m with h | h
    · rw [D.e_eq_w h]; exact Or.inl ⟨i + 2, ⟨by omega, by omega⟩, rfl⟩
    · obtain rfl : i = D.m := by omega
      rw [D.e_top]; exact Or.inr ⟨D.w (D.m + 1), ⟨D.m + 1, ⟨by omega, le_rfl⟩, rfl⟩, rfl⟩

private theorem cov (D : Data) : ∀ i, 1 ≤ i → i ≤ D.m → ∀ t : ℝ, 1 ≤ t → t ≤ (D.e i).1 →
    ∃ j, 1 ≤ j ∧ j ≤ i ∧ j % 2 = i % 2 ∧ (D.w j).1 ≤ t ∧ t ≤ (D.e j).1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi1 him t ht1 ht2
    by_cases hi3 : i ≤ 2
    · refine ⟨i, hi1, le_rfl, rfl, ?_, ht2⟩
      rw [w_fst]
      interval_cases i <;> simp [cden] <;> linarith
    · by_cases hle : t ≤ (D.e (i - 2)).1
      · obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ :=
          ih (i - 2) (by omega) (by omega) (by omega) t ht1 hle
        exact ⟨j, hj1, by omega, by omega, hj4, hj5⟩
      · refine ⟨i, hi1, le_rfl, rfl, ?_, ht2⟩
        have : D.e (i - 2) = D.w i := by
          rw [D.e_eq_w (by omega)]; congr 1; omega
        rw [← this]; linarith

private theorem phi_um_sub (D : Data) (i : ℕ) (p : ℝ × ℝ) :
    D.phi i (D.um - p) = D.phiS i p := (D.phiS_eq i p).symm

private theorem phiS_um_sub (D : Data) (i : ℕ) (p : ℝ × ℝ) :
    D.phiS i (D.um - p) = D.phi i p := by
  rw [D.phiS_eq, sub_sub_cancel]

private theorem lower (D : Data) (hm : 1 ≤ D.m) (p : ℝ × ℝ)
    (hQ : ∀ i ≤ D.m, 1 ≤ D.phi i p ∧ 1 ≤ D.phiS i p) :
    ∃ r ∈ convexHull ℝ D.verts, r.1 = p.1 ∧ r.2 ≤ p.2 := by
  have ht1 : 1 ≤ p.1 := by simpa [phi_zero] using (hQ 0 (by omega)).1
  have hta : p.1 ≤ D.a := by
    have := (hQ 0 (by omega)).2; rw [phiS_eq, phi_zero] at this; simp [um] at this; linarith
  set T := (D.w (D.m + 1)).1 with hT
  have heM : (D.e D.m).1 = D.a + 1 - T := by rw [e_top]; simp [um, hT]
  have heM1 (h : 2 ≤ D.m) : (D.e (D.m - 1)).1 = T := by
    rw [D.e_eq_w (by omega), hT]; congr 2; omega
  -- odd pieces bound `p` from below directly, even pieces after reflection
  have odd_case (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ D.m) (hjo : j % 2 = 1) (h1 : (D.w j).1 ≤ p.1)
      (h2 : p.1 ≤ (D.e j).1) : ∃ r ∈ convexHull ℝ D.verts, r.1 = p.1 ∧ r.2 ≤ p.2 := by
    obtain ⟨r, hr, hr1, hr2⟩ := D.piece_point hj1 hjm (hQ j hjm).1 h1 h2
    rw [(Nat.odd_iff.mpr hjo).add_one.neg_one_pow] at hr2
    exact ⟨r, D.seg_sub_hull hj1 hjm hr, hr1, by linarith⟩
  have even_case (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ D.m) (hje : j % 2 = 0)
      (h1 : (D.w j).1 ≤ D.a + 1 - p.1) (h2 : D.a + 1 - p.1 ≤ (D.e j).1) :
      ∃ r ∈ convexHull ℝ D.verts, r.1 = p.1 ∧ r.2 ≤ p.2 := by
    have hq1 : (D.um - p).1 = D.a + 1 - p.1 := by simp [um]
    obtain ⟨r, hr, hr1, hr2⟩ := D.piece_point hj1 hjm
      (by rw [phi_um_sub]; exact (hQ j hjm).2) (by rwa [hq1]) (by rwa [hq1])
    rw [(Nat.even_iff.mpr hje).add_one.neg_one_pow] at hr2
    refine ⟨D.um - r, D.reflect_hull (D.seg_sub_hull hj1 hjm hr), ?_, ?_⟩
    · simp only [Prod.fst_sub, hr1, hq1]; simp [um]
    · simp only [Prod.snd_sub] at hr2 ⊢; linarith
  rcases Nat.mod_two_eq_zero_or_one D.m with hpar | hpar
  · by_cases hle : p.1 ≤ T
    · obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ :=
        D.cov (D.m - 1) (by omega) (by omega) p.1 ht1 (by rw [heM1 (by omega)]; exact hle)
      exact odd_case j hj1 (by omega) (by omega) hj4 hj5
    · obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ :=
        D.cov D.m hm le_rfl (D.a + 1 - p.1) (by linarith) (by rw [heM]; linarith)
      exact even_case j hj1 hj2 (by omega) hj4 hj5
  · by_cases hle : p.1 ≤ D.a + 1 - T
    · obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := D.cov D.m hm le_rfl p.1 ht1 (by rw [heM]; exact hle)
      exact odd_case j hj1 hj2 (by omega) hj4 hj5
    · have hm3 : 2 ≤ D.m := by
        by_contra hcon
        have : T = 1 := by rw [hT, w_fst, show D.m = 1 by omega]; simp [cden]
        linarith
      obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := D.cov (D.m - 1) (by omega) (by omega)
        (D.a + 1 - p.1) (by linarith) (by rw [heM1 hm3]; linarith)
      exact even_case j hj1 (by omega) (by omega) hj4 hj5

private theorem mem_segment_vertical {r l p : ℝ × ℝ} (h1 : r.1 = p.1) (h2 : l.1 = p.1)
    (h3 : r.2 ≤ p.2) (h4 : p.2 ≤ l.2) : p ∈ segment ℝ r l := by
  rw [show r = (p.1, r.2) from Prod.ext h1 rfl, show l = (p.1, l.2) from Prod.ext h2 rfl,
    ← Prod.image_mk_segment_right]
  exact ⟨p.2, by rw [segment_eq_Icc (h3.trans h4)]; exact ⟨h3, h4⟩, rfl⟩

private theorem mem_hull_of (D : Data) (hm : 1 ≤ D.m) (p : ℝ × ℝ)
    (hQ : ∀ i ≤ D.m, 1 ≤ D.phi i p ∧ 1 ≤ D.phiS i p) : p ∈ convexHull ℝ D.verts := by
  obtain ⟨r, hr, hr1, hr2⟩ := D.lower hm p hQ
  obtain ⟨r', hr', hr1', hr2'⟩ := D.lower hm (D.um - p) (fun i hi =>
    ⟨by rw [phi_um_sub]; exact (hQ i hi).2, by rw [phiS_um_sub]; exact (hQ i hi).1⟩)
  have hl := D.reflect_hull hr'
  refine (convex_convexHull ℝ D.verts).segment_subset hr hl
    (mem_segment_vertical hr1 ?_ hr2 ?_)
  · simp only [Prod.fst_sub] at hr1' ⊢; rw [hr1']; ring
  · simp only [Prod.snd_sub] at hr2' ⊢; linarith

private theorem reflect_intPts (D : Data) {p : ℝ × ℝ} (hp : p ∈ D.intPts) :
    D.um - p ∈ D.intPts := by
  obtain ⟨x, y, rfl, h⟩ := (D.mem_intPts p).mp hp
  exact (D.mem_intPts _).mpr ⟨_, _, D.um_sub_pt x y, D.inI_reflect h⟩

private theorem verts_sub (D : Data) : D.verts ⊆ D.intPts := by
  rintro _ (⟨k, ⟨hk1, hk⟩, rfl⟩ | ⟨_, ⟨k, ⟨hk1, hk⟩, rfl⟩, rfl⟩)
  · exact D.w_mem_intPts hk1 hk
  · exact D.reflect_intPts (D.w_mem_intPts hk1 hk)

private theorem hull_eq (D : Data) (hm : 1 ≤ D.m) : D.hull = convexHull ℝ D.verts := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ D.verts)
    intro p hp
    exact D.mem_hull_of hm p (fun i hi => D.phi_ge_intPts hi hp)
  · exact convexHull_mono D.verts_sub

private theorem det_dirs (D : Data) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ D.m) :
    det2 (D.v (k - 2 + 1)) (D.v (k + 1)) ≠ 0 := by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    rw [show 1 - 2 + 1 = 1 by rfl, D.det_v 1]; norm_num
  · have e1 : k - 2 + 1 = k - 1 := by omega
    have hv := D.v_add_two (k - 1)
    rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at hv
    rw [e1, hv]
    have h1 := D.det_v (k - 1)
    rw [show k - 1 + 1 = k by omega] at h1
    have hq : (1 : ℝ) ≤ D.q (k - 1) := by exact_mod_cast D.hq (k - 1) (by omega)
    have : det2 (D.v (k - 1)) (D.v (k - 1) + (D.q (k - 1) : ℝ) • D.v k) =
        D.q (k - 1) * (-1) ^ (k - 1) := by
      rw [← h1]; simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]; ring
    rw [this]
    exact mul_ne_zero (by linarith) (pow_ne_zero _ (by norm_num))

private theorem w_ext (D : Data) (hm : 1 ≤ D.m) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ D.m + 1) :
    D.w k ∈ Set.extremePoints ℝ D.hull ∧ D.um - D.w k ∈ Set.extremePoints ℝ D.hull := by
  have hw := D.w_mem_intPts hk1 hk
  have hA : D.phi (k - 2) (D.w k) = 1 := by
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      exact D.phi_zero_w_one
    · simpa [show k - 2 + 2 = k by omega] using D.phi_w_add_two (k - 2)
  have hA' : D.phiS (k - 2) (D.um - D.w k) = 1 := by rw [phiS_um_sub]; exact hA
  have hs (j : ℕ) : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  have gA := fun p hp => D.phi_ge_hull (i := k - 2) (p := p) (by omega) hp
  have hwH := subset_convexHull ℝ _ hw
  have hSH := subset_convexHull ℝ _ (D.reflect_intPts hw)
  rcases Nat.lt_or_ge k (D.m + 1) with hlt | hge
  · have gB := fun p hp => D.phi_ge_hull (i := k) (p := p) (by omega) hp
    have hdet := D.det_dirs hk1 (by omega)
    exact ⟨extreme_of_two _ _ _ _ _ _ _ _ hdet (hs _) (hs _) (fun p hp => (gA p hp).1)
        (fun p hp => (gB p hp).1) hwH hA (D.phi_w k),
      extreme_of_two _ _ _ _ _ _ _ _ hdet (hs _) (hs _) (fun p hp => (gA p hp).2)
        (fun p hp => (gB p hp).2) hSH hA' (show D.phiS k (D.um - D.w k) = 1 by
          rw [phiS_um_sub]; exact D.phi_w k)⟩
  · obtain rfl : k = D.m + 1 := by omega
    have hB : D.phiS D.m (D.w (D.m + 1)) = 1 := by rw [phiS_eq, ← e_top]; exact D.phi_line _ _
    have gB := fun p hp => D.phi_ge_hull (i := D.m) (p := p) le_rfl hp
    have hdet : det2 (D.v (D.m + 1 - 2 + 1)) (D.v (D.m + 1)) ≠ 0 := by
      rw [show D.m + 1 - 2 + 1 = D.m by omega, D.det_v]; exact hs _
    exact ⟨extreme_of_two _ _ _ _ _ _ _ _ hdet (hs _) (hs _) (fun p hp => (gA p hp).1)
        (fun p hp => (gB p hp).2) hwH hA hB,
      extreme_of_two _ _ _ _ _ _ _ _ hdet (hs _) (hs _) (fun p hp => (gA p hp).2)
        (fun p hp => (gB p hp).1) hSH hA' (show D.phi D.m (D.um - D.w (D.m + 1)) = 1 by
          rw [phi_um_sub]; exact hB)⟩

private theorem ext_eq (D : Data) (hm : 1 ≤ D.m) : Set.extremePoints ℝ D.hull = D.verts := by
  apply Set.Subset.antisymm
  · rw [D.hull_eq hm]; exact extremePoints_convexHull_subset
  · rintro _ (⟨k, ⟨hk1, hk⟩, rfl⟩ | ⟨_, ⟨k, ⟨hk1, hk⟩, rfl⟩, rfl⟩)
    · exact (D.w_ext hm hk1 hk).1
    · exact (D.w_ext hm hk1 hk).2

private theorem w_snd (D : Data) (k : ℕ) : (D.w k).2 = cnum D.q k := by simp [w, cc, v]

private theorem cnum_strict (D : Data) {j k : ℕ} (hj : 2 ≤ j) (hjk : j < k) (hk : k ≤ D.m + 2) :
    cnum D.q j < cnum D.q k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hs := cnum_lt D.q D.m D.hq (k - 1) (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at hs
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with h | h
    · rw [h]; exact hs
    · exact (ih h (by omega)).trans hs

private theorem two_cnum_lt (D : Data) (hm : 1 ≤ D.m) : 2 * cnum D.q (D.m + 1) < D.n := by
  rw [← D.hn, cnum_add_two]
  have := D.hqm
  have h1 := cnum_ge_one D.q D.m D.hq (D.m + 1) (by omega) (by omega)
  have h2 := cnum_ge_one D.q D.m D.hq D.m hm (by omega)
  nlinarith

private theorem lowVerts_finite (D : Data) : D.lowVerts.Finite :=
  (Set.finite_Icc 1 (D.m + 1)).image _

private theorem disjoint_lowVerts (D : Data) (hm : 1 ≤ D.m) :
    Disjoint D.lowVerts ((fun p => D.um - p) '' D.lowVerts) := by
  rw [Set.disjoint_left]
  rintro _ ⟨k, ⟨hk1, hk⟩, rfl⟩ ⟨_, ⟨j, ⟨hj1, hj⟩, rfl⟩, hjk⟩
  have h2 := congrArg Prod.snd hjk
  simp only [Prod.snd_sub, w_snd, um] at h2
  have hk' := D.cnum_mono hk1 hk (by omega)
  have hj' := D.cnum_mono hj1 hj (by omega)
  have := D.two_cnum_lt hm
  have h3 : (cnum D.q k : ℝ) + cnum D.q j = D.n := by linarith
  have h4 : cnum D.q k + cnum D.q j = (D.n : ℤ) := by exact_mod_cast h3
  omega

private theorem w_injOn (D : Data) (s : Set ℕ)
    (hmono : ∀ j ∈ s, ∀ k ∈ s, j < k → cnum D.q j < cnum D.q k) : Set.InjOn D.w s := by
  intro j hj k hk hjk
  have h2 := congrArg Prod.snd hjk
  simp only [w_snd] at h2
  have h2' : cnum D.q j = cnum D.q k := by exact_mod_cast h2
  rcases lt_trichotomy j k with h | h | h
  · exact absurd h2' (hmono j hj k hk h).ne
  · exact h
  · exact absurd h2'.symm (hmono k hk j hj h).ne

private theorem ncard_lowVerts (D : Data) (hm : 1 ≤ D.m) :
    D.lowVerts.ncard = if 1 < D.q 0 then D.m + 1 else D.m := by
  split_ifs with hq0
  · have hinj : Set.InjOn D.w (Set.Icc 1 (D.m + 1)) := by
      apply D.w_injOn (Set.Icc 1 (D.m + 1))
      intro j hj k hk hjk
      rcases Nat.lt_or_ge j 2 with h | h
      · obtain rfl : j = 1 := by have := hj.1; omega
        have h1 : cnum D.q 1 < cnum D.q 2 := by simp [cnum]; omega
        rcases Nat.lt_or_ge k 3 with h' | h'
        · obtain rfl : k = 2 := by omega
          exact h1
        · exact h1.trans (D.cnum_strict le_rfl (by omega) (by have := hk.2; omega))
      · exact D.cnum_strict h hjk (by have := hk.2; omega)
    rw [lowVerts, hinj.ncard_image, ← Finset.coe_Icc, Set.ncard_coe_finset,
      Nat.card_Icc]
    omega
  · have hq1 : D.q 0 = 1 := by have := D.hq 0 (by omega); omega
    have h12 : D.w 1 = D.w 2 := by
      simp [w, cc, v, cnum, cden, hq1]
    have hW : D.lowVerts = D.w '' Set.Icc 2 (D.m + 1) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨k, ⟨hk1, hk⟩, rfl⟩
        rcases Nat.lt_or_ge k 2 with h | h
        · obtain rfl : k = 1 := by omega
          exact ⟨2, ⟨le_rfl, by omega⟩, h12.symm⟩
        · exact ⟨k, ⟨h, hk⟩, rfl⟩
      · exact Set.image_mono (Set.Icc_subset_Icc (by omega) le_rfl)
    have hinj : Set.InjOn D.w (Set.Icc 2 (D.m + 1)) := by
      apply D.w_injOn (Set.Icc 2 (D.m + 1))
      intro j hj k hk hjk
      exact D.cnum_strict hj.1 hjk (by have := hk.2; omega)
    rw [hW, hinj.ncard_image, ← Finset.coe_Icc, Set.ncard_coe_finset,
      Nat.card_Icc]
    omega

private theorem ncard_verts (D : Data) (hm : 1 ≤ D.m) :
    D.verts.ncard = if 1 < D.q 0 then 2 * (D.m + 1) else 2 * D.m := by
  have hS : ((fun p => D.um - p) '' D.lowVerts).ncard = D.lowVerts.ncard :=
    Set.ncard_image_of_injective _ (fun x y h => by simpa using h)
  rw [verts, Set.ncard_union_eq (D.disjoint_lowVerts hm) D.lowVerts_finite
    (D.lowVerts_finite.image _), hS,
    D.ncard_lowVerts hm]
  split_ifs <;> ring

end Data

/-! ### The lattice points on the boundary -/

private def seg (st d : ℝ × ℝ) (L : ℕ) : Set (ℝ × ℝ) := (fun t : ℕ => st + (t : ℝ) • d) '' Set.Iic L

private theorem seg_ncard (st d : ℝ × ℝ) (L : ℕ) (hd : 0 < d.2) :
    (seg st d L).ncard = L + 1 ∧ ∀ p ∈ seg st d L, st.2 ≤ p.2 ∧ p.2 ≤ (st + (L : ℝ) • d).2 ∧
      (p.2 = st.2 → p = st) ∧ (p.2 = (st + (L : ℝ) • d).2 → p = st + (L : ℝ) • d) := by
  refine ⟨?_, ?_⟩
  · rw [seg, Set.ncard_image_of_injective _ fun s t h => by
      simp only [Prod.ext_iff, Prod.smul_snd, smul_eq_mul, add_right_inj] at h
      exact_mod_cast mul_right_cancel₀ hd.ne' h.2, ← Finset.coe_Iic, Set.ncard_coe_finset,
      Nat.card_Iic]
  · rintro _ ⟨t, ht, rfl⟩
    have h1 : (t : ℝ) ≤ L := by exact_mod_cast ht
    have h0 : (0 : ℝ) ≤ t := t.cast_nonneg
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_right_inj, add_eq_left]
    refine ⟨by nlinarith, by nlinarith, fun h => ?_, fun h => ?_⟩
    · rw [show (t : ℝ) = 0 by nlinarith, zero_smul]
    · rw [show (t : ℝ) = L by nlinarith]

private theorem seg_finite (st d : ℝ × ℝ) (L : ℕ) : (seg st d L).Finite :=
  (Set.finite_Iic L).image _

private theorem chain_ncard (st d : ℕ → ℝ × ℝ) (L : ℕ → ℕ) (K : ℕ)
    (hd : ∀ j ≤ K, 0 < (d j).2) (hst : ∀ j < K, st (j + 1) = st j + (L j : ℝ) • d j) :
    let C := ⋃ j ∈ Finset.range (K + 1), seg (st j) (d j) (L j)
    let top := st K + (L K : ℝ) • d K
    C.Finite ∧ C.ncard = (∑ j ∈ Finset.range (K + 1), L j) + 1 ∧
      (∀ p ∈ C, p.2 ≤ top.2 ∧ (p.2 = top.2 → p = top)) ∧ st 0 ∈ C ∧ top ∈ C := by
  intro C top
  induction K with
  | zero =>
    obtain ⟨h1, h2⟩ := seg_ncard _ _ _ (hd 0 le_rfl)
    have hC : C = seg (st 0) (d 0) (L 0) := by simp [C]
    rw [hC, h1]
    exact ⟨seg_finite _ _ _, by simp, fun p hp => ⟨(h2 p hp).2.1, (h2 p hp).2.2.2⟩,
      ⟨0, by simp, by simp⟩, ⟨L 0, by simp, rfl⟩⟩
  | succ K ih =>
    obtain ⟨hfin, hcard, htop, h0, hT⟩ :=
      ih (fun j hj => hd j (by omega)) (fun j hj => hst j (by omega))
    set C' := ⋃ j ∈ Finset.range (K + 1), seg (st j) (d j) (L j)
    set S := seg (st (K + 1)) (d (K + 1)) (L (K + 1))
    have hsplit : C = C' ∪ S := by
      simp only [C, C', S, Finset.range_add_one, Finset.set_biUnion_insert]
      exact Set.union_comm _ _
    obtain ⟨hn, hS⟩ := seg_ncard (st (K + 1)) _ _ (hd (K + 1) le_rfl)
    have hstK := hst K (by omega)
    have hT' : st (K + 1) ∈ S := ⟨0, by simp, by simp⟩
    have hle : (st (K + 1)).2 ≤ top.2 := (hS top ⟨L (K + 1), Set.mem_Iic.mpr le_rfl, rfl⟩).1
    have hinter : C' ∩ S = {st (K + 1)} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      refine ⟨fun h => ?_, fun h => h ▸ ⟨hstK ▸ hT, hT'⟩⟩
      have := (hS p h.2).1; rw [hstK] at this ⊢
      exact (htop p h.1).2 (le_antisymm (htop p h.1).1 this)
    refine ⟨hsplit ▸ hfin.union (seg_finite _ _ _), ?_, fun p hp => ?_, hsplit ▸ Or.inl h0,
      hsplit ▸ Or.inr ⟨L (K + 1), Set.mem_Iic.mpr le_rfl, rfl⟩⟩
    · have h := Set.ncard_union_add_ncard_inter C' S hfin (seg_finite _ _ _)
      rw [hinter, Set.ncard_singleton, hn, hcard, ← hsplit] at h
      rw [Finset.sum_range_succ]; omega
    · rw [hsplit] at hp
      rcases hp with hp | hp
      · have hp1 := (htop p hp).1; rw [← hstK] at hp1
        refine ⟨hp1.trans hle, fun h => ?_⟩
        have e1 := le_antisymm hp1 (h ▸ hle)
        rw [(htop p hp).2 (hstK ▸ e1), ← hstK]
        exact ((hS top ⟨L (K + 1), Set.mem_Iic.mpr le_rfl, rfl⟩).2.2.1 (by rw [← e1, h])).symm
      · exact ⟨(hS p hp).2.1, (hS p hp).2.2.2⟩

private theorem convex_P {a n : ℕ} (hn : 0 < n) : Convex ℝ (stdCleanParallelogram a n) := by
  intro x hx y hy s t hs ht hst
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  rw [mem_P hn] at hx hy
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [mem_P hn]
  obtain ⟨h1, h2, h3, h4⟩ := hx; obtain ⟨k1, k2, k3, k4⟩ := hy
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have : (n : ℝ) = s * n + t * n := by rw [← add_mul, hst, one_mul]
    nlinarith

namespace Data

private theorem hull_sub (D : Data) : D.hull ⊆ interior (stdCleanParallelogram D.a D.n) :=
  convexHull_min (fun _ hp => hp.1) (convex_P D.n_pos).interior

private theorem mem_intPts_of (D : Data) {p : ℝ × ℝ} (hp : p ∈ D.hull) (hl : p ∈ latticePoints) :
    p ∈ D.intPts := ⟨D.hull_sub hp, hl⟩

private def st (D : Data) (i : ℕ) : ℝ × ℝ := if i = 0 then D.w 1 else D.w i

private def lenN (D : Data) (i : ℕ) : ℕ := if i = 0 then (D.q 0 - 1).toNat else (D.len i).toNat

private def piece (D : Data) (i : ℕ) : Set (ℝ × ℝ) := seg (D.st i) (D.v (i + 1)) (D.lenN i)

private def en (D : Data) (i : ℕ) : ℝ × ℝ := D.st i + (D.lenN i : ℝ) • D.v (i + 1)

private theorem lenN_cast (D : Data) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ D.m) :
    (D.lenN i : ℝ) = D.len i := by
  have := D.len_pos hi
  simp only [lenN, show i ≠ 0 by omega, ↓reduceIte]
  exact_mod_cast Int.toNat_of_nonneg (by omega)

private theorem en_eq_e (D : Data) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ D.m) : D.en i = D.e i := by
  simp only [en, e, st, show i ≠ 0 by omega, ↓reduceIte, D.lenN_cast hi1 hi]

private theorem en_zero (D : Data) : D.en 0 = D.w 2 := by
  have h0 := D.hq 0 (by omega)
  have : ((D.q 0 - 1).toNat : ℝ) = D.q 0 - 1 := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  simp only [en, st, lenN, ↓reduceIte, this, w, v, cc]
  ext <;> simp [cden, cnum]

private theorem cramer (D : Data) (i : ℕ) (zx zy : ℤ)
    (h : cden D.q (i + 1) * zy = cnum D.q (i + 1) * zx) :
    ∃ t : ℤ, zx = t * cden D.q (i + 1) ∧ zy = t * cnum D.q (i + 1) := by
  have hdet := det_succ D.q (i + 1)
  have hsq : ((-1 : ℤ) ^ (i + 1)) * (-1) ^ (i + 1) = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨i + 1, rfl⟩
  refine ⟨(-1) ^ (i + 1) * (zx * cnum D.q (i + 2) - zy * cden D.q (i + 2)), ?_, ?_⟩
  · linear_combination (-((-1) ^ (i + 1) * zx)) * hdet + (-zx) * hsq +
      ((-1) ^ (i + 1) * cden D.q (i + 2)) * h
  · linear_combination (-((-1) ^ (i + 1) * zy)) * hdet + (-zy) * hsq +
      ((-1) ^ (i + 1) * cnum D.q (i + 2)) * h

end Data

private theorem seg_sub_segment (st d : ℝ × ℝ) (L : ℕ) :
    seg st d L ⊆ segment ℝ st (st + (L : ℝ) • d) := by
  rintro _ ⟨t, ht, rfl⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · obtain rfl : t = 0 := by simpa using ht
    simp
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h := (convex_segment st (st + (L : ℝ) • d)).add_smul_mem (left_mem_segment ℝ _ _)
    (by simpa using right_mem_segment ℝ st (st + (L : ℝ) • d)) (t := (t : ℝ) / L)
    ⟨by positivity, (div_le_one hL').mpr (by exact_mod_cast ht)⟩
  rwa [smul_smul, div_mul_cancel₀ _ hL'.ne'] at h

namespace Data

private theorem seg_point_lattice (D : Data) (i t : ℕ) :
    D.w i + (t : ℝ) • D.v (i + 1) ∈ latticePoints := by
  refine ⟨((i % 2 : ℕ) + cden D.q i + t * cden D.q (i + 1), cnum D.q i + t * cnum D.q (i + 1)),
    ?_⟩
  simp only [w, cc, v, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, zero_add]
  generalize (i % 2 : ℕ) = r
  ext <;> push_cast <;> ring

private theorem piece_spec (D : Data) (hm : 1 ≤ D.m) {i : ℕ} (hi : i ≤ D.m) :
    ∀ p ∈ D.piece i, p ∈ D.intPts ∧ D.phi i p = 1 := by
  rintro _ ⟨t, ht, rfl⟩
  change D.st i + (t : ℝ) • D.v (i + 1) ∈ D.intPts ∧
    D.phi i (D.st i + (t : ℝ) • D.v (i + 1)) = 1
  have hseg : D.st i + (t : ℝ) • D.v (i + 1) ∈ segment ℝ (D.st i) (D.en i) :=
    seg_sub_segment _ _ _ ⟨t, ht, rfl⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · have hsub : segment ℝ (D.st 0) (D.en 0) ⊆ D.hull := by
      rw [D.hull_eq hm, en_zero]
      apply segment_subset_convexHull
      · exact Or.inl ⟨1, ⟨le_rfl, by omega⟩, rfl⟩
      · exact Or.inl ⟨2, ⟨by omega, by omega⟩, rfl⟩
    refine ⟨D.mem_intPts_of (hsub hseg) ⟨(1, 1 + (t : ℤ)), ?_⟩, ?_⟩
    · simp [st, w, cc, v, cden, cnum, add_comm]
    · rw [phi_zero]; simp [st, w, cc, v, cden, cnum]
  · have hsti : D.st i = D.w i := by simp [st, show i ≠ 0 by omega]
    have hsub : segment ℝ (D.st i) (D.en i) ⊆ D.hull := by
      rw [D.hull_eq hm, D.en_eq_e hi1 hi, hsti]
      exact D.seg_sub_hull hi1 hi
    have hpH := hsub hseg
    rw [hsti] at hpH ⊢
    exact ⟨D.mem_intPts_of hpH (D.seg_point_lattice i t), by simpa [w] using D.phi_line i t⟩

private theorem tight_sub (D : Data) {i : ℕ} (hi : i ≤ D.m) {p : ℝ × ℝ}
    (hp : p ∈ D.intPts) (h : D.phi i p = 1) : p ∈ D.piece i := by
  obtain ⟨x, y, rfl, h1, h2, h3, h4⟩ := (D.mem_intPts p).mp hp
  rw [phi_pt] at h
  have hZ : D.phiZ i x y = 1 := by exact_mod_cast h
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · obtain rfl : x = 1 := by simpa [phiZ, cnum, cden] using hZ
    have hy : y ≤ D.q 0 := by
      by_contra hcon
      nlinarith [rem_add_two D.q D.m 0, rem_zero D.q D.m, rem_one D.q D.m, D.ha, D.hn, D.a_pos,
        (rem_facts D.q D.m D.hq D.hqm 1 (by omega)).2,
        mul_le_mul_of_nonneg_left (show D.q 0 + 1 ≤ y by omega) (show (0 : ℤ) ≤ D.a by omega)]
    refine ⟨(y - 1).toNat, by simp only [Set.mem_Iic, lenN, ↓reduceIte]; omega, ?_⟩
    have : (((y - 1).toNat : ℕ) : ℝ) = y - 1 := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ y - 1)
    simp only [st, ↓reduceIte, w, cc, v, this, pt]
    ext <;> simp [cden, cnum]
  have hX : cden D.q (i + 1) * y - cnum D.q (i + 1) * (x - (i % 2 : ℕ)) = (-1) ^ (i + 1) := by
    have := congrArg (fun z => (-1 : ℤ) ^ (i + 1) * z) hZ
    simp only [phiZ, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨i + 1, rfl⟩, one_mul,
      mul_one] at this
    exact this
  obtain ⟨t, hzx, hzy⟩ := D.cramer i (x - (i % 2 : ℕ) - cden D.q i) (y - cnum D.q i) (by
    rw [pow_succ] at hX; linear_combination hX + det_succ D.q i)
  have hx : x = (i % 2 : ℕ) + cden D.q i + t * cden D.q (i + 1) := by linarith
  have hy : y = cnum D.q i + t * cnum D.q (i + 1) := by linarith
  have ht0 : 0 ≤ t := by
    by_contra hcon
    nlinarith [D.cnum_mono (j := i) (k := i + 1) hi1 (by omega) (by omega),
      cnum_ge_one D.q D.m D.hq (i + 1) (by omega) (by omega)]
  have hF : 0 < rem D.q D.m (i + 2) - (t - D.q i) * rem D.q D.m (i + 1) := by
    have hE : D.a * y - D.n * x = err D.q D.m (i + 2) + (t - D.q i) * err D.q D.m (i + 1) -
        D.n * (i % 2 : ℕ) := by rw [err_add_two, D.err_eq, D.err_eq, hx, hy]; ring
    rcases Nat.even_or_odd i with he | ho
    · rw [Nat.even_iff.mp he, D.err_odd he.add_one,
        D.err_even (by obtain ⟨k, hk⟩ := he; exact ⟨k + 1, by omega⟩)] at hE
      push_cast at hE; linarith
    · rw [Nat.odd_iff.mp ho, D.err_even ho.add_one,
        D.err_odd (by obtain ⟨k, hk⟩ := ho; exact ⟨k + 1, by omega⟩)] at hE
      push_cast at hE; linarith
  have htL : t ≤ D.len i := by
    by_contra hcon
    have hr : rem D.q D.m (i + 2) < rem D.q D.m (i + 1) :=
      (rem_facts D.q D.m D.hq D.hqm (i + 1) (by omega)).2
    have hr1 := D.rem_ge (k := i + 1) (by omega)
    unfold len at hcon
    split_ifs at hcon with hlt
    · nlinarith
    · have him : i = D.m := by omega
      rw [him, rem_self, rem_pred] at hF; linarith
  have hL := D.len_pos hi
  refine ⟨t.toNat, by simp only [Set.mem_Iic, lenN, show i ≠ 0 by omega, ↓reduceIte]; omega, ?_⟩
  have htn : ((t.toNat : ℕ) : ℝ) = t := by exact_mod_cast Int.toNat_of_nonneg ht0
  simp only [st, show i ≠ 0 by omega, ↓reduceIte, w, cc, v, htn, pt]
  rw [hx, hy]
  generalize (i % 2 : ℕ) = r
  ext <;> simp

end Data

private theorem sum_parity (f : ℕ → ℕ) (m : ℕ) (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range ((m - 1) / 2 + 1), f (2 * j + 1)) +
      (∑ j ∈ Finset.range (m / 2 + 1), f (2 * j)) = ∑ i ∈ Finset.range (m + 1), f i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simp [Finset.sum_range_succ]; ring
    · have ih := ih hm'
      rw [Finset.sum_range_succ _ (m + 1), ← ih]
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · have e1 : (m + 1 - 1) / 2 + 1 = ((m - 1) / 2 + 1) + 1 := by omega
        have e2 : (m + 1) / 2 + 1 = m / 2 + 1 := by omega
        have e3 : 2 * ((m - 1) / 2 + 1) + 1 = m + 1 := by omega
        rw [e1, e2, Finset.sum_range_succ (fun j => f (2 * j + 1)), e3]; ring
      · have e1 : (m + 1 - 1) / 2 + 1 = (m - 1) / 2 + 1 := by omega
        have e2 : (m + 1) / 2 + 1 = (m / 2 + 1) + 1 := by omega
        have e3 : 2 * (m / 2 + 1) = m + 1 := by omega
        rw [e1, e2, Finset.sum_range_succ (fun j => f (2 * j)), e3]; ring

private theorem no_pinch (H : Set (ℝ × ℝ)) (hint : (interior H).Nonempty)
    (d c d' c' p q0 q1 : ℝ × ℝ)
    (hd : 0 < d.2) (hd' : 0 < d'.2) (hf : ∀ q ∈ H, 1 ≤ 1 * det2 d (q - c))
    (hg : ∀ q ∈ H, 1 ≤ -1 * det2 d' (q - c')) (hpf : 1 * det2 d (p - c) = 1)
    (hpg : -1 * det2 d' (p - c') = 1) (hq0 : q0 ∈ H) (hq1 : q1 ∈ H) (h0 : q0.2 < p.2)
    (h1 : p.2 < q1.2) : False := by
  -- `H` lies in the cone at `p` cut out by the two tight constraints
  have key (q) (hq : q ∈ H) : 0 ≤ det2 d (q - p) ∧ det2 d' (q - p) ≤ 0 := by
    have := hf q hq; have := hg q hq
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at *; constructor <;> nlinarith
  have elim (q) (hq : q ∈ H) : 0 ≤ (d.1 * d'.2 - d.2 * d'.1) * (q.2 - p.2) := by
    have := key q hq; simp only [det2, Prod.fst_sub, Prod.snd_sub] at this
    nlinarith [mul_nonneg hd'.le this.1, mul_le_mul_of_nonneg_left this.2 hd.le]
  have hD : d.1 * d'.2 - d.2 * d'.1 = 0 := by
    have a0 := elim q0 hq0; have a1 := elim q1 hq1
    rcases lt_trichotomy (d.1 * d'.2 - d.2 * d'.1) 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  obtain ⟨x, hx⟩ := hint
  refine not_interior_of_tight H 1 d c x one_ne_zero (fun h => by simp [h] at hd) hf ?_ hx
  obtain ⟨k1, k2⟩ := key x (interior_subset hx)
  have hrel : d.2 * det2 d' (x - p) = d'.2 * det2 d (x - p) := by
    simp only [det2]; linear_combination (-(x - p).2) * hD
  have : det2 d (x - p) = 0 := by nlinarith [mul_le_mul_of_nonneg_left k2 hd.le]
  simp only [det2, Prod.fst_sub, Prod.snd_sub] at this hpf ⊢; linarith

namespace Data

private theorem row_unique (D : Data) {p p' : ℝ × ℝ} (hp : p ∈ D.intPts) (hp' : p' ∈ D.intPts)
    (h : p.2 = p'.2) : p = p' := by
  obtain ⟨x, y, rfl, h1, h2, -, -⟩ := (D.mem_intPts p).mp hp
  obtain ⟨x', y', rfl, h1', h2', -, -⟩ := (D.mem_intPts p').mp hp'
  have hy : y = y' := by simpa [pt] using h
  subst hy
  have hx : x = x' := by
    have hn := D.n_pos
    by_contra hne
    rcases lt_or_gt_of_ne hne with h3 | h3
    · have : (D.n : ℤ) * x + D.n ≤ D.n * x' := by nlinarith
      linarith
    · have : (D.n : ℤ) * x' + D.n ≤ D.n * x := by nlinarith
      linarith
  rw [hx]

private def sail (D : Data) (r : ℕ) : Set (ℝ × ℝ) :=
  ⋃ j ∈ Finset.range ((D.m - r) / 2 + 1), D.piece (2 * j + r)

private def rightHalf (D : Data) : Set (ℝ × ℝ) := D.sail 1 ∪ (fun p => D.um - p) '' D.sail 0

private theorem v_snd_pos (D : Data) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ D.m + 2) : 0 < (D.v k).2 := by
  have := cnum_ge_one D.q D.m D.hq k hk1 hk
  simp only [v]; exact_mod_cast this

private theorem sail_chain (D : Data) {r : ℕ} (hr : r ≤ 1) :
    (D.sail r).Finite ∧
      (D.sail r).ncard = (∑ j ∈ Finset.range ((D.m - r) / 2 + 1), D.lenN (2 * j + r)) + 1 ∧
      (∀ p ∈ D.sail r, p.2 ≤ (D.en (2 * ((D.m - r) / 2) + r)).2 ∧
        (p.2 = (D.en (2 * ((D.m - r) / 2) + r)).2 → p = D.en (2 * ((D.m - r) / 2) + r))) ∧
      D.w 1 ∈ D.sail r ∧ D.en (2 * ((D.m - r) / 2) + r) ∈ D.sail r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := chain_ncard (fun j => D.st (2 * j + r))
    (fun j => D.v (2 * j + r + 1)) (fun j => D.lenN (2 * j + r)) ((D.m - r) / 2)
    (fun j hj => D.v_snd_pos (by omega) (by omega)) fun j hj => by
      change D.st (2 * (j + 1) + r) = D.en (2 * j + r)
      rcases Nat.eq_zero_or_pos (2 * j + r) with h0 | h0
      · rw [h0, en_zero]; simp [st, show 2 * (j + 1) + r = 2 by omega]
      · rw [D.en_eq_e h0 (by omega), D.e_eq_w (by omega)]
        simp only [st, show 2 * (j + 1) + r ≠ 0 by omega, ↓reduceIte]; congr 1; omega
  exact ⟨h1, h2, h3, (show D.st (2 * 0 + r) = D.w 1 by interval_cases r <;> simp [st]) ▸ h4, h5⟩

private theorem junction (D : Data) (hm : 1 ≤ D.m) :
    D.en (2 * ((D.m - 1) / 2) + 1) = D.um - D.en (2 * ((D.m - 0) / 2) + 0) := by
  simp only [Nat.sub_zero, add_zero]
  rcases Nat.mod_two_eq_zero_or_one D.m with h | h
  · have e1 : 2 * ((D.m - 1) / 2) + 1 = D.m - 1 := by omega
    have e2 : 2 * (D.m / 2) = D.m := by omega
    rw [e1, e2, D.en_eq_e (by omega) (by omega), D.e_eq_w (by omega),
      D.en_eq_e (by omega) le_rfl, D.e_top, sub_sub_cancel]
    congr 1; omega
  · have e1 : 2 * ((D.m - 1) / 2) + 1 = D.m := by omega
    have e2 : 2 * (D.m / 2) = D.m - 1 := by omega
    rw [e1, e2, D.en_eq_e (by omega) le_rfl, D.e_top]
    congr 1
    rcases Nat.lt_or_ge D.m 2 with h' | h'
    · obtain h1 : D.m = 1 := by omega
      rw [h1, en_zero]
    · rw [D.en_eq_e (by omega) (by omega), D.e_eq_w (by omega)]; congr 1; omega

private theorem sub_injective (D : Data) : Function.Injective (fun p : ℝ × ℝ => D.um - p) :=
  fun x y h => by simpa using h

private theorem rightHalf_ncard (D : Data) (hm : 1 ≤ D.m) :
    D.rightHalf.Finite ∧ D.rightHalf.ncard = (∑ i ∈ Finset.range (D.m + 1), D.lenN i) + 1 := by
  obtain ⟨o1, o2, o3, -, o6⟩ := D.sail_chain (r := 1) le_rfl
  obtain ⟨e1, e2, e3, -, e6⟩ := D.sail_chain (r := 0) zero_le_one
  have hjun := D.junction hm
  have hinter : D.sail 1 ∩ (fun p => D.um - p) '' D.sail 0 =
      {D.en (2 * ((D.m - 1) / 2) + 1)} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h => ⟨h ▸ o6, ⟨_, e6, h ▸ hjun.symm⟩⟩⟩
    rintro ⟨hp, q, hq, rfl⟩
    refine (o3 _ hp).2 (le_antisymm (o3 _ hp).1 ?_)
    have := (e3 q hq).1
    rw [hjun]; simp only [Prod.snd_sub]; linarith
  have h := Set.ncard_union_add_ncard_inter (D.sail 1) _ o1 (e1.image (fun p => D.um - p))
  rw [hinter, Set.ncard_singleton, Set.ncard_image_of_injective _ D.sub_injective, o2, e2] at h
  refine ⟨o1.union (e1.image _), ?_⟩
  rw [rightHalf, ← sum_parity D.lenN D.m hm]
  simp only [Nat.sub_zero, add_zero] at h; omega

private def bdry (D : Data) : Set (ℝ × ℝ) :=
  {p | p ∈ D.intPts ∧ ∃ i ≤ D.m, D.phi i p = 1 ∨ D.phiS i p = 1}

private theorem mem_sail (D : Data) {r : ℕ} (hr : r ≤ D.m) {p : ℝ × ℝ} (hp : p ∈ D.sail r) :
    ∃ j, 2 * j + r ≤ D.m ∧ p ∈ D.piece (2 * j + r) := by
  obtain ⟨j, hj, hp⟩ := Set.mem_iUnion₂.mp hp
  exact ⟨j, by have := Finset.mem_range.mp hj; omega, hp⟩

private theorem bdry_eq (D : Data) (hm : 1 ≤ D.m) :
    D.bdry = D.rightHalf ∪ (fun p => D.um - p) '' D.rightHalf := by
  have hS : (fun p => D.um - p) '' D.rightHalf = (fun p => D.um - p) '' D.sail 1 ∪ D.sail 0 := by
    rw [rightHalf, Set.image_union, Set.image_image]; simp only [sub_sub_cancel, Set.image_id']
  have mem (r : ℕ) (hr : r ≤ 1) (q) (hq : q ∈ D.sail r) :
      q ∈ D.intPts ∧ ∃ i ≤ D.m, D.phi i q = 1 := by
    obtain ⟨j, hj, hq⟩ := D.mem_sail (by omega) hq
    exact ⟨(D.piece_spec hm hj q hq).1, _, hj, (D.piece_spec hm hj q hq).2⟩
  have sub (i : ℕ) (hi : i ≤ D.m) (q) (hq : q ∈ D.piece i) : q ∈ D.sail (i % 2) :=
    Set.mem_biUnion (x := i / 2) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      (by rw [show 2 * (i / 2) + i % 2 = i by omega]; exact hq)
  rw [hS]; ext p
  constructor
  · rintro ⟨hp, i, hi, h | h⟩
    · have := sub i hi _ (D.tight_sub hi hp h)
      rcases Nat.mod_two_eq_zero_or_one i with h2 | h2 <;> rw [h2] at this
      · exact Or.inr (Or.inr this)
      · exact Or.inl (Or.inl this)
    · have := sub i hi _ (D.tight_sub hi (D.reflect_intPts hp) (by rw [phi_um_sub]; exact h))
      rcases Nat.mod_two_eq_zero_or_one i with h2 | h2 <;> rw [h2] at this
      · exact Or.inl (Or.inr ⟨_, this, sub_sub_cancel _ _⟩)
      · exact Or.inr (Or.inl ⟨_, this, sub_sub_cancel _ _⟩)
  · rintro ((hp | ⟨q, hq, rfl⟩) | (⟨q, hq, rfl⟩ | hp))
    · obtain ⟨h1, i, hi, h2⟩ := mem 1 le_rfl p hp; exact ⟨h1, i, hi, Or.inl h2⟩
    · obtain ⟨h1, i, hi, h2⟩ := mem 0 zero_le_one q hq
      exact ⟨D.reflect_intPts h1, i, hi, Or.inr (by rw [phiS_um_sub]; exact h2)⟩
    · obtain ⟨h1, i, hi, h2⟩ := mem 1 le_rfl q hq
      exact ⟨D.reflect_intPts h1, i, hi, Or.inr (by rw [phiS_um_sub]; exact h2)⟩
    · obtain ⟨h1, i, hi, h2⟩ := mem 0 zero_le_one p hp; exact ⟨h1, i, hi, Or.inl h2⟩

private theorem right_tight (D : Data) (hm : 1 ≤ D.m) {p : ℝ × ℝ} (hp : p ∈ D.rightHalf) :
    p ∈ D.intPts ∧ ∃ d c : ℝ × ℝ, 0 < d.2 ∧ (∀ q ∈ D.hull, 1 ≤ 1 * det2 d (q - c)) ∧
      1 * det2 d (p - c) = 1 := by
  rcases hp with hp | ⟨r, hr, rfl⟩
  · obtain ⟨j, hj, hp⟩ := D.mem_sail hm hp
    obtain ⟨h1, h2⟩ := D.piece_spec hm hj p hp
    have hs : (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 := Even.neg_one_pow ⟨j + 1, by ring⟩
    refine ⟨h1, _, cc (2 * j + 1), D.v_snd_pos (k := 2 * j + 1 + 1) (by omega) (by omega),
      fun q hq => ?_, ?_⟩
    · have := (D.phi_ge_hull hj hq).1; rwa [phi, hs] at this
    · rwa [phi, hs] at h2
  · obtain ⟨j, hj, hr⟩ := D.mem_sail (Nat.zero_le _) hr
    obtain ⟨h1, h2⟩ := D.piece_spec hm hj r hr
    have hs : (-1 : ℝ) ^ (2 * j + 0) = 1 := Even.neg_one_pow ⟨j, by ring⟩
    refine ⟨D.reflect_intPts h1, _, D.um - cc (2 * j + 0),
      D.v_snd_pos (k := 2 * j + 0 + 1) (by omega) (by omega), fun q hq => ?_, ?_⟩
    · have := (D.phi_ge_hull hj hq).2; rwa [phiS, hs] at this
    · have : D.phiS (2 * j + 0) (D.um - r) = 1 := by rw [phiS_um_sub]; exact h2
      rwa [phiS, hs] at this

private theorem left_tight (D : Data) (hm : 1 ≤ D.m) {p : ℝ × ℝ}
    (hp : p ∈ (fun p => D.um - p) '' D.rightHalf) :
    ∃ d c : ℝ × ℝ, 0 < d.2 ∧ (∀ q ∈ D.hull, 1 ≤ -1 * det2 d (q - c)) ∧
      -1 * det2 d (p - c) = 1 := by
  obtain ⟨r, hr, rfl⟩ := hp
  obtain ⟨-, d, c, hd, hf, hrc⟩ := D.right_tight hm hr
  have hS (q : ℝ × ℝ) : -1 * det2 d (q - (D.um - c)) = 1 * det2 d (D.um - q - c) := by
    simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  refine ⟨d, D.um - c, hd, fun q hq => ?_, by rw [hS, sub_sub_cancel]; exact hrc⟩
  rw [hS]; exact hf _ (by rw [D.hull_eq hm] at hq ⊢; exact D.reflect_hull hq)

private theorem a_ge_two (D : Data) (hm : 1 ≤ D.m) : 2 ≤ (D.a : ℤ) := by
  rw [← D.ha, cden_add_two]
  have := D.hqm
  have h1 := cden_ge_one D.q D.m D.hq (D.m + 1) (by omega) (by omega)
  have h2 := cden_nonneg D.q D.m D.hq D.m (by omega)
  nlinarith

private theorem w_one (D : Data) : D.w 1 = ((1 : ℝ), (1 : ℝ)) := by
  simp [w, cc, v, cnum, cden]

private theorem inter_rightHalf (D : Data) (hm : 1 ≤ D.m) (hint : (interior D.hull).Nonempty) :
    D.rightHalf ∩ (fun p => D.um - p) '' D.rightHalf = {D.w 1, D.um - D.w 1} := by
  obtain ⟨-, -, -, o5, -⟩ := D.sail_chain (r := 1) le_rfl
  obtain ⟨-, -, -, e5, -⟩ := D.sail_chain (r := 0) zero_le_one
  have hw1 : D.w 1 ∈ D.rightHalf := Or.inl o5
  have hw1' : D.um - D.w 1 ∈ D.rightHalf := Or.inr ⟨D.w 1, e5, rfl⟩
  have hI1 : D.w 1 ∈ D.intPts := D.w_mem_intPts le_rfl (by omega)
  have hI1' : D.um - D.w 1 ∈ D.intPts := D.reflect_intPts hI1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hp'⟩
    obtain ⟨hpI, d, c, hd, hf, hpf⟩ := D.right_tight hm hp
    obtain ⟨d', c', hd', hg, hpg⟩ := D.left_tight hm hp'
    obtain ⟨x, y, rfl, -, -, hy1, hy2⟩ := (D.mem_intPts _).mp hpI
    have hq0 : D.w 1 ∈ D.hull := subset_convexHull ℝ _ hI1
    have hq1 : D.um - D.w 1 ∈ D.hull := subset_convexHull ℝ _ hI1'
    by_cases hlo : y = 1
    · left; apply D.row_unique hpI hI1; simp [pt, hlo, w_one]
    · by_cases hhi : y = D.n - 1
      · right; apply D.row_unique hpI hI1'; simp [pt, hhi, w_one, um]
      · exfalso
        refine no_pinch D.hull hint d c d' c' (pt x y) (D.w 1) (D.um - D.w 1) hd hd' hf hg hpf hpg
          hq0 hq1 ?_ ?_
        · simp only [w_one, pt]
          have : (1 : ℤ) < y := by omega
          exact_mod_cast this
        · simp only [w_one, pt, um, Prod.snd_sub]
          have : y < (D.n : ℤ) - 1 := by omega
          have : (y : ℝ) < ((D.n : ℤ) - 1 : ℤ) := by exact_mod_cast this
          push_cast at this; linarith
  · rintro (rfl | rfl)
    · exact ⟨hw1, ⟨D.um - D.w 1, hw1', sub_sub_cancel _ _⟩⟩
    · exact ⟨hw1', ⟨D.w 1, hw1, rfl⟩⟩

private theorem bdry_ncard (D : Data) (hm : 1 ≤ D.m) (hint : (interior D.hull).Nonempty) :
    D.bdry.Finite ∧ D.bdry.ncard = 2 * (∑ i ∈ Finset.range (D.m + 1), D.lenN i) := by
  obtain ⟨hfin, hcard⟩ := D.rightHalf_ncard hm
  have hS : ((fun p => D.um - p) '' D.rightHalf).ncard = D.rightHalf.ncard :=
    Set.ncard_image_of_injective _ D.sub_injective
  have hne : D.w 1 ≠ D.um - D.w 1 := by
    intro h
    have := congrArg Prod.fst h
    simp only [w_one, um, Prod.fst_sub] at this
    have h2 := D.a_ge_two hm
    have : (2 : ℝ) ≤ D.a := by exact_mod_cast h2
    linarith
  rw [D.bdry_eq hm]
  refine ⟨hfin.union (hfin.image _), ?_⟩
  have h := Set.ncard_union_add_ncard_inter D.rightHalf ((fun p => D.um - p) '' D.rightHalf) hfin
    (hfin.image _)
  rw [D.inter_rightHalf hm hint, Set.ncard_pair hne, hS, hcard] at h
  omega

private theorem sum_lenN (D : Data) (hm : 1 ≤ D.m) :
    ((∑ i ∈ Finset.range (D.m + 1), D.lenN i : ℕ) : ℤ) =
      (∑ i ∈ Finset.range (D.m + 1), D.q i) - 2 := by
  push_cast
  obtain ⟨k, hk⟩ : ∃ k, D.m = k + 1 := ⟨D.m - 1, by omega⟩
  have hlen (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ D.m) : (D.lenN i : ℤ) = D.len i := by
    have := D.len_pos hi
    simp only [lenN, show i ≠ 0 by omega, ↓reduceIte]
    exact Int.toNat_of_nonneg (by omega)
  have h0 : (D.lenN 0 : ℤ) = D.q 0 - 1 := by
    have := D.hq 0 (by omega)
    simp only [lenN, ↓reduceIte]; exact Int.toNat_of_nonneg (by omega)
  rw [hk, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ (fun i => D.q i),
    Finset.sum_range_succ' (fun i => D.q i)]
  have hmid : ∑ i ∈ Finset.range k, (D.lenN (i + 1) : ℤ) = ∑ i ∈ Finset.range k, D.q (i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hlen (i + 1) (by omega) (by omega)]
    simp [len, show i + 1 < D.m by omega]
  have htop : (D.lenN (k + 1) : ℤ) = D.q (k + 1) - 1 := by
    rw [hlen (k + 1) (by omega) (by omega)]
    simp [len, hk]
  rw [hmid, h0, htop]; ring

end Data

/-! ### Pick's theorem in `ℝ × ℝ`, and the area -/

private def toR2 (z : Fin 2 → ℤ) : ℝ × ℝ := ((z 0 : ℝ), (z 1 : ℝ))

private theorem toR2_injective : Function.Injective toR2 := by
  intro z z' h
  simp only [toR2, Prod.mk.injEq, Int.cast_inj] at h
  funext i; fin_cases i <;> simp [h.1, h.2]

private theorem toR2_image (X : Set (ℝ × ℝ)) :
    toR2 '' {z | toR2 z ∈ X} = X ∩ latticePoints := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨hz, ⟨(z 0, z 1), rfl⟩⟩
  · rintro ⟨hp, ⟨⟨x, y⟩, rfl⟩⟩
    exact ⟨![x, y], by simpa [toR2] using hp, by simp [toR2]⟩

private theorem ncard_toR2 (X : Set (ℝ × ℝ)) :
    {z | toR2 z ∈ X}.ncard = (X ∩ latticePoints).ncard := by
  rw [← toR2_image, Set.ncard_image_of_injective _ toR2_injective]

private theorem pick_prod (S : Set (ℝ × ℝ)) (hS : S.Finite) (hSl : S ⊆ latticePoints)
    (hint : (interior (convexHull ℝ S)).Nonempty) :
    (volume (convexHull ℝ S)).toReal =
      ((interior (convexHull ℝ S) ∩ latticePoints).ncard : ℝ) +
        ((frontier (convexHull ℝ S) ∩ latticePoints).ncard : ℝ) / 2 - 1 := by
  let F := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hF (f : Fin 2 → ℝ) : F f = (f 0, f 1) := rfl
  have hZ : {z : Fin 2 → ℤ | toR2 z ∈ S}.Finite := hS.preimage toR2_injective.injOn
  set Zf := hZ.toFinset with hZf
  have himg : (fun z i => (z i : ℝ)) '' (Zf : Set (Fin 2 → ℤ)) = F ⁻¹' S := by
    ext f
    simp only [Set.mem_image, Finset.mem_coe, hZf, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Set.mem_preimage, hF]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hf
      obtain ⟨⟨x, y⟩, hxy⟩ := hSl hf
      simp only [Prod.mk.injEq] at hxy
      refine ⟨![x, y], ?_, ?_⟩
      · simpa [toR2, hxy.1, hxy.2] using hf
      · funext i; fin_cases i <;> simp [hxy.1, hxy.2]
  have hhull : convexHull ℝ (F ⁻¹' S) = F ⁻¹' convexHull ℝ S := by
    have h1 := F.symm.toLinearEquiv.toLinearMap.image_convexHull S
    have e1 : ∀ T : Set (ℝ × ℝ), F.symm.toLinearEquiv.toLinearMap '' T = F ⁻¹' T := by
      intro T; exact F.symm.toEquiv.image_eq_preimage_symm T
    rw [e1, e1] at h1
    exact h1.symm
  have hvol : volume (F ⁻¹' convexHull ℝ S) = volume (convexHull ℝ S) :=
    (volume_preserving_finTwoArrow ℝ).measure_preimage_equiv _
  have hcount (X : Set (ℝ × ℝ)) :
      {z : Fin 2 → ℤ | (fun i => (z i : ℝ)) ∈ F ⁻¹' X}.ncard = (X ∩ latticePoints).ncard :=
    ncard_toR2 X
  have hI : interior (F ⁻¹' convexHull ℝ S) = F ⁻¹' interior (convexHull ℝ S) :=
    (F.toHomeomorph.preimage_interior _).symm
  have hFr : frontier (F ⁻¹' convexHull ℝ S) = F ⁻¹' frontier (convexHull ℝ S) :=
    (F.toHomeomorph.preimage_frontier _).symm
  have hpick := pick_convex_lattice_polygon Zf (by
    rw [himg, hhull, hI]
    obtain ⟨p, hp⟩ := hint
    exact ⟨F.symm p, by simpa using hp⟩)
  rw [himg, hhull, hI, hFr, hvol, hcount, hcount] at hpick
  exact hpick

namespace Data

private theorem intPts_ncard (D : Data) (hcop : Nat.Coprime D.a D.n) :
    D.intPts.Finite ∧ D.intPts.ncard = D.n - 1 := by
  have h := interior_stdCleanParallelogram_latticePoints (by have := D.a_pos; omega)
    (by have := D.a_lt_n; omega) hcop
  have hinj : Function.Injective
      (fun k : ℕ => (Int.fract ((k : ℝ) * (D.n - D.a) / D.n) + (k : ℝ) * D.a / D.n, (k : ℝ))) := by
    intro k k' hk
    have : (k : ℝ) = k' := congrArg Prod.snd hk
    exact_mod_cast this
  rw [intPts, h]
  refine ⟨(Set.finite_Icc (1 : ℕ) (D.n - 1)).image
    (fun k : ℕ => (Int.fract ((k : ℝ) * (D.n - D.a) / D.n) + (k : ℝ) * D.a / D.n, (k : ℝ))), ?_⟩
  rw [Set.ncard_image_of_injective _ hinj, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

private theorem hull_closed (D : Data) (hfin : D.intPts.Finite) : IsClosed D.hull :=
  (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed

private theorem interior_nonempty (D : Data) (hfin : D.intPts.Finite) (hpos : 0 < volume D.hull) :
    (interior D.hull).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hfr : frontier D.hull = D.hull := by
    rw [(D.hull_closed hfin).frontier_eq, h, Set.sdiff_empty]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have := (convex_convexHull ℝ D.intPts).addHaar_frontier (μ := volume)
  change volume (frontier D.hull) = 0 at this
  rw [hfr] at this
  exact hpos.ne' this

private theorem frontier_iff (D : Data) (hm : 1 ≤ D.m) (hfin : D.intPts.Finite) {p : ℝ × ℝ}
    (hp : p ∈ D.intPts) : p ∈ frontier D.hull ↔ p ∈ D.bdry := by
  rw [(D.hull_closed hfin).frontier_eq]
  refine ⟨fun h => Classical.byContradiction fun hB => h.2 ?_,
    fun ⟨_, i, hi, h⟩ => ⟨subset_convexHull ℝ _ hp, ?_⟩⟩
  · obtain ⟨x, y, rfl, hxy⟩ := (D.mem_intPts _).mp hp
    have hall : ∀ i ∈ Finset.range (D.m + 1), 1 < D.phi i (pt x y) ∧ 1 < D.phiS i (pt x y) := by
      intro i hi
      have hi' : i ≤ D.m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 := D.corner hi' hxy
      have h2 := D.corner hi' (D.inI_reflect hxy)
      have e1 : D.phi i (pt x y) ≠ 1 := fun h => hB ⟨hp, i, hi', Or.inl h⟩
      have e2 : D.phiS i (pt x y) ≠ 1 := fun h => hB ⟨hp, i, hi', Or.inr h⟩
      rw [phi_pt] at e1 ⊢; rw [phiS_pt] at e2 ⊢
      exact ⟨by exact_mod_cast lt_of_le_of_ne h1 fun h => e1 (by rw [← h]; norm_num),
        by exact_mod_cast lt_of_le_of_ne h2 fun h => e2 (by rw [← h]; norm_num)⟩
    rw [mem_interior_iff_mem_nhds, D.hull_eq hm]
    refine Filter.mem_of_superset ((Filter.eventually_all_finset _).mpr fun i hi =>
      (continuousAt_const.eventually_lt (by unfold phi det2; fun_prop) (hall i hi).1).and
        (continuousAt_const.eventually_lt (by unfold phiS det2; fun_prop) (hall i hi).2))
      fun q hq => D.mem_hull_of hm q fun i hi => ?_
    have := hq i (Finset.mem_range.mpr (by omega)); exact ⟨this.1.le, this.2.le⟩
  · have hv : D.v (i + 1) ≠ 0 := fun h0 => by
      have := D.v_snd_pos (k := i + 1) (by omega) (by omega); simp [h0] at this
    rcases h with h | h
    · exact not_interior_of_tight _ _ _ _ p (pow_ne_zero _ (by norm_num)) hv
        (fun q hq => (D.phi_ge_hull hi hq).1) h
    · exact not_interior_of_tight _ _ _ _ p (pow_ne_zero _ (by norm_num)) hv
        (fun q hq => (D.phi_ge_hull hi hq).2) h

private theorem area (D : Data) (hm : 1 ≤ D.m) (hcop : Nat.Coprime D.a D.n)
    (hpos : 0 < volume D.hull) :
    (volume D.hull).toReal = D.n - ((∑ i ∈ Finset.range (D.m + 1), D.q i : ℤ) : ℝ) := by
  obtain ⟨hfin, hcard⟩ := D.intPts_ncard hcop
  have hint := D.interior_nonempty hfin hpos
  obtain ⟨hBfin, hBcard⟩ := D.bdry_ncard hm hint
  have hfr := (D.hull_closed hfin).frontier_eq
  have hfr' : frontier D.hull ∩ latticePoints = D.bdry := by
    ext p
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun hp => ⟨(D.frontier_iff hm hfin hp.1).mpr hp, hp.1.2⟩⟩
    have hpI := D.mem_intPts_of (hfr ▸ h1).1 h2
    exact (D.frontier_iff hm hfin hpI).mp h1
  have hin : interior D.hull ∩ latticePoints = D.intPts \ D.bdry := by
    ext p
    refine ⟨fun ⟨h1, h2⟩ => ⟨D.mem_intPts_of (interior_subset h1) h2, fun hB => ?_⟩,
      fun ⟨hpI, hB⟩ => ⟨Classical.byContradiction fun h => hB ?_, hpI.2⟩⟩
    · exact (hfr ▸ (D.frontier_iff hm hfin hB.1).mpr hB).2 h1
    · exact (D.frontier_iff hm hfin hpI).mp (hfr ▸ ⟨subset_convexHull ℝ _ hpI, h⟩)
  have hsub : D.bdry ⊆ D.intPts := fun p hp => hp.1
  have hpick := pick_prod D.intPts hfin (fun p hp => hp.2) hint
  rw [← hull, hfr', hin, Set.ncard_sdiff hsub hBfin, hcard, hBcard] at hpick
  have hle : 2 * (∑ i ∈ Finset.range (D.m + 1), D.lenN i) ≤ D.n - 1 := by
    rw [← hBcard, ← hcard]; exact Set.ncard_le_ncard hsub hfin
  have hs := congrArg (fun z : ℤ => (z : ℝ)) (D.sum_lenN hm)
  rw [hpick, Nat.cast_sub hle, Nat.cast_sub (by have := D.n_pos; omega : 1 ≤ D.n)]
  push_cast at hs ⊢
  rw [hs]; ring

end Data

/-! ### From the continued fraction of `n / a` to integer data -/

section

open GenContFract
open GenContFract (of)

private theorem pq_int (x : ℚ) (i : ℕ) :
    ((⌊partialQuotient x i⌋ : ℤ) : ℚ) = partialQuotient x i := by
  rcases i with _ | i
  · rw [(convergentVec_initial x).2.2.2]; simp
  · simp only [partialQuotient, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    cases h : (of x).partDens.get? i with
    | none => simp
    | some b => obtain ⟨z, rfl⟩ := exists_int_eq_of_partDen h; simp

private theorem not_term {x : ℚ} {m : ℕ} (hm : IsLeast {k | (of x).TerminatedAt k} m) {j : ℕ}
    (hj : j < m) : ¬(of x).TerminatedAt j := fun h => by have := hm.2 h; omega

private theorem pq_succ {x : ℚ} {m : ℕ} (hm : IsLeast {k | (of x).TerminatedAt k} m) {j : ℕ}
    (hj : j < m) : ∃ b, (of x).partDens.get? j = some b ∧ partialQuotient x (j + 1) = b := by
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp
    (mt terminatedAt_iff_partDen_none.mpr (not_term hm hj))
  exact ⟨b, hb, by simp [partialQuotient, hb]⟩

private theorem pq_ge_one {x : ℚ} (hx : 1 ≤ x) {m : ℕ} (hm : IsLeast {k | (of x).TerminatedAt k} m)
    {i : ℕ} (hi : i ≤ m) : 1 ≤ partialQuotient x i := by
  rcases i with _ | j
  · rw [(convergentVec_initial x).2.2.2]
    exact_mod_cast Int.le_floor.mpr (by simpa using hx)
  · obtain ⟨b, hb, hq⟩ := pq_succ hm (j := j) (by omega)
    rw [hq]; exact of_one_le_get?_partDen hb

private noncomputable def qz (x : ℚ) (i : ℕ) : ℤ := ⌊partialQuotient x i⌋

private theorem conv_eq (x : ℚ) {m : ℕ} (hm : IsLeast {k | (of x).TerminatedAt k} m) :
    ∀ k ≤ m, convergentVec x (k : ℤ) =
      (((cden (qz x) (k + 2) : ℤ) : ℝ), ((cnum (qz x) (k + 2) : ℤ) : ℝ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨-, -, h0, hq0⟩ := convergentVec_initial x
    have hqz0 : qz x 0 = ⌊x⌋ := by simp [qz, hq0]
    rcases k with _ | _ | j
    · simp [h0, cden, cnum, hqz0]
    · obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.mp (not_term hm (j := 0) (by omega))
      have hqz1 : (qz x 1 : ℚ) = gp.b := by
        rw [qz, pq_int]; simp [partialQuotient, partDen_eq_s_b hs]
      simp only [convergentVec, show ((0 + 1 : ℕ) : ℤ) = 1 by rfl]
      simp only [show (1 : ℤ) ≠ -2 by omega, show (1 : ℤ) ≠ -1 by omega, ↓reduceIte,
        Int.toNat_one, first_num_eq hs, first_den_eq hs, of_partNum_eq_one (partNum_eq_s_a hs),
        of_h_eq_floor, cden, cnum, mul_one, mul_zero, add_zero, zero_add, ← hqz1, hqz0]
      push_cast; ring_nf
    · obtain ⟨b, hb, hqb⟩ := pq_succ hm (j := j + 1) (by omega)
      have hqz : (b : ℝ) = ((qz x (j + 2) : ℤ) : ℝ) := by
        rw [show (qz x (j + 2) : ℝ) = ((qz x (j + 2) : ℚ) : ℝ) by push_cast; rfl, qz, pq_int, hqb]
      have e2 : convergentVec x ((j : ℤ) + 1) =
          (((cden (qz x) (j + 2 + 1) : ℤ) : ℝ), ((cnum (qz x) (j + 2 + 1) : ℤ) : ℝ)) := by
        rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring]
        exact ih _ (by omega) (by omega)
      change convergentVec x ((j + 2 : ℕ) : ℤ) =
        (((cden (qz x) (j + 2 + 2) : ℤ) : ℝ), ((cnum (qz x) (j + 2 + 2) : ℤ) : ℝ))
      rw [show ((j + 2 : ℕ) : ℤ) = (j : ℤ) + 2 by push_cast; ring,
        (convergentVec_recurrence x j hb).1, ih j (by omega) (by omega), e2,
        cden_add_two (qz x) (j + 2), cnum_add_two (qz x) (j + 2), hqz]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> push_cast <;> ring

private theorem terminal {a n m : ℕ} (ha : 1 ≤ a) (han : a < n) (hcop : Nat.Coprime a n)
    (hm : IsLeast {k | (of ((n : ℚ) / a)).TerminatedAt k} m) :
    cnum (qz ((n : ℚ) / a)) (m + 2) = n ∧ cden (qz ((n : ℚ) / a)) (m + 2) = a := by
  set x := (n : ℚ) / a with hx
  have hx1 : 1 ≤ x := by
    rw [hx, le_div_iff₀ (by exact_mod_cast (by omega : 0 < a)), one_mul]; exact_mod_cast han.le
  have hq1 : ∀ i ≤ m, 1 ≤ qz x i := fun i hi => by
    have h := pq_ge_one hx1 hm hi; rw [← pq_int] at h; exact_mod_cast h
  have hcv := conv_eq x hm m le_rfl
  simp only [convergentVec, show (m : ℤ) ≠ -2 by omega, show (m : ℤ) ≠ -1 by omega,
    ↓reduceIte, Int.toNat_natCast, Prod.mk.injEq] at hcv
  have hcor := of_correctness_of_terminatedAt hm.1
  rw [conv_eq_num_div_den, show (of x).nums m = (cnum (qz x) (m + 2) : ℚ) by
    exact_mod_cast hcv.2, show (of x).dens m = (cden (qz x) (m + 2) : ℚ) by
    exact_mod_cast hcv.1] at hcor
  have hsq : ((-1 : ℤ) ^ (m + 1)) * (-1) ^ (m + 1) = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨m + 1, rfl⟩
  have h := Rat.div_int_inj (a := n) (b := a) (c := cnum (qz x) (m + 2))
    (d := cden (qz x) (m + 2)) (by omega)
    (by linarith [cden_ge_one (qz x) m hq1 (m + 2) (by omega) le_rfl]) (by simpa using hcop.symm)
    (Int.isCoprime_iff_gcd_eq_one.mp ⟨(-1) ^ (m + 1) * cden (qz x) (m + 1),
      (-1) ^ (m + 1) * -cnum (qz x) (m + 1), by
        linear_combination (-1) ^ (m + 1) * det_succ (qz x) (m + 1) + hsq⟩)
    (by push_cast; exact hcor)
  exact ⟨h.1.symm, h.2.symm⟩

end

/-! ### Assembling the proof -/

private theorem main {a n m : ℕ} (ha : 1 ≤ a)
    (han : a < n) (hcop : Nat.Coprime a n)
    (hm : IsLeast {k | (GenContFract.of ((n : ℚ) / a)).TerminatedAt k} m)
    (hpos : 0 < volume (convexHull ℝ (interior (stdCleanParallelogram a n) ∩ latticePoints))) :
    let H := convexHull ℝ (interior (stdCleanParallelogram a n) ∩ latticePoints)
    let q := partialQuotient ((n : ℚ) / a)
    (Set.extremePoints ℝ H).ncard = (if 1 < q 0 then 2 * (m + 1) else 2 * m) ∧
      ((∑ i ∈ Finset.range (m + 1), q i : ℚ) : ℝ) =
        (volume (stdCleanParallelogram a n)).toReal - (volume H).toReal := by
  intro H q
  have hx1 : 1 < (n : ℚ) / a := by
    rw [lt_div_iff₀ (by exact_mod_cast (by omega : 0 < a)), one_mul]; exact_mod_cast han
  have hqi (i : ℕ) : q i = (qz ((n : ℚ) / a) i : ℚ) := (pq_int _ i).symm
  have hq1 : ∀ i ≤ m, 1 ≤ qz ((n : ℚ) / a) i := fun i hi => by
    have h := pq_ge_one hx1.le hm hi; rw [← pq_int] at h; exact_mod_cast h
  have hqm : 2 ≤ qz ((n : ℚ) / a) m := by
    have h := partialQuotient_last_ge_two ha han hm; rw [← pq_int] at h; exact_mod_cast h
  obtain ⟨hA, hB⟩ := terminal ha han hcop hm
  let D : Data := ⟨qz ((n : ℚ) / a), m, a, n, hq1, hqm, hB, hA⟩
  have hH : H = D.hull := rfl
  obtain ⟨p, hp⟩ := D.interior_nonempty (D.intPts_ncard hcop).1 hpos
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · -- for `m = 0` we have `a = 1`, and `H` lies on the line `x = 1`
    have ha1 : (D.a : ℝ) = 1 := by
      have : cden (qz ((n : ℚ) / a)) (0 + 2) = a := by rw [← hm0]; exact hB
      simp [cden] at this; exact_mod_cast this.symm
    have h1 := D.phi_ge_hull (i := 0) (by omega) (interior_subset hp)
    rw [D.phiS_eq, D.phi_zero, D.phi_zero] at h1
    simp only [Data.um, Prod.fst_sub, ha1] at h1
    exact (not_interior_of_tight D.hull _ (D.v 1) (Data.cc 0) p (by norm_num)
      (fun h0 => by simpa [Data.v, cnum] using congrArg Prod.snd h0)
      (fun r hr => (D.phi_ge_hull (i := 0) (by omega) hr).1)
      (show D.phi 0 p = 1 by rw [D.phi_zero]; linarith [h1.1, h1.2]) hp).elim
  refine ⟨?_, ?_⟩
  · rw [hH, D.ext_eq hm1, D.ncard_verts hm1, hqi 0]
    simp only [show (1 : ℚ) < (qz ((n : ℚ) / a) 0 : ℚ) ↔ 1 < qz ((n : ℚ) / a) 0 by norm_cast]
    rfl
  · rw [volume_P (by omega), ENNReal.toReal_natCast, hH, D.area hm1 hcop hpos]
    simp only [hqi]; push_cast; ring

end interiorHull_stdCleanParallelogram_vertices_area

/-- **Vertices and area of the interior hull of a standard clean parallelogram.** Let
$1 \le a < n$ with $\gcd(a, n) = 1$, let
$P_{a,n} = \{s (1, 0) + t (a, n) : 0 \le s \le 1,\ 0 \le t \le 1\}$, let
$n / a = [q_0; q_1, \dots, q_m]$ be the regular continued fraction of $n / a$, and let $H$ be the
convex hull of the lattice points in the interior of $P_{a,n}$. If $H$ has positive area, then
$H$ has $2(m + 1)$ vertices when $q_0 > 1$ and $2m$ vertices otherwise (that is, when $q_0 = 1$),
and $q_0 + q_1 + \dots + q_m = \mathrm{area}(P_{a,n}) - \mathrm{area}(H)$.

Source: Gabriel Khan, Mizan R. Khan, Riaz R. Khan, and Peng Zhao, *A Geometric Relationship
between Continued Fractions and Clean Lattice Parallelograms*, INTEGERS 26 (2026), Article A10,
Lemma 11 (`integers-2026-A10-lem-11`). -/
public theorem interiorHull_stdCleanParallelogram_vertices_area {a n m : ℕ} (ha : 1 ≤ a)
    (han : a < n) (hcop : Nat.Coprime a n)
    (hm : IsLeast {k | (GenContFract.of ((n : ℚ) / a)).TerminatedAt k} m)
    (hpos : 0 < volume (convexHull ℝ (interior (stdCleanParallelogram a n) ∩ latticePoints))) :
    let H := convexHull ℝ (interior (stdCleanParallelogram a n) ∩ latticePoints)
    let q := partialQuotient ((n : ℚ) / a)
    (Set.extremePoints ℝ H).ncard = (if 1 < q 0 then 2 * (m + 1) else 2 * m) ∧
      ((∑ i ∈ Finset.range (m + 1), q i : ℚ) : ℝ) =
        (volume (stdCleanParallelogram a n)).toReal - (volume H).toReal :=
  interiorHull_stdCleanParallelogram_vertices_area.main ha han hcop hm hpos

end MetaMathlibExt
