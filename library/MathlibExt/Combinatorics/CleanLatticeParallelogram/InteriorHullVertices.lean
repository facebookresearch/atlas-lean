/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import MathlibExt.Combinatorics.CleanLatticeParallelogram
import Mathlib.RingTheory.Coprime.Lemmas
import MathlibExt.Combinatorics.CleanLatticeParallelogram.InteriorPoints
import MathlibExt.Combinatorics.CleanLatticeParallelogramConvergentVecMemQuarters

/-!
# Vertices of the interior hull of a standard clean parallelogram

Let `1 ≤ a < n` be coprime natural numbers, let `n / a = [q_0; q_1, …, q_m]` with `m ≥ 2`, and
let `v_i = (B_i, A_i)` be its convergent vectors. `extremePoints_interiorHull_stdCleanParallelogram`
shows that the vertices of the convex hull of the lattice points in the interior of `P_{a,n}` are
`u_{-1} = (1, 1)`, the points `u_i = v_i + (1, 0)` for odd `i < m`, the points `v_i` for even
`i < m`, and the images of all of these under `p ↦ (a + 1, n) - p`.

## Proof outline

By `interior_stdCleanParallelogram_latticePoints`, the lattice points in the interior of
`P_{a,n}` are the integer points `(x, y)` with `0 < y < n` and `0 < n x - a y < n`. Write `A_i`,
`B_i` and `q_i` for the integer data of the convergents, and let `e_i` be `v_i` for even `i` and
`u_i` for odd `i`. For `-2 ≤ i < m` let `s_i(z)` be the coefficient of `v_i` when `z - (i mod 2, 0)`
is written in the unimodular basis `(v_i, v_{i+1})`.

* Every interior lattice point `z` satisfies `s_i(z) ≥ 1`: `s_i(z)` is an integer and `n s_i(z)`
  is positive, because the numbers `(-1)^j (n B_j - a A_j)` are nonnegative for `j ≤ m`.
* For `0 ≤ i < m`, the point `e_i` is the only interior lattice point with `s_{i-2} = s_i = 1`,
  and `u_{-1}` is the only one with `x + y = 2`. So these points, and by symmetry their
  reflections, are extreme points of the hull.
* An interior lattice point at height `y` with `A_i ≤ y ≤ A_{i+1}`, where `-1 ≤ i ≤ m - 2`, lies
  between the lines `s_i = 1` and `s_{i-1} = 1`, at heights where both lines carry segments joining
  claimed vertices (a segment can be a single point: for `n / a = 5 / 3`, the only claimed vertex
  on the line `s_{-2} = 1` is `(1, 1)`). For `A_{m-1} ≤ y ≤ n - A_{m-1}` the line
  `s_{m-2} = 1` and its reflection play this role, and the upper half follows by symmetry. So every
  interior lattice point lies in the hull of the claimed vertices.

The bound `2 A_{m-1} ≤ n` used in the last step comes from `convergentVec_mem_quarters`. The route
differs from the paper's, which shows that the polygon through the claimed vertices contains every
interior lattice point (with Lemma 9) and turns left at each vertex (with Lemma 10).

## References

* [G. Khan, M. R. Khan, R. R. Khan, and P. Zhao, *A Geometric Relationship between Continued
  Fractions and Clean Lattice Parallelograms* (Theorem 6, pp. 13–16)][khan2026clean],
  INTEGERS 26 (2026), Article A10.
-/

namespace MetaMathlibExt

namespace extremePoints_interiorHull_stdCleanParallelogram

/-- An integer point, as a point of the plane. -/
private def toPlane (z : ℤ × ℤ) : ℝ × ℝ := ((z.1 : ℝ), (z.2 : ℝ))

/-- If an affine function on `S` attains its minimum only at `e`, then `e` is an extreme point of
the hull of `S`. -/
private theorem extreme {S : Set (ℤ × ℤ)} {e : ℤ × ℤ} (he : e ∈ S) {φ : ℤ × ℤ → ℤ}
    {α β γ : ℤ} (hφ : ∀ z, φ z = α * z.1 + β * z.2 + γ) (h : ∀ z ∈ S, z ≠ e → φ e < φ z) :
    toPlane e ∈ Set.extremePoints ℝ (convexHull ℝ (toPlane '' S)) := by
  let f : ℝ × ℝ → ℝ := fun p => α * p.1 + β * p.2
  have hf (x y : ℝ × ℝ) (s t : ℝ) : f (s • x + t • y) = s * f x + t * f y := by
    simp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  let T : Set (ℝ × ℝ) := {p | p = toPlane e ∨ f (toPlane e) < f p}
  have hT : Convex ℝ T := by
    intro x hx y hy s t hs ht hst
    obtain rfl : s = 1 - t := by linarith
    have hlt {u v : ℝ × ℝ} (hu : u = toPlane e ∨ f (toPlane e) < f u) (hv : f (toPlane e) < f v)
        (ht' : 0 < t) : f (toPlane e) < f ((1 - t) • u + t • v) := by
      rw [hf]
      rcases hu with rfl | hu
      · nlinarith [mul_pos ht' (sub_pos.mpr hv)]
      · nlinarith [mul_pos ht' (sub_pos.mpr hv), mul_nonneg hs (sub_pos.mpr hu).le]
    rcases ht.eq_or_lt with rfl | ht'
    · simpa using hx
    rcases hy with rfl | hy
    · rcases hx with rfl | hx
      · left
        rw [← add_smul, sub_add_cancel, one_smul]
      · rcases hs.eq_or_lt with hs' | hs'
        · left
          obtain rfl : t = 1 := by linarith
          simp
        · right
          rw [hf]
          nlinarith [mul_pos hs' (sub_pos.mpr hx)]
    · exact Or.inr (hlt hx hy ht')
  have hsub : convexHull ℝ (toPlane '' S) ⊆ T := by
    refine convexHull_min ?_ hT
    rintro _ ⟨z, hz, rfl⟩
    by_cases hze : z = e
    · exact Or.inl (by rw [hze])
    · right
      have h' := h z hz hze
      rw [hφ, hφ] at h'
      have h'' : ((α * e.1 + β * e.2 : ℤ) : ℝ) < ((α * z.1 + β * z.2 : ℤ) : ℝ) := by
        exact_mod_cast (by linarith : α * e.1 + β * e.2 < α * z.1 + β * z.2)
      push_cast at h''
      simpa [f, toPlane] using h''
  refine mem_extremePoints.2 ⟨subset_convexHull ℝ _ ⟨e, he, rfl⟩, fun x₁ hx₁ x₂ hx₂ hx => ?_⟩
  obtain ⟨s, t, hs, ht, hst, hx⟩ := hx
  obtain rfl : s = 1 - t := by linarith
  have key : f (toPlane e) = (1 - t) * f x₁ + t * f x₂ := by rw [← hx, hf]
  rcases hsub hx₁ with h1 | h1 <;> rcases hsub hx₂ with h2 | h2
  · exact ⟨h1, h2⟩
  · exfalso
    rw [h1] at key
    nlinarith [mul_pos ht (sub_pos.mpr h2)]
  · exfalso
    rw [h2] at key
    nlinarith [mul_pos hs (sub_pos.mpr h1)]
  · exfalso
    nlinarith [mul_pos hs (sub_pos.mpr h1), mul_pos ht (sub_pos.mpr h2)]

/-- A segment whose endpoints bracket a height `k` has a point at height `k`. -/
private theorem exists_mem_segment_snd {e f : ℝ × ℝ} {k : ℝ} (hk : e.2 ≤ k ∧ k ≤ f.2) :
    ∃ l ∈ segment ℝ e f, l.2 = k := by
  rcases eq_or_lt_of_le (hk.1.trans hk.2) with h | h
  · exact ⟨e, left_mem_segment ℝ e f, by linarith [hk.1, hk.2]⟩
  · have hd : 0 < f.2 - e.2 := by linarith
    refine ⟨(1 - (k - e.2) / (f.2 - e.2)) • e + ((k - e.2) / (f.2 - e.2)) • f,
      ⟨_, _, ?_, ?_, by ring, rfl⟩, ?_⟩
    · rw [sub_nonneg, div_le_one hd]
      linarith
    · exact div_nonneg (by linarith) hd.le
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      ring

/-- A segment whose endpoints lie on a line lies on that line. -/
private theorem line_of_mem_segment {e f l : ℝ × ℝ} {α β γ : ℝ} (he : α * e.1 + β * e.2 = γ)
    (hf : α * f.1 + β * f.2 = γ) (hl : l ∈ segment ℝ e f) : α * l.1 + β * l.2 = γ := by
  obtain ⟨s, t, -, -, hst, rfl⟩ := hl
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination s * he + t * hf + γ * hst

/-- A point between two points of its height lies on the segment joining them. -/
private theorem mem_segment_of_snd_eq {l r p : ℝ × ℝ} (hl : l.2 = p.2) (hr : r.2 = p.2)
    (h₁ : l.1 ≤ p.1) (h₂ : p.1 ≤ r.1) : p ∈ segment ℝ l r := by
  have hp : p.1 ∈ segment ℝ l.1 r.1 := by
    rw [segment_eq_Icc (h₁.trans h₂)]
    exact ⟨h₁, h₂⟩
  have h' := Prod.image_mk_segment_left (𝕜 := ℝ) l.1 r.1 p.2
  rw [show l = (l.1, p.2) from Prod.ext rfl hl, show r = (r.1, p.2) from Prod.ext rfl hr]
  exact h' ▸ ⟨p.1, hp, rfl⟩

/-- A point on the nonnegative sides of two lines whose `x` coefficients have opposite signs lies
in the hull of two points on each line whose heights bracket its height. -/
private theorem between_real {e f g h p : ℝ × ℝ} {α β γ α' β' γ' : ℝ} (hα : 0 < α)
    (hα' : α' < 0) (he : α * e.1 + β * e.2 = γ) (hf : α * f.1 + β * f.2 = γ)
    (hp : γ ≤ α * p.1 + β * p.2) (hg : α' * g.1 + β' * g.2 = γ')
    (hh : α' * h.1 + β' * h.2 = γ') (hp' : γ' ≤ α' * p.1 + β' * p.2)
    (hef : e.2 ≤ p.2 ∧ p.2 ≤ f.2) (hgh : g.2 ≤ p.2 ∧ p.2 ≤ h.2) :
    p ∈ convexHull ℝ {e, f, g, h} := by
  obtain ⟨l, hl, hl₂⟩ := exists_mem_segment_snd hef
  obtain ⟨r, hr, hr₂⟩ := exists_mem_segment_snd hgh
  have hl₁ := line_of_mem_segment he hf hl
  have hr₁ := line_of_mem_segment hg hh hr
  rw [hl₂] at hl₁
  rw [hr₂] at hr₁
  have h₁ : l.1 ≤ p.1 := by nlinarith
  have h₂ : p.1 ≤ r.1 := by nlinarith
  have hlC : l ∈ convexHull ℝ {e, f, g, h} := segment_subset_convexHull (by simp) (by simp) hl
  have hrC : r ∈ convexHull ℝ {e, f, g, h} := segment_subset_convexHull (by simp) (by simp) hr
  exact (convex_convexHull ℝ _).segment_subset hlC hrC (mem_segment_of_snd_eq hl₂ hr₂ h₁ h₂)

/-- A lattice point with `1 ≤ φ` and `1 ≤ ψ`, where the `x` coefficients of `φ` and `ψ` have
opposite signs, lies in the hull of two points on each of the lines `φ = 1` and `ψ = 1` whose
heights bracket its height. -/
private theorem between {e f g h p : ℤ × ℤ} {φ ψ : ℤ × ℤ → ℤ} {α β γ α' β' γ' : ℤ}
    (hφ : ∀ z, φ z = α * z.1 + β * z.2 + γ) (hψ : ∀ z, ψ z = α' * z.1 + β' * z.2 + γ')
    (hαα' : α * α' < 0) (he : φ e = 1) (hf : φ f = 1) (hp : 1 ≤ φ p) (hg : ψ g = 1)
    (hh : ψ h = 1) (hp' : 1 ≤ ψ p) (hef : e.2 ≤ p.2 ∧ p.2 ≤ f.2)
    (hgh : g.2 ≤ p.2 ∧ p.2 ≤ h.2) :
    toPlane p ∈ convexHull ℝ {toPlane e, toPlane f, toPlane g, toPlane h} := by
  rw [hφ] at he hf hp
  rw [hψ] at hg hh hp'
  have cast_eq {u : ℤ × ℤ} {α β c : ℤ} (hu : α * u.1 + β * u.2 + c = 1) :
      (α : ℝ) * (toPlane u).1 + (β : ℝ) * (toPlane u).2 = 1 - c := by
    have : ((α * u.1 + β * u.2 + c : ℤ) : ℝ) = 1 := by exact_mod_cast hu
    push_cast at this
    simp only [toPlane]
    linarith
  have cast_le {u : ℤ × ℤ} {α β c : ℤ} (hu : 1 ≤ α * u.1 + β * u.2 + c) :
      1 - c ≤ (α : ℝ) * (toPlane u).1 + (β : ℝ) * (toPlane u).2 := by
    have : (1 : ℝ) ≤ ((α * u.1 + β * u.2 + c : ℤ) : ℝ) := by exact_mod_cast hu
    push_cast at this
    simp only [toPlane]
    linarith
  have hef' : (toPlane e).2 ≤ (toPlane p).2 ∧ (toPlane p).2 ≤ (toPlane f).2 := by
    simp only [toPlane]
    exact ⟨by exact_mod_cast hef.1, by exact_mod_cast hef.2⟩
  have hgh' : (toPlane g).2 ≤ (toPlane p).2 ∧ (toPlane p).2 ≤ (toPlane h).2 := by
    simp only [toPlane]
    exact ⟨by exact_mod_cast hgh.1, by exact_mod_cast hgh.2⟩
  rcases lt_or_gt_of_ne (show α ≠ 0 by rintro rfl; simp at hαα') with hα | hα
  · have hα' : 0 < α' := by nlinarith
    have hs : ({toPlane e, toPlane f, toPlane g, toPlane h} : Set (ℝ × ℝ)) =
        {toPlane g, toPlane h, toPlane e, toPlane f} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hs]
    exact between_real (by exact_mod_cast hα') (by exact_mod_cast hα) (cast_eq hg) (cast_eq hh)
      (cast_le hp') (cast_eq he) (cast_eq hf) (cast_le hp) hgh' hef'
  · have hα' : α' < 0 := by nlinarith
    exact between_real (by exact_mod_cast hα) (by exact_mod_cast hα') (cast_eq he) (cast_eq hf)
      (cast_le hp) (cast_eq hg) (cast_eq hh) (cast_le hp') hef' hgh'

/-- The hull of a set invariant under `t ↦ w - t` is invariant under it. -/
private theorem sub_mem_convexHull {T : Set (ℝ × ℝ)} (w : ℝ × ℝ) (hT : ∀ t ∈ T, w - t ∈ T)
    {q : ℝ × ℝ} (hq : q ∈ convexHull ℝ T) : w - q ∈ convexHull ℝ T := by
  let f : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := (AffineEquiv.constVSub ℝ w).toAffineMap
  have hf (x : ℝ × ℝ) : f x = w - x := rfl
  have hsub : convexHull ℝ T ⊆ f ⁻¹' convexHull ℝ T := by
    refine convexHull_min (fun t ht => ?_) ((convex_convexHull ℝ T).affine_preimage f)
    rw [Set.mem_preimage, hf]
    exact subset_convexHull ℝ T (hT t ht)
  simpa only [Set.mem_preimage, hf] using hsub hq

/-- Twice the height of the convergent vector `v_i` is at most `n` for `0 ≤ i < m`, as `v_i` or
`v_i + (1, 0)` lies in the lower half of `P_{a,n}` (`convergentVec_mem_quarters`). -/
private theorem two_mul_snd_le {a n m : ℕ} (ha : 1 ≤ a) (han : a < n) (hcop : Nat.Coprime a n)
    (hm : IsLeast {k | (GenContFract.of ((n : ℚ) / a)).TerminatedAt k} m) {i : ℕ} (him : i < m) :
    2 * (convergentVec ((n : ℚ) / a) i).2 ≤ n := by
  have hn : (0 : ℝ) ≤ n := by positivity
  obtain ⟨heven, hodd⟩ := convergentVec_mem_quarters ha han hcop hm him
  rcases Nat.even_or_odd i with hi | hi
  · obtain ⟨s, t, -, -, -, ht, hv⟩ := (heven hi).1
    have h := congrArg Prod.snd hv
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add] at h
    rw [h]
    nlinarith
  · obtain ⟨p, ⟨s, t, -, -, -, ht, rfl⟩, hv⟩ := (hodd hi).1
    have h := congrArg Prod.snd hv
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add, add_zero] at h
    rw [← h]
    nlinarith

/-- One step of the recurrence for convergent vectors, with a positive integral partial
quotient. -/
private theorem step {x : ℚ} (hx : 1 ≤ x) {m : ℕ}
    (hm : IsLeast {k | (GenContFract.of x).TerminatedAt k} m) (j : ℕ) (hj : j ≤ m) :
    ∃ Q : ℤ, 1 ≤ Q ∧
      convergentVec x j =
        convergentVec x ((j : ℤ) - 2) + (Q : ℝ) • convergentVec x ((j : ℤ) - 1) := by
  obtain ⟨h₂, h₁, h₀, -⟩ := convergentVec_initial x
  cases j with
  | zero =>
    refine ⟨⌊x⌋, Int.le_floor.mpr (by exact_mod_cast hx), ?_⟩
    simp [h₂, h₁, h₀]
  | succ k =>
    have hk : ¬(GenContFract.of x).TerminatedAt k := fun h => by
      have := hm.2 h
      omega
    obtain ⟨b, hb⟩ :=
      Option.ne_none_iff_exists'.mp (mt GenContFract.terminatedAt_iff_partDen_none.mpr hk)
    obtain ⟨Q, rfl⟩ := GenContFract.exists_int_eq_of_partDen hb
    have hQ : (1 : ℚ) ≤ Q := GenContFract.of_one_le_get?_partDen hb
    refine ⟨Q, by exact_mod_cast hQ, ?_⟩
    cases k with
    | zero =>
      obtain ⟨gp, hs, hgb⟩ := GenContFract.exists_s_b_of_partDen hb
      have ha := GenContFract.of_partNum_eq_one (GenContFract.partNum_eq_s_a hs)
      norm_num [convergentVec, GenContFract.first_num_eq hs, GenContFract.first_den_eq hs, ha,
        hgb, GenContFract.of_h_eq_floor, Prod.ext_iff]
      ring
    | succ l =>
      have hv := (convergentVec_recurrence x l hb).1
      have e : ((l + 1 + 1 : ℕ) : ℤ) = (l : ℤ) + 2 := by push_cast; ring
      rw [e, show (l : ℤ) + 2 - 2 = l by ring, show (l : ℤ) + 2 - 1 = l + 1 by ring]
      simpa using hv

/-- Integer data of a regular continued fraction, indexed from `-2`: numerators `A`,
denominators `B` and partial quotients `q` of the convergents, up to the index `m`. -/
private structure CFData (A B q : ℤ → ℤ) (m : ℤ) : Prop where
  A_neg_two : A (-2) = 0
  A_neg_one : A (-1) = 1
  B_neg_two : B (-2) = 1
  B_neg_one : B (-1) = 0
  recur : ∀ i : ℤ, 0 ≤ i → i ≤ m →
    1 ≤ q i ∧ A i = q i * A (i - 1) + A (i - 2) ∧ B i = q i * B (i - 1) + B (i - 2)

private theorem CFData.rec2 {A B q : ℤ → ℤ} {m : ℤ} (D : CFData A B q m) {i : ℤ}
    (hi : -2 ≤ i) (him : i ≤ m - 2) :
    1 ≤ q (i + 2) ∧ A (i + 2) = q (i + 2) * A (i + 1) + A i ∧
      B (i + 2) = q (i + 2) * B (i + 1) + B i := by
  simpa only [show i + 2 - 1 = i + 1 by ring, show i + 2 - 2 = i by ring] using
    D.recur (i + 2) (by omega) (by omega)

/-- The determinant identity `B_i A_{i+1} - A_i B_{i+1} = (-1)^i`. -/
private theorem CFData.det {A B q : ℤ → ℤ} {m : ℤ} (D : CFData A B q m) {i : ℤ}
    (hi : -2 ≤ i) (him : i ≤ m - 1) :
    B i * A (i + 1) - A i * B (i + 1) = 1 - 2 * (i % 2) := by
  induction i, hi using Int.leInduction with
  | base => norm_num [D.A_neg_two, D.A_neg_one, D.B_neg_two, D.B_neg_one]
  | succ i hi ih =>
    obtain ⟨-, hA, hB⟩ := D.rec2 hi (by omega)
    have ih := ih (by omega)
    rw [show i + 1 + 1 = i + 2 by ring, hA, hB, show (i + 1) % 2 = 1 - i % 2 by omega]
    linear_combination -ih

/-- The numerators are nonnegative and nondecreasing, and positive from index `-1` on. The
denominators are nonnegative, no two consecutive ones are both zero, and they are positive from
index `0` on. -/
private theorem CFData.growth {A B q : ℤ → ℤ} {m : ℤ} (D : CFData A B q m) {i : ℤ}
    (hi : -1 ≤ i) (him : i ≤ m) :
    0 ≤ A (i - 1) ∧ A (i - 1) ≤ A i ∧ 1 ≤ A i ∧ 0 ≤ B (i - 1) ∧ 0 ≤ B i ∧
      1 ≤ B (i - 1) + B i ∧ (0 ≤ i → 1 ≤ B i) := by
  induction i, hi using Int.leInduction with
  | base => norm_num [D.A_neg_two, D.A_neg_one, D.B_neg_two, D.B_neg_one]
  | succ i hi ih =>
    obtain ⟨hq, hA, hB⟩ := D.recur (i + 1) (by omega) him
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := ih (by omega)
    rw [show i + 1 - 1 = i by ring, show i + 1 - 2 = i - 1 by ring] at hA hB
    rw [show i + 1 - 1 = i by ring]
    refine ⟨by omega, ?_, ?_, by omega, ?_, ?_, fun _ => ?_⟩ <;> nlinarith

/-- The integer data of the continued fraction of `n / a`. -/
private theorem cf_data {a n m : ℕ} (ha : 1 ≤ a) (han : a < n) (hcop : Nat.Coprime a n)
    (hm : IsLeast {k | (GenContFract.of ((n : ℚ) / a)).TerminatedAt k} m) :
    ∃ A B q : ℤ → ℤ, CFData A B q m ∧
      (∀ i : ℤ, -2 ≤ i → i ≤ m → convergentVec ((n : ℚ) / a) i = toPlane (B i, A i)) ∧
      A m = n ∧ B m = a := by
  set x : ℚ := (n : ℚ) / a with hxdef
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hx : 1 ≤ x := by
    rw [hxdef, le_div_iff₀ ha', one_mul]
    exact_mod_cast han.le
  have hst := step hx hm
  obtain ⟨h₂, h₁, -, -⟩ := convergentVec_initial x
  have hint : ∀ i : ℤ, -1 ≤ i → i ≤ m →
      (∃ z : ℤ × ℤ, convergentVec x (i - 1) = toPlane z) ∧
        ∃ z : ℤ × ℤ, convergentVec x i = toPlane z := by
    intro i hi
    induction i, hi using Int.leInduction with
    | base =>
      intro _
      refine ⟨⟨(1, 0), ?_⟩, ⟨(0, 1), ?_⟩⟩
      · rw [show (-1 : ℤ) - 1 = -2 by norm_num, h₂]
        simp [toPlane]
      · rw [h₁]
        simp [toPlane]
    | succ i hi ih =>
      intro him
      obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := ih (by omega)
      refine ⟨⟨z₂, by rwa [show i + 1 - 1 = i by ring]⟩, ?_⟩
      obtain ⟨Q, -, hQ⟩ := hst (i + 1).toNat (by omega)
      rw [show (((i + 1).toNat : ℕ) : ℤ) = i + 1 by omega, show i + 1 - 2 = i - 1 by ring,
        show i + 1 - 1 = i by ring] at hQ
      refine ⟨z₁ + Q • z₂, ?_⟩
      rw [hQ, hz₁, hz₂]
      ext <;> simp [toPlane]
  have hint' : ∀ i : ℤ, -2 ≤ i → i ≤ m → ∃ z : ℤ × ℤ, convergentVec x i = toPlane z := by
    intro i hi him
    rcases eq_or_lt_of_le hi with rfl | hi
    · simpa using (hint (-1) le_rfl (by omega)).1
    · exact (hint i (by omega) him).2
  choose! z hz using hint'
  have hst' : ∀ i : ℤ, 0 ≤ i → i ≤ m → ∃ Q : ℤ, 1 ≤ Q ∧
      convergentVec x i = convergentVec x (i - 2) + (Q : ℝ) • convergentVec x (i - 1) := by
    intro i hi him
    obtain ⟨Q, h1, h3⟩ := hst i.toNat (by omega)
    rw [Int.toNat_of_nonneg hi] at h3
    exact ⟨Q, h1, h3⟩
  choose! q hq using hst'
  have hz₂ := hz (-2) le_rfl (by omega)
  have hz₁ := hz (-1) (by norm_num) (by omega)
  rw [h₂] at hz₂
  rw [h₁] at hz₁
  simp only [toPlane, Prod.ext_iff] at hz₂ hz₁
  have D : CFData (fun i => (z i).2) (fun i => (z i).1) q m := by
    refine ⟨by exact_mod_cast hz₂.2.symm, by exact_mod_cast hz₁.2.symm,
      by exact_mod_cast hz₂.1.symm, by exact_mod_cast hz₁.1.symm, fun i hi him => ?_⟩
    obtain ⟨h1, h3⟩ := hq i hi him
    rw [hz i (by omega) him, hz (i - 2) (by omega) (by omega),
      hz (i - 1) (by omega) (by omega)] at h3
    simp only [toPlane, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at h3
    refine ⟨h1, ?_, ?_⟩
    · have : ((z i).2 : ℝ) = (q i : ℝ) * (z (i - 1)).2 + (z (i - 2)).2 := by linarith [h3.2]
      exact_mod_cast this
    · have : ((z i).1 : ℝ) = (q i : ℝ) * (z (i - 1)).1 + (z (i - 2)).1 := by linarith [h3.1]
      exact_mod_cast this
  refine ⟨fun i => (z i).2, fun i => (z i).1, q, D, fun i hi him => hz i hi him, ?_⟩
  -- The last convergent is `n / a` in lowest terms.
  have hB : 1 ≤ (z m).1 := (D.growth (i := m) (by omega) le_rfl).2.2.2.2.2.2 (by omega)
  have hdet := D.det (i := m - 1) (by omega) (by omega)
  simp only [show (m : ℤ) - 1 + 1 = m by ring] at hdet
  have hconv := GenContFract.of_correctness_of_terminatedAt hm.1
  rw [GenContFract.conv_eq_num_div_den] at hconv
  have hvm := hz m (by omega) le_rfl
  simp only [convergentVec, show (m : ℤ) ≠ -2 by omega, show (m : ℤ) ≠ -1 by omega,
    ite_false, Int.toNat_natCast, toPlane, Prod.ext_iff] at hvm
  have hden : (GenContFract.of x).dens m = (z m).1 := by exact_mod_cast hvm.1
  have hnum : (GenContFract.of x).nums m = (z m).2 := by exact_mod_cast hvm.2
  rw [hden, hnum, hxdef] at hconv
  have hBq : ((z m).1 : ℚ) ≠ 0 := by exact_mod_cast (show (z m).1 ≠ 0 by omega)
  have hcross : (n : ℤ) * (z m).1 = a * (z m).2 := by
    field_simp at hconv
    exact_mod_cast hconv
  have hcop' : IsCoprime (a : ℤ) n := Nat.isCoprime_iff_coprime.mpr hcop
  have hcopAB : IsCoprime (z m).1 (z m).2 := by
    rcases Int.emod_two_eq_zero_or_one ((m : ℤ) - 1) with h | h <;> rw [h] at hdet
    · exact ⟨-(z (m - 1)).2, (z (m - 1)).1, by linear_combination hdet⟩
    · exact ⟨(z (m - 1)).2, -(z (m - 1)).1, by linear_combination -hdet⟩
  have h1 : (a : ℤ) ∣ (z m).1 := hcop'.dvd_of_dvd_mul_left ⟨(z m).2, hcross⟩
  have h2 : (z m).1 ∣ a := hcopAB.dvd_of_dvd_mul_right ⟨n, by rw [← hcross]; ring⟩
  have hBa : (z m).1 = a := Int.dvd_antisymm (by omega) (by omega) h2 h1
  refine ⟨?_, hBa⟩
  rw [hBa] at hcross
  have ha0 : (a : ℤ) ≠ 0 := by omega
  exact (mul_left_cancel₀ ha0 (by rw [← hcross]; ring)).symm

/-- The integer points `(x, y)` in the interior of `P_{a,n}`. -/
private def interiorPts (a n : ℕ) : Set (ℤ × ℤ) :=
  {z | 0 < z.2 ∧ z.2 < n ∧ 0 < (n : ℤ) * z.1 - a * z.2 ∧ (n : ℤ) * z.1 - a * z.2 < n}

/-- The point reflection `z ↦ (a + 1, n) - z`. -/
private def antipode (a n : ℕ) (z : ℤ × ℤ) : ℤ × ℤ := ((a : ℤ) + 1 - z.1, (n : ℤ) - z.2)

/-- The vertex `v_i` for even `i` and `v_i + (1, 0)` for odd `i`. -/
private def vtx (A B : ℤ → ℤ) (i : ℤ) : ℤ × ℤ := (B i + i % 2, A i)

/-- The coefficient of `v_i` when `z - (i mod 2, 0)` is written in the basis `(v_i, v_{i+1})`. -/
private def coord (A B : ℤ → ℤ) (i : ℤ) (z : ℤ × ℤ) : ℤ :=
  (1 - 2 * (i % 2)) * ((z.1 - i % 2) * A (i + 1) - z.2 * B (i + 1))

/-- The quantity `(-1)^j (n B_j - a A_j)`, positive for `-1 ≤ j < m` and zero at `j = m`. -/
private def gap (A B : ℤ → ℤ) (a n : ℕ) (j : ℤ) : ℤ := (1 - 2 * (j % 2)) * (n * B j - a * A j)

private theorem coord_eq (A B : ℤ → ℤ) (i : ℤ) (z : ℤ × ℤ) :
    coord A B i z = (1 - 2 * (i % 2)) * A (i + 1) * z.1 + -((1 - 2 * (i % 2)) * B (i + 1)) * z.2 +
      -((1 - 2 * (i % 2)) * (i % 2) * A (i + 1)) := by
  unfold coord
  ring

private theorem antipode_mem {a n : ℕ} {z : ℤ × ℤ} (hz : z ∈ interiorPts a n) :
    antipode a n z ∈ interiorPts a n := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [antipode] <;> linarith

private theorem antipode_antipode (a n : ℕ) (z : ℤ × ℤ) : antipode a n (antipode a n z) = z := by
  simp [antipode]

private theorem one_le_fst {a n : ℕ} {z : ℤ × ℤ} (hz : z ∈ interiorPts a n) : 1 ≤ z.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  by_contra! h
  have : (n : ℤ) * z.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  have : 0 ≤ (a : ℤ) * z.2 := mul_nonneg (by positivity) h1.le
  linarith

private theorem gap_rec {A B q : ℤ → ℤ} {m : ℤ} (D : CFData A B q m) (a n : ℕ) {i : ℤ}
    (hi : 0 ≤ i) (him : i ≤ m) :
    gap A B a n (i - 2) = q i * gap A B a n (i - 1) + gap A B a n i := by
  obtain ⟨-, hA, hB⟩ := D.recur i hi him
  unfold gap
  rw [show (i - 2) % 2 = i % 2 by omega, show (i - 1) % 2 = 1 - i % 2 by omega, hA, hB]
  ring

/-- The identity `A_{j+1} g_j + A_j g_{j+1} = n` for `g = gap A B a n`. -/
private theorem gap_key {A B q : ℤ → ℤ} {m : ℤ} (D : CFData A B q m) (a n : ℕ) {j : ℤ}
    (hj : -2 ≤ j) (hjm : j ≤ m - 1) :
    A (j + 1) * gap A B a n j + A j * gap A B a n (j + 1) = n := by
  have hdet := D.det hj hjm
  unfold gap
  rw [show (j + 1) % 2 = 1 - j % 2 by omega]
  rcases Int.emod_two_eq_zero_or_one j with h | h <;> rw [h] at hdet ⊢
  · linear_combination (n : ℤ) * hdet
  · linear_combination -(n : ℤ) * hdet

/-- `g_j > 0` and `g_{j+1} ≥ 0` for `-1 ≤ j ≤ m - 1`, where `g = gap A B a n`. -/
private theorem gap_pos {A B q : ℤ → ℤ} {m : ℤ} (D : CFData A B q m) {a n : ℕ}
    (hAm : A m = n) (hBm : B m = a) {j : ℤ} (hjm : j ≤ m - 1) (hj : -1 ≤ j) :
    0 < gap A B a n j ∧ 0 ≤ gap A B a n (j + 1) := by
  induction j, hjm using Int.leInductionDown with
  | base =>
    have hdet := D.det (i := m - 1) (by omega) le_rfl
    rw [show m - 1 + 1 = m by ring, hAm, hBm] at hdet
    unfold gap
    rw [show m - 1 + 1 = m by ring, hAm, hBm]
    constructor
    · rw [show (n : ℤ) * B (m - 1) - a * A (m - 1) = 1 - 2 * ((m - 1) % 2) by
        linear_combination hdet]
      rcases Int.emod_two_eq_zero_or_one (m - 1) with h | h <;> rw [h] <;> norm_num
    · simp [mul_comm]
  | pred j hjm ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hq := (D.recur (j + 1) (by omega) (by omega)).1
    have hr := gap_rec D a n (i := j + 1) (by omega) (by omega)
    rw [show j + 1 - 2 = j - 1 by ring, show j + 1 - 1 = j by ring] at hr
    rw [show j - 1 + 1 = j by ring, hr]
    exact ⟨by nlinarith, h1.le⟩

/-- Integer facts about the convergent data of `n / a`. -/
private structure Facts (A B q : ℤ → ℤ) (a n : ℕ) (m : ℤ) : Prop where
  data : CFData A B q m
  A_last : A m = n
  B_last : B m = a
  two_mul_le : 2 * A (m - 1) ≤ n
  two_le : 2 ≤ m
  one_le_a : 1 ≤ a
  a_lt : a < n

private theorem Facts.gap_lt {A B q : ℤ → ℤ} {a n : ℕ} {m : ℤ} (F : Facts A B q a n m) {j : ℤ}
    (hj : -1 ≤ j) (hjm : j ≤ m - 1) : gap A B a n j < n ∧ A j < n := by
  have D := F.data
  have hpos (k : ℤ) (hk : -1 ≤ k) (hkm : k ≤ m - 1) := gap_pos D F.A_last F.B_last hkm hk
  have hA (k : ℤ) (hk : -1 ≤ k) (hkm : k ≤ m) := (D.growth hk hkm).2.2.1
  constructor
  · rcases lt_or_eq_of_le hjm with h | rfl
    · have hk := gap_key D a n (by omega : -2 ≤ j) (by omega : j ≤ m - 1)
      have := (hpos j hj (by omega)).1
      have := (hpos (j + 1) (by omega) (by omega)).1
      have := hA j hj (by omega)
      have := hA (j + 1) (by omega) (by omega)
      nlinarith
    · have hdet := D.det (i := m - 1) (by omega) le_rfl
      rw [show m - 1 + 1 = m by ring, F.A_last, F.B_last] at hdet
      unfold gap
      rw [show (n : ℤ) * B (m - 1) - a * A (m - 1) = 1 - 2 * ((m - 1) % 2) by
        linear_combination hdet]
      have := F.a_lt
      have := F.one_le_a
      rcases Int.emod_two_eq_zero_or_one (m - 1) with h | h <;> rw [h] <;> omega
  · rcases eq_or_lt_of_le hj with rfl | h
    · rw [D.A_neg_one]
      have := F.one_le_a
      have := F.a_lt
      omega
    · have hk := gap_key D a n (by omega : -2 ≤ j - 1) (by omega : j - 1 ≤ m - 1)
      rw [show j - 1 + 1 = j by ring] at hk
      have := (hpos (j - 1) (by omega) (by omega)).1
      have := (hpos j hj hjm).1
      have := hA (j - 1) (by omega) (by omega)
      have := hA j hj (by omega)
      nlinarith

/-- Every interior lattice point `z` satisfies `1 ≤ coord A B i z` for `-2 ≤ i ≤ m - 1`. -/
private theorem Facts.one_le_coord {A B q : ℤ → ℤ} {a n : ℕ} {m : ℤ} (F : Facts A B q a n m)
    {z : ℤ × ℤ} (hz : z ∈ interiorPts a n) {i : ℤ} (hi : -2 ≤ i) (him : i ≤ m - 1) :
    1 ≤ coord A B i z := by
  have D := F.data
  have h2m := F.two_le
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have hA : 1 ≤ A (i + 1) := (D.growth (i := i + 1) (by omega) (by omega)).2.2.1
  have hδ : 0 ≤ gap A B a n (i + 1) := by
    rcases eq_or_lt_of_le hi with rfl | hi'
    · have := (gap_pos D F.A_last F.B_last (j := -1) (by omega) le_rfl).1
      norm_num at this ⊢
      exact this.le
    · exact (gap_pos D F.A_last F.B_last (j := i) him (by omega)).2
  unfold gap at hδ
  rw [show (i + 1) % 2 = 1 - i % 2 by omega] at hδ
  have hn : (0 : ℤ) < n := by omega
  suffices 0 < coord A B i z by omega
  unfold coord
  rcases Int.emod_two_eq_zero_or_one i with h | h <;> rw [h] at hδ ⊢
  · have key : (n : ℤ) * ((1 - 2 * 0) * ((z.1 - 0) * A (i + 1) - z.2 * B (i + 1))) =
        ((n : ℤ) * z.1 - a * z.2) * A (i + 1) +
          z.2 * ((1 - 2 * (1 - 0)) * (n * B (i + 1) - a * A (i + 1))) := by ring
    have : 0 < (n : ℤ) * ((1 - 2 * 0) * ((z.1 - 0) * A (i + 1) - z.2 * B (i + 1))) := by
      rw [key]
      nlinarith [mul_pos h3 (show (0 : ℤ) < A (i + 1) by omega), mul_nonneg h1.le hδ]
    exact pos_of_mul_pos_right this hn.le
  · have key : (n : ℤ) * ((1 - 2 * 1) * ((z.1 - 1) * A (i + 1) - z.2 * B (i + 1))) =
        ((n : ℤ) - (n * z.1 - a * z.2)) * A (i + 1) +
          z.2 * ((1 - 2 * (1 - 1)) * (n * B (i + 1) - a * A (i + 1))) := by ring
    have : 0 < (n : ℤ) * ((1 - 2 * 1) * ((z.1 - 1) * A (i + 1) - z.2 * B (i + 1))) := by
      rw [key]
      nlinarith [mul_pos (show (0 : ℤ) < n - (n * z.1 - a * z.2) by omega)
        (show (0 : ℤ) < A (i + 1) by omega), mul_nonneg h1.le hδ]
    exact pos_of_mul_pos_right this hn.le

private theorem coord_self {A B q : ℤ → ℤ} {m : ℤ} (D : CFData A B q m) {i : ℤ} (hi : -2 ≤ i)
    (him : i ≤ m - 1) : coord A B i (vtx A B i) = 1 := by
  have hdet := D.det hi him
  unfold coord vtx
  rcases Int.emod_two_eq_zero_or_one i with h | h <;> rw [h] at hdet ⊢
  · linear_combination hdet
  · linear_combination -hdet

private theorem coord_add_two {A B q : ℤ → ℤ} {m : ℤ} (D : CFData A B q m) {i : ℤ} (hi : -2 ≤ i)
    (him : i ≤ m - 2) : coord A B i (vtx A B (i + 2)) = 1 := by
  have hdet := D.det hi (by omega)
  obtain ⟨-, hA, hB⟩ := D.rec2 hi him
  unfold coord vtx
  rw [show (i + 2) % 2 = i % 2 by omega, hA, hB]
  rcases Int.emod_two_eq_zero_or_one i with h | h <;> rw [h] at hdet ⊢
  · linear_combination hdet
  · linear_combination -hdet

private theorem Facts.coord_mid {A B q : ℤ → ℤ} {a n : ℕ} {m : ℤ} (F : Facts A B q a n m) :
    coord A B (m - 2) (antipode a n (vtx A B (m - 1))) = 1 := by
  have hdet := F.data.det (i := m - 1) (by linarith [F.two_le]) le_rfl
  rw [show m - 1 + 1 = m by ring, F.A_last, F.B_last] at hdet
  unfold coord antipode vtx
  rw [show m - 2 + 1 = m - 1 by ring, show (m - 2) % 2 = 1 - (m - 1) % 2 by omega]
  rcases Int.emod_two_eq_zero_or_one (m - 1) with h | h <;> rw [h] at hdet ⊢
  · linear_combination hdet
  · linear_combination -hdet

private theorem coord_neg_two {A B q : ℤ → ℤ} {m : ℤ} (D : CFData A B q m) :
    coord A B (-2) (vtx A B (-1)) = 1 := by
  unfold coord vtx
  norm_num [D.A_neg_one, D.B_neg_one]

private theorem Facts.vtx_mem {A B q : ℤ → ℤ} {a n : ℕ} {m : ℤ} (F : Facts A B q a n m) {i : ℤ}
    (hi : -1 ≤ i) (him : i ≤ m - 1) : vtx A B i ∈ interiorPts a n := by
  have D := F.data
  have hpos := (gap_pos D F.A_last F.B_last him hi).1
  obtain ⟨hlt, hAn⟩ := F.gap_lt hi him
  have hA := (D.growth hi (by omega)).2.2.1
  unfold gap at hpos hlt
  refine ⟨hA, hAn, ?_, ?_⟩ <;> simp only [vtx] <;>
    rcases Int.emod_two_eq_zero_or_one i with h | h <;> rw [h] at hpos hlt ⊢ <;> linarith

private theorem eq_zero_of_two_lines {d₁ d₂ a₁ b₁ a₂ b₂ : ℤ} (h₁ : d₁ * a₁ = d₂ * b₁)
    (h₂ : d₁ * a₂ = d₂ * b₂) (hdet : b₁ * a₂ - a₁ * b₂ ≠ 0) : d₁ = 0 ∧ d₂ = 0 := by
  constructor
  · have : d₁ * (b₁ * a₂ - a₁ * b₂) = 0 := by linear_combination b₁ * h₂ - b₂ * h₁
    exact (mul_eq_zero.mp this).resolve_right hdet
  · have : d₂ * (b₁ * a₂ - a₁ * b₂) = 0 := by linear_combination a₁ * h₂ - a₂ * h₁
    exact (mul_eq_zero.mp this).resolve_right hdet

/-- The two supporting lines through a vertex meet only at that vertex. -/
private theorem eq_vtx {A B q : ℤ → ℤ} {m : ℤ} (D : CFData A B q m) {i : ℤ} (hi : 0 ≤ i)
    (him : i ≤ m - 1) {z : ℤ × ℤ} (h₁ : coord A B (i - 2) z = 1) (h₂ : coord A B i z = 1) :
    z = vtx A B i := by
  have e₁ := coord_add_two D (i := i - 2) (by omega) (by omega)
  have e₂ := coord_self D (i := i) (by omega) him
  rw [show i - 2 + 2 = i by ring] at e₁
  rw [coord_eq] at h₁ h₂ e₁ e₂
  rw [show i - 2 + 1 = i - 1 by ring] at h₁ e₁
  have hdet := D.det (i := i - 1) (by omega) (by omega)
  obtain ⟨hq, hA, hB⟩ := D.rec2 (i := i - 1) (by omega) (by omega)
  rw [show i - 1 + 2 = i + 1 by ring, show i - 1 + 1 = i by ring] at hA hB
  rw [show i - 1 + 2 = i + 1 by ring] at hq
  rw [show i - 1 + 1 = i by ring] at hdet
  have hσ₁ : (1 - 2 * ((i - 2) % 2)) ≠ 0 := by omega
  have hσ₂ : (1 - 2 * (i % 2)) ≠ 0 := by omega
  have l₁ : (z.1 - (vtx A B i).1) * A (i - 1) = (z.2 - (vtx A B i).2) * B (i - 1) := by
    have : (1 - 2 * ((i - 2) % 2)) *
        ((z.1 - (vtx A B i).1) * A (i - 1) - (z.2 - (vtx A B i).2) * B (i - 1)) = 0 := by
      linear_combination h₁ - e₁
    linarith [(mul_eq_zero.mp this).resolve_left hσ₁]
  have l₂ : (z.1 - (vtx A B i).1) * A (i + 1) = (z.2 - (vtx A B i).2) * B (i + 1) := by
    have : (1 - 2 * (i % 2)) *
        ((z.1 - (vtx A B i).1) * A (i + 1) - (z.2 - (vtx A B i).2) * B (i + 1)) = 0 := by
      linear_combination h₂ - e₂
    linarith [(mul_eq_zero.mp this).resolve_left hσ₂]
  have hne : B (i - 1) * A (i + 1) - A (i - 1) * B (i + 1) ≠ 0 := by
    rw [hA, hB]
    have : B (i - 1) * (q (i + 1) * A i + A (i - 1)) - A (i - 1) * (q (i + 1) * B i + B (i - 1)) =
        q (i + 1) * (B (i - 1) * A i - A (i - 1) * B i) := by ring
    rw [this, hdet]
    exact mul_ne_zero (by omega) (by omega)
  obtain ⟨d₁, d₂⟩ := eq_zero_of_two_lines l₁ l₂ hne
  exact Prod.ext (by linarith) (by linarith)

/-- The lattice points in the interior of `P_{a,n}` are the integer points `(x, y)` with
`0 < y < n` and `0 < n x - a y < n`; this reads `interior_stdCleanParallelogram_latticePoints`
in coordinates. -/
private theorem interior_inter {a n : ℕ} (ha : 1 ≤ a) (han : a < n) (hcop : Nat.Coprime a n) :
    interior (stdCleanParallelogram a n) ∩ latticePoints = toPlane '' interiorPts a n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- The abscissa of the interior lattice point at height `k` is `⌈k a / n⌉`.
  have abscissa (k : ℕ) :
      Int.fract ((k : ℝ) * (n - a) / n) + (k : ℝ) * a / n = (⌈(k : ℝ) * a / n⌉ : ℤ) := by
    have hshift : (k : ℝ) * (n - a) / n = (k : ℝ) + -((k : ℝ) * a / n) := by
      field_simp
      ring
    rw [hshift, Int.fract_natCast_add, Int.fract, Int.floor_neg, Int.cast_neg]
    ring
  rw [interior_stdCleanParallelogram_latticePoints ha han hcop]
  ext p
  constructor
  · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
    set c := ⌈(k : ℝ) * a / n⌉
    have hc1 : (k : ℝ) * a / n ≤ c := Int.le_ceil _
    have hc2 : (c : ℝ) - 1 < (k : ℝ) * a / n := by linarith [Int.ceil_lt_add_one ((k : ℝ) * a / n)]
    rw [div_le_iff₀ hnR] at hc1
    rw [lt_div_iff₀ hnR] at hc2
    have hle : (a : ℤ) * k ≤ n * c := by
      have : ((a * k : ℤ) : ℝ) ≤ ((n * c : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hlt : (n : ℤ) * c < a * k + n := by
      have : ((n * c : ℤ) : ℝ) < ((a * k + n : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hne : (n : ℤ) * c ≠ a * k := by
      intro h
      have hdvd : n ∣ a * k := by
        have : ((n : ℕ) : ℤ) ∣ ((a * k : ℕ) : ℤ) := ⟨c, by push_cast; linarith⟩
        exact Int.natCast_dvd_natCast.mp this
      have := Nat.le_of_dvd (by omega) ((Nat.Coprime.dvd_of_dvd_mul_left hcop.symm) hdvd)
      omega
    refine ⟨(c, k), ?_, ?_⟩
    · change 0 < (k : ℤ) ∧ (k : ℤ) < n ∧ 0 < (n : ℤ) * c - a * k ∧ (n : ℤ) * c - a * k < n
      omega
    · ext
      · exact (abscissa k).symm
      · simp [toPlane]
  · rintro ⟨⟨x, y⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
    dsimp only at h1 h2 h3 h4
    have hy : ((y.toNat : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h1.le
    refine ⟨y.toNat, ⟨by omega, by omega⟩, ?_⟩
    have hx : ⌈((y.toNat : ℕ) : ℝ) * a / n⌉ = x := by
      rw [Int.ceil_eq_iff, hy, lt_div_iff₀ hnR, div_le_iff₀ hnR]
      have h3' : ((a * y : ℤ) : ℝ) < ((n * x : ℤ) : ℝ) := Int.cast_lt.mpr (by linarith)
      have h4' : ((n * x : ℤ) : ℝ) < ((a * y + n : ℤ) : ℝ) := Int.cast_lt.mpr (by linarith)
      push_cast at h3' h4'
      constructor <;> linarith
    ext
    · change Int.fract (((y.toNat : ℕ) : ℝ) * (n - a) / n) + ((y.toNat : ℕ) : ℝ) * a / n = (x : ℝ)
      rw [abscissa, hx]
    · exact hy

/-- The claimed vertices: the points `vtx i` and their reflections, for `-1 ≤ i ≤ m - 1`. -/
private def vtxSet (A B : ℤ → ℤ) (a n : ℕ) (m : ℤ) : Set (ℤ × ℤ) :=
  {z | ∃ i : ℤ, -1 ≤ i ∧ i ≤ m - 1 ∧ (z = vtx A B i ∨ z = antipode a n (vtx A B i))}

private theorem antipode_mem_vtxSet {A B : ℤ → ℤ} {a n : ℕ} {m : ℤ} {z : ℤ × ℤ}
    (hz : z ∈ vtxSet A B a n m) : antipode a n z ∈ vtxSet A B a n m := by
  obtain ⟨i, hi, him, rfl | rfl⟩ := hz
  · exact ⟨i, hi, him, Or.inr rfl⟩
  · exact ⟨i, hi, him, Or.inl (antipode_antipode a n _)⟩

private theorem Facts.vtxSet_subset {A B q : ℤ → ℤ} {a n : ℕ} {m : ℤ} (F : Facts A B q a n m) :
    vtxSet A B a n m ⊆ interiorPts a n := by
  rintro _ ⟨i, hi, him, rfl | rfl⟩
  · exact F.vtx_mem hi him
  · exact antipode_mem (F.vtx_mem hi him)

private theorem affine_add {φ ψ : ℤ × ℤ → ℤ} {α β γ α' β' γ' : ℤ}
    (hφ : ∀ z, φ z = α * z.1 + β * z.2 + γ) (hψ : ∀ z, ψ z = α' * z.1 + β' * z.2 + γ') :
    ∀ z, φ z + ψ z = (α + α') * z.1 + (β + β') * z.2 + (γ + γ') := by
  intro z
  rw [hφ, hψ]
  ring

private theorem affine_antipode {φ : ℤ × ℤ → ℤ} {α β γ : ℤ}
    (hφ : ∀ z, φ z = α * z.1 + β * z.2 + γ) (a n : ℕ) :
    ∀ z, φ (antipode a n z) = -α * z.1 + -β * z.2 + (α * (a + 1) + β * n + γ) := by
  intro z
  rw [hφ]
  simp only [antipode]
  ring

/-- A height `1 ≤ y ≤ A_k` lies in a band `A_i ≤ y ≤ A_{i+1}` with `-1 ≤ i ≤ k - 1`. -/
private theorem exists_band {A : ℤ → ℤ} (hA : A (-1) = 1) {y : ℤ} (hy : 1 ≤ y) {k : ℤ}
    (hk : 0 ≤ k) (hyk : y ≤ A k) : ∃ i, -1 ≤ i ∧ i ≤ k - 1 ∧ A i ≤ y ∧ y ≤ A (i + 1) := by
  induction k, hk using Int.leInduction with
  | base => exact ⟨-1, le_rfl, by omega, by omega, by simpa using hyk⟩
  | succ k hk ih =>
    by_cases h : y ≤ A k
    · obtain ⟨i, h1, h2, h3, h4⟩ := ih h
      exact ⟨i, h1, by omega, h3, h4⟩
    · exact ⟨k, by omega, by omega, by omega, hyk⟩

/-- An interior lattice point at a height `A_i ≤ y ≤ A_{i+1}`, where `-1 ≤ i ≤ m - 2`, lies in
the hull of the claimed vertices. -/
private theorem Facts.mem_hull_band {A B q : ℤ → ℤ} {a n : ℕ} {m : ℤ} (F : Facts A B q a n m)
    {z : ℤ × ℤ} (hz : z ∈ interiorPts a n) {i : ℤ} (hi : -1 ≤ i) (him : i ≤ m - 2)
    (h₁ : A i ≤ z.2) (h₂ : z.2 ≤ A (i + 1)) :
    toPlane z ∈ convexHull ℝ (toPlane '' vtxSet A B a n m) := by
  have D := F.data
  have h2m := F.two_le
  obtain ⟨f, hfV, hf₁, hf₂⟩ : ∃ f ∈ vtxSet A B a n m, coord A B i f = 1 ∧ A (i + 1) ≤ f.2 := by
    rcases lt_or_eq_of_le him with h | h
    · refine ⟨vtx A B (i + 2), ⟨i + 2, by omega, by omega, Or.inl rfl⟩,
        coord_add_two D (by omega) (by omega), ?_⟩
      have := (D.growth (i := i + 2) (by omega) (by omega)).2.1
      rwa [show i + 2 - 1 = i + 1 by ring] at this
    · refine ⟨antipode a n (vtx A B (m - 1)), ⟨m - 1, by omega, le_rfl, Or.inr rfl⟩, ?_, ?_⟩
      · rw [h]
        exact F.coord_mid
      · have := F.two_mul_le
        simp only [antipode, vtx]
        rw [show i + 1 = m - 1 by omega]
        omega
  obtain ⟨g, hgV, hg₁, hg₂⟩ : ∃ g ∈ vtxSet A B a n m, coord A B (i - 1) g = 1 ∧ g.2 ≤ A i := by
    rcases eq_or_lt_of_le hi with h | h
    · subst h
      exact ⟨vtx A B (-1), ⟨-1, le_rfl, by omega, Or.inl rfl⟩, by simpa using coord_neg_two D,
        le_rfl⟩
    · refine ⟨vtx A B (i - 1), ⟨i - 1, by omega, by omega, Or.inl rfl⟩,
        coord_self D (by omega) (by omega), ?_⟩
      exact (D.growth (i := i) (by omega) (by omega)).2.1
  have hh : coord A B (i - 1) (vtx A B (i + 1)) = 1 := by
    have := coord_add_two D (i := i - 1) (by omega) (by omega)
    rwa [show i - 1 + 2 = i + 1 by ring] at this
  have hsub : ({toPlane (vtx A B i), toPlane f, toPlane g, toPlane (vtx A B (i + 1))} :
      Set (ℝ × ℝ)) ⊆ toPlane '' vtxSet A B a n m := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨_, ⟨i, hi, by omega, Or.inl rfl⟩, rfl⟩
    · exact ⟨f, hfV, rfl⟩
    · exact ⟨g, hgV, rfl⟩
    · exact ⟨_, ⟨i + 1, by omega, by omega, Or.inl rfl⟩, rfl⟩
  refine convexHull_mono hsub (between (coord_eq A B i) (coord_eq A B (i - 1)) ?_
    (coord_self D (by omega) (by omega)) hf₁ (F.one_le_coord hz (by omega) (by omega)) hg₁ hh
    (F.one_le_coord hz (by omega) (by omega)) ⟨h₁, h₂.trans hf₂⟩ ⟨hg₂.trans h₁, h₂⟩)
  have hA₁ := (D.growth (i := i + 1) (by omega) (by omega)).2.2.1
  have hA₀ := (D.growth (i := i) (by omega) (by omega)).2.2.1
  rw [show i - 1 + 1 = i by ring, show (i - 1) % 2 = 1 - i % 2 by omega]
  rcases Int.emod_two_eq_zero_or_one i with h | h <;> rw [h] <;> nlinarith

/-- An interior lattice point at a height `A_{m-1} ≤ y ≤ n - A_{m-1}` lies in the hull of the
claimed vertices. -/
private theorem Facts.mem_hull_mid {A B q : ℤ → ℤ} {a n : ℕ} {m : ℤ} (F : Facts A B q a n m)
    {z : ℤ × ℤ} (hz : z ∈ interiorPts a n) (h₁ : A (m - 1) ≤ z.2) (h₂ : z.2 ≤ n - A (m - 1)) :
    toPlane z ∈ convexHull ℝ (toPlane '' vtxSet A B a n m) := by
  have D := F.data
  have h2m := F.two_le
  have hle : A (m - 2) ≤ A (m - 1) := by
    have := (D.growth (i := m - 1) (by omega) (by omega)).2.1
    rwa [show m - 1 - 1 = m - 2 by ring] at this
  have hsub : ({toPlane (vtx A B (m - 2)), toPlane (antipode a n (vtx A B (m - 1))),
      toPlane (vtx A B (m - 1)), toPlane (antipode a n (vtx A B (m - 2)))} : Set (ℝ × ℝ)) ⊆
      toPlane '' vtxSet A B a n m := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨_, ⟨m - 2, by omega, by omega, Or.inl rfl⟩, rfl⟩
    · exact ⟨_, ⟨m - 1, by omega, le_rfl, Or.inr rfl⟩, rfl⟩
    · exact ⟨_, ⟨m - 1, by omega, le_rfl, Or.inl rfl⟩, rfl⟩
    · exact ⟨_, ⟨m - 2, by omega, by omega, Or.inr rfl⟩, rfl⟩
  have hφ := coord_eq A B (m - 2)
  refine convexHull_mono hsub (between hφ (affine_antipode hφ a n) ?_
    (coord_self D (by omega) (by omega)) F.coord_mid (F.one_le_coord hz (by omega) (by omega))
    F.coord_mid (by rw [antipode_antipode]; exact coord_self D (by omega) (by omega))
    (F.one_le_coord (antipode_mem hz) (by omega) (by omega)) ⟨?_, ?_⟩ ⟨h₁, ?_⟩)
  · have hA := (D.growth (i := m - 2 + 1) (by omega) (by omega)).2.2.1
    have hσ : (1 - 2 * ((m - 2) % 2)) ≠ 0 := by omega
    have hα : (1 - 2 * ((m - 2) % 2)) * A (m - 2 + 1) ≠ 0 := mul_ne_zero hσ (by omega)
    have := mul_self_pos.mpr hα
    linarith
  · simp only [vtx]
    omega
  · simp only [antipode, vtx]
    omega
  · simp only [antipode, vtx]
    omega

/-- Every interior lattice point lies in the hull of the claimed vertices. -/
private theorem Facts.mem_hull {A B q : ℤ → ℤ} {a n : ℕ} {m : ℤ} (F : Facts A B q a n m)
    {z : ℤ × ℤ} (hz : z ∈ interiorPts a n) :
    toPlane z ∈ convexHull ℝ (toPlane '' vtxSet A B a n m) := by
  have D := F.data
  have h2m := F.two_le
  have lower {z : ℤ × ℤ} (hz : z ∈ interiorPts a n) (h : z.2 ≤ n - A (m - 1)) :
      toPlane z ∈ convexHull ℝ (toPlane '' vtxSet A B a n m) := by
    by_cases h' : z.2 ≤ A (m - 1)
    · obtain ⟨i, h1, h2, h3, h4⟩ := exists_band D.A_neg_one hz.1 (k := m - 1) (by omega) h'
      exact F.mem_hull_band hz h1 (by omega) h3 h4
    · exact F.mem_hull_mid hz (by omega) h
  by_cases h : z.2 ≤ n - A (m - 1)
  · exact lower hz h
  · have hlow := lower (antipode_mem hz) (by
      have := F.two_mul_le
      simp only [antipode]
      omega)
    have hw : toPlane z = ((a : ℝ) + 1, (n : ℝ)) - toPlane (antipode a n z) := by
      ext <;> simp [toPlane, antipode]
    rw [hw]
    refine sub_mem_convexHull _ ?_ hlow
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨antipode a n v, antipode_mem_vtxSet hv, ?_⟩
    ext <;> simp [toPlane, antipode]

/-- Each claimed vertex is the unique minimizer of an affine function over the interior
lattice points. -/
private theorem Facts.supporting {A B q : ℤ → ℤ} {a n : ℕ} {m : ℤ} (F : Facts A B q a n m)
    {i : ℤ} (hi : -1 ≤ i) (him : i ≤ m - 1) :
    ∃ (φ : ℤ × ℤ → ℤ) (α β γ : ℤ), (∀ z, φ z = α * z.1 + β * z.2 + γ) ∧
      ∀ z ∈ interiorPts a n, z ≠ vtx A B i → φ (vtx A B i) < φ z := by
  have D := F.data
  rcases eq_or_lt_of_le hi with rfl | hi'
  · refine ⟨fun z => z.1 + z.2, 1, 1, 0, fun z => by ring, fun z hz hne => ?_⟩
    have h1 := one_le_fst hz
    have h2 := hz.1
    have he : vtx A B (-1) = (1, 1) := by
      simp [vtx, D.A_neg_one, D.B_neg_one]
    rw [he] at hne ⊢
    simp only
    by_contra! hle
    exact hne (Prod.ext (by omega) (by omega))
  · refine ⟨fun z => coord A B (i - 2) z + coord A B i z, _, _, _,
      affine_add (coord_eq A B (i - 2)) (coord_eq A B i), fun z hz hne => ?_⟩
    have e₁ := coord_add_two D (i := i - 2) (by omega) (by omega)
    rw [show i - 2 + 2 = i by ring] at e₁
    have e₂ := coord_self D (i := i) (by omega) him
    have l₁ := F.one_le_coord hz (i := i - 2) (by omega) (by omega)
    have l₂ := F.one_le_coord hz (i := i) (by omega) him
    simp only [e₁, e₂]
    by_contra! hle
    exact hne (eq_vtx D (by omega) him (by omega) (by omega))

/-- Every claimed vertex is an extreme point of the hull of the interior lattice points. -/
private theorem Facts.mem_extremePoints {A B q : ℤ → ℤ} {a n : ℕ} {m : ℤ}
    (F : Facts A B q a n m) {e : ℤ × ℤ} (he : e ∈ vtxSet A B a n m) :
    toPlane e ∈ Set.extremePoints ℝ (convexHull ℝ (toPlane '' interiorPts a n)) := by
  obtain ⟨i, hi, him, rfl | rfl⟩ := he
  · obtain ⟨φ, α, β, γ, hφ, hlt⟩ := F.supporting hi him
    exact extreme (F.vtx_mem hi him) hφ hlt
  · obtain ⟨φ, α, β, γ, hφ, hlt⟩ := F.supporting hi him
    refine extreme (φ := fun z => φ (antipode a n z)) (antipode_mem (F.vtx_mem hi him))
      (affine_antipode hφ a n) (fun z hz hne => ?_)
    simp only [antipode_antipode]
    exact hlt (antipode a n z) (antipode_mem hz) (fun h => hne (by rw [← h, antipode_antipode]))

end extremePoints_interiorHull_stdCleanParallelogram

open extremePoints_interiorHull_stdCleanParallelogram in
/-- **Vertices of the interior hull of a standard clean parallelogram.** Let $1 \le a < n$ with
$\gcd(a, n) = 1$, let $P_{a,n} = \{s (1, 0) + t (a, n) : 0 \le s \le 1,\ 0 \le t \le 1\}$, and let
$n / a = [q_0; q_1, \dots, q_m]$ be the regular continued fraction of $n / a$, with $m \ge 2$.
Write $A_i / B_i$ for its $i$-th convergent, and put $v_{-1} = (0, 1)$, $v_i = (B_i, A_i)$ for
$i \ge 0$, $u_i = v_i + (1, 0)$ (so $u_{-1} = (1, 1)$) and $w = (a + 1, n)$. Then the vertices of
the convex hull of the lattice points in the interior of $P_{a,n}$ are exactly $u_{-1}$ and
$w - u_{-1}$, the points $u_i$ and $w - u_i$ for odd $i$ with $0 \le i < m$, and the points $v_i$
and $w - v_i$ for even $i$ with $0 \le i < m$.

Source: Gabriel Khan, Mizan R. Khan, Riaz R. Khan, and Peng Zhao, *A Geometric Relationship
between Continued Fractions and Clean Lattice Parallelograms*, INTEGERS 26 (2026), Article A10,
Theorem 6 (`integers-2026-A10-thm-6`). -/
public theorem extremePoints_interiorHull_stdCleanParallelogram {a n m : ℕ} (ha : 1 ≤ a)
    (han : a < n) (hcop : Nat.Coprime a n)
    (hm : IsLeast {k | (GenContFract.of ((n : ℚ) / a)).TerminatedAt k} m) (hm2 : 2 ≤ m) :
    let v := convergentVec ((n : ℚ) / a)
    let u : ℤ → ℝ × ℝ := fun i => v i + (1, 0)
    let um : ℝ × ℝ := ((a : ℝ) + 1, (n : ℝ))
    Set.extremePoints ℝ (convexHull ℝ (interior (stdCleanParallelogram a n) ∩ latticePoints)) =
      {u (-1), um - u (-1)} ∪ {p | ∃ i : ℕ, Odd i ∧ i < m ∧ (p = u i ∨ p = um - u i)} ∪
        {p | ∃ i : ℕ, Even i ∧ i < m ∧ (p = v i ∨ p = um - v i)} := by
  intro v u um
  obtain ⟨A, B, q, D, hv, hAm, hBm⟩ := cf_data ha han hcop hm
  have h2A : 2 * A (m - 1) ≤ n := by
    have h := two_mul_snd_le ha han hcop hm (i := m - 1) (by omega)
    rw [show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega, hv _ (by omega) (by omega)] at h
    simp only [toPlane] at h
    exact_mod_cast h
  have F : Facts A B q a n m := ⟨D, hAm, hBm, h2A, by exact_mod_cast hm2, ha, han⟩
  have hodd (i : ℤ) (hi : -2 ≤ i) (him : i ≤ m) (h : i % 2 = 1) : u i = toPlane (vtx A B i) := by
    simp only [u, v, hv i hi him, toPlane, vtx, h]
    ext <;> simp
  have heven (i : ℤ) (hi : -2 ≤ i) (him : i ≤ m) (h : i % 2 = 0) : v i = toPlane (vtx A B i) := by
    simp only [v, hv i hi him, toPlane, vtx, h]
    ext <;> simp
  have hrefl (z : ℤ × ℤ) : um - toPlane z = toPlane (antipode a n z) := by
    ext <;> simp [um, toPlane, antipode]
  have hR : ({u (-1), um - u (-1)} ∪ {p | ∃ i : ℕ, Odd i ∧ i < m ∧ (p = u i ∨ p = um - u i)} ∪
      {p | ∃ i : ℕ, Even i ∧ i < m ∧ (p = v i ∨ p = um - v i)}) = toPlane '' vtxSet A B a n m := by
    ext p
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Set.mem_image]
    constructor
    · rintro (((rfl | rfl) | ⟨i, hi, him, rfl | rfl⟩) | ⟨i, hi, him, rfl | rfl⟩)
      · exact ⟨_, ⟨-1, le_rfl, by omega, Or.inl rfl⟩,
          (hodd (-1) (by norm_num) (by omega) (by norm_num)).symm⟩
      · exact ⟨_, ⟨-1, le_rfl, by omega, Or.inr rfl⟩,
          by rw [hodd (-1) (by norm_num) (by omega) (by norm_num), hrefl]⟩
      · have h := Nat.odd_iff.mp hi
        exact ⟨_, ⟨i, by omega, by omega, Or.inl rfl⟩, (hodd i (by omega) (by omega)
          (by omega)).symm⟩
      · have h := Nat.odd_iff.mp hi
        exact ⟨_, ⟨i, by omega, by omega, Or.inr rfl⟩,
          by rw [hodd i (by omega) (by omega) (by omega), hrefl]⟩
      · have h := Nat.even_iff.mp hi
        exact ⟨_, ⟨i, by omega, by omega, Or.inl rfl⟩, (heven i (by omega) (by omega)
          (by omega)).symm⟩
      · have h := Nat.even_iff.mp hi
        exact ⟨_, ⟨i, by omega, by omega, Or.inr rfl⟩,
          by rw [heven i (by omega) (by omega) (by omega), hrefl]⟩
    · rintro ⟨z, ⟨i, hi, him, rfl | rfl⟩, rfl⟩
      · rcases (by omega : i = -1 ∨ 0 ≤ i) with rfl | hi0
        · exact Or.inl (Or.inl (Or.inl (hodd (-1) (by norm_num) (by omega) (by norm_num)).symm))
        · lift i to ℕ using hi0
          rcases Nat.even_or_odd i with he | ho
          · have h := Nat.even_iff.mp he
            exact Or.inr ⟨i, he, by omega, Or.inl (heven i (by omega) (by omega)
              (by omega)).symm⟩
          · have h := Nat.odd_iff.mp ho
            exact Or.inl (Or.inr ⟨i, ho, by omega, Or.inl (hodd i (by omega) (by omega)
              (by omega)).symm⟩)
      · rcases (by omega : i = -1 ∨ 0 ≤ i) with rfl | hi0
        · refine Or.inl (Or.inl (Or.inr ?_))
          rw [hodd (-1) (by norm_num) (by omega) (by norm_num), hrefl]
        · lift i to ℕ using hi0
          rcases Nat.even_or_odd i with he | ho
          · have h := Nat.even_iff.mp he
            refine Or.inr ⟨i, he, by omega, Or.inr ?_⟩
            rw [heven i (by omega) (by omega) (by omega), hrefl]
          · have h := Nat.odd_iff.mp ho
            refine Or.inl (Or.inr ⟨i, ho, by omega, Or.inr ?_⟩)
            rw [hodd i (by omega) (by omega) (by omega), hrefl]
  rw [interior_inter ha han hcop, hR]
  apply Set.Subset.antisymm
  · have hconv : convexHull ℝ (toPlane '' interiorPts a n) =
        convexHull ℝ (toPlane '' vtxSet A B a n m) := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro _ ⟨z, hz, rfl⟩
        exact F.mem_hull hz
      · exact convexHull_mono (Set.image_mono F.vtxSet_subset)
    rw [hconv]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨e, he, rfl⟩
    exact F.mem_extremePoints he

end MetaMathlibExt
