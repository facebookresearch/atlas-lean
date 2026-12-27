/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.CleanLatticeParallelogram
import Mathlib.Analysis.Convex.Join
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import MathlibExt.Combinatorics.CleanLatticeParallelogram.ConvergentVectors

/-!
# Lattice points in a convergent triangle

For natural numbers $a \ge 1$ and $n$, let $m$ be the first termination index of the regular
continued fraction of $n/a$. For $0 \le i \le m$, use $v_{i-2}$ and $v_{i-1}$ as a lattice
basis. The convex hull in the plane of $0$, $v_{i-2}$ and $v_i$ (which may be degenerate when
$q_i = 0$) becomes the convex hull of $(0,0)$, $(1,0)$ and $(1,q_i)$. Its lattice points are the
origin and the $q_i+1$ points on the segment $[(1,0), (1,q_i)]$, all outside the planar interior.

## References

* Gabriel Khan, Mizan R. Khan, Riaz R. Khan, and Peng Zhao, *A Geometric Relationship between
  Continued Fractions and Clean Lattice Parallelograms*, INTEGERS 26 (2026), Article A10,
  pp. 1–23, Section 3, Theorem 4 and Lemma 9 (pp. 12–13).
  https://math.colgate.edu/~integers/aa10/aa10.pdf
* Harold M. Stark, *An Introduction to Number Theory*, MIT Press, 1991, Theorem 7.20:
  the continued-fraction determinant identity cited in Theorem 4.
* The recurrence and consecutive determinant arguments follow the private helpers `step` in
  `MathlibExt.Combinatorics.CleanLatticeParallelogram.Determinant` and `consecutive_columns` in
  `MathlibExt.Combinatorics.CleanLatticeParallelogram.ConvergentVectors`, respectively. The
  lattice spanning assertion is the second clause of `convergentVec_parallelogram_latticePoints`.
-/

namespace MetaMathlibExt

open Set
open GenContFract

/- The step uses the two initial vectors at index zero and the first continuant at index one. -/
private theorem triangle_step {x : ℚ} (hx : 0 ≤ x) {m : ℕ}
    (hm : IsLeast {k | (GenContFract.of x).TerminatedAt k} m) (i : ℕ) (hi : i ≤ m) :
    ∃ q : ℤ, 0 ≤ q ∧ partialQuotient x i = q ∧
      convergentVec x i =
        convergentVec x ((i : ℤ) - 2) + (q : ℝ) • convergentVec x ((i : ℤ) - 1) := by
  obtain ⟨h₂, h₁, h₀, hq₀⟩ := convergentVec_initial x
  cases i with
  | zero =>
    exact ⟨⌊x⌋, Int.floor_nonneg.mpr hx, hq₀, by
      simp [h₂, h₁, h₀, Prod.mk_add_mk, Prod.smul_mk]⟩
  | succ j =>
    have hn : ¬(GenContFract.of x).TerminatedAt j := fun h => by
      have := hm.2 h
      omega
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (mt terminatedAt_iff_partDen_none.mpr hn)
    obtain ⟨q, hq⟩ := exists_int_eq_of_partDen hb
    have hqpos : 0 ≤ q := by
      have hbpos := of_one_le_get?_partDen hb
      rw [hq] at hbpos
      exact_mod_cast (zero_le_one.trans hbpos)
    refine ⟨q, hqpos, by simpa [partialQuotient, hb] using hq, ?_⟩
    cases j with
    | zero =>
      obtain ⟨gp, hs, hgb⟩ := exists_s_b_of_partDen hb
      have ha := of_partNum_eq_one (partNum_eq_s_a hs)
      norm_num [convergentVec, first_num_eq hs, first_den_eq hs, ha, hgb, hq,
        Prod.mk_add_mk, Prod.smul_mk, add_comm]
    | succ j =>
      have hv := (convergentVec_recurrence x j hb).1
      simpa [Nat.cast_succ, hq, add_assoc, show (j : ℤ) + 2 - 1 = j + 1 by omega] using hv

private theorem triangle_columns_det (x : ℚ) {m i : ℕ}
    (hm : IsLeast {k | (GenContFract.of x).TerminatedAt k} m) (hi : i ≤ m) :
    let u := convergentVec x ((i : ℤ) - 2)
    let w := convergentVec x ((i : ℤ) - 1)
    u.1 * w.2 - u.2 * w.1 = 1 ∨ u.1 * w.2 - u.2 * w.1 = -1 := by
  obtain ⟨h₂, h₁, h₀, _⟩ := convergentVec_initial x
  rcases i with _ | _ | j
  · left
    norm_num [h₂, h₁]
  · right
    norm_num [h₁, h₀]
  · have hj : ¬(GenContFract.of x).TerminatedAt j := fun h => by
      have := hm.2 h
      omega
    have hdet := (SimpContFract.of x).determinant hj
    change (GenContFract.of x).nums j * (GenContFract.of x).dens (j + 1) -
      (GenContFract.of x).dens j * (GenContFract.of x).nums (j + 1) = (-1 : ℚ) ^ (j + 1) at hdet
    have hv (k : ℕ) : convergentVec x k =
        (((GenContFract.of x).dens k : ℝ), ((GenContFract.of x).nums k : ℝ)) := by
      simp [convergentVec, show (k : ℤ) ≠ -2 by omega, show (k : ℤ) ≠ -1 by omega]
    have hcast : (((j + 2 : ℕ) : ℤ) - 2) = (j : ℤ) := by omega
    have hcast' : (((j + 2 : ℕ) : ℤ) - 1) = ((j + 1 : ℕ) : ℤ) := by omega
    dsimp only
    rw [hcast, hcast', hv, hv]
    have hdet' := congrArg (fun r : ℚ => (r : ℝ)) hdet
    push_cast at hdet'
    rcases neg_one_pow_eq_or ℝ (j + 1) with h | h
    · right
      linarith
    · left
      linarith

/- Coordinates in an ordered pair of vectors of nonzero determinant, written in the direction
from the coordinate plane to the original plane. -/
private noncomputable def triangleBasis (u w : ℝ × ℝ) (hd : u.1 * w.2 - u.2 * w.1 ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := p.1 • u + p.2 • w
  invFun p := ((p.1 * w.2 - p.2 * w.1) / (u.1 * w.2 - u.2 * w.1),
    (u.1 * p.2 - u.2 * p.1) / (u.1 * w.2 - u.2 * w.1))
  left_inv p := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      field_simp (disch := simpa only [mul_comm] using hd) <;> ring
  right_inv p := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      field_simp (disch := simpa only [mul_comm] using hd) <;> ring
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' r p := by simp [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem vertical_edge {q : ℝ} (hq : 0 ≤ q) :
    segment ℝ (1, 0) (1, q) = ({1} : Set ℝ) ×ˢ Icc 0 q := by
  let f : ℝ →ᵃ[ℝ] ℝ × ℝ := AffineMap.lineMap (1, 0) (1, 1)
  have hf (t : ℝ) : f t = (1, t) := by
    ext <;> simp [f, AffineMap.lineMap_apply_module, Prod.smul_mk]
  have he := image_segment ℝ f 0 q
  rw [hf, hf, segment_eq_Icc hq] at he
  rw [← he]
  ext p
  simp only [mem_image, hf, mem_prod, mem_singleton_iff, Prod.ext_iff]
  constructor
  · rintro ⟨t, ht, hx, hy⟩
    exact ⟨hx.symm, hy ▸ ht⟩
  · rintro ⟨hp, ht⟩
    exact ⟨p.2, ht, hp.symm, rfl⟩

private theorem coordinate_triangle (q : ℤ) (hq : 0 ≤ q) :
    ((segment ℝ (1, 0) (1, (q : ℝ)) ∩ latticePoints).ncard : ℚ) = q + 1 ∧
      interior (convexHull ℝ ({0, (1, 0), (1, (q : ℝ))} : Set (ℝ × ℝ))) ∩ latticePoints = ∅ ∧
      (convexHull ℝ {0, (1, 0), (1, (q : ℝ))} ∩ latticePoints) \ {0, (1, 0), (1, (q : ℝ))} ⊆
        segment ℝ (1, 0) (1, (q : ℝ)) := by
  let E : Set (ℝ × ℝ) := segment ℝ (1, 0) (1, (q : ℝ))
  let T := convexHull ℝ ({0, (1, 0), (1, (q : ℝ))} : Set (ℝ × ℝ))
  have hedge : E = ({1} : Set ℝ) ×ˢ Icc 0 (q : ℝ) := vertical_edge (by exact_mod_cast hq)
  have hpoints : E ∩ latticePoints = (fun k : ℤ => ((1 : ℝ), (k : ℝ))) '' Icc 0 q := by
    rw [hedge]
    ext p
    constructor
    · rintro ⟨hp, ⟨⟨x, y⟩, rfl⟩⟩
      obtain ⟨hx, hl, hu⟩ : (x : ℝ) = 1 ∧ 0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ q := hp
      exact ⟨y, ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩, Prod.ext hx.symm rfl⟩
    · rintro ⟨y, ⟨hl, hu⟩, rfl⟩
      have hl' : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hl
      have hu' : (y : ℝ) ≤ (q : ℝ) := by exact_mod_cast hu
      exact ⟨⟨rfl, hl', hu'⟩, ⟨(1, y), by simp⟩⟩
  have hcount : ((E ∩ latticePoints).ncard : ℚ) = q + 1 := by
    rw [hpoints, ncard_image_of_injective _ (fun _ _ h => Int.cast_injective (congrArg Prod.snd h))]
    have hcard : ((Icc (0 : ℤ) q).ncard : ℤ) = q + 1 := by
      rw [← Finset.coe_Icc, ncard_coe_finset]
      have hc := Int.card_Icc_of_le (a := 0) (b := q) (by omega)
      simpa only [sub_zero] using hc
    exact_mod_cast hcard
  have hslab : T ⊆ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    apply convexHull_min _ ((convex_Icc 0 1).prod convex_univ)
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [mem_prod, mem_Icc]
  refine ⟨hcount, ?_, ?_⟩
  · rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨hp, ⟨⟨x, y⟩, rfl⟩⟩
    have hs := interior_mono hslab hp
    rw [interior_prod_eq, interior_Icc, interior_univ] at hs
    have hx : (0 : ℝ) < (x : ℝ) ∧ (x : ℝ) < 1 := hs.1
    have hl : (0 : ℤ) < x := by exact_mod_cast hx.1
    have hu : x < 1 := by exact_mod_cast hx.2
    omega
  · intro p hp
    obtain ⟨⟨hpT, ⟨⟨x, y⟩, rfl⟩⟩, hpne⟩ := hp
    have hx : (0 : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 := (hslab hpT).1
    have hl : (0 : ℤ) ≤ x := by exact_mod_cast hx.1
    have hu : x ≤ 1 := by exact_mod_cast hx.2
    rw [← convexJoin_singleton_segment, mem_convexJoin] at hpT
    obtain ⟨_, hz₀, z, hz, s, t, _, _, _, hp⟩ := hpT
    rw [mem_singleton_iff.mp hz₀, smul_zero, zero_add] at hp
    have hz' : z ∈ ({1} : Set ℝ) ×ˢ Icc 0 (q : ℝ) := hedge ▸ (show z ∈ E from hz)
    have hz₁ : z.1 = 1 := hz'.1
    change t • z = ((x : ℝ), (y : ℝ)) at hp
    have ht : t = (x : ℝ) := by simpa [hz₁] using congrArg Prod.fst hp
    obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    · have hp0 : ((↑(0 : ℤ) : ℝ), (y : ℝ)) = 0 := by simpa [ht] using hp.symm
      exact (hpne (mem_insert_iff.mpr (Or.inl hp0))).elim
    · have hpz : z = ((↑(1 : ℤ) : ℝ), (y : ℝ)) := by simpa [ht] using hp
      simpa only [← hpz] using hz

/-- **Lattice points of the triangle with vertices $0$, $v_{i-2}$, $v_i$.** Let $a \ge 1$ and $n$
be natural numbers, let $n / a = [q_0; q_1, \dots, q_m]$ be the regular continued fraction of
$n / a$, where $m$ is the least index at which it terminates, and let $v_j$ be its convergent
vectors. For every integer $i$ with $0 \le i \le m$, let $T_i$ be the convex hull in the real
plane of $0$, $v_{i-2}$ and $v_i$ (allowing those points to coincide when $q_i = 0$). Then the
segment $[v_{i-2}, v_i]$ contains exactly $q_i + 1$ lattice points, the interior of $T_i$ in the
plane contains no lattice point, and every lattice point of $T_i$ other than these defining points
lies on the segment $[v_{i-2}, v_i]$.

Source: Gabriel Khan, Mizan R. Khan, Riaz R. Khan, and Peng Zhao, *A Geometric Relationship
between Continued Fractions and Clean Lattice Parallelograms*, INTEGERS 26 (2026), Article A10,
Lemma 9 (`integers-2026-A10-lem-9`).
The source assumes $0 < a < n$ and $\gcd(a, n) = 1$; the other cases are derived here. -/
public theorem convergentVec_triangle_latticePoints {a n m : ℕ} (ha : 1 ≤ a)
    (hm : IsLeast {k | (GenContFract.of ((n : ℚ) / a)).TerminatedAt k} m)
    {i : ℕ} (him : i ≤ m) :
    let v' := convergentVec ((n : ℚ) / a) ((i : ℤ) - 2)
    let v := convergentVec ((n : ℚ) / a) i
    ((segment ℝ v' v ∩ latticePoints).ncard : ℚ) = partialQuotient ((n : ℚ) / a) i + 1 ∧
      interior (convexHull ℝ {0, v', v}) ∩ latticePoints = ∅ ∧
      (convexHull ℝ {0, v', v} ∩ latticePoints) \ {0, v', v} ⊆ segment ℝ v' v := by
  intro v' v
  let x := (n : ℚ) / a
  let w := convergentVec x ((i : ℤ) - 1)
  obtain ⟨q, hq, hquot, hstep⟩ := triangle_step (x := x) (by dsimp [x]; positivity) hm i him
  change v = v' + (q : ℝ) • w at hstep
  have hd : v'.1 * w.2 - v'.2 * w.1 ≠ 0 := by
    rcases triangle_columns_det x hm him with h | h <;> rw [h] <;> norm_num
  let f := triangleBasis v' w hd
  have hf (s t : ℝ) : f (s, t) = s • v' + t • w := rfl
  have h₁ : f (1, 0) = v' := by simp [hf]
  have hq' : f (1, (q : ℝ)) = v := by rw [hstep]; simp [hf]
  have hcols : latticeParallelogram v' w ∩ latticePoints = {0, v', w, v' + w} ∧
      ∀ p ∈ latticePoints, ∃ s t : ℤ, p = (s : ℝ) • v' + (t : ℝ) • w := by
    simpa only [v', w, x, show (i : ℤ) - 2 + 1 = (i : ℤ) - 1 by omega] using
      (convergentVec_parallelogram_latticePoints ha hm (i := (i : ℤ) - 2) (by omega) (by omega))
  have hlattice : f '' latticePoints = latticePoints := by
    have hu : v' ∈ latticeParallelogram v' w ∩ latticePoints := by rw [hcols.1]; simp
    have hw : w ∈ latticeParallelogram v' w ∩ latticePoints := by rw [hcols.1]; simp
    obtain ⟨⟨a₁, a₂⟩, ha'⟩ := hu.2
    obtain ⟨⟨b₁, b₂⟩, hb'⟩ := hw.2
    ext p
    constructor
    · rintro ⟨_, ⟨⟨s, t⟩, rfl⟩, rfl⟩
      refine ⟨(s * a₁ + t * b₁, s * a₂ + t * b₂), ?_⟩
      simp [hf, ← ha', ← hb', Prod.smul_mk, Prod.mk_add_mk]
    · intro hp
      obtain ⟨s, t, hp⟩ := hcols.2 p hp
      exact ⟨((s : ℝ), (t : ℝ)), ⟨(s, t), rfl⟩, (hf s t).trans hp.symm⟩
  have hE : f '' segment ℝ (1, 0) (1, (q : ℝ)) = segment ℝ v' v := by
    change f.toLinearEquiv.toLinearMap.toAffineMap '' _ = _
    rw [image_segment]
    exact congrArg₂ (segment ℝ) h₁ hq'
  have hV : f '' ({0, (1, 0), (1, (q : ℝ))} : Set (ℝ × ℝ)) = {0, v', v} := by
    simp [image_insert_eq, h₁, hq']
  have hT : f '' convexHull ℝ {0, (1, 0), (1, (q : ℝ))} = convexHull ℝ {0, v', v} := by
    change f.toLinearEquiv.toLinearMap '' convexHull ℝ _ = _
    rw [LinearMap.image_convexHull]
    exact congrArg (convexHull ℝ) hV
  obtain ⟨hcount, hinterior, hboundary⟩ := coordinate_triangle q hq
  have hinj := f.injective
  rw [hquot, ← hE, ← hlattice, ← image_inter hinj, ncard_image_of_injective _ hinj]
  refine ⟨hcount, ?_, ?_⟩
  · rw [← hT]
    change interior (f.toHomeomorph '' _) ∩ f.toHomeomorph '' latticePoints = ∅
    rw [← f.toHomeomorph.image_interior, ← image_inter f.toHomeomorph.injective,
      hinterior, image_empty]
  · rw [← hT, ← hV, ← image_inter hinj, ← image_sdiff hinj]
    exact image_mono hboundary

end MetaMathlibExt
