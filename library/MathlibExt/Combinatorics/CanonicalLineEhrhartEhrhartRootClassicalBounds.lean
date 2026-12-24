/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.Combinatorics.CanonicalLineInterlacing
public import MathlibExt.Combinatorics.CanonicalLineModelRootAsymptotic
public import MathlibExt.Combinatorics.CanonicalLineRealInterlacing
public import MathlibExt.Combinatorics.Enumerative.OrdinaryEhrhartCount
public import Mathlib
public import MathlibExt.Combinatorics.CanonicalLineEhrhartPBasisCanonicalLineProperties
public import MathlibExt.Combinatorics.CanonicalLineEhrhartSortedClParametersAreSnn
public import MathlibExt.Combinatorics.CanonicalLineEhrhartClParameterBoundedByPBasisRoot
public import MathlibExt.Combinatorics.CanonicalLineEhrhartClspanSubsetClspanPBasisZero
import MathlibExt.Geometry.LatticePointEnumerator

/-!
# Classical bounds on Ehrhart roots

`MetaMathlibExt.ehrhart_root_classical_bounds` bounds the modulus of every complex root
of the counting polynomial of a full-dimensional lattice polytope by $1 + (d+1)!$.
Its real roots lie in $[-d, \lfloor d/2 \rfloor)$. A partition of the cone over the polytope
gives a nonnegative binomial expansion. Reflecting its half-open fundamental parallelepipeds
gives the comparison of lattice counts used for the real upper bound.

## References

* Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
  INTEGERS 25 (2025), Article A68, Theorem 1.
-/

namespace MetaMathlibExt

open scoped BigOperators Topology
open Filter Polynomial Set

@[expose] public noncomputable section

/-- **Lattice points as real points.** A lattice point $x = (x_1, \dots, x_d) \in \mathbb{Z}^d$
is regarded as the point of $\mathbb{R}^d$ with the same coordinates $x_1, \dots, x_d$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, definition of a lattice polytope.
-/
public def latticePointToReal {d : ℕ} (x : Fin d → ℤ) : Fin d → ℝ := fun i => x i

/-- **Lattice polytopes.** The lattice polytope spanned by a finite set $V \subseteq \mathbb{Z}^d$
is the convex hull in $\mathbb{R}^d$ of the points of $V$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, definition of a lattice polytope.
-/
public def latticePolytope {d : ℕ} (vertices : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  convexHull ℝ (latticePointToReal '' (vertices : Set (Fin d → ℤ)))

/-- **Full-dimensional sets.** A subset $P$ of $\mathbb{R}^d$ is full-dimensional when it is
nonempty and the direction of its affine span is all of $\mathbb{R}^d$ (equivalently, the affine
span of $P$ is $\mathbb{R}^d$).

Nonemptiness matters only for $d = 0$: the empty subset of $\mathbb{R}^0$ has an affine span
whose direction $\{0\}$ is all of $\mathbb{R}^0$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, full-dimensional lattice-polytope convention.
-/
public def IsFullDimensional {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  P.Nonempty ∧ (affineSpan ℝ P).direction = ⊤

/-- **Polynomial counting the lattice points of dilates.** Let $V \subseteq \mathbb{Z}^d$ be a
finite set and let $P \subseteq \mathbb{R}^d$ be the lattice polytope spanned by $V$, its convex
hull. A complex polynomial $E$ counts the lattice points of $P$ when, for every natural number
$k$, $E(k)$ equals the ordinary Ehrhart count $|kP \cap \mathbb{Z}^d|$, the number of points of
$\mathbb{Z}^d$ of the form $kx$ with $x$ a rational point of $P$.

By Ehrhart's theorem such a polynomial exists, and it is unique.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, definition of the Ehrhart polynomial.
-/
public def EhrhartCounts {d : ℕ} (vertices : Finset (Fin d → ℤ)) (E : Polynomial ℂ) : Prop :=
  ∀ k : ℕ, E.eval (k : ℂ) =
    (ordinaryEhrhartCount d
      {x : Fin d → ℚ | (fun i => (x i : ℝ)) ∈ latticePolytope vertices} k : ℂ)

private theorem vertices_nonempty {d : ℕ} {vertices : Finset (Fin d → ℤ)}
    (hfull : IsFullDimensional (latticePolytope vertices)) : vertices.Nonempty := by
  classical
  by_contra h
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  have hm := hfull.1
  simp [he, latticePolytope] at hm

private theorem ehrhart_eval_zero {d : ℕ} {vertices : Finset (Fin d → ℤ)} {E : Polynomial ℂ}
    (hfull : IsFullDimensional (latticePolytope vertices)) (hcount : EhrhartCounts vertices E) :
    E.eval 0 = 1 := by
  classical
  obtain ⟨v, hv⟩ := vertices_nonempty hfull
  let P : Set (Fin d → ℚ) := {x | (fun i => (x i : ℝ)) ∈ latticePolytope vertices}
  have hvP : (fun i => (v i : ℚ)) ∈ P := by
    have h := subset_convexHull ℝ (latticePointToReal '' (vertices : Set (Fin d → ℤ)))
      ⟨v, hv, rfl⟩
    simp only [P, Set.mem_ofPred_eq, Rat.cast_intCast]
    exact h
  have hzero : ((fun x : Fin d → ℚ => (0 : ℚ) • x) '' P) = {0} := by
    ext x
    simp only [Set.mem_image, zero_smul, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hx⟩ => hx.symm, fun hx => ⟨_, hvP, hx.symm⟩⟩
  have hsubset : ({0} : Set (Fin d → ℚ)) ⊆
      Set.range (fun z : Fin d → ℤ => fun i => (z i : ℚ)) := by
    rintro x (rfl : x = 0)
    exact ⟨0, by ext i; simp⟩
  have h := hcount 0
  change E.eval (↑(0 : ℕ)) = (ordinaryEhrhartCount d P 0 : ℂ) at h
  simp only [ordinaryEhrhartCount, Nat.cast_zero, hzero, Set.inter_eq_left.mpr hsubset] at h
  simpa using h

-- After division by the leading monomial, each basis polynomial is a product of factors
-- close to one. Bounding the distance of the product from one puts it in the right half-plane.
private theorem norm_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (u : ι → ℂ)
    (hs : ∑ i ∈ s, ‖u i‖ ≤ 1 / 2) :
    ‖(∏ i ∈ s, (1 + u i)) - 1‖ ≤ 2 * ∑ i ∈ s, ‖u i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hs ⊢
    rw [Finset.prod_insert hi]
    let p := ∏ j ∈ s, (1 + u j)
    let S := ∑ j ∈ s, ‖u j‖
    have hS : S ≤ 1 / 2 := by
      dsimp [S]
      linarith [norm_nonneg (u i)]
    have hp : ‖p - 1‖ ≤ 2 * S := ih hS
    have hpn : ‖p‖ ≤ 2 := by
      calc
        ‖p‖ = ‖p - 1 + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖p - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    calc
      ‖(1 + u i) * p - 1‖ = ‖u i * p + (p - 1)‖ := by
        congr 1
        ring
      _ ≤ ‖u i * p‖ + ‖p - 1‖ := norm_add_le _ _
      _ ≤ 2 * (‖u i‖ + S) := by
        rw [norm_mul]
        linarith [mul_le_mul_of_nonneg_left hpn (norm_nonneg (u i))]

private theorem twice_sq_le_factorial_succ {d : ℕ} (hd : 3 ≤ d) :
    2 * d ^ 2 ≤ (d + 1).factorial := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd' : 3 ≤ d
    · rw [Nat.factorial_succ]
      have h := Nat.mul_le_mul_left (d + 1 + 1) (ih hd')
      have hsq : 2 * (d + 1) ^ 2 ≤ (d + 1 + 1) * (2 * d ^ 2) := by
        nlinarith [Nat.mul_le_mul_right (2 * d ^ 2) (show 3 ≤ d + 1 + 1 by omega)]
      exact hsq.trans h
    · have h : d = 2 := by omega
      subst d
      decide

private theorem sum_norm_shift_lt_half {d j : ℕ} (hj : j ≤ d) {z : ℂ}
    (hz : 1 + ((d + 1).factorial : ℝ) < ‖z‖) :
    (∑ i ∈ Finset.range d, ‖(((d : ℝ) - j - i : ℝ) : ℂ) / z‖) < 1 / 2 := by
  have hzp : 0 < ‖z‖ := by linarith [Nat.cast_nonneg (α := ℝ) (d + 1).factorial]
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_div]
  apply (div_lt_iff₀ hzp).2
  by_cases hd : 3 ≤ d
  · have hsum : (∑ i ∈ Finset.range d, |(d : ℝ) - j - i|) ≤ (d : ℝ) ^ 2 := by
      calc
        _ ≤ ∑ _i ∈ Finset.range d, (d : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          have hji : (j : ℝ) ≤ d := by exact_mod_cast hj
          have hii : (i : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.mp hi).le
          apply abs_le.mpr
          constructor <;> linarith
        _ = _ := by simp [pow_two]
    have hfac : 2 * (d : ℝ) ^ 2 ≤ ((d + 1).factorial : ℝ) := by
      exact_mod_cast twice_sq_le_factorial_succ hd
    linarith
  · interval_cases d <;> interval_cases j <;>
      norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hz ⊢ <;>
      first | exact norm_pos_iff.mp hzp | linarith

private def shiftedProduct (d j : ℕ) (z : ℂ) : ℂ :=
  ∏ i ∈ Finset.range d, (z + (((d : ℝ) - j - i : ℝ) : ℂ))

private theorem shiftedProduct_large_re {d j : ℕ} (hj : j ≤ d) {z : ℂ}
    (hz : 1 + ((d + 1).factorial : ℝ) < ‖z‖) : 0 < (shiftedProduct d j z / z ^ d).re := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
    linarith [Nat.cast_nonneg (α := ℝ) (d + 1).factorial]
  have heq : shiftedProduct d j z / z ^ d =
      ∏ i ∈ Finset.range d, (1 + (((d : ℝ) - j - i : ℝ) : ℂ) / z) := by
    have hpow : (∏ _i ∈ Finset.range d, z) = z ^ d := by simp
    rw [shiftedProduct, ← hpow, ← Finset.prod_div_distrib]
    simp [add_div, hz0]
  rw [heq]
  have h := sum_norm_shift_lt_half hj hz
  have hp := norm_prod_one_add_sub_one_le _ _ h.le
  have hre := Complex.abs_re_le_norm
    ((∏ i ∈ Finset.range d, (1 + (((d : ℝ) - j - i : ℝ) : ℂ) / z)) - 1)
  rw [Complex.sub_re, Complex.one_re] at hre
  linarith [(abs_le.mp (hre.trans hp)).1]

private def fallingProduct (d : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.range d, (x - i)

private theorem fallingProduct_at_degree (d : ℕ) :
    fallingProduct d d = (d.factorial : ℝ) := by
  induction d with
  | zero => simp [fallingProduct]
  | succ d ih =>
    rw [fallingProduct, Finset.prod_range_succ', Nat.factorial_succ, Nat.cast_mul, ← ih]
    simp [fallingProduct, Nat.cast_succ, mul_comm]

private theorem fallingProduct_natCast_nonneg (d n : ℕ) : 0 ≤ fallingProduct d n := by
  by_cases h : n < d
  · rw [fallingProduct, Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self (n : ℝ))]
  · apply Finset.prod_nonneg
    intro i hi
    exact sub_nonneg.mpr (by exact_mod_cast (Finset.mem_range.mp hi).le.trans (by omega : d ≤ n))

private theorem fallingProduct_mono {d : ℕ} {x y : ℝ} (hx : (d : ℝ) - 1 ≤ x) (hxy : x ≤ y) :
    fallingProduct d x ≤ fallingProduct d y := by
  apply Finset.prod_le_prod₀
  · intro i hi
    have h : ((i + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Finset.mem_range.mp hi
    push_cast at h
    linarith
  · intro i _
    linarith

private theorem abs_fallingProduct_lt_factorial {d : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hxd : x < (d : ℝ) - 1) :
    |fallingProduct d x| < (d.factorial : ℝ) := by
  let r := ⌊x⌋₊ + 1
  have hxr : x < (r : ℝ) := by simpa [r] using Nat.lt_floor_add_one x
  have hrx : (r : ℝ) - 1 ≤ x := by simpa [r] using Nat.floor_le hx
  have hr : r ≤ d := by
    by_contra! h
    have h' : (d : ℝ) < r := by exact_mod_cast h
    linarith
  have hrpos : 0 < r := by dsimp [r]; omega
  have hsplit : fallingProduct d x = fallingProduct r x *
      ∏ i ∈ Finset.range (d - r), (x - ↑(r + i)) := by
    unfold fallingProduct
    conv_lhs => rw [← Nat.add_sub_of_le hr]
    exact Finset.prod_range_add _ _ _
  have hfirst : |fallingProduct r x| < (r.factorial : ℝ) := by
    by_cases hzero : fallingProduct r x = 0
    · rw [hzero, abs_zero]
      positivity
    rw [← fallingProduct_at_degree]
    unfold fallingProduct
    simp only [← Real.norm_eq_abs, norm_prod]
    apply Finset.prod_lt_prod_of_nonempty₀
    · intro i hi
      exact norm_pos_iff.mpr fun he => hzero (Finset.prod_eq_zero hi he)
    · intro i hi
      have hi' : ((i + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Finset.mem_range.mp hi
      push_cast at hi'
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x - (i : ℝ))]
      linarith
    · exact ⟨0, Finset.mem_range.mpr hrpos⟩
  have hrest : |∏ i ∈ Finset.range (d - r), (x - ↑(r + i))| ≤ ((d - r).factorial : ℝ) := by
    simp only [← Real.norm_eq_abs, norm_prod, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
    intro i _
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [Real.norm_eq_abs, abs_of_nonpos (by push_cast; linarith : x - (↑(r + i) : ℝ) ≤ 0)]
    push_cast
    linarith
  have hfac : r.factorial * (d - r).factorial ≤ d.factorial := by
    calc
      _ = 1 * r.factorial * (d - r).factorial := by simp
      _ ≤ d.choose r * r.factorial * (d - r).factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_pos hr))
      _ = _ := Nat.choose_mul_factorial_mul_factorial hr
  rw [hsplit, abs_mul]
  calc
    _ < (r.factorial : ℝ) * ((d - r).factorial : ℝ) :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hfirst hrest (abs_nonneg _) (by positivity)
    _ ≤ _ := by exact_mod_cast hfac

private theorem shiftedProduct_ofReal (d j : ℕ) (x : ℝ) :
    shiftedProduct d j (x : ℂ) = (fallingProduct d (x + d - j) : ℂ) := by
  simp only [shiftedProduct, fallingProduct, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Complex.ofReal_add]
  congr 1
  ring

private theorem weighted_fallingProduct_pos {d : ℕ} {w : ℕ → ℝ}
    (hd : 2 ≤ d) (hw : ∀ j, 0 ≤ w j) (hw0 : 0 < w 0)
    {x : ℝ} (hx : ((d / 2 : ℕ) : ℝ) ≤ x)
    (hreflect :
      ∑ j ∈ Finset.range (d + 1), w j * fallingProduct d ((d / 2 : ℕ) + (j : ℝ) - 1) ≤
        ∑ j ∈ Finset.range (d + 1), w j * fallingProduct d ((d / 2 : ℕ) + (d : ℝ) - j)) :
    0 < ∑ j ∈ Finset.range (d + 1), w j * fallingProduct d (x + d - j) := by
  -- Compare each term at x with the difference between the ordinary and reflected terms
  -- at m. The hypothesis on the reflected sum makes the weighted difference nonnegative.
  let m := d / 2
  let f (j : ℕ) := fallingProduct d (x + d - j)
  let a (j : ℕ) := fallingProduct d ((m : ℝ) + d - j)
  let b (j : ℕ) := fallingProduct d ((m : ℝ) + j - 1)
  change (m : ℝ) ≤ x at hx
  have hx0 : 0 ≤ x := (Nat.cast_nonneg m).trans hx
  have hmpos : 1 ≤ m := by dsimp [m]; omega
  have ha {j : ℕ} (hj : j ≤ d) (hm : m < j) : a j = 0 := by
    have hi : m + d - j < d := by omega
    have he : (m : ℝ) + d - j = ↑(m + d - j) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    dsimp only [a]
    rw [he, fallingProduct, Finset.prod_eq_zero (Finset.mem_range.mpr hi) (sub_self _)]
  have hgood {j : ℕ} (hj : j ≤ d) (h : (j : ℝ) ≤ x + 1) : a j ≤ f j := by
    by_cases hm : j ≤ m
    · apply fallingProduct_mono
      · have hm' : (j : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      · linarith
    · rw [ha hj (by omega)]
      apply Finset.prod_nonneg
      intro i hi
      have hi' : ((i + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Finset.mem_range.mp hi
      push_cast at hi'
      linarith
  have hb (j : ℕ) : 0 ≤ b j := by
    have he : (m : ℝ) + j - 1 = ↑(m + j - 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    dsimp only [b]
    rw [he]
    exact fallingProduct_natCast_nonneg _ _
  -- When j > x + 1 the product can be negative, but its magnitude is less than d!
  -- and the corresponding reflected product is at least d!.
  have hbad {j : ℕ} (hj : j ≤ d) (h : x + 1 < (j : ℝ)) : a j - b j < f j := by
    have hjd : (j : ℝ) ≤ d := by exact_mod_cast hj
    have hjm : m + 1 < j := by exact_mod_cast (show (m : ℝ) + 1 < j by linarith)
    have hmd' : (d : ℝ) ≤ m + (j : ℝ) - 1 := by
      have hmj : d + 1 ≤ m + j := by dsimp [m] at *; omega
      have hmj' : (d : ℝ) + 1 ≤ m + j := by exact_mod_cast hmj
      linarith
    have hfac : (d.factorial : ℝ) ≤ b j := by
      dsimp only [b]
      rw [← fallingProduct_at_degree]
      exact fallingProduct_mono (by linarith) hmd'
    have hf := abs_fallingProduct_lt_factorial (by linarith : 0 ≤ x + d - j)
      (by linarith : x + d - j < (d : ℝ) - 1)
    rw [ha hj (by omega), zero_sub]
    exact (neg_le_neg hfac).trans_lt (abs_lt.mp hf).1
  by_cases h : ∃ j ∈ Finset.range (d + 1), x + 1 < (j : ℝ) ∧ 0 < w j
  · obtain ⟨j, hj, hjx, hwj⟩ := h
    have hlt : ∑ i ∈ Finset.range (d + 1), w i * (a i - b i) <
        ∑ i ∈ Finset.range (d + 1), w i * f i := by
      apply Finset.sum_lt_sum
      · intro i hi
        apply mul_le_mul_of_nonneg_left _ (hw i)
        have hid := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hin : (i : ℝ) ≤ x + 1
        · exact (sub_le_self _ (hb i)).trans (hgood hid hin)
        · exact (hbad hid (lt_of_not_ge hin)).le
      · exact ⟨j, hj, mul_lt_mul_of_pos_left (hbad (by
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjx) hwj⟩
    have hn : 0 ≤ ∑ i ∈ Finset.range (d + 1), w i * (a i - b i) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact sub_nonneg.mpr hreflect
    exact hn.trans_lt hlt
  · apply Finset.sum_pos'
    · intro i hi
      by_cases hin : (i : ℝ) ≤ x + 1
      · apply mul_nonneg (hw i)
        refine (show 0 ≤ a i from ?_).trans
          (hgood (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hin)
        have hid := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have he : (m : ℝ) + d - i = ↑(m + d - i) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add]
        dsimp only [a]
        rw [he]
        exact fallingProduct_natCast_nonneg _ _
      · have hw' : w i = 0 := le_antisymm
          (le_of_not_gt (fun hpos => h ⟨i, hi, lt_of_not_ge hin, hpos⟩)) (hw i)
        simp [hw']
    · refine ⟨0, by simp, mul_pos hw0 ?_⟩
      apply Finset.prod_pos
      intro i hi
      have hi' : (i : ℝ) < d := by exact_mod_cast Finset.mem_range.mp hi
      simp only [Nat.cast_zero, sub_zero]
      linarith

-- For each dependent support, choose one kernel vector on which the objective is nonzero.
-- Its minimizing supports give simplicial cones whose interiors are disjoint.
section Cone

open Module

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

private def IsConeMinimum (A : (ι → ℝ) →ₗ[ℝ] V) (c : (ι → ℝ) →ₗ[ℝ] ℝ)
    (u : ι → ℝ) : Prop :=
  0 ≤ u ∧ ∀ v : ι → ℝ, 0 ≤ v → A v = A u → c u ≤ c v

private def IsGenericCost (A : (ι → ℝ) →ₗ[ℝ] V) (c : (ι → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ s : Finset ι,
    (∃ q : ι → ℝ, A q = 0 ∧ (∀ i ∉ s, q i = 0) ∧ q ≠ 0) →
    ∃ q : ι → ℝ, A q = 0 ∧ (∀ i ∉ s, q i = 0) ∧ c q ≠ 0

section

variable [Finite ι]

private theorem exists_generic_cost (A : (ι → ℝ) →ₗ[ℝ] V) : ∃ c, IsGenericCost A c := by
  classical
  let D := {s : Finset ι // ∃ q : ι → ℝ, A q = 0 ∧ (∀ i ∉ s, q i = 0) ∧ q ≠ 0}
  have h (s : D) := s.property
  choose q hA hs hq using h
  let eval (s : D) : ((ι → ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun c => c (q s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hproper (s : D) : (eval s).ker ≠ ⊤ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hq s)
    intro he
    have hm : (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ) ∈ (eval s).ker := he ▸ Submodule.mem_top
    exact hi (LinearMap.mem_ker.mp hm)
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun s => (eval s).ker) hproper
  refine ⟨c, ?_⟩
  intro s hdep
  let t : D := ⟨s, hdep⟩
  exact ⟨q t, hA t, hs t, hc t⟩

private theorem eventually_nonneg_perturb {u q : ι → ℝ} (hu : 0 ≤ u)
    (hq : ∀ i, u i = 0 → 0 ≤ q i) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ u + t • q := by
  apply Filter.eventually_all.mpr
  intro i
  by_cases hi : u i = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    change 0 ≤ u i + t * q i
    simpa [hi] using mul_nonneg ht.le (hq i hi)
  · have htend : Tendsto (fun t : ℝ => u i + t * q i) (𝓝[>] 0) (𝓝 (u i)) := by
      have hc : Continuous (fun t : ℝ => u i + t * q i) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hi' : 0 < u i := lt_of_le_of_ne (hu i) (Ne.symm hi)
    exact (htend.eventually (Ioi_mem_nhds hi')).mono fun _ ht => ht.le

private theorem coneMinimum_basic {A : (ι → ℝ) →ₗ[ℝ] V} {c : (ι → ℝ) →ₗ[ℝ] ℝ}
    (hc : IsGenericCost A c) {u : ι → ℝ} (hu : IsConeMinimum A c u)
    {p : ι → ℝ} (hp : A p = 0) (hp0 : ∀ i, u i = 0 → p i = 0) : p = 0 := by
  classical
  let instIndex : Fintype ι := Fintype.ofFinite ι
  by_contra hne
  let s := Finset.univ.filter fun i => u i ≠ 0
  have hz (i : ι) : i ∉ s ↔ u i = 0 := by simp [s]
  obtain ⟨q, hAq, hq0, hq⟩ := hc s ⟨p, hp, fun i hi => hp0 i ((hz i).mp hi), hne⟩
  have h1 := eventually_nonneg_perturb hu.1 (q := q) fun i hi => by
    rw [hq0 i ((hz i).mpr hi)]
  have h2 := eventually_nonneg_perturb hu.1 (q := -q) fun i hi => by
    simp [hq0 i ((hz i).mpr hi)]
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hplus, hminus⟩ := (htpos.and (h1.and h2)).exists
  have hplus' := hu.2 _ hplus (by simp [hAq])
  have hminus' := hu.2 _ hminus (by simp [hAq])
  simp only [map_add, map_smul, map_neg, smul_eq_mul, mul_neg] at hplus' hminus'
  exact hq ((mul_eq_zero.mp (by linarith : t * c q = 0)).resolve_left ht.ne')

private theorem coneMinimum_unique {A : (ι → ℝ) →ₗ[ℝ] V} {c : (ι → ℝ) →ₗ[ℝ] ℝ}
    (hc : IsGenericCost A c) {u v : ι → ℝ} (hu : IsConeMinimum A c u)
    (hv : IsConeMinimum A c v) (he : A u = A v) : u = v := by
  let w := (1 / 2 : ℝ) • (u + v)
  have hwA : A w = A u := by
    dsimp only [w]
    rw [map_smul, map_add, ← he, ← two_smul ℝ, smul_smul]
    norm_num
  have hcv := le_antisymm (hu.2 v hv.1 he.symm) (hv.2 u hu.1 he)
  have hcw : c w = c u := by simp [w, hcv]; ring
  have hw : IsConeMinimum A c w :=
    ⟨smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (add_nonneg hu.1 hv.1), fun v hv h =>
      hcw.symm ▸ hu.2 v hv (h.trans hwA)⟩
  have h := coneMinimum_basic hc hw (p := u - v) (by simp [he]) (fun i hi => by
    change (1 / 2 : ℝ) * (u i + v i) = 0 at hi
    change u i - v i = 0
    linarith only [hi, show 0 ≤ u i from hu.1 i, show 0 ≤ v i from hv.1 i])
  exact sub_eq_zero.mp h

private theorem coneMinimum_transfer {A : (ι → ℝ) →ₗ[ℝ] V} {c : (ι → ℝ) →ₗ[ℝ] ℝ}
    {u v : ι → ℝ} (hu : IsConeMinimum A c u) (hv : 0 ≤ v)
    (hs : ∀ i, u i = 0 → v i = 0) : IsConeMinimum A c v := by
  refine ⟨hv, fun w hw he => ?_⟩
  have hev := eventually_nonneg_perturb hu.1 (q := w - v) fun i hi => by
    change 0 ≤ w i - v i
    simpa [hs i hi] using hw i
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hnonneg⟩ := (htpos.and hev).exists
  have h := hu.2 _ hnonneg (by simp [he])
  simp only [map_add, map_sub, map_smul, smul_eq_mul, le_add_iff_nonneg_right] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h ht)

end

variable [Fintype ι]

private theorem combination_on_support (g : ι → V) (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∉ s, u i = 0) :
    Fintype.linearCombination ℝ g u = ∑ i : s, u i • g i := by
  rw [Fintype.linearCombination_apply, Finset.sum_coe_sort s (fun i => u i • g i)]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [hu i hi]).symm

private theorem coneMinimum_support_independent {g : ι → V} {c : (ι → ℝ) →ₗ[ℝ] ℝ}
    (hc : IsGenericCost (Fintype.linearCombination ℝ g) c) {u : ι → ℝ}
    (hu : IsConeMinimum (Fintype.linearCombination ℝ g) c u) :
    LinearIndepOn ℝ g (Finset.univ.filter fun i => u i ≠ 0 : Finset ι) := by
  classical
  let s := Finset.univ.filter fun i => u i ≠ 0
  apply linearIndepOn_finset_iff.mpr
  intro p hp i hi
  let q (j : ι) := if j ∈ s then p j else 0
  have hq0 (j) (hj : j ∉ s) : q j = 0 := ite_eq_right hj
  have hq : Fintype.linearCombination ℝ g q = 0 := by
    rw [combination_on_support _ _ _ hq0, Finset.sum_coe_sort s (fun j => q j • g j)]
    refine Eq.trans ?_ hp
    exact Finset.sum_congr rfl fun j hj => by simp [q, show j ∈ s from hj]
  have hz := coneMinimum_basic hc hu hq fun j hj => hq0 j (by simp [s, hj])
  have his : i ∈ s := hi
  simpa [q, his] using congrFun hz i

private def OptimalBasis (g : ι → V) (c : (ι → ℝ) →ₗ[ℝ] ℝ) :=
  {s : Finset ι // LinearIndependent ℝ (fun i : s => g i) ∧
    Submodule.span ℝ (Set.range fun i : s => g i) = ⊤ ∧
    ∃ u, IsConeMinimum (Fintype.linearCombination ℝ g) c u ∧ (∀ i, u i ≠ 0 ↔ i ∈ s)}

private instance instFiniteOptimalBasis (g : ι → V) (c : (ι → ℝ) →ₗ[ℝ] ℝ) :
    Finite (OptimalBasis g c) := by
  unfold OptimalBasis
  infer_instance

private def OptimalBasis.vectors {g : ι → V} {c : (ι → ℝ) →ₗ[ℝ] ℝ}
    (s : OptimalBasis g c) : Module.Basis (↥s.val) ℝ V :=
  Module.Basis.mk s.property.1 s.property.2.1.ge

private theorem OptimalBasis.vectors_apply {g : ι → V} {c : (ι → ℝ) →ₗ[ℝ] ℝ}
    (s : OptimalBasis g c) (i : s.val) : s.vectors i = g i := by
  simp [OptimalBasis.vectors]

private def PositiveChart {g : ι → V} {c : (ι → ℝ) →ₗ[ℝ] ℝ} (s : OptimalBasis g c)
    (x : V) : Prop :=
  ∀ i, 0 < s.vectors.repr x i

private theorem positiveChart_unique {g : ι → V} {c : (ι → ℝ) →ₗ[ℝ] ℝ}
    (hc : IsGenericCost (Fintype.linearCombination ℝ g) c) (x : V)
    {s t : OptimalBasis g c} (hs : PositiveChart s x) (ht : PositiveChart t x) : s = t := by
  classical
  have h (s : OptimalBasis g c) (hs : PositiveChart s x) :
      ∃ u, IsConeMinimum (Fintype.linearCombination ℝ g) c u ∧
        Fintype.linearCombination ℝ g u = x ∧ (∀ i, u i ≠ 0 ↔ i ∈ s.val) := by
    let u (i : ι) : ℝ := if hi : i ∈ s.val then s.vectors.repr x ⟨i, hi⟩ else 0
    obtain ⟨p, hp, hps⟩ := s.property.2.2
    have hzero (i) (hi : i ∉ s.val) : u i = 0 := dite_eq_right hi
    have hneq (i) : u i ≠ 0 ↔ i ∈ s.val := by
      by_cases hi : i ∈ s.val
      · simp [u, hi, (hs ⟨i, hi⟩).ne']
      · simp [u, hi]
    refine ⟨u, coneMinimum_transfer hp ?_ (fun i h => hzero i (by simpa [h] using hps i)), ?_,
      hneq⟩
    · intro i
      change 0 ≤ u i
      by_cases hi : i ∈ s.val
      · simpa [u, hi] using (hs ⟨i, hi⟩).le
      · rw [hzero i hi]
    · rw [combination_on_support _ _ _ hzero]
      simpa [u, OptimalBasis.vectors_apply] using s.vectors.sum_repr x
  obtain ⟨u, hu, hux, hus⟩ := h s hs
  obtain ⟨v, hv, hvx, hvt⟩ := h t ht
  have he := coneMinimum_unique hc hu hv (hux.trans hvx.symm)
  apply Subtype.ext
  ext i
  exact (hus i).symm.trans (he ▸ hvt i)

private theorem eventually_not_mem_submodule [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] {S : Submodule ℝ V} (hS : IsClosed (S : Set V))
    {v : V} (hv : v ∉ S) (x : V) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∉ S := by
  by_cases hx : x ∈ S
  · filter_upwards [self_mem_nhdsWithin] with t ht htmem
    have hs := S.sub_mem htmem hx
    rw [add_sub_cancel_left] at hs
    exact hv ((S.smul_mem_iff (show t ≠ 0 from (show 0 < t from ht).ne')).mp hs)
  · have hcont : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    have h : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact h.eventually (hS.isOpen_compl.mem_nhds hx)

private def FeasibleCone (g : ι → V) :=
  {x : V | ∃ u : ι → ℝ, 0 ≤ u ∧ Fintype.linearCombination ℝ g u = x}

private theorem exists_coneMinimum {n : ℕ} {g : ι → Fin (n + 1) → ℝ}
    (hg : ∀ i, g i 0 = 1) (c : (ι → ℝ) →ₗ[ℝ] ℝ) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ FeasibleCone g) :
    ∃ u, IsConeMinimum (Fintype.linearCombination ℝ g) c u ∧
      Fintype.linearCombination ℝ g u = x := by
  let A := Fintype.linearCombination ℝ g
  let P : Set (ι → ℝ) := {u | 0 ≤ u ∧ A u = x}
  have hform : P = Set.Icc 0 (fun _ => x 0) ∩ A ⁻¹' {x} := by
    ext u
    constructor
    · rintro ⟨hu, he⟩
      have hsum : ∑ i, u i = x 0 := by
        simpa [A, Fintype.linearCombination_apply, Finset.sum_apply, hg, smul_eq_mul]
          using congrFun he 0
      refine ⟨⟨hu, fun i => ?_⟩, he⟩
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ i)
    · rintro ⟨hu, he⟩
      exact ⟨hu.1, he⟩
  have hcompact : IsCompact P := by
    rw [hform]
    exact isCompact_Icc.inter_right (isClosed_singleton.preimage A.continuous_of_finiteDimensional)
  obtain ⟨u, hu, hopt⟩ := hcompact.exists_isMinOn hx c.continuous_of_finiteDimensional.continuousOn
  exact ⟨u, ⟨hu.1, fun v hv he => hopt ⟨hv, he.trans hu.2⟩⟩, hu.2⟩

private theorem positiveChart_exists {n : ℕ} {g : ι → Fin (n + 1) → ℝ}
    (hg : ∀ i, g i 0 = 1) {c : (ι → ℝ) →ₗ[ℝ] ℝ}
    (hc : IsGenericCost (Fintype.linearCombination ℝ g) c) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ FeasibleCone g)
    (hs : ∀ s : Finset ι, Submodule.span ℝ (Set.range fun i : s => g i) ≠ ⊤ →
      x ∉ Submodule.span ℝ (Set.range fun i : s => g i)) :
    ∃ s : OptimalBasis g c, PositiveChart s x := by
  classical
  obtain ⟨u, hu, he⟩ := exists_coneMinimum hg c hx
  let s := Finset.univ.filter fun i => u i ≠ 0
  have hmem (i) : u i ≠ 0 ↔ i ∈ s := by simp [s]
  have hrep : ∑ i : s, u i • g i = x :=
    (combination_on_support _ _ _ (fun i hi => not_not.mp ((hmem i).not.mpr hi))).symm.trans he
  have hspan : Submodule.span ℝ (Set.range fun i : s => g i) = ⊤ := by
    by_contra hn
    apply hs s hn
    rw [← hrep]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b : OptimalBasis g c := ⟨s, coneMinimum_support_independent hc hu, hspan, u, hu, hmem⟩
  refine ⟨b, fun i => ?_⟩
  have heq : ∑ j : s, u j • b.vectors j = x := by simpa [OptimalBasis.vectors_apply] using hrep
  have hre := congrArg b.vectors.equivFun heq
  have hui : 0 < u i := (hu.1 i).lt_of_ne (((hmem i).mpr i.property).symm)
  rw [map_sum] at hre
  have hcoord : b.vectors.repr x i = u i := by
    simpa [Module.Basis.equivFun_apply, Finset.sum_apply, Module.Basis.repr_self,
      Finsupp.single_apply] using (congrFun hre i).symm
  simpa [hcoord] using hui

-- A point belongs to this chart if a small displacement along v moves it into the
-- interior of the cone. Only facets facing away from v require a strict inequality.
private def HalfOpenChart {g : ι → V} {c : (ι → ℝ) →ₗ[ℝ] ℝ} (s : OptimalBasis g c)
    (v x : V) : Prop :=
  ∀ i, 0 ≤ s.vectors.repr x i ∧ (s.vectors.repr v i < 0 → 0 < s.vectors.repr x i)

private theorem eventually_add_mul_pos_iff (a b : ℝ) (hb : b ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < a + t * b ↔ 0 ≤ a ∧ (b < 0 → 0 < a) := by
  have hcont : Continuous (fun t : ℝ => a + t * b) := by fun_prop
  have htend : Tendsto (fun t : ℝ => a + t * b) (𝓝[>] 0) (𝓝 a) := by
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · filter_upwards [htend.eventually (Iio_mem_nhds ha)] with t ht
    exact iff_of_false (not_lt.mpr ht.le) (fun h => ha.not_ge h.1)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rcases lt_or_gt_of_ne hb with hneg | hpos
    · simpa [hneg] using (mul_neg_of_pos_of_neg ht hneg).le
    · simp [mul_pos ht hpos, hpos.not_gt]
  · filter_upwards [htend.eventually (Ioi_mem_nhds ha)] with t ht
    exact iff_of_true ht ⟨ha.le, fun _ => ha⟩

private theorem eventually_positiveChart_iff {g : ι → V} {c : (ι → ℝ) →ₗ[ℝ] ℝ}
    (s : OptimalBasis g c) {v : V} (hv : ∀ i, s.vectors.repr v i ≠ 0) (x : V) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, PositiveChart s (x + t • v) ↔ HalfOpenChart s v x := by
  have hev := Filter.eventually_all.mpr fun i => eventually_add_mul_pos_iff
    (s.vectors.repr x i) (s.vectors.repr v i) (hv i)
  filter_upwards [hev] with t ht
  simp only [PositiveChart, HalfOpenChart, map_add, map_smul, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul]
  exact forall_congr' ht

private theorem exists_halfOpen_cone_partition {n : ℕ} [Nonempty ι]
    (g : ι → Fin (n + 1) → ℝ) (hg : ∀ i, g i 0 = 1)
    (hspan : Submodule.span ℝ (Set.range g) = ⊤) :
    ∃ (c : (ι → ℝ) →ₗ[ℝ] ℝ) (v : Fin (n + 1) → ℝ), 0 < v 0 ∧
      (∀ (s : OptimalBasis g c) i, s.vectors.repr v i ≠ 0) ∧
      (∀ x ∈ FeasibleCone g, ∃! s : OptimalBasis g c, HalfOpenChart s v x) ∧
      (∀ (x : Fin (n + 1) → ℝ) (s t : OptimalBasis g c),
        HalfOpenChart s (-v) x → HalfOpenChart t (-v) x → s = t) := by
  classical
  let A := Fintype.linearCombination ℝ g
  obtain ⟨c, hc⟩ := exists_generic_cost A
  let U (s : Finset ι) := Submodule.span ℝ (Set.range fun i : s => g i)
  let S := {s : Finset ι // U s ≠ ⊤}
  let T := Σ s : OptimalBasis g c, ↥s.val
  let W (s : S ⊕ T) : Submodule ℝ (Fin (n + 1) → ℝ) := s.elim
    (fun s => U s.val) (fun si => (si.1.vectors.coord si.2).ker)
  have hW (s : S ⊕ T) : W s ≠ ⊤ := by
    rcases s with s | ⟨b, i⟩
    · exact s.property
    · intro h
      have he : b.vectors i ∈ W (Sum.inr ⟨b, i⟩) := by rw [h]; trivial
      have hzero := LinearMap.mem_ker.mp (show b.vectors i ∈ (b.vectors.coord i).ker from he)
      simp at hzero
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W hW
  have hArange : LinearMap.range A = ⊤ := by
    simpa only [A, Fintype.range_linearCombination] using hspan
  obtain ⟨p, hp⟩ : w ∈ LinearMap.range A := by rw [hArange]; trivial
  let z := A (fun _ => 1)
  have hwpos : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < 1 + t * p i := by
    apply Filter.eventually_all.mpr
    intro i
    have h : Continuous (fun t : ℝ => 1 + t * p i) := by fun_prop
    have ht : Tendsto (fun t : ℝ => 1 + t * p i) (𝓝[>] 0) (𝓝 1) := by
      simpa using (h.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact ht.eventually (Ioi_mem_nhds zero_lt_one)
  have hwgen := Filter.eventually_all.mpr fun s =>
    eventually_not_mem_submodule (W s).isClosed_of_finiteDimensional (hw s) z
  obtain ⟨t, htp, htg⟩ := (hwpos.and hwgen).exists
  let v := z + t • w
  have hvA : A (fun i => 1 + t * p i) = v := by
    change A ((fun _ => 1) + t • p) = v
    simp [v, z, hp]
  have hv0 : 0 < v 0 := by
    rw [← hvA]
    simpa [A, Fintype.linearCombination_apply, Finset.sum_apply, hg, smul_eq_mul]
      using (Finset.sum_pos (fun i _ => htp i) Finset.univ_nonempty)
  have hvcoord (s : OptimalBasis g c) (i : s.val) : s.vectors.repr v i ≠ 0 :=
    htg (Sum.inr ⟨s, i⟩)
  refine ⟨c, v, hv0, hvcoord, fun x hx => ?_, fun x s t hs ht => ?_⟩
  · have hevS := Filter.eventually_all.mpr fun s : S =>
      eventually_not_mem_submodule (U s.val).isClosed_of_finiteDimensional
        (htg (Sum.inl s)) x
    have hevB := Filter.eventually_all.mpr fun s : OptimalBasis g c =>
      eventually_positiveChart_iff s (hvcoord s) x
    have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨ε, hε, hS, hB⟩ := (htpos.and (hevS.and hevB)).exists
    obtain ⟨u, hu, hux⟩ := hx
    have hf : x + ε • v ∈ FeasibleCone g := by
      refine ⟨u + ε • (fun i => 1 + t * p i), ?_, by simp [A, ← hux, ← hvA]⟩
      intro i
      exact add_nonneg (hu i) (mul_nonneg hε.le (htp i).le)
    obtain ⟨s, hs⟩ := positiveChart_exists hg hc hf fun s hn => hS ⟨s, hn⟩
    exact ⟨s, (hB s).mp hs, fun b hb => positiveChart_unique hc _
      ((hB b).mpr hb) hs⟩
  · have hneg (b : OptimalBasis g c) (i : b.val) : b.vectors.repr (-v) i ≠ 0 := by
      simpa using hvcoord b i
    obtain ⟨_, hs', ht'⟩ := ((eventually_positiveChart_iff s (hneg s) x).and
      (eventually_positiveChart_iff t (hneg t) x)).exists
    exact positiveChart_unique hc _ (hs'.mpr hs) (ht'.mpr ht)

end Cone

private theorem castVector_injective {n : ℕ} :
    Function.Injective (latticePointToReal (d := n)) := by
  intro x y h
  funext i
  exact Int.cast_injective (α := ℝ) (congrFun h i)

private theorem castVector_add {n : ℕ} (x y : Fin n → ℤ) :
    latticePointToReal (x + y) = latticePointToReal x + latticePointToReal y := by
  ext i
  simp [latticePointToReal]

private theorem castVector_sub {n : ℕ} (x y : Fin n → ℤ) :
    latticePointToReal (x - y) = latticePointToReal x - latticePointToReal y := by
  ext i
  simp [latticePointToReal]

private theorem castVector_sum_smul {n : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → Fin n → ℤ) (u : ι → ℤ) :
    latticePointToReal (∑ i, u i • g i) = ∑ i, (u i : ℝ) • latticePointToReal (g i) := by
  ext i
  simp [latticePointToReal, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul]

private theorem basis_repr_sum_smul {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (Fin n → ℝ)) (g : ι → Fin n → ℤ)
    (hg : ∀ i, latticePointToReal (g i) = b i) (u : ι → ℤ) (i : ι) :
    b.repr (latticePointToReal (∑ j, u j • g j)) i = (u i : ℝ) := by
  classical
  rw [castVector_sum_smul]
  simp [hg, Module.Basis.repr_self, Finsupp.single_apply]

-- Use [0, 1) for a closed facet and (0, 1] for an open facet.
-- Reflection interchanges these choices in every coordinate.
private def AtomCoord (w a : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ 1 ∧ (w < 0 → 0 < a) ∧ (0 < w → a < 1)

private theorem atomCoord_reflect {w a : ℝ} (h : AtomCoord w a) :
    AtomCoord (-w) (1 - a) := by
  obtain ⟨h0, h1, hneg, hpos⟩ := h
  refine ⟨by linarith, by linarith, fun hw => ?_, fun hw => ?_⟩
  · linarith [hpos (by linarith : 0 < w)]
  · linarith [hneg (by linarith : w < 0)]

private theorem exists_atomCoord {w a : ℝ} (hw : w ≠ 0) (ha : 0 ≤ a)
    (ha' : w < 0 → 0 < a) : ∃ k : ℕ, AtomCoord w (a - k) := by
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · let k := ⌈a⌉ - 1
    have hak : (k : ℝ) < a := by
      simp only [k, Int.cast_sub, Int.cast_one]
      linarith [Int.ceil_lt_add_one a]
    have hk : 0 ≤ k := by
      have hceil : (0 : ℝ) < ⌈a⌉ := (ha' hneg).trans_le (Int.le_ceil a)
      have hceil' : (0 : ℤ) < ⌈a⌉ := by exact_mod_cast hceil
      dsimp [k]
      omega
    have hcoe : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
    refine ⟨k.toNat, ?_⟩
    rw [hcoe]
    have hle : a - (k : ℝ) ≤ 1 := by
      simp only [k, Int.cast_sub, Int.cast_one]
      linarith [Int.le_ceil a]
    exact ⟨sub_nonneg.mpr hak.le, hle, fun _ => sub_pos.mpr hak, fun h => (hneg.not_gt h).elim⟩
  · let k := ⌊a⌋₊
    have hle := Nat.floor_le ha
    have hlt := Nat.lt_floor_add_one a
    exact ⟨k, sub_nonneg.mpr hle, by dsimp [k]; linarith,
      fun h => (hpos.not_gt h).elim, fun _ => by dsimp [k]; linarith⟩

private theorem atomCoord_steps_injective {w a b : ℝ} (hw : w ≠ 0)
    (ha : AtomCoord w a) (hb : AtomCoord w b) {i j : ℕ}
    (he : a + i = b + j) : i = j := by
  have hab : a < b + 1 := by
    rcases lt_or_gt_of_ne hw with hneg | hpos
    · linarith [ha.2.1, hb.2.2.1 hneg]
    · linarith [ha.2.2.2 hpos, hb.1]
  have hba : b < a + 1 := by
    rcases lt_or_gt_of_ne hw with hneg | hpos
    · linarith [hb.2.1, ha.2.2.1 hneg]
    · linarith [hb.2.2.2 hpos, ha.1]
  rcases lt_trichotomy i j with hij | heq | hji
  · have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith
  · exact heq
  · have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
    linarith

private def ChartAtoms {n : ℕ} {ι : Type*}
    (b : Module.Basis ι ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :=
  {z : Fin n → ℤ // ∀ i, AtomCoord (b.repr v i) (b.repr (latticePointToReal z) i)}

open scoped Pointwise in
private instance instFiniteChartAtoms {n : ℕ} {ι : Type*}
    (b : Module.Basis ι ℝ (Fin n → ℝ)) (v : Fin n → ℝ) : Finite (ChartAtoms b v) := by
  classical
  have instFiniteIndex : Finite ι := Module.Finite.finite_basis b
  let instIndex : Fintype ι := Fintype.ofFinite ι
  let box : Set (Fin n → ℝ) := b.equivFun.symm '' Icc (0 : ι → ℝ) 1
  have hcomp : IsCompact box :=
    isCompact_Icc.image b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  let P := LatticePointEnumerator.latticePointSet n box 1
  have hP : P.Finite := LatticePointEnumerator.finite_latticePointSet n box 1 hcomp.isBounded
  let instFinitePoints : Finite P := hP.to_subtype
  let f : ChartAtoms b v → P := fun z => ⟨latticePointToReal z.val, by
    change latticePointToReal z.val ∈ (1 : ℝ) • box ∩
      (LatticePointEnumerator.stdLattice n : Set (Fin n → ℝ))
    rw [one_smul]
    refine ⟨⟨b.equivFun (latticePointToReal z.val), ⟨fun i => (z.property i).1, fun i => ?_⟩,
      b.equivFun.symm_apply_apply _⟩, ?_⟩
    · exact (z.property i).2.1
    · exact LatticePointEnumerator.mem_stdLattice_iff.mpr fun i => ⟨z.val i, rfl⟩⟩
  exact Finite.of_injective f fun x y h =>
    Subtype.ext (castVector_injective (congrArg Subtype.val h))

private theorem chartAtoms_height {n : ℕ} {ι : Type*}
    (b : Module.Basis ι ℝ (Fin (n + 1) → ℝ)) (hb : ∀ i, b i 0 = 1)
    {v : Fin (n + 1) → ℝ} (hv : 0 < v 0) (z : ChartAtoms b v) :
    0 ≤ z.val 0 ∧ z.val 0 ≤ n := by
  have instFiniteIndex : Finite ι := Module.Finite.finite_basis b
  let instIndex : Fintype ι := Fintype.ofFinite ι
  have hsum (x : Fin (n + 1) → ℝ) : ∑ i, b.repr x i = x 0 := by
    simpa [Finset.sum_apply, hb, smul_eq_mul] using congrFun (b.sum_repr x) 0
  have hp : ∃ i, 0 < b.repr v i := by
    by_contra! h
    exact hv.not_ge ((hsum v).symm.trans_le (Finset.sum_nonpos fun i _ => h i))
  obtain ⟨i, hi⟩ := hp
  have hle := Finset.sum_lt_sum (fun j _ => (z.property j).2.1)
    ⟨i, Finset.mem_univ i, (z.property i).2.2.2 hi⟩
  have h0 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (z.property j).1
  have hcard : Fintype.card ι = n + 1 := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis (Pi.basisFun ℝ _)]
    simp
  rw [hsum] at h0 hle
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard] at hle
  change 0 ≤ (z.val 0 : ℝ) at h0
  change (z.val 0 : ℝ) < ((n + 1 : ℕ) : ℝ) at hle
  have hi' : z.val 0 < (n : ℤ) + 1 := by exact_mod_cast hle
  exact ⟨by exact_mod_cast h0, by omega⟩

private theorem chartAtoms_add_steps {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (Fin n → ℝ)) (g : ι → Fin n → ℤ)
    (hg : ∀ i, latticePointToReal (g i) = b i) {v : Fin n → ℝ} (z : ChartAtoms b v)
    (u : ι → ℕ) (i : ι) :
    b.repr (latticePointToReal (z.val + ∑ j, (u j : ℤ) • g j)) i =
      b.repr (latticePointToReal z.val) i + u i := by
  rw [castVector_add, map_add, Finsupp.add_apply, basis_repr_sum_smul b g hg]
  simp

private theorem chartAtoms_add_steps_injective {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (Fin n → ℝ)) (g : ι → Fin n → ℤ)
    (hg : ∀ i, latticePointToReal (g i) = b i) {v : Fin n → ℝ} (hv : ∀ i, b.repr v i ≠ 0)
    {z z' : ChartAtoms b v} {u u' : ι → ℕ}
    (he : z.val + ∑ j, (u j : ℤ) • g j = z'.val + ∑ j, (u' j : ℤ) • g j) :
    z = z' ∧ u = u' := by
  have hu : u = u' := by
    funext i
    apply atomCoord_steps_injective (hv i) (z.property i) (z'.property i)
    simpa only [chartAtoms_add_steps b g hg] using
      congrArg (fun z => b.repr (latticePointToReal z) i) he
  exact ⟨Subtype.ext (add_right_cancel (hu ▸ he)), hu⟩

private theorem chartAtoms_add_steps_surjective {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (Fin n → ℝ)) (g : ι → Fin n → ℤ)
    (hg : ∀ i, latticePointToReal (g i) = b i) {v : Fin n → ℝ} (hv : ∀ i, b.repr v i ≠ 0)
    {x : Fin n → ℤ} (hx : ∀ i, 0 ≤ b.repr (latticePointToReal x) i ∧
      (b.repr v i < 0 → 0 < b.repr (latticePointToReal x) i)) :
    ∃ (z : ChartAtoms b v) (u : ι → ℕ), z.val + ∑ j, (u j : ℤ) • g j = x := by
  choose u hu using fun i => exists_atomCoord (hv i) (hx i).1 (hx i).2
  let z := x - ∑ j, (u j : ℤ) • g j
  have hz (i) : b.repr (latticePointToReal z) i = b.repr (latticePointToReal x) i - u i := by
    dsimp only [z]
    rw [castVector_sub, map_sub, Finsupp.sub_apply, basis_repr_sum_smul b g hg]
    simp
  exact ⟨⟨z, fun i => (hz i).symm ▸ hu i⟩, u, sub_add_cancel _ _⟩

private def chartAtoms_reflect {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (Fin n → ℝ)) (g : ι → Fin n → ℤ)
    (hg : ∀ i, latticePointToReal (g i) = b i) (v : Fin n → ℝ) (z : ChartAtoms b v) :
    ChartAtoms b (-v) :=
  ⟨(∑ i, g i) - z.val, fun i => by
    have hsum : b.repr (latticePointToReal (∑ j, g j)) i = 1 := by
      simpa using basis_repr_sum_smul b g hg (fun _ => 1) i
    rw [castVector_sub, map_sub, Finsupp.sub_apply, hsum, map_neg, Finsupp.neg_apply]
    exact atomCoord_reflect (z.property i)⟩

private theorem chartAtoms_reflect_injective {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (Fin n → ℝ)) (g : ι → Fin n → ℤ)
    (hg : ∀ i, latticePointToReal (g i) = b i) (v : Fin n → ℝ) :
    Function.Injective (chartAtoms_reflect b g hg v) := by
  intro z z' h
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  change (∑ i, g i) - z.val = (∑ i, g i) - z'.val at h'
  calc
    z.val = (∑ i, g i) - ((∑ i, g i) - z.val) := by abel
    _ = (∑ i, g i) - ((∑ i, g i) - z'.val) := by rw [h']
    _ = z'.val := by abel

private def SliceSteps (ι : Type*) [Fintype ι] (k : ℕ) (h : ℤ) :=
  {a : ι → ℕ // h + (↑(∑ i, a i) : ℤ) = k}

open scoped Classical in
private def sliceStepsEquiv {ι : Type*} [Fintype ι] (k : ℕ) (h : ℤ) (hk : h ≤ k) :
    Sym ι ((k : ℤ) - h).toNat ≃ SliceSteps ι k h :=
  (Sym.equivNatSumOfFintype ι _).trans (Equiv.subtypeEquivRight fun u => by
    have hcast := Int.toNat_of_nonneg (sub_nonneg.mpr hk)
    omega)

private instance instFiniteSliceSteps (ι : Type*) [Fintype ι] (k : ℕ) (h : ℤ) :
    Finite (SliceSteps ι k h) := by
  classical
  by_cases hk : h ≤ k
  · exact Finite.of_equiv _ (sliceStepsEquiv k h hk)
  · have instEmpty : IsEmpty (SliceSteps ι k h) := ⟨fun ⟨a, ha⟩ => hk (by omega)⟩
    infer_instance

private theorem card_sliceSteps {ι : Type*} [Fintype ι] {d k h : ℕ}
    (hi : Fintype.card ι = d + 1) (hk : h ≤ k + d) :
    Nat.card (SliceSteps ι k (h : ℤ)) = (k + d - h).choose d := by
  classical
  by_cases hhk : h ≤ k
  · rw [← Nat.card_congr (sliceStepsEquiv (ι := ι) k h (by exact_mod_cast hhk)),
      Sym.natCard_sym_eq_choose, Nat.card_eq_fintype_card, hi]
    have he : ((k : ℤ) - (h : ℤ)).toNat = k - h := by omega
    rw [he]
    have hsum : d + 1 + (k - h) - 1 = k + d - h := by omega
    rw [hsum, ← Nat.choose_symm (by omega : d ≤ k + d - h)]
    congr 1
    omega
  · have hempty : IsEmpty (SliceSteps ι k (h : ℤ)) := ⟨fun ⟨a, ha⟩ => hhk (by omega)⟩
    rw [Nat.card_eq_zero.mpr (.inl hempty), Nat.choose_eq_zero_of_lt (by omega)]

section LatticeCone

variable {ι : Type*} [Fintype ι] {d : ℕ}

private def realGenerators (g : ι → Fin (d + 1) → ℤ) : ι → Fin (d + 1) → ℝ :=
  fun i => latticePointToReal (g i)

private def ConeSlice (g : ι → Fin (d + 1) → ℤ) (k : ℕ) :=
  {x : Fin (d + 1) → ℤ // x 0 = k ∧ latticePointToReal x ∈ FeasibleCone (realGenerators g)}

private theorem halfOpenChart_mem_cone {g : ι → Fin (d + 1) → ℤ}
    {c : (ι → ℝ) →ₗ[ℝ] ℝ} (s : OptimalBasis (realGenerators g) c)
    {x v : Fin (d + 1) → ℝ} (hx : HalfOpenChart s v x) :
    x ∈ FeasibleCone (realGenerators g) := by
  classical
  let u (i : ι) : ℝ := if hi : i ∈ s.val then s.vectors.repr x ⟨i, hi⟩ else 0
  have hu (i : ι) (hi : i ∉ s.val) : u i = 0 := dite_eq_right hi
  refine ⟨u, fun i => ?_, ?_⟩
  · by_cases hi : i ∈ s.val
    · simpa [u, hi] using (hx ⟨i, hi⟩).1
    · simp [u, hi]
  · rw [combination_on_support _ _ _ hu]
    simpa [u, OptimalBasis.vectors_apply] using s.vectors.sum_repr x

omit [Fintype ι] in
private theorem sum_steps_height (g : ι → Fin (d + 1) → ℤ) (hg : ∀ i, g i 0 = 1)
    {s : Finset ι} (u : s → ℕ) :
    (∑ i : s, (u i : ℤ) • g i) 0 = (↑(∑ i : s, u i) : ℤ) := by
  simp [Finset.sum_apply, zsmul_eq_mul, hg, Nat.cast_sum]

private def coneSliceEmbedding {g : ι → Fin (d + 1) → ℤ} (hg : ∀ i, g i 0 = 1)
    {c : (ι → ℝ) →ₗ[ℝ] ℝ} {v : Fin (d + 1) → ℝ} {k : ℕ}
    (hv : ∀ (s : OptimalBasis (realGenerators g) c) i, s.vectors.repr v i ≠ 0)
    (huniq : ∀ x (s t : OptimalBasis (realGenerators g) c),
      HalfOpenChart s v x → HalfOpenChart t v x → s = t) :
    (Σ s : OptimalBasis (realGenerators g) c,
      Σ z : ChartAtoms s.vectors v, SliceSteps s.val k (z.val 0)) ↪ ConeSlice g k := by
  let f (a : Σ s : OptimalBasis (realGenerators g) c,
      Σ z : ChartAtoms s.vectors v, SliceSteps s.val k (z.val 0)) :=
    a.2.1.val + ∑ i : a.1.val, (a.2.2.val i : ℤ) • g i
  have hchart (a : Σ s : OptimalBasis (realGenerators g) c,
      Σ z : ChartAtoms s.vectors v, SliceSteps s.val k (z.val 0)) :
      HalfOpenChart a.1 v (latticePointToReal (f a)) := by
    intro i
    have h := chartAtoms_add_steps a.1.vectors (fun i : a.1.val => g i)
      (fun i => (a.1.vectors_apply i).symm) a.2.1 a.2.2.val i
    change a.1.vectors.repr (latticePointToReal (f a)) i = _ at h
    rw [h]
    exact ⟨add_nonneg (a.2.1.property i).1 (Nat.cast_nonneg _), fun hi =>
      add_pos_of_pos_of_nonneg ((a.2.1.property i).2.2.1 hi) (Nat.cast_nonneg _)⟩
  refine ⟨fun a => ⟨f a, ?_, halfOpenChart_mem_cone a.1 (hchart a)⟩, ?_⟩
  · change a.2.1.val 0 + _ = k
    rw [sum_steps_height g hg a.2.2.val]
    exact a.2.2.property
  · rintro ⟨s, z, a⟩ ⟨t, z', a'⟩ he
    have hval : f ⟨s, z, a⟩ = f ⟨t, z', a'⟩ := congrArg Subtype.val he
    have hst := huniq _ s t (hchart ⟨s, z, a⟩) (by rw [hval]; exact hchart ⟨t, z', a'⟩)
    subst t
    have h := chartAtoms_add_steps_injective s.vectors (fun i : s.val => g i)
      (fun i => (s.vectors_apply i).symm) (hv s) (z := z) (z' := z')
      (u := a.val) (u' := a'.val) hval
    obtain ⟨rfl, hh⟩ := h
    have ha : a = a' := Subtype.ext hh
    subst a'
    rfl

private theorem coneSliceEmbedding_surjective {g : ι → Fin (d + 1) → ℤ}
    (hg : ∀ i, g i 0 = 1) {c : (ι → ℝ) →ₗ[ℝ] ℝ}
    {v : Fin (d + 1) → ℝ} {k : ℕ}
    (hv : ∀ (s : OptimalBasis (realGenerators g) c) i, s.vectors.repr v i ≠ 0)
    (huniq : ∀ x (s t : OptimalBasis (realGenerators g) c),
      HalfOpenChart s v x → HalfOpenChart t v x → s = t)
    (hcover : ∀ x ∈ FeasibleCone (realGenerators g),
      ∃ s : OptimalBasis (realGenerators g) c, HalfOpenChart s v x) :
    Function.Surjective (coneSliceEmbedding hg (k := k) hv huniq) := by
  intro x
  obtain ⟨s, hs⟩ := hcover _ x.property.2
  obtain ⟨z, u, hu⟩ := chartAtoms_add_steps_surjective s.vectors (fun i : s.val => g i)
    (fun i => (s.vectors_apply i).symm) (hv s) hs
  have he := congrFun hu 0
  change z.val 0 + _ = x.val 0 at he
  rw [sum_steps_height g hg u, x.property.1] at he
  exact ⟨⟨s, z, ⟨u, he⟩⟩, Subtype.ext hu⟩

private theorem sum_by_height {A : Type*} [Fintype A] {d : ℕ} (h : A → ℕ)
    (hh : ∀ a, h a ≤ d) (f : ℕ → ℕ) :
    (∑ a, f (h a)) =
      ∑ j ∈ Finset.range (d + 1), (Finset.univ.filter fun a => h a = j).card * f j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := h)
    (t := Finset.range (d + 1)) (fun a _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hh a)))]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ _a ∈ Finset.univ.filter (fun a => h a = j), f j := by
      exact Finset.sum_congr rfl fun a ha => congrArg f (Finset.mem_filter.mp ha).2
    _ = _ := by simp

-- Group the lattice points of the fundamental boxes by height. The reflected boxes
-- give a second, injective count inside the same slices.
private theorem coneSlice_binomial_expansion [Nonempty ι]
    (g : ι → Fin (d + 1) → ℤ) (hg : ∀ i, g i 0 = 1)
    (hspan : Submodule.span ℝ (Set.range (realGenerators g)) = ⊤) :
    ∃ w : ℕ → ℕ,
      (∀ k, Nat.card (ConeSlice g k) =
        ∑ j ∈ Finset.range (d + 1), w j * (k + d - j).choose d) ∧
      (∀ k : ℕ, 0 < k →
        (∑ j ∈ Finset.range (d + 1), w j * (k + j - 1).choose d) ≤
          Nat.card (ConeSlice g k)) := by
  classical
  obtain ⟨c, v, hv, hvcoord, hpart, hpart'⟩ := exists_halfOpen_cone_partition
    (realGenerators g) (fun i => by simp [realGenerators, latticePointToReal, hg]) hspan
  let S := OptimalBasis (realGenerators g) c
  let B := Σ s : S, ChartAtoms s.vectors v
  let instBases : Fintype S := Fintype.ofFinite S
  let instAtoms : Fintype B := Fintype.ofFinite B
  let h (b : B) := (b.2.val 0).toNat
  have hdim (s : S) : Fintype.card (↥s.val) = d + 1 := by
    rw [← Module.finrank_eq_card_basis s.vectors, Module.finrank_eq_card_basis (Pi.basisFun ℝ _)]
    simp
  have hh (b : B) : (h b : ℤ) = b.2.val 0 ∧ h b ≤ d := by
    have ht := chartAtoms_height b.1.vectors
      (fun i => by simp [OptimalBasis.vectors_apply, realGenerators, latticePointToReal, hg])
      hv b.2
    exact ⟨Int.toNat_of_nonneg ht.1, by dsimp [h]; omega⟩
  let e (k : ℕ) := coneSliceEmbedding hg (k := k) hvcoord
    (fun x s t hs ht => by
      obtain ⟨b, _, hb⟩ := hpart x (halfOpenChart_mem_cone s hs)
      exact (hb s hs).trans (hb t ht).symm)
  let e' (k : ℕ) := Equiv.ofBijective (e k)
    ⟨(e k).injective, coneSliceEmbedding_surjective hg hvcoord _ (fun x hx => (hpart x hx).exists)⟩
  let f (b : B) := chartAtoms_reflect b.1.vectors (fun i : b.1.val => g i)
    (fun i => (b.1.vectors_apply i).symm) v b.2
  have hf (b : B) : ((d + 1 - h b : ℕ) : ℤ) = (f b).val 0 := by
    have hcast := hh b
    change _ = (∑ i : b.1.val, g i) 0 - b.2.val 0
    rw [Finset.sum_apply, ← hcast.1]
    simp only [hg, Finset.sum_const, Finset.card_univ, hdim, nsmul_eq_mul, mul_one,
      Int.ofNat_sub (by omega : h b ≤ d + 1)]
  refine ⟨fun j => (Finset.univ.filter fun b : B => h b = j).card, fun k => ?_, fun k hk => ?_⟩
  · let reindex :
        (Σ b : B, SliceSteps b.1.val k (b.2.val 0)) ≃
          (Σ s : S, Σ z : ChartAtoms s.vectors v, SliceSteps s.val k (z.val 0)) :=
      Equiv.sigmaAssoc (fun (s : S) (z : ChartAtoms s.vectors v) => SliceSteps s.val k (z.val 0))
    rw [← Nat.card_congr (reindex.trans (e' k)), Nat.card_sigma,
      ← sum_by_height h (fun b => (hh b).2) (fun j => (k + d - j).choose d)]
    apply Finset.sum_congr rfl
    intro b _
    rw [← (hh b).1]
    exact card_sliceSteps (hdim b.1) (by have := (hh b).2; omega)
  · let instSlice : Finite (ConeSlice g k) := Finite.of_equiv _ (e' k)
    have hv' (s : S) (i : s.val) : s.vectors.repr (-v) i ≠ 0 := by
      simpa using hvcoord s i
    let emb : (Σ b : B, SliceSteps b.1.val k ((f b).val 0)) →
        (Σ s : S, Σ z : ChartAtoms s.vectors (-v), SliceSteps s.val k (z.val 0)) :=
      fun a => ⟨a.1.1, f a.1, a.2⟩
    have hemb : Function.Injective emb := by
      rintro ⟨⟨s, z⟩, a⟩ ⟨⟨t, z'⟩, a'⟩ he
      have hst := congrArg Sigma.fst he
      change s = t at hst
      subst t
      have he' := (Sigma.mk.inj_iff.mp he).2
      have he'' := eq_of_heq he'
      have hz := chartAtoms_reflect_injective s.vectors (fun i : s.val => g i)
        (fun i => (s.vectors_apply i).symm) v (congrArg Sigma.fst he'')
      change z = z' at hz
      subst z'
      cases he''
      rfl
    have hle := Nat.card_le_card_of_injective _
      ((coneSliceEmbedding hg hv' hpart').injective.comp hemb)
    rw [Nat.card_sigma] at hle
    rw [← sum_by_height h (fun b => (hh b).2) (fun j => (k + j - 1).choose d)]
    refine le_trans (le_of_eq ?_) hle
    apply Finset.sum_congr rfl
    intro b _
    rw [← hf b, card_sliceSteps (hdim b.1) (by omega)]
    congr 1
    have := (hh b).2
    omega

end LatticeCone

private def homogenizedVertex {d : ℕ} (vertices : Finset (Fin d → ℤ))
    (i : vertices) : Fin (d + 1) → ℤ :=
  Fin.cons 1 i.val

private theorem latticePolytope_eq_hull_range {d : ℕ} (vertices : Finset (Fin d → ℤ)) :
    latticePolytope vertices = convexHull ℝ (Set.range fun i : vertices =>
      latticePointToReal i.val) := by
  rw [latticePolytope]
  congr 1
  ext x
  exact ⟨fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩, fun ⟨i, hi⟩ => ⟨i, i.property, hi⟩⟩

private theorem span_homogenizedVertex {d : ℕ} {vertices : Finset (Fin d → ℤ)}
    (hfull : IsFullDimensional (latticePolytope vertices)) :
    Submodule.span ℝ (Set.range (realGenerators (homogenizedVertex vertices))) = ⊤ := by
  let S := Submodule.span ℝ (Set.range (realGenerators (homogenizedVertex vertices)))
  let F : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun p => Fin.cons (0 : ℝ) p
      map_add' := fun p q => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun t p => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  have hle : vectorSpan ℝ (Set.range fun i : vertices => latticePointToReal i.val) ≤
      S.comap F := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    have h (a : vertices) : realGenerators (homogenizedVertex vertices) a ∈ S :=
      Submodule.subset_span (Set.mem_range_self a)
    have he : F (latticePointToReal i.val -ᵥ latticePointToReal j.val) =
        realGenerators (homogenizedVertex vertices) i -
          realGenerators (homogenizedVertex vertices) j := by
      ext k
      refine Fin.cases ?_ (fun k => ?_) k <;>
        simp [F, realGenerators, homogenizedVertex, latticePointToReal, vsub_eq_sub]
    change F _ ∈ S
    rw [he]
    exact S.sub_mem (h i) (h j)
  rw [← direction_affineSpan, ← affineSpan_convexHull, ← latticePolytope_eq_hull_range,
    hfull.2] at hle
  obtain ⟨a, ha⟩ := vertices_nonempty hfull
  let v := realGenerators (homogenizedVertex vertices) (⟨a, ha⟩ : vertices)
  have hv : v ∈ S := Submodule.subset_span ⟨_, rfl⟩
  apply top_unique
  intro x _
  let p (i : Fin d) := x i.succ - x 0 * v i.succ
  have hp : F p ∈ S := hle Submodule.mem_top
  have he : x = x 0 • v + F p := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [F, v, realGenerators, homogenizedVertex, latticePointToReal]
    · simp [F, p, smul_eq_mul]
  rw [he]
  exact S.add_mem (S.smul_mem _ hv) hp

private theorem latticePolytope_has_weights {d : ℕ} {vertices : Finset (Fin d → ℤ)}
    {p : Fin d → ℝ} (hp : p ∈ latticePolytope vertices) :
    ∃ a : vertices → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
      (∑ i, a i • latticePointToReal i.val) = p := by
  classical
  rw [latticePolytope_eq_hull_range, convexHull_range_eq_exists_affineCombination] at hp
  obtain ⟨s, b, hb, hs, hbp⟩ := hp
  let a (i : vertices) := if i ∈ s then b i else 0
  refine ⟨a, fun i => ?_, ?_, ?_⟩
  · by_cases hi : i ∈ s <;> simp [a, hi, hb]
  · simpa only [a, Finset.sum_ite_mem, Finset.univ_inter] using hs
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hbp
    simpa only [a, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] using hbp

-- For k > 0 the point z / k is rational even though its convex weights can be real.
-- At height zero the only possible lattice point is the origin.
private theorem slice_mem_iff_rational_mem {d : ℕ} {vertices : Finset (Fin d → ℤ)}
    (hne : vertices.Nonempty) (k : ℕ) (z : Fin d → ℤ) :
    latticePointToReal (Fin.cons (k : ℤ) z) ∈
        FeasibleCone (realGenerators (homogenizedVertex vertices)) ↔
      (fun i => (z i : ℚ)) ∈
        ((fun x : Fin d → ℚ => (k : ℚ) • x) ''
          {x | (fun i => (x i : ℝ)) ∈ latticePolytope vertices}) := by
  classical
  let g := realGenerators (homogenizedVertex vertices)
  have hg0 (i : vertices) : g i 0 = 1 := by
    simp [g, realGenerators, latticePointToReal, homogenizedVertex]
  have hgs (i : vertices) (j : Fin d) : g i j.succ = latticePointToReal i.val j := rfl
  constructor
  · rintro ⟨a, ha, he⟩
    change Fintype.linearCombination ℝ g a = _ at he
    have hsum : ∑ i, a i = (k : ℝ) := by
      simpa [Fintype.linearCombination_apply, Finset.sum_apply, latticePointToReal, hg0,
        smul_eq_mul] using congrFun he 0
    have hz : (∑ i, a i • latticePointToReal i.val) = latticePointToReal z := by
      ext j
      simpa [Fintype.linearCombination_apply, Finset.sum_apply, latticePointToReal, hgs]
        using congrFun he j.succ
    by_cases hk : k = 0
    · have ha0 : ∀ i, a i = 0 := by
        intro i
        have hs : ∑ j, a j = 0 := by simpa [hk] using hsum
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha j)).mp hs i (Finset.mem_univ _)
      have hz0 : z = 0 := castVector_injective (by
        rw [← hz]
        ext j
        simp [ha0, latticePointToReal])
      obtain ⟨u, hu⟩ := hne
      refine ⟨fun i => (u i : ℚ), ?_, ?_⟩
      · have h := subset_convexHull ℝ (latticePointToReal '' (vertices : Set (Fin d → ℤ)))
          ⟨u, hu, rfl⟩
        simp only [Set.mem_ofPred_eq, Rat.cast_intCast]
        exact h
      · ext i
        simp [hk, hz0]
    · have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk
      refine ⟨fun i => (z i : ℚ) / k, ?_, ?_⟩
      · change (fun i => (((z i : ℚ) / k : ℚ) : ℝ)) ∈ latticePolytope vertices
        rw [latticePolytope_eq_hull_range]
        apply mem_convexHull_of_exists_fintype
          (fun i => (k : ℝ)⁻¹ * a i) (fun i : vertices => latticePointToReal i.val)
        · exact fun i => mul_nonneg (by positivity) (ha i)
        · rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hkR]
        · exact fun i => ⟨i, rfl⟩
        · simp only [mul_smul, ← Finset.smul_sum, hz]
          ext j
          simp [latticePointToReal, div_eq_inv_mul, mul_comm, smul_eq_mul]
      · ext i
        simp [smul_eq_mul, mul_div_cancel₀, hkQ]
  · rintro ⟨q, hq, hz⟩
    obtain ⟨a, ha, hsum, he⟩ := latticePolytope_has_weights hq
    refine ⟨fun i => (k : ℝ) * a i, fun i => mul_nonneg (Nat.cast_nonneg _) (ha i), ?_⟩
    change Fintype.linearCombination ℝ g (fun i => (k : ℝ) * a i) = _
    rw [Fintype.linearCombination_apply]
    simp only [mul_smul, ← Finset.smul_sum]
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · change (k : ℝ) * (∑ j, a j • g j) 0 = (k : ℝ)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hg0, mul_one, hsum]
    · have hr := congrArg (fun x : ℚ => (x : ℝ)) (congrFun hz i)
      have hq' : (∑ j, a j * latticePointToReal j.val i) = (q i : ℝ) := by
        simpa [Finset.sum_apply, smul_eq_mul] using congrFun he i
      change (k : ℝ) * (∑ j, a j • g j) i.succ = (z i : ℝ)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hgs, hq']
      simpa [smul_eq_mul] using hr

private theorem card_coneSlice_eq_ehrhart {d : ℕ} {vertices : Finset (Fin d → ℤ)}
    (hne : vertices.Nonempty) (k : ℕ) :
    Nat.card (ConeSlice (homogenizedVertex vertices) k) =
      ordinaryEhrhartCount d {x | (fun i => (x i : ℝ)) ∈ latticePolytope vertices} k := by
  let P : Set (Fin d → ℚ) := {x | (fun i => (x i : ℝ)) ∈ latticePolytope vertices}
  let S := ((fun x : Fin d → ℚ => (k : ℚ) • x) '' P) ∩
    Set.range (fun z : Fin d → ℤ => fun i => (z i : ℚ))
  let f (x : ConeSlice (homogenizedVertex vertices) k) : S :=
    ⟨fun i => (x.val i.succ : ℚ), (slice_mem_iff_rational_mem hne k (Fin.tail x.val)).mp (by
      have hx : Fin.cons (k : ℤ) (Fin.tail x.val) = x.val := by
        calc
          _ = Fin.cons (x.val 0) (Fin.tail x.val) :=
            congrArg (fun t : ℤ => Fin.cons t (Fin.tail x.val)) x.property.1.symm
          _ = x.val := Fin.cons_self_tail _
      rw [hx]
      exact x.property.2), ⟨Fin.tail x.val, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    refine Fin.cases (x.property.1.trans y.property.1.symm) (fun j => ?_) i
    have h := congrFun (congrArg Subtype.val he) j
    change (x.val j.succ : ℚ) = (y.val j.succ : ℚ) at h
    exact_mod_cast h
  have hsurj : Function.Surjective f := by
    rintro ⟨q, hq, z, rfl⟩
    refine ⟨⟨Fin.cons (k : ℤ) z, rfl,
      (slice_mem_iff_rational_mem hne k z).mpr hq⟩, Subtype.ext ?_⟩
    ext i
    rfl
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_coe_set_eq]
  rfl

private theorem fallingProduct_nat (d k : ℕ) :
    fallingProduct d (k : ℝ) = (d.factorial : ℝ) * (k.choose d : ℝ) := by
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
    ← descPochhammer_eval_eq_descFactorial ℝ, descPochhammer_eval_eq_prod_range]
  rfl

private theorem eval_eq_weighted_shiftedProduct {d : ℕ} {E : Polynomial ℂ} {w : ℕ → ℕ}
    (h : ∀ k : ℕ, E.eval (k : ℂ) =
      ((∑ j ∈ Finset.range (d + 1), w j * (k + d - j).choose d : ℕ) : ℂ)) :
    ∀ z : ℂ, (d.factorial : ℂ) * E.eval z =
      ∑ j ∈ Finset.range (d + 1), (w j : ℂ) * shiftedProduct d j z := by
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (d + 1),
    C (w j : ℂ) * ∏ i ∈ Finset.range d, (X + C (((d : ℝ) - j - i : ℝ) : ℂ))
  have hQ (z : ℂ) : Q.eval z =
      ∑ j ∈ Finset.range (d + 1), (w j : ℂ) * shiftedProduct d j z := by
    simp [Q, eval_finsetSum, eval_prod, shiftedProduct]
  have he : C (d.factorial : ℂ) * E = Q := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
    rintro _ ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq, eval_mul, eval_C, hQ, h k, Nat.cast_sum, Nat.cast_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hle : j ≤ k + d := by have := Finset.mem_range.mp hj; omega
    have hs : (k : ℝ) + d - j = ↑(k + d - j) := by
      rw [Nat.cast_sub hle, Nat.cast_add]
    rw [← Complex.ofReal_natCast k, shiftedProduct_ofReal, hs, fallingProduct_nat,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
    ring
  intro z
  simpa only [eval_mul, eval_C, hQ] using congrArg (Polynomial.eval z) he

private theorem weighted_fallingProduct_left_ne_zero {d : ℕ} {w : ℕ → ℕ} (hw0 : 0 < w 0)
    {x : ℝ} (hx : x < -(d : ℝ)) :
    ∑ j ∈ Finset.range (d + 1), (w j : ℝ) * fallingProduct d (x + d - j) ≠ 0 := by
  let p (j : ℕ) := ∏ i ∈ Finset.range d, ((i : ℝ) - (x + d - j))
  have hp (j : ℕ) : 0 < p j := by
    apply Finset.prod_pos
    intro i _
    linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  have hprod (j : ℕ) : fallingProduct d (x + d - j) = (-1 : ℝ) ^ d * p j := by
    have hneg := Finset.prod_neg (s := Finset.range d) (f := fun i => (i : ℝ) - (x + d - j))
    simpa [fallingProduct, p, neg_sub] using hneg
  have hswap (j : ℕ) : (w j : ℝ) * ((-1 : ℝ) ^ d * p j) =
      (-1 : ℝ) ^ d * ((w j : ℝ) * p j) := mul_left_comm _ _ _
  simp_rw [hprod, hswap, ← Finset.mul_sum]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt ?_)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hp j).le)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), mul_pos (by exact_mod_cast hw0) (hp 0)⟩

private theorem weighted_reflection_le {d k : ℕ} {w : ℕ → ℕ} (hk : 0 < k)
    (h : (∑ j ∈ Finset.range (d + 1), w j * (k + j - 1).choose d) ≤
          ∑ j ∈ Finset.range (d + 1), w j * (k + d - j).choose d) :
    ∑ j ∈ Finset.range (d + 1), (w j : ℝ) * fallingProduct d ((k : ℝ) + j - 1) ≤
      ∑ j ∈ Finset.range (d + 1), (w j : ℝ) * fallingProduct d ((k : ℝ) + d - j) := by
  have hh : (↑(∑ j ∈ Finset.range (d + 1), w j * (k + j - 1).choose d) : ℝ) ≤
      (↑(∑ j ∈ Finset.range (d + 1), w j * (k + d - j).choose d) : ℝ) := by exact_mod_cast h
  have hreal := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (d.factorial : ℝ))
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum] at hreal
  have hl :
      ∑ j ∈ Finset.range (d + 1), (w j : ℝ) * fallingProduct d ((k : ℝ) + j - 1) =
        ∑ j ∈ Finset.range (d + 1),
          (d.factorial : ℝ) * ((w j : ℝ) * (↑((k + j - 1).choose d))) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_sub (by omega : 1 ≤ k + j),
      fallingProduct_nat]
    ring
  have hr :
      ∑ j ∈ Finset.range (d + 1), (w j : ℝ) * fallingProduct d ((k : ℝ) + d - j) =
        ∑ j ∈ Finset.range (d + 1),
          (d.factorial : ℝ) * ((w j : ℝ) * (↑((k + d - j).choose d))) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hle : j ≤ k + d := by have := Finset.mem_range.mp hj; omega
    rw [← Nat.cast_add, ← Nat.cast_sub hle, fallingProduct_nat]
    ring
  rw [hl, hr]
  exact hreal

/-- **Classical bounds on Ehrhart roots.** Let $P \subseteq \mathbb{R}^d$ be a full-dimensional
lattice polytope, the convex hull of a finite set of points of $\mathbb{Z}^d$, and let $E$ be a
complex polynomial with $E(k) = |kP \cap \mathbb{Z}^d|$ for every natural number $k$. Then every
complex root $\alpha$ of $E$ satisfies $|\alpha| \le 1 + (d+1)!$, and every real root $\alpha$
of $E$ satisfies $-d \le \alpha < \lfloor d/2 \rfloor$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Theorem 1 (quoting Beck, De Loera, Develin, Pfeifle,
and Stanley, Theorem 1.2).
-/
public theorem ehrhart_root_classical_bounds {d : ℕ}
    (vertices : Finset (Fin d → ℤ)) (E : Polynomial ℂ)
    (hfull : IsFullDimensional (latticePolytope vertices))
    (hcount : EhrhartCounts vertices E) :
    (∀ α : ℂ, E.IsRoot α → ‖α‖ ≤ 1 + (d + 1).factorial) ∧
      ∀ α : ℂ, E.IsRoot α → α.im = 0 →
        -(d : ℝ) ≤ α.re ∧ α.re < (d / 2 : ℕ)
    := by
  classical
  have hne := vertices_nonempty hfull
  have instVertices : Nonempty (↥vertices) := by obtain ⟨a, ha⟩ := hne; exact ⟨⟨a, ha⟩⟩
  obtain ⟨w, hcount', hreflect⟩ := coneSlice_binomial_expansion (homogenizedVertex vertices)
    (fun _ => rfl) (span_homogenizedVertex hfull)
  have heval (k : ℕ) : E.eval (k : ℂ) =
      ((∑ j ∈ Finset.range (d + 1), w j * (k + d - j).choose d : ℕ) : ℂ) := by
    rw [hcount k, ← card_coneSlice_eq_ehrhart hne k, hcount' k]
  have hw0 : w 0 = 1 := by
    have hs : ∑ j ∈ Finset.range (d + 1), w j * (0 + d - j).choose d = w 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j hj hjne
        have hd : d - j < d := by have := Finset.mem_range.mp hj; omega
        simp [Nat.choose_eq_zero_of_lt hd]
      · exact fun h => (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim
    have h := heval 0
    rw [Nat.cast_zero, ehrhart_eval_zero hfull hcount, hs] at h
    exact_mod_cast h.symm
  have he := eval_eq_weighted_shiftedProduct heval
  constructor
  · intro α hα
    by_contra! hlarge
    have hzero : ∑ j ∈ Finset.range (d + 1), (w j : ℂ) * (shiftedProduct d j α / α ^ d) =
        0 := by
      simp only [← mul_div_assoc, ← Finset.sum_div, ← he, hα.eq_zero, mul_zero, zero_div]
    have hreal : ∑ j ∈ Finset.range (d + 1), (w j : ℝ) * (shiftedProduct d j α / α ^ d).re =
        0 := by
      simpa [Complex.re_sum, Complex.mul_re] using congrArg Complex.re hzero
    have hpos : 0 < ∑ j ∈ Finset.range (d + 1),
        (w j : ℝ) * (shiftedProduct d j α / α ^ d).re := by
      apply Finset.sum_pos'
      · intro j hj
        exact mul_nonneg (Nat.cast_nonneg _) (shiftedProduct_large_re (by
          have := Finset.mem_range.mp hj
          omega) hlarge).le
      · exact ⟨0, by simp, mul_pos (by simp [hw0]) (shiftedProduct_large_re (Nat.zero_le _) hlarge)⟩
    exact hpos.ne' hreal
  · intro α hα him
    let x := α.re
    have hcast : (x : ℂ) = α := by
      apply Complex.ext <;> simp [x, him]
    have hzero : (∑ j ∈ Finset.range (d + 1), (w j : ℝ) * fallingProduct d (x + d - j)) = 0 := by
      apply Complex.ofReal_injective
      simpa [hcast, ← shiftedProduct_ofReal, Complex.ofReal_sum, Complex.ofReal_mul, hα.eq_zero]
        using (he (x : ℂ)).symm
    refine ⟨le_of_not_gt (fun h =>
      weighted_fallingProduct_left_ne_zero (by simp [hw0]) h hzero), ?_⟩
    by_contra! hlarge
    change ((d / 2 : ℕ) : ℝ) ≤ x at hlarge
    by_cases hd : 2 ≤ d
    · have h := hreflect (d / 2) (by omega)
      rw [hcount'] at h
      exact (weighted_fallingProduct_pos hd (fun _ => Nat.cast_nonneg _) (by simp [hw0])
        hlarge (weighted_reflection_le (by omega) h)).ne' hzero
    · interval_cases d
      · simp [fallingProduct, hw0] at hzero
      · have hx0 : 0 ≤ x := by simpa using hlarge
        have hp : 0 ≤ (w 1 : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx0
        norm_num [fallingProduct, hw0, Finset.sum_range_succ] at hzero
        linarith

end

end MetaMathlibExt
