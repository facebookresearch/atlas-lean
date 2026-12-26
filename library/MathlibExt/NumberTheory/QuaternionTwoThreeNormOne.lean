/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

/-!
# A cuspless quaternion norm-one group

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §2.
-/
namespace QuaternionAlgebra
open Matrix Topology
open scoped MatrixGroups Quaternion
private abbrev Q (R : Type*) [Ring R] :=
  QuaternionAlgebra R 2 0 3

private def N {R : Type*} [CommRing R] (a b c d : R) :=
  a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2

private lemma pair (u v : ℤ) (h : (3 : ℤ) ∣ u ^ 2 - 2 * v ^ 2) :
    (3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v := by
  have e : ((u : ZMod 3) ^ 2 - 2 * (v : ZMod 3) ^ 2) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
  have t :=
    (by decide +kernel : ∀ u v : ZMod 3, u ^ 2 - 2 * v ^ 2 = 0 → u = 0 ∧ v = 0) _ _ e
  exact
    ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp t.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp t.2⟩

private lemma descend (a b c d : ℤ) (h : N a b c d = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  generalize hm : a.natAbs + b.natAbs + c.natAbs + d.natAbs = k
  induction k using Nat.strong_induction_on generalizing a b c d with
  | ind k ih => ?_
  dsimp [N] at h
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := pair a b ⟨c ^ 2 - 2 * d ^ 2, by linear_combination h⟩
  obtain ⟨⟨t, ht⟩, ⟨u, hu⟩⟩ :=
    pair c d
      ⟨r ^ 2 - 2 * s ^ 2, by
        rw [hr, hs] at h
        linarith only [show 3 * (c ^ 2 - 2 * d ^ 2) = 9 * (r ^ 2 - 2 * s ^ 2) by
            linear_combination -h]⟩
  by_cases z : r.natAbs + s.natAbs + t.natAbs + u.natAbs = 0
  · have hr0 : r = 0 := Int.natAbs_eq_zero.mp (by omega)
    have hs0 : s = 0 := Int.natAbs_eq_zero.mp (by omega)
    have ht0 : t = 0 := Int.natAbs_eq_zero.mp (by omega)
    have hu0 : u = 0 := Int.natAbs_eq_zero.mp (by omega)
    exact ⟨by simpa only [hr0, mul_zero] using hr, by simpa only [hs0, mul_zero] using hs,
      by simpa only [ht0, mul_zero] using ht, by simpa only [hu0, mul_zero] using hu⟩
  · have H : r.natAbs + s.natAbs + t.natAbs + u.natAbs < k := by
      simp only [hr, hs, ht, hu, Int.natAbs_mul] at hm; norm_num at hm; omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      ih _ H r s t u
        (by
          dsimp [N]; rw [hr, hs, ht, hu] at h
          linarith only [show 9 * (r ^ 2 - 2 * s ^ 2 - 3 * t ^ 2 + 6 * u ^ 2) = 0 by
              linear_combination h])
        rfl
    exact ⟨by simpa only [mul_zero] using hr, by simpa only [mul_zero] using hs,
      by simpa only [mul_zero] using ht, by simpa only [mul_zero] using hu⟩

private lemma noRat (a b c d : ℚ) (h : N a b c d = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let k : ℤ := a.den * b.den * c.den * d.den
  have k0 : k ≠ 0 := by dsimp [k]; positivity
  have clear (x : ℚ) (div : (x.den : ℤ) ∣ k) : ∃ w : ℤ, (w : ℚ) = k * x := by
    obtain ⟨n, hn⟩ := div
    exact ⟨n * x.num, by rw [hn]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩
  obtain ⟨A, eA⟩ := clear a ⟨b.den * c.den * d.den, by dsimp [k]; ring⟩
  obtain ⟨B, eB⟩ := clear b ⟨a.den * c.den * d.den, by dsimp [k]; ring⟩
  obtain ⟨C, eC⟩ := clear c ⟨a.den * b.den * d.den, by dsimp [k]; ring⟩
  obtain ⟨D, eD⟩ := clear d ⟨a.den * b.den * c.den, by dsimp [k]; ring⟩
  have e : N A B C D = 0 := by
    have eq : N (A : ℚ) B C D = 0 := by
      dsimp [N] at h ⊢; rw [eA, eB, eC, eD]
      linear_combination (k : ℚ) ^ 2 * h
    dsimp only [N] at eq ⊢; exact_mod_cast eq
  obtain ⟨hA, hB, hC, hD⟩ := descend A B C D e; simp [hA, hB, hC, hD, k0] at eA eB eC eD
  tauto

private lemma divQ (x : Q ℚ) (hx : x ≠ 0) : IsUnit x := by
  let n := N x.re x.imI x.imJ x.imK
  have hn : n ≠ 0 := fun h =>
    hx (by obtain ⟨a, b, c, d⟩ := noRat _ _ _ _ h; ext <;> assumption)
  let y : Q ℚ := ⟨x.re / n, -x.imI / n, -x.imJ / n, -x.imK / n⟩
  refine ⟨⟨x, y, ?_, ?_⟩, rfl⟩ <;> ext <;> dsimp [y] <;> field_simp [hn] <;>
      dsimp [n, N] <;>
    ring

private noncomputable abbrev r :=
  Real.sqrt 2

private lemma rr : r ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private noncomputable def mat (p : Q ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(p.re : ℝ) + r * p.imI, 3 * ((p.imJ : ℝ) + r * p.imK);
    (p.imJ : ℝ) - r * p.imK, (p.re : ℝ) - r * p.imI]

private lemma matMul (p q : Q ℤ) : mat (p * q) = mat p * mat q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;>
      rw [rr] <;>
    ring

private lemma detM (p : Q ℤ) : (mat p).det = (N p.re p.imI p.imJ p.imK : ℤ) := by
  rw [Matrix.det_fin_two]; dsimp [mat, N]; push_cast; ring_nf; rw [rr]; ring

private noncomputable def G : Subgroup SL(2, ℝ)
    where
  carrier := {g | ∃ p : Q ℤ, mat p = g.val}
  one_mem' :=
    ⟨1, by ext i j; fin_cases i <;> fin_cases j <;> norm_num [mat, Matrix.one_apply]⟩
  mul_mem' := by rintro g h ⟨p, hp⟩ ⟨q, hq⟩; exact ⟨p * q, by rw [matMul, hp, hq]; rfl⟩
  inv_mem' := by
    rintro g ⟨p, hp⟩; refine ⟨⟨p.re, -p.imI, -p.imJ, -p.imK⟩, ?_⟩
    rw [SpecialLinearGroup.coe_inv, ← hp, Matrix.adjugate_fin_two]; ext i j
    fin_cases i <;> fin_cases j <;> simp [mat] <;> ring

private noncomputable def readM (m : Matrix (Fin 2) (Fin 2) ℝ) : Fin 4 → ℝ :=
  ![(m 0 0 + m 1 1) / 2, (m 0 0 - m 1 1) / (2 * r), (m 0 1 / 3 + m 1 0) / 2,
    (m 0 1 / 3 - m 1 0) / (2 * r)]

private lemma readBack (p : Q ℤ) :
    readM (mat p) = fun i => ((equivTuple 2 0 3 p i : ℤ) : ℝ) := by
  funext i
  fin_cases i <;> dsimp [mat, readM, equivTuple] <;>
      field_simp [show r ≠ 0 from Real.sqrt_ne_zero'.mpr (by norm_num)] <;>
    ring

private lemma discG : DiscreteTopology G := by
  classical
  let coords (x : G) : Fin 4 → ℤ := equivTuple 2 0 3 x.property.choose
  have read (x : G) (i : Fin 4) : (coords x i : ℝ) = readM x.val.val i := by
    rw [← x.property.choose_spec, readBack]
  apply DiscreteTopology.of_continuous_injective (f := coords)
  · apply continuous_pi; intro i
    apply Real.isClosedEmbedding_intCast.isInducing.continuous_iff.mpr
    change Continuous (fun x : G => (coords x i : ℝ)); simp_rw [read]
    fin_cases i <;> dsimp [readM] <;> fun_prop
  · intro x y eq; have pp := (equivTuple 2 0 3).injective eq; apply Subtype.ext
    apply Subtype.ext
    exact
      x.property.choose_spec.symm.trans ((congrArg mat pp).trans y.property.choose_spec)

private lemma signScalar (g : SL(2, ℝ)) (hg : g ∈ G) (h : |g.val.trace| = 2) :
    g = 1 ∨ g = -1 := by
  obtain ⟨p, hp⟩ := hg
  have tr : g.val.trace = 2 * p.re := by
    rw [← hp, Matrix.trace_fin_two]; dsimp [mat]
    ring
  have det := detM p; rw [hp, g.det_coe] at det
  have n : N p.re p.imI p.imJ p.imK = 1 := by exact_mod_cast det.symm
  have w : p.re = 1 ∨ p.re = -1 := by
    rw [tr, abs_eq (by norm_num : (0 : ℝ) ≤ 2)] at h; rcases h with h | h
    · left; exact_mod_cast (show (p.re : ℝ) = 1 by linarith)
    · right; exact_mod_cast (show (p.re : ℝ) = -1 by linarith)
  have nv : N 0 p.imI p.imJ p.imK = 0 := by
    dsimp [N] at n ⊢
    rcases w with h | h <;> rw [h] at n <;> linarith
  obtain ⟨_, b, c, d⟩ := descend _ _ _ _ nv
  rcases w with w | w <;> [left; right] <;> apply Subtype.ext <;> rw [← hp] <;>
          ext i j <;>
        fin_cases i <;>
      fin_cases j <;>
    norm_num [mat, w, b, c, d, Matrix.one_apply]

/-- **The quaternion order of parameters two and three has a sharp hyperbolic trace gap.**
Let $B$ be the quaternion algebra over $\mathbb Q$ with $i^2=2$, $j^2=3$, $ij=-ji$, and $\mathcal
O=\mathbb Z+\mathbb Zi+\mathbb Zj+\mathbb Zij$. Its norm-one elements form a discrete subgroup of
$\mathrm{SL}_2(\mathbb R)$. Only the two scalar matrices can have absolute trace two; the least
larger absolute trace is four. The element 2+j attaining it has expanding eigenvalue 2+√3.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, §2, pp. 29–31, constructs the norm-one groups and classifies their transformations by trace. The specific division algebra, trace bound and witness are derived here.
-/
public theorem quaternion_two_three_norm_one_trace_gap :
    (∀ q : QuaternionAlgebra ℚ 2 0 3, q ≠ 0 → IsUnit q) ∧
      ∃ Γ : Subgroup SL(2, ℝ),
        DiscreteTopology Γ ∧
          (∀ g : SL(2, ℝ),
              g ∈ Γ ↔
                ∃ w x y z : ℤ,
                  g.val =
                    !![(w : ℝ) + Real.sqrt 2 * x, 3 * ((y : ℝ) + Real.sqrt 2 * z);
                      (y : ℝ) - Real.sqrt 2 * z, (w : ℝ) - Real.sqrt 2 * x]) ∧
            (∀ g ∈ Γ, abs g.val.trace = 2 → g = 1 ∨ g = -1) ∧
              (∀ g ∈ Γ, 2 < abs g.val.trace → 4 ≤ abs g.val.trace) ∧
                ∃ g ∈ Γ,
                  g.val = !![(2 : ℝ), 3; 1, 2] ∧
                    g.val.trace = 4 ∧
                      1 < 2 + Real.sqrt 3 ∧
                        g.val.mulVec ![Real.sqrt 3, 1] =
                          (2 + Real.sqrt 3) • ![Real.sqrt 3, 1] := by
  refine ⟨divQ, G, discG, ?_, signScalar, ?_, ?_⟩
  · intro g; constructor
    · rintro ⟨⟨w, x, y, z⟩, e⟩; exact ⟨w, x, y, z, e.symm⟩
    · rintro ⟨w, x, y, z, e⟩; exact ⟨⟨w, x, y, z⟩, e.symm⟩
  · rintro g ⟨p, hp⟩ h
    have e : g.val.trace = 2 * p.re := by
      rw [← hp, Matrix.trace_fin_two]; dsimp [mat]
      ring
    rw [e, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← Int.cast_abs] at h ⊢
    have lt : 1 < ((abs p.re : ℤ) : ℝ) := by linarith
    have hh : (1 : ℤ) < abs p.re := by exact_mod_cast lt
    have hh' : (2 : ℝ) ≤ (abs p.re : ℤ) := by
      exact_mod_cast (show (2 : ℤ) ≤ abs p.re by omega)
    linarith
  · let g : SL(2, ℝ) := ⟨!![2, 3; 1, 2], by norm_num [Matrix.det_fin_two]⟩
    refine
      ⟨g, ⟨⟨2, 0, 1, 0⟩, by ext i j; fin_cases i <;> fin_cases j <;> norm_num [g, mat]⟩,
        rfl, by norm_num [g, Matrix.trace_fin_two], by linarith [Real.sqrt_nonneg 3], ?_⟩
    ext i
    fin_cases i <;> simp [g, Matrix.mulVec, Fin.sum_univ_two, dotProduct] <;>
      nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]


end QuaternionAlgebra
