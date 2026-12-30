/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.Parallelograms
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.TypicalPairs
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.Shearing
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.ScaleChoice
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.GridUniqueness
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.DoubleAverages
public import MathlibExt.Topology.MetricSpace.PolishOfLocallyCompact

/-!
# Exceptions to Littlewood's conjecture: the low entropy case

Let `i, j, k` be distinct and let `μ` be an ergodic diagonal-invariant probability measure carried
by a compact diagonal-invariant `K₀ ⊆ K δ`, `δ > 0`. If `U_{ik}` and `U_{kj}` are trivial, so is
`U_{ij}` (`isTrivialRoot_of_trivial`). Otherwise choose a good return `aⁿ x = g x` with `a`
centralizing `U_{ij}`. The dyadic conditional measures give three separated root parameters for
which both `c u x` and `c aⁿ u x` belong to the typical set for a selected diagonal `c`. The
typical-pair estimate forces all three sheared matrices to have small entries at `(i, j)`, `(i, k)`
and `(k, j)`, contradicting `false_of_three_sheared`.

## References

* [M. Einsiedler, A. Katok and E. Lindenstrauss, *Invariant measures and the set of exceptions to
  Littlewood's conjecture* (Theorem 2.3 and §4)][einsiedler2006invariant], for the low entropy
  case in general; the compact-carrier implication above is formalized here for
  `SL₃(ℝ)/SL₃(ℤ)`
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal Matrix
open DyadicDigits FiberKernel GridKernels DoubleAverages

/-- The space of lattices is Polish. -/
private local instance instPolishSpaceX : PolishSpace X :=
  MathlibExt.PolishOfLocallyCompact.polishSpace_of_locallyCompact X

/-! ### Conjugation by root elements and diagonal elements -/

private theorem exp_mul_log_two (p : ℤ) : Real.exp (p * Real.log 2) = (2 : ℝ) ^ p := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos two_pos, mul_comm]

/-- The coefficients of `g` that conjugation by large elements of `U_{ij}` amplifies. -/
private noncomputable def shearCoeff (i j k : Fin 3) (g : G) : Fin 4 → ℝ :=
  ![|(g : Matrix (Fin 3) (Fin 3) ℝ) j j - (g : Matrix (Fin 3) (Fin 3) ℝ) i i|,
    |(g : Matrix (Fin 3) (Fin 3) ℝ) j i|, |(g : Matrix (Fin 3) (Fin 3) ℝ) j k|,
    |(g : Matrix (Fin 3) (Fin 3) ℝ) k i|]

/-- The conjugate of `g` by `u_{ij}(r)` and then by a diagonal element. -/
private noncomputable def sheared {i j : Fin 3} (hij : i ≠ j) (S T r : ℝ) (g : G) : G :=
  aG S T * (rootG hij r * g * rootG hij (-r)) * (aG S T)⁻¹

/-- The entries of a conjugate by a root element and then a diagonal element. -/
private theorem sheared_apply {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) {S T : ℝ}
    {p q : ℤ}
    (h1 : ex S T i - ex S T j = p * Real.log 2) (h2 : ex S T i - ex S T k = q * Real.log 2) (r : ℝ)
    (g : G) :
    (sheared hij S T r g : Matrix (Fin 3) (Fin 3) ℝ) i j =
        (2 : ℝ) ^ p * ((g : Matrix (Fin 3) (Fin 3) ℝ) i j +
          r * ((g : Matrix (Fin 3) (Fin 3) ℝ) j j - (g : Matrix (Fin 3) (Fin 3) ℝ) i i) -
          r ^ 2 * (g : Matrix (Fin 3) (Fin 3) ℝ) j i) ∧
      (sheared hij S T r g : Matrix (Fin 3) (Fin 3) ℝ) i k =
        (2 : ℝ) ^ q * ((g : Matrix (Fin 3) (Fin 3) ℝ) i k +
          r * (g : Matrix (Fin 3) (Fin 3) ℝ) j k) ∧
      (sheared hij S T r g : Matrix (Fin 3) (Fin 3) ℝ) k j =
        (2 : ℝ) ^ (p - q) * ((g : Matrix (Fin 3) (Fin 3) ℝ) k j -
          r * (g : Matrix (Fin 3) (Fin 3) ℝ) k i) ∧
      (sheared hij S T r g : Matrix (Fin 3) (Fin 3) ℝ) i i =
        (g : Matrix (Fin 3) (Fin 3) ℝ) i i + r * (g : Matrix (Fin 3) (Fin 3) ℝ) j i ∧
      (sheared hij S T r g : Matrix (Fin 3) (Fin 3) ℝ) j j =
        (g : Matrix (Fin 3) (Fin 3) ℝ) j j - r * (g : Matrix (Fin 3) (Fin 3) ℝ) j i ∧
      (sheared hij S T r g : Matrix (Fin 3) (Fin 3) ℝ) k k =
        (g : Matrix (Fin 3) (Fin 3) ℝ) k k ∧
      (sheared hij S T r g : Matrix (Fin 3) (Fin 3) ℝ) j i =
        (2 : ℝ) ^ (-p) * (g : Matrix (Fin 3) (Fin 3) ℝ) j i ∧
      (sheared hij S T r g : Matrix (Fin 3) (Fin 3) ℝ) k i =
        (2 : ℝ) ^ (-q) * (g : Matrix (Fin 3) (Fin 3) ℝ) k i ∧
      (sheared hij S T r g : Matrix (Fin 3) (Fin 3) ℝ) j k =
        (2 : ℝ) ^ (q - p) * (g : Matrix (Fin 3) (Fin 3) ℝ) j k := by
  have hE : ∀ a b, (sheared hij S T r g : Matrix (Fin 3) (Fin 3) ℝ) a b =
      Real.exp (ex S T a - ex S T b) *
        ((rootG hij r * g * rootG hij (-r) : G) : Matrix (Fin 3) (Fin 3) ℝ) a b := by
    intro a b
    have := conj_aG_pow_apply S T 1 (rootG hij r * g * rootG hij (-r)) a b
    rw [sheared]
    simpa only [pow_one, Nat.cast_one, one_mul] using this
  have e1 : ex S T k - ex S T j = ((p - q : ℤ) : ℝ) * Real.log 2 := by push_cast; linarith
  have e2 : ex S T j - ex S T i = ((-p : ℤ) : ℝ) * Real.log 2 := by push_cast; linarith
  have e3 : ex S T k - ex S T i = ((-q : ℤ) : ℝ) * Real.log 2 := by push_cast; linarith
  have e4 : ex S T j - ex S T k = ((q - p : ℤ) : ℝ) * Real.log 2 := by push_cast; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hE, conj_rootG_apply, h1, exp_mul_log_two]
    simp only [↓reduceIte]
    ring
  · rw [hE, conj_rootG_apply, h2, exp_mul_log_two]
    simp only [↓reduceIte, hkj, sub_zero]
  · rw [hE, conj_rootG_apply, e1, exp_mul_log_two]
    simp only [↓reduceIte, hik.symm, add_zero]
  · rw [hE, conj_rootG_apply, sub_self, Real.exp_zero, one_mul]
    simp only [↓reduceIte, hij, sub_zero]
  · rw [hE, conj_rootG_apply, sub_self, Real.exp_zero, one_mul]
    simp only [↓reduceIte, hij.symm, add_zero]
  · rw [hE, conj_rootG_apply, sub_self, Real.exp_zero, one_mul]
    simp only [↓reduceIte, hik.symm, hkj, add_zero, sub_zero]
  · rw [hE, conj_rootG_apply, e2, exp_mul_log_two]
    simp only [↓reduceIte, hij, hij.symm, add_zero, sub_zero]
  · rw [hE, conj_rootG_apply, e3, exp_mul_log_two]
    simp only [↓reduceIte, hik.symm, hij, add_zero, sub_zero]
  · rw [hE, conj_rootG_apply, e4, exp_mul_log_two]
    simp only [↓reduceIte, hij.symm, hkj, add_zero, sub_zero]

/-- The four sheared coefficients at the scale `K` are at most one. -/
private theorem scale_bounds {i j k : Fin 3} {g : G} {p q K : ℤ}
    (hK : IsScale (shearCoeff i j k g) p q K) :
    (2 : ℝ) ^ K *
        |(g : Matrix (Fin 3) (Fin 3) ℝ) j j - (g : Matrix (Fin 3) (Fin 3) ℝ) i i| ≤ 1 ∧
      (2 : ℝ) ^ (2 * K - p) * |(g : Matrix (Fin 3) (Fin 3) ℝ) j i| ≤ 1 ∧
      (2 : ℝ) ^ (K + q - p) * |(g : Matrix (Fin 3) (Fin 3) ℝ) j k| ≤ 1 ∧
      (2 : ℝ) ^ (K - q) * |(g : Matrix (Fin 3) (Fin 3) ℝ) k i| ≤ 1 :=
  ⟨hK.1 0, hK.1 1, hK.1 2, hK.1 3⟩

/-- Let `i, j, k` be distinct, and let `p, q` be the base-two exponent differences at `(i, j)` and
`(i, k)` of the conjugating diagonal element. At a scale `K ≥ 0` with `p ≤ q ≤ 0`, assume
`2 ^ (-K) ≤ τ / 2` and that every entry of `g - 1` has absolute value at most `min (τ / 2) 1`. For
`|r| ≤ 2 ^ (K - p)` the sheared matrix has entries bounded by four in absolute value and satisfies
`NearCentral i j k τ`. -/
private theorem sheared_near {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) {S T : ℝ}
    {p q K : ℤ}
    (h1 : ex S T i - ex S T j = p * Real.log 2) (h2 : ex S T i - ex S T k = q * Real.log 2)
    {g : G} (hK : IsScale (shearCoeff i j k g) p q K) (hK0 : 0 ≤ K) (hq : q ≤ 0) (hpq : p ≤ q)
    {r : ℝ} (hr : |r| ≤ (2 : ℝ) ^ (K - p)) {τ : ℝ} (hτ : (2 : ℝ) ^ (-K) ≤ τ / 2)
    (hg : ∀ l m, |(g : Matrix (Fin 3) (Fin 3) ℝ) l m - (1 : Matrix (Fin 3) (Fin 3) ℝ) l m| ≤ τ / 2)
    (hg1 : ∀ l m, |(g : Matrix (Fin 3) (Fin 3) ℝ) l m - (1 : Matrix (Fin 3) (Fin 3) ℝ) l m| ≤ 1) :
    (∀ l m, |(sheared hij S T r g : Matrix (Fin 3) (Fin 3) ℝ) l m| ≤ 4) ∧
      NearCentral i j k τ (sheared hij S T r g) := by
  obtain ⟨b0, b1, b2, b3⟩ := scale_bounds hK
  obtain ⟨fij, fik, fkj, fii, fjj, fkk, fji, fki, fjk⟩ := sheared_apply hij hik hkj h1 h2 r g
  set gm : Matrix (Fin 3) (Fin 3) ℝ := (g : Matrix (Fin 3) (Fin 3) ℝ)
  have h2p : ∀ n : ℤ, (0 : ℝ) < (2 : ℝ) ^ n := fun n ↦ by positivity
  have hle1 : ∀ n : ℤ, n ≤ 0 → (2 : ℝ) ^ n ≤ 1 := fun n hn ↦ zpow_le_one_of_nonpos₀ one_le_two hn
  have hKle : (2 : ℝ) ^ (-K) ≤ 1 := hle1 _ (by linarith)
  -- the parts that are not sheared
  have a1 : |r * gm j i| ≤ (2 : ℝ) ^ (-K) := by
    calc |r * gm j i| = |r| * |gm j i| := abs_mul _ _
      _ ≤ (2 : ℝ) ^ (K - p) * |gm j i| := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
      _ = (2 : ℝ) ^ (-K) * ((2 : ℝ) ^ (2 * K - p) * |gm j i|) := by
          rw [← mul_assoc, ← zpow_add₀ two_ne_zero]
          congr 2
          ring
      _ ≤ (2 : ℝ) ^ (-K) * 1 := mul_le_mul_of_nonneg_left b1 (h2p _).le
      _ = (2 : ℝ) ^ (-K) := mul_one _
  have a2 : |(2 : ℝ) ^ (-p) * gm j i| ≤ (2 : ℝ) ^ (-K) := by
    calc |(2 : ℝ) ^ (-p) * gm j i| = (2 : ℝ) ^ (-p) * |gm j i| := by
          rw [abs_mul, abs_of_pos (h2p _)]
      _ = (2 : ℝ) ^ (-K) * ((2 : ℝ) ^ (-K) * ((2 : ℝ) ^ (2 * K - p) * |gm j i|)) := by
          rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
          congr 2
          ring
      _ ≤ (2 : ℝ) ^ (-K) * (1 * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul hKle b1 (by positivity) zero_le_one) (h2p _).le
      _ = (2 : ℝ) ^ (-K) := by ring
  have a3 : |(2 : ℝ) ^ (-q) * gm k i| ≤ (2 : ℝ) ^ (-K) := by
    calc |(2 : ℝ) ^ (-q) * gm k i| = (2 : ℝ) ^ (-q) * |gm k i| := by
          rw [abs_mul, abs_of_pos (h2p _)]
      _ = (2 : ℝ) ^ (-K) * ((2 : ℝ) ^ (K - q) * |gm k i|) := by
          rw [← mul_assoc, ← zpow_add₀ two_ne_zero]
          congr 2
          ring
      _ ≤ (2 : ℝ) ^ (-K) * 1 := mul_le_mul_of_nonneg_left b3 (h2p _).le
      _ = (2 : ℝ) ^ (-K) := mul_one _
  have a4 : |(2 : ℝ) ^ (q - p) * gm j k| ≤ (2 : ℝ) ^ (-K) := by
    calc |(2 : ℝ) ^ (q - p) * gm j k| = (2 : ℝ) ^ (q - p) * |gm j k| := by
          rw [abs_mul, abs_of_pos (h2p _)]
      _ = (2 : ℝ) ^ (-K) * ((2 : ℝ) ^ (K + q - p) * |gm j k|) := by
          rw [← mul_assoc, ← zpow_add₀ two_ne_zero]
          congr 2
          ring
      _ ≤ (2 : ℝ) ^ (-K) * 1 := mul_le_mul_of_nonneg_left b2 (h2p _).le
      _ = (2 : ℝ) ^ (-K) := mul_one _
  -- the sheared parts are bounded
  have c0 : |(2 : ℝ) ^ p * (r * (gm j j - gm i i))| ≤ 1 := by
    calc |(2 : ℝ) ^ p * (r * (gm j j - gm i i))| = (2 : ℝ) ^ p * (|r| * |gm j j - gm i i|) := by
          rw [abs_mul, abs_mul, abs_of_pos (h2p _)]
      _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ (K - p) * |gm j j - gm i i|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (abs_nonneg _)) (h2p _).le
      _ = (2 : ℝ) ^ K * |gm j j - gm i i| := by
          rw [← mul_assoc, ← zpow_add₀ two_ne_zero]
          congr 2
          ring
      _ ≤ 1 := b0
  have c1 : |(2 : ℝ) ^ p * (r ^ 2 * gm j i)| ≤ 1 := by
    calc |(2 : ℝ) ^ p * (r ^ 2 * gm j i)| = (2 : ℝ) ^ p * (|r| * |r| * |gm j i|) := by
          rw [abs_mul, abs_mul, abs_of_pos (h2p _), sq, abs_mul]
      _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ (K - p) * (2 : ℝ) ^ (K - p) * |gm j i|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul hr hr (abs_nonneg _) (h2p _).le) (abs_nonneg _)) (h2p _).le
      _ = (2 : ℝ) ^ (2 * K - p) * |gm j i| := by
          rw [← mul_assoc, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
          congr 2
          ring
      _ ≤ 1 := b1
  have c2 : |(2 : ℝ) ^ q * (r * gm j k)| ≤ 1 := by
    calc |(2 : ℝ) ^ q * (r * gm j k)| = (2 : ℝ) ^ q * (|r| * |gm j k|) := by
          rw [abs_mul, abs_mul, abs_of_pos (h2p _)]
      _ ≤ (2 : ℝ) ^ q * ((2 : ℝ) ^ (K - p) * |gm j k|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (abs_nonneg _)) (h2p _).le
      _ = (2 : ℝ) ^ (K + q - p) * |gm j k| := by
          rw [← mul_assoc, ← zpow_add₀ two_ne_zero]
          congr 2
          ring
      _ ≤ 1 := b2
  have c3 : |(2 : ℝ) ^ (p - q) * (r * gm k i)| ≤ 1 := by
    calc |(2 : ℝ) ^ (p - q) * (r * gm k i)| = (2 : ℝ) ^ (p - q) * (|r| * |gm k i|) := by
          rw [abs_mul, abs_mul, abs_of_pos (h2p _)]
      _ ≤ (2 : ℝ) ^ (p - q) * ((2 : ℝ) ^ (K - p) * |gm k i|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (abs_nonneg _)) (h2p _).le
      _ = (2 : ℝ) ^ (K - q) * |gm k i| := by
          rw [← mul_assoc, ← zpow_add₀ two_ne_zero]
          congr 2
          ring
      _ ≤ 1 := b3
  have hoff : ∀ {l m : Fin 3}, l ≠ m → |gm l m| ≤ 1 := fun {l m} h ↦ by
    have := hg1 l m
    rwa [Matrix.one_apply_ne h, sub_zero] at this
  have hdiag : ∀ l, |gm l l - 1| ≤ τ / 2 := fun l ↦ by
    have := hg l l
    rwa [Matrix.one_apply_eq] at this
  have hdiag1 : ∀ l, |gm l l| ≤ 2 := fun l ↦ by
    have := hg1 l l
    rw [Matrix.one_apply_eq] at this
    calc |gm l l| = |(gm l l - 1) + 1| := by ring_nf
      _ ≤ |gm l l - 1| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ 2 := by rw [abs_one]; linarith
  have hsmall : ∀ {n : ℤ}, n ≤ 0 → ∀ {x : ℝ}, |x| ≤ 1 → |(2 : ℝ) ^ n * x| ≤ 1 := by
    intro n hn x hx
    rw [abs_mul, abs_of_pos (h2p _)]
    calc (2 : ℝ) ^ n * |x| ≤ 1 * 1 := mul_le_mul (hle1 _ hn) hx (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  constructor
  · refine forall_pair_of_ne hij hik hkj ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [fii]
      refine (abs_add_le _ _).trans ?_
      linarith [hdiag1 i]
    · rw [fik, mul_add]
      refine (abs_add_le _ _).trans ?_
      linarith [hsmall hq (hoff hik)]
    · rw [fij, mul_sub, mul_add]
      refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      linarith [hsmall (hpq.trans hq) (hoff hij)]
    · rw [fki]
      linarith
    · rw [fkk]
      linarith [hdiag1 k]
    · rw [fkj, mul_sub]
      refine (abs_sub _ _).trans ?_
      linarith [hsmall (sub_nonpos.2 hpq) (hoff hkj)]
    · rw [fji]
      linarith
    · rw [fjk]
      linarith
    · rw [fjj]
      refine (abs_sub _ _).trans ?_
      linarith [hdiag1 j]
  · have hτ0 : 0 < τ := by linarith [h2p (-K)]
    refine forall_pair_of_ne (P := fun l m ↦ (l, m) ≠ (i, j) → (l, m) ≠ (i, k) → (l, m) ≠ (k, j) →
      |(sheared hij S T r g : Matrix (Fin 3) (Fin 3) ℝ) l m -
        (1 : Matrix (Fin 3) (Fin 3) ℝ) l m| ≤ τ) hij hik hkj ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro _ _ _
      rw [fii, Matrix.one_apply_eq, add_sub_right_comm]
      refine (abs_add_le _ _).trans ?_
      linarith [hdiag i]
    · exact fun _ h _ ↦ absurd rfl h
    · exact fun h _ _ ↦ absurd rfl h
    · intro _ _ _
      rw [fki, Matrix.one_apply_ne hik.symm, sub_zero]
      linarith
    · intro _ _ _
      rw [fkk, Matrix.one_apply_eq]
      linarith [hdiag k]
    · exact fun _ _ h ↦ absurd rfl h
    · intro _ _ _
      rw [fji, Matrix.one_apply_ne hij.symm, sub_zero]
      linarith
    · intro _ _ _
      rw [fjk, Matrix.one_apply_ne hkj.symm, sub_zero]
      linarith
    · intro _ _ _
      rw [fjj, Matrix.one_apply_eq, sub_right_comm]
      refine (abs_sub _ _).trans ?_
      linarith [hdiag j]

/-- Let `i, j, k` be distinct, and let `p, q` be the base-two exponent differences at `(i, j)` and
`(i, k)` of the conjugating diagonal element. For `ρ > 0` and a scale `K` at `p, q`, three
parameters of absolute value at most `2 ^ (K - p)` separated by at least `ρ * 2 ^ (K - p)` cannot
all give sheared matrices whose entries at `(i, j)`, `(i, k)` and `(k, j)` have absolute value
`< ρ ^ 2 / 32`. -/
private theorem false_of_three_sheared {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    {S T : ℝ} {p q K : ℤ} (h1 : ex S T i - ex S T j = p * Real.log 2)
    (h2 : ex S T i - ex S T k = q * Real.log 2) {g : G}
    (hK : IsScale (shearCoeff i j k g) p q K) {ρ : ℝ} (hρ : 0 < ρ) {r : Fin 3 → ℝ}
    (hr : ∀ a, |r a| ≤ (2 : ℝ) ^ (K - p))
    (hsep : ∀ a b, a ≠ b → ρ * (2 : ℝ) ^ (K - p) ≤ |r a - r b|)
    (hsmall : ∀ a, |(sheared hij S T (r a) g : Matrix (Fin 3) (Fin 3) ℝ) i j| < ρ ^ 2 / 32 ∧
      |(sheared hij S T (r a) g : Matrix (Fin 3) (Fin 3) ℝ) i k| < ρ ^ 2 / 32 ∧
      |(sheared hij S T (r a) g : Matrix (Fin 3) (Fin 3) ℝ) k j| < ρ ^ 2 / 32) : False := by
  set gm : Matrix (Fin 3) (Fin 3) ℝ := (g : Matrix (Fin 3) (Fin 3) ℝ)
  set R : ℝ := (2 : ℝ) ^ (K - p) with hR
  have hRpos : 0 < R := by positivity
  set s : Fin 3 → ℝ := fun a ↦ r a / R with hs
  have hrs : ∀ a, r a = R * s a := fun a ↦ by rw [hs, mul_div_cancel₀ _ hRpos.ne']
  have hs1 : ∀ a, |s a| ≤ 1 := fun a ↦ by
    rw [hs, abs_div, abs_of_pos hRpos]
    exact (div_le_one hRpos).2 (hr a)
  have hsep' : ∀ a b, a ≠ b → ρ ≤ |s a - s b| := fun a b hab ↦ by
    rw [hs, ← sub_div, abs_div, abs_of_pos hRpos, le_div_iff₀ hRpos]
    exact hsep a b hab
  have e0 : (2 : ℝ) ^ p * R = (2 : ℝ) ^ K := by
    rw [hR, ← zpow_add₀ two_ne_zero]
    congr 1
    ring
  have e1 : (2 : ℝ) ^ p * (R * R) = (2 : ℝ) ^ (2 * K - p) := by
    rw [hR, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
    congr 1
    ring
  have e2 : (2 : ℝ) ^ q * R = (2 : ℝ) ^ (K + q - p) := by
    rw [hR, ← zpow_add₀ two_ne_zero]
    congr 1
    ring
  have e3 : (2 : ℝ) ^ (p - q) * R = (2 : ℝ) ^ (K - q) := by
    rw [hR, ← zpow_add₀ two_ne_zero]
    congr 1
    ring
  have q1 := coeff_le_of_three (c₀ := (2 : ℝ) ^ p * gm i j)
    (c₁ := (2 : ℝ) ^ K * (gm j j - gm i i)) (c₂ := (2 : ℝ) ^ (2 * K - p) * gm j i) hρ hs1 hsep'
    fun a ↦ by
      have := (hsmall a).1
      rw [(sheared_apply hij hik hkj h1 h2 (r a) g).1, hrs a] at this
      rw [← e0, ← e1]
      convert this using 2
      ring
  have q2 := slope_le_of_two (c₀ := (2 : ℝ) ^ q * gm i k) (c₁ := (2 : ℝ) ^ (K + q - p) * gm j k)
    hρ (hs1 0) (hs1 1) (hsep' 0 1 (by decide)) (by
      have := (hsmall 0).2.1
      rw [(sheared_apply hij hik hkj h1 h2 (r 0) g).2.1, hrs 0] at this
      rw [← e2]
      convert this using 2
      ring) (by
      have := (hsmall 1).2.1
      rw [(sheared_apply hij hik hkj h1 h2 (r 1) g).2.1, hrs 1] at this
      rw [← e2]
      convert this using 2
      ring)
  have q3 := slope_le_of_two (c₀ := (2 : ℝ) ^ (p - q) * gm k j)
    (c₁ := -((2 : ℝ) ^ (K - q) * gm k i)) hρ (hs1 0) (hs1 1) (hsep' 0 1 (by decide)) (by
      have := (hsmall 0).2.2
      rw [(sheared_apply hij hik hkj h1 h2 (r 0) g).2.2.1, hrs 0] at this
      rw [← e3]
      convert this using 2
      ring) (by
      have := (hsmall 1).2.2
      rw [(sheared_apply hij hik hkj h1 h2 (r 1) g).2.2.1, hrs 1] at this
      rw [← e3]
      convert this using 2
      ring)
  have h2p : ∀ n : ℤ, (0 : ℝ) < (2 : ℝ) ^ n := fun n ↦ by positivity
  rw [abs_mul, abs_of_pos (h2p _), abs_mul, abs_of_pos (h2p _)] at q1
  rw [abs_mul, abs_of_pos (h2p _)] at q2
  rw [abs_neg, abs_mul, abs_of_pos (h2p _)] at q3
  obtain ⟨a, ha⟩ := hK.2
  fin_cases a
  · have h : 1 < (2 : ℝ) ^ (K + 1) * |gm j j - gm i i| := ha
    rw [zpow_add_one₀ two_ne_zero] at h
    linarith [q1.1]
  · have h : 1 < (2 : ℝ) ^ (2 * (K + 1) - p) * |gm j i| := ha
    rw [show 2 * (K + 1) - p = 2 * K - p + 1 + 1 by ring, zpow_add_one₀ two_ne_zero,
      zpow_add_one₀ two_ne_zero] at h
    linarith [q1.2]
  · have h : 1 < (2 : ℝ) ^ (K + 1 + q - p) * |gm j k| := ha
    rw [show K + 1 + q - p = K + q - p + 1 by ring, zpow_add_one₀ two_ne_zero] at h
    linarith
  · have h : 1 < (2 : ℝ) ^ (K + 1 - q) * |gm k i| := ha
    rw [show K + 1 - q = K - q + 1 by ring, zpow_add_one₀ two_ne_zero] at h
    linarith

/-! ### The diagonal group on points and digits -/

private theorem aG_pow (S T : ℝ) (n : ℕ) : aG S T ^ n = aG (n * S) (n * T) := by
  induction n with
  | zero => simp [aG_zero_zero]
  | succ n ih =>
    rw [pow_succ, ih, aG_mul_aG]
    congr 1 <;> push_cast <;> ring

private theorem ex_comb (a b c S T S' T' S'' T'' : ℝ) (l : Fin 3) :
    ex (a * S + b * S' + c * S'') (a * T + b * T' + c * T'') l =
      a * ex S T l + b * ex S' T' l + c * ex S'' T'' l := by
  fin_cases l <;> simp [ex]
  ring

/-- A diagonal element acting on a lattice and `2 ^ p` acting on its digits. -/
private noncomputable def act (S T : ℝ) (p : ℤ) : X × (ℤ → Bool) → X × (ℤ → Bool) :=
  gridAct (fun x : X ↦ aG S T • x) p

private theorem act_act (S T S' T' : ℝ) (p p' : ℤ) (ω : X × (ℤ → Bool)) :
    act S T p (act S' T' p' ω) = act (S + S') (T + T') (p + p') ω := by
  simp only [act, gridAct, shiftBy_shiftBy, smul_smul, aG_mul_aG]

private theorem act_iterate (S T : ℝ) (p : ℤ) (n : ℕ) (ω : X × (ℤ → Bool)) :
    (act S T p)^[n] ω = act (n * S) (n * T) (n * p) ω := by
  induction n with
  | zero => simp [act, gridAct, aG_zero_zero, shiftBy_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, act_act]
    congr 1 <;> push_cast <;> ring

private theorem measurePreserving_act {μ : Measure X} [IsProbabilityMeasure μ] (hinv : AInv μ)
    (S T : ℝ) (p : ℤ) : MeasurePreserving (act S T p) (μ.prod digitMeasure) (μ.prod digitMeasure) :=
  measurePreserving_gridAct (hinv S T) p

private theorem aG_smul_rootFlow {i j : Fin 3} (hij : i ≠ j) {S T : ℝ} {p : ℤ}
    (h : ex S T i - ex S T j = p * Real.log 2) (r : ℝ) (x : X) :
    aG S T • rootFlow hij r x = rootFlow hij ((2 : ℝ) ^ p * r) (aG S T • x) := by
  rw [rootFlow, rootFlow, aG_smul_rootG, h, exp_mul_log_two]

private theorem ae_gridKernel_aG {μ : Measure X} [IsProbabilityMeasure μ] (hinv : AInv μ)
    {i j : Fin 3} (hij : i ≠ j) {S T : ℝ} {p : ℤ} (h : ex S T i - ex S T j = p * Real.log 2)
    (n : ℤ) : ∀ᵐ ω ∂μ.prod digitMeasure,
      gridKernel μ (rootFlow hij) (n + p) (gridMap (rootFlow hij) (n + p) (act S T p ω)) =
        (gridKernel μ (rootFlow hij) n (gridMap (rootFlow hij) n ω)).map (act S T p) :=
  ae_gridKernel_act (measurable_rootFlow hij) (hinv S T) (c := fun x ↦ aG (-S) (-T) • x)
    (hinv (-S) (-T)).measurable (fun x ↦ by rw [smul_smul, aG_neg_mul, one_smul])
    (aG_smul_rootFlow hij h) n

private theorem measurable_gridAct_aG (S T : ℝ) (p : ℤ) : Measurable (act S T p) :=
  ((continuous_const_smul (aG S T)).measurable.comp measurable_fst).prodMk
    ((measurable_shiftBy p).comp measurable_snd)

/-! ### Adapted diagonal elements -/

/-- Parameters of three diagonal elements adapted to `U_{ij}`, `k` being the third index. The first
contracts `U_{ij}` by the factor two and centralizes `U_{ik}`, the second centralizes `U_{ij}` and
contracts `U_{ik}` by the factor two, and the third centralizes `U_{ij}`, with exponents `1`, `-2`,
`1` at `i`, `k`, `j`. -/
private structure AdaptedDiag (i j k : Fin 3) where
  (s₁ t₁ s₂ t₂ s₀ t₀ : ℝ)
  e₁i : ex s₁ t₁ i = -(Real.log 2 / 3)
  e₁k : ex s₁ t₁ k = -(Real.log 2 / 3)
  e₁j : ex s₁ t₁ j = 2 * Real.log 2 / 3
  e₂i : ex s₂ t₂ i = -(Real.log 2 / 3)
  e₂k : ex s₂ t₂ k = 2 * Real.log 2 / 3
  e₂j : ex s₂ t₂ j = -(Real.log 2 / 3)
  e₀i : ex s₀ t₀ i = 1
  e₀k : ex s₀ t₀ k = -2
  e₀j : ex s₀ t₀ j = 1

private theorem nonempty_adapted {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) :
    Nonempty (AdaptedDiag i j k) := by
  obtain ⟨s₁, t₁, e₁i, e₁k, e₁j⟩ := exists_ex_eq hik hkj hij
    (show -(Real.log 2 / 3) + -(Real.log 2 / 3) + 2 * Real.log 2 / 3 = 0 by ring)
  obtain ⟨s₂, t₂, e₂i, e₂k, e₂j⟩ := exists_ex_eq hik hkj hij
    (show -(Real.log 2 / 3) + 2 * Real.log 2 / 3 + -(Real.log 2 / 3) = 0 by ring)
  obtain ⟨s₀, t₀, e₀i, e₀k, e₀j⟩ := exists_ex_eq hik hkj hij
    (show (1 : ℝ) + (-2) + 1 = 0 by norm_num)
  exact ⟨⟨s₁, t₁, s₂, t₂, s₀, t₀, e₁i, e₁k, e₁j, e₂i, e₂k, e₂j, e₀i, e₀k, e₀j⟩⟩

section AdaptedDiag

variable {i j k : Fin 3}

/-- The first parameter of the product of the powers `m`, `l`, `n` of the adapted elements. -/
private noncomputable def AdaptedDiag.S (d : AdaptedDiag i j k) (m l n : ℕ) : ℝ :=
  m * d.s₁ + l * d.s₂ + n * d.s₀

/-- The second parameter of the product of the powers `m`, `l`, `n` of the adapted elements. -/
private noncomputable def AdaptedDiag.T (d : AdaptedDiag i j k) (m l n : ℕ) : ℝ :=
  m * d.t₁ + l * d.t₂ + n * d.t₀

private theorem AdaptedDiag.ex_sub_ij (d : AdaptedDiag i j k) (m l n : ℕ) :
    ex (d.S m l n) (d.T m l n) i - ex (d.S m l n) (d.T m l n) j =
      ((-(m : ℤ) : ℤ) : ℝ) * Real.log 2 := by
  rw [AdaptedDiag.S, AdaptedDiag.T, ex_comb, ex_comb, d.e₁i, d.e₂i, d.e₀i, d.e₁j, d.e₂j, d.e₀j]
  push_cast
  ring

private theorem AdaptedDiag.ex_sub_ik (d : AdaptedDiag i j k) (m l : ℕ) :
    ex (d.S m l 0) (d.T m l 0) i - ex (d.S m l 0) (d.T m l 0) k =
      ((-(l : ℤ) : ℤ) : ℝ) * Real.log 2 := by
  rw [AdaptedDiag.S, AdaptedDiag.T, ex_comb, ex_comb, d.e₁i, d.e₂i, d.e₀i, d.e₁k, d.e₂k, d.e₀k]
  push_cast
  ring

private theorem AdaptedDiag.iterate_eq (d : AdaptedDiag i j k) (m l n : ℕ)
    (ω : X × (ℤ → Bool)) :
    (act d.s₁ d.t₁ (-1))^[m] ((act d.s₂ d.t₂ 0)^[l] ((act d.s₀ d.t₀ 0)^[n] ω)) =
      act (d.S m l n) (d.T m l n) (-(m : ℤ)) ω := by
  rw [act_iterate, act_iterate, act_iterate, act_act, act_act, AdaptedDiag.S, AdaptedDiag.T]
  congr 1
  ring

private theorem AdaptedDiag.aG_mul (d : AdaptedDiag i j k) (m l n : ℕ) :
    aG (n * d.s₀) (n * d.t₀) * aG (d.S m l 0) (d.T m l 0) = aG (d.S m l n) (d.T m l n) := by
  rw [aG_mul_aG]
  simp only [AdaptedDiag.S, AdaptedDiag.T, Nat.cast_zero, zero_mul, add_zero]
  congr 1 <;> ring

/-- The third adapted element commutes with `U_{ij}`. -/
private theorem AdaptedDiag.rootG_smul (d : AdaptedDiag i j k) (hij : i ≠ j) (n : ℕ) (r : ℝ)
    (x : X) :
    rootG hij r • aG (n * d.s₀) (n * d.t₀) • x = aG (n * d.s₀) (n * d.t₀) • rootG hij r • x := by
  have h : ex (n * d.s₀) (n * d.t₀) i - ex (n * d.s₀) (n * d.t₀) j = 0 := by
    have h5 := ex_comb n 0 0 d.s₀ d.t₀ 0 0 0 0
    simp only [zero_mul, add_zero] at h5
    rw [h5, h5, d.e₀i, d.e₀j, sub_self]
  rw [aG_smul_rootG, h, Real.exp_zero, one_mul]

/-- If the third adapted element carries `x` to `g x`, it carries `c u x` to the sheared conjugate
of `g` applied to `c u x`, for `u ∈ U_{ij}` and `c` a product of the other two. -/
private theorem AdaptedDiag.sheared_smul (d : AdaptedDiag i j k) (hij : i ≠ j) {m l n : ℕ} {r : ℝ}
    {g : G} {x : X}
    (hg : aG (n * d.s₀) (n * d.t₀) • x = g • x) :
    sheared hij (d.S m l 0) (d.T m l 0) r g • aG (d.S m l 0) (d.T m l 0) • rootG hij r • x =
      aG (n * d.s₀) (n * d.t₀) • aG (d.S m l 0) (d.T m l 0) • rootG hij r • x := by
  set c := aG (d.S m l 0) (d.T m l 0) with hc
  have h4 : sheared hij (d.S m l 0) (d.T m l 0) r g * (c * rootG hij r) =
      c * (rootG hij r * g) := by
    have h5 : rootG hij (-r) * rootG hij r = 1 := by
      rw [← Matrix.SpecialLinearGroup.transvection_add, neg_add_cancel,
        Matrix.SpecialLinearGroup.transvection_coeff_zero]
    calc sheared hij (d.S m l 0) (d.T m l 0) r g * (c * rootG hij r) =
          c * (rootG hij r * g * (rootG hij (-r) * rootG hij r)) := by
            rw [sheared, ← hc]
            group
      _ = _ := by rw [h5, mul_one]
  have h6 : ∀ z : X, c • aG (n * d.s₀) (n * d.t₀) • z = aG (n * d.s₀) (n * d.t₀) • c • z := by
    intro z
    rw [hc, smul_smul, smul_smul, aG_mul_aG, aG_mul_aG, add_comm (d.S m l 0),
      add_comm (d.T m l 0)]
  calc sheared hij (d.S m l 0) (d.T m l 0) r g • c • rootG hij r • x =
        (sheared hij (d.S m l 0) (d.T m l 0) r g * (c * rootG hij r)) • x := by
          rw [mul_smul, mul_smul]
    _ = c • rootG hij r • g • x := by rw [h4, mul_smul, mul_smul]
    _ = _ := by rw [← hg, d.rootG_smul hij, h6]

end AdaptedDiag

/-! ### Good points -/

private theorem lt_of_mul_le {c d : ℝ} (hc : 0 < c) {x y : ℝ≥0∞} (h : ENNReal.ofReal c * x ≤ y)
    (hy : y < ENNReal.ofReal (c * d)) : x < ENNReal.ofReal d := by
  by_contra! hd
  refine absurd (h.trans_lt hy) (not_lt.2 ?_)
  rw [ENNReal.ofReal_mul hc.le]
  exact mul_le_mul_right hd _

private theorem ofReal_ne_zero_of_pos {c : ℝ} (hc : 0 < c) : ENNReal.ofReal c ≠ 0 := by
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  exact hc

/-- The points that see the complement of `F` with conditional probability more than `1 / 8` at some
scale. -/
private noncomputable def badSet (μ : Measure X) [IsProbabilityMeasure μ] {i j : Fin 3}
    (hij : i ≠ j) (F : Set X) : Set (X × (ℤ → Bool)) :=
  {ω | ∃ n : ℤ, ENNReal.ofReal (1 / 8) <
    gridKernel μ (rootFlow hij) n (gridMap (rootFlow hij) n ω) (Prod.fst ⁻¹' Fᶜ)}

section Good

variable {μ : Measure X} [IsProbabilityMeasure μ] {i j k : Fin 3} {hij : i ≠ j}
  {K₀ F : Set X} {H : Set (X × (ℤ → Bool))}

private theorem measurableSet_badSet (hF : MeasurableSet F) : MeasurableSet (badSet μ hij F) := by
  have : badSet μ hij F = ⋃ n : ℤ, {ω | ENNReal.ofReal (1 / 8) <
      gridKernel μ (rootFlow hij) n (gridMap (rootFlow hij) n ω) (Prod.fst ⁻¹' Fᶜ)} := by
    ext ω
    simp [badSet]
  rw [this]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_lt measurable_const
    ((Kernel.measurable_coe _ (measurable_fst hF.compl)).comp
      (measurable_gridMap (measurable_rootFlow hij) n))

private theorem measure_badSet_lt (hF : MeasurableSet F) {c : ℝ}
    (h : μ Fᶜ < ENNReal.ofReal ((1 / 8) * c)) :
    (μ.prod digitMeasure) (badSet μ hij F) < ENNReal.ofReal c := by
  refine lt_of_mul_le (by norm_num) (mul_measure_exists_lt_gridKernel_le (measurable_rootFlow hij)
    (rootFlow_add hij) (measurable_fst hF.compl) _) ?_
  rwa [measurePreserving_fst.measure_preimage hF.compl.nullMeasurableSet]

/-- The points of `X × {0, 1}^ℤ` used below. Their orbits under the first two adapted elements meet
`badSet μ hij F` rarely, and their orbits under the first one meet `H` rarely. The conditional
measures at their images under products of powers of the adapted elements are the images of those at
the point itself, and these are carried by the fibres. The lattice is in `K₀`. -/
private structure IsGood (μ : Measure X) [IsProbabilityMeasure μ] (hij : i ≠ j)
    (d : AdaptedDiag i j k) (K₀ F : Set X) (H : Set (X × (ℤ → Bool)))
    (ω : X × (ℤ → Bool)) : Prop where
  sum_visits_le : ∀ n m : ℕ, ∑ l ∈ Finset.range m, birkhoffSum (act d.s₁ d.t₁ (-1))
    ((badSet μ hij F).indicator fun _ ↦ (1 : ℝ)) n ((act d.s₂ d.t₂ 0)^[l] ω) ≤
      2 * (1 / 64) * (n * m)
  visits_le : ∀ n : ℕ,
    birkhoffSum (act d.s₁ d.t₁ (-1)) (H.indicator fun _ ↦ (1 : ℝ)) n ω ≤ 1 / 600 * n
  gridKernel_eq : ∀ (m l n : ℕ) (v : ℤ), gridKernel μ (rootFlow hij) (v + -(m : ℤ))
      (gridMap (rootFlow hij) (v + -(m : ℤ)) (act (d.S m l n) (d.T m l n) (-(m : ℤ)) ω)) =
    (gridKernel μ (rootFlow hij) v (gridMap (rootFlow hij) v ω)).map
      (act (d.S m l n) (d.T m l n) (-(m : ℤ)))
  gridKernel_fiber : ∀ v : ℤ, gridKernel μ (rootFlow hij) v (gridMap (rootFlow hij) v ω)
    {ω' | gridMap (rootFlow hij) v ω' ≠ gridMap (rootFlow hij) v ω} = 0
  mem : ω.1 ∈ K₀

/-- For a diagonal-invariant probability measure carried by compact `K₀`, if measurable `F` and `H`
satisfy the stated smallness bounds on `μ Fᶜ` and `(μ.prod digitMeasure) H`, the good points contain
a measurable set of positive product measure. -/
private theorem exists_measurableSet_isGood {d : AdaptedDiag i j k} (hinv : AInv μ)
    (hK₀ : IsCompact K₀) (hμK : μ K₀ = 1) (hF : MeasurableSet F)
    (hFμ : μ Fᶜ < ENNReal.ofReal ((1 / 8) * ((1 / 64) * ((1 / 64) * (1 / 4)))))
    (hH : MeasurableSet H)
    (hHμ : (μ.prod digitMeasure) H < ENNReal.ofReal ((1 / 600) * (1 / 4))) :
    ∃ Y : Set (X × (ℤ → Bool)), MeasurableSet Y ∧ (μ.prod digitMeasure) Y ≠ 0 ∧
      ∀ ω ∈ Y, IsGood μ hij d K₀ F H ω := by
  set P := μ.prod digitMeasure with hP
  have hT : MeasurePreserving (act d.s₁ d.t₁ (-1)) P P := measurePreserving_act hinv _ _ _
  have hT' : MeasurePreserving (act d.s₂ d.t₂ 0) P P := measurePreserving_act hinv _ _ _
  set B₂ : Set (X × (ℤ → Bool)) := {ω | ∃ n m : ℕ, 2 * (1 / 64 : ℝ) * (n * m) <
    ∑ l ∈ Finset.range m, birkhoffSum (act d.s₁ d.t₁ (-1))
      ((badSet μ hij F).indicator fun _ ↦ (1 : ℝ)) n ((act d.s₂ d.t₂ 0)^[l] ω)} with hB₂
  have hB₂P : P B₂ < ENNReal.ofReal (1 / 4) :=
    lt_of_mul_le (by norm_num : (0 : ℝ) < 1 / 64) le_rfl (lt_of_mul_le (by norm_num)
      (mul_measure_exists_lt_double_visits_le P hT hT' (measurableSet_badSet hF) (by norm_num))
      (measure_badSet_lt hF hFμ))
  set B₃ : Set (X × (ℤ → Bool)) := {ω | ∃ n : ℕ, (1 / 600 : ℝ) * n <
    birkhoffSum (act d.s₁ d.t₁ (-1)) (H.indicator fun _ ↦ (1 : ℝ)) n ω} with hB₃
  have hB₃P : P B₃ < ENNReal.ofReal (1 / 4) :=
    lt_of_mul_le (by norm_num) (mul_measure_exists_lt_visits_le P hT hH (by norm_num)) hHμ
  -- the almost sure properties
  set N : Set (X × (ℤ → Bool)) := {ω | (∀ (m l n : ℕ) (v : ℤ),
      gridKernel μ (rootFlow hij) (v + -(m : ℤ)) (gridMap (rootFlow hij) (v + -(m : ℤ))
        (act (d.S m l n) (d.T m l n) (-(m : ℤ)) ω)) =
      (gridKernel μ (rootFlow hij) v (gridMap (rootFlow hij) v ω)).map
        (act (d.S m l n) (d.T m l n) (-(m : ℤ)))) ∧
    (∀ v : ℤ, gridKernel μ (rootFlow hij) v (gridMap (rootFlow hij) v ω)
      {ω' | gridMap (rootFlow hij) v ω' ≠ gridMap (rootFlow hij) v ω} = 0) ∧ ω.1 ∈ K₀} with hN
  have hN0 : P Nᶜ = 0 := by
    refine ae_iff.1 (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · exact ae_all_iff.2 fun m ↦ ae_all_iff.2 fun l ↦ ae_all_iff.2 fun n ↦ ae_all_iff.2 fun v ↦
        ae_gridKernel_aG hinv hij (d.ex_sub_ij m l n) v
    · exact ae_all_iff.2 fun v ↦
        ae_fiberKernel_fiber (measurable_gridMap (measurable_rootFlow hij) v)
    · exact measurePreserving_fst.quasiMeasurePreserving.ae
        (ae_iff.2 ((prob_compl_eq_zero_iff hK₀.isClosed.measurableSet).2 hμK))
  have hbad : P (B₂ ∪ B₃ ∪ Nᶜ) < 1 := by
    calc P (B₂ ∪ B₃ ∪ Nᶜ) ≤ P B₂ + P B₃ + P Nᶜ :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ = P B₂ + P B₃ := by rw [hN0, add_zero]
      _ < ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := ENNReal.add_lt_add hB₂P hB₃P
      _ ≤ 1 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine ⟨(toMeasurable P (B₂ ∪ B₃ ∪ Nᶜ))ᶜ, (measurableSet_toMeasurable _ _).compl, fun h ↦ ?_,
    fun ω hω ↦ ?_⟩
  · have h4 := (prob_compl_eq_zero_iff (measurableSet_toMeasurable P (B₂ ∪ B₃ ∪ Nᶜ))).1 h
    rw [measure_toMeasurable] at h4
    exact hbad.ne h4
  · have h2 : ω ∉ B₂ := fun h ↦ hω (subset_toMeasurable _ _ (Or.inl (Or.inl h)))
    have h3 : ω ∉ B₃ := fun h ↦ hω (subset_toMeasurable _ _ (Or.inl (Or.inr h)))
    have h4 : ω ∈ N := by
      by_contra h
      exact hω (subset_toMeasurable _ _ (Or.inr h))
    exact ⟨fun n m ↦ not_lt.1 fun h ↦ h2 ⟨n, m, h⟩, fun n ↦ not_lt.1 fun h ↦ h3 ⟨n, h⟩, h4.1,
      h4.2.1, h4.2.2⟩

/-- For a diagonal-invariant probability measure `μ` and measurable `Y` of positive product measure
with lattice coordinates in compact `K₀`, some point returns to `Y` under a positive iterate of the
given diagonal element, its lattice displaced by an element of the prescribed neighbourhood of the
identity. -/
private theorem exists_return (hinv : AInv μ) (hK₀ : IsCompact K₀) {Y : Set (X × (ℤ → Bool))}
    (hYm : MeasurableSet Y) (hY0 : (μ.prod digitMeasure) Y ≠ 0) (hYK : ∀ ω ∈ Y, ω.1 ∈ K₀)
    {W : Set G} (hW : W ∈ 𝓝 (1 : G)) (S T : ℝ) :
    ∃ ω ∈ Y, ∃ n : ℕ, n ≠ 0 ∧ (act S T 0)^[n] ω ∈ Y ∧
      ∃ g ∈ W, aG (n * S) (n * T) • ω.1 = g • ω.1 := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨δ, hδ, hclose⟩ := exists_dist_lt_imp_exists_smul hK₀ hW
  obtain ⟨v, hv⟩ : ∃ v : ℕ, (μ.prod digitMeasure) (Y ∩ Prod.fst ⁻¹'
      Metric.ball (TopologicalSpace.denseSeq X v) (δ / 2)) ≠ 0 := by
    by_contra! hno
    refine hY0 (measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null hno))
    obtain ⟨v, hv⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt ω.1 (half_pos hδ)
    exact mem_iUnion.2 ⟨v, hω, hv⟩
  obtain ⟨ω, ⟨hωY, hωb⟩, n, hn, hωY', hωb'⟩ :=
    (measurePreserving_act hinv S T 0).conservative.exists_mem_iterate_mem
      (hYm.inter (measurable_fst Metric.isOpen_ball.measurableSet)).nullMeasurableSet hv
  have hfst : ((act S T 0)^[n] ω).1 = aG (n * S) (n * T) • ω.1 := by
    rw [act_iterate]
    rfl
  obtain ⟨g, hgW, hg⟩ := hclose ω.1 (hYK ω hωY) ((act S T 0)^[n] ω).1 (by
    have h4 : dist ω.1 (TopologicalSpace.denseSeq X v) < δ / 2 := hωb
    have h5 : dist ((act S T 0)^[n] ω).1 (TopologicalSpace.denseSeq X v) < δ / 2 := hωb'
    linarith [dist_triangle_right ω.1 ((act S T 0)^[n] ω).1 (TopologicalSpace.denseSeq X v)])
  exact ⟨ω, hωY, n, hn, hωY', g, hgW, by rw [← hfst, hg]⟩

/-! ### The selected scale -/

/-- For two good points and sufficiently small nonnegative coefficients `α` not all zero, some
powers `m`, `l` of the first two adapted elements carry both points outside `badSet μ hij F`, while
the scale `K` of `α` at the exponents `-m`, `-l` is large and `K + m` avoids the times at which the
first point is in `H`. -/
private theorem exists_good_powers {d : AdaptedDiag i j k} {ω₀ ω₁ : X × (ℤ → Bool)}
    (h₀ : IsGood μ hij d K₀ F H ω₀) (h₁ : IsGood μ hij d K₀ F H ω₁) {α : Fin 4 → ℝ}
    (hα : ∀ a, 0 ≤ α a) (hne : ∃ a, α a ≠ 0) {n₁ : ℕ}
    (hαs : ∀ a, α a ≤ ((2 : ℝ) ^ (2 * (8 * (n₁ + 1))))⁻¹) :
    ∃ (m l : ℕ) (K : ℤ), (n₁ : ℤ) ≤ K ∧ l ≤ m ∧ IsScale α (-m) (-l) K ∧
      (act d.s₁ d.t₁ (-1))^[m] ((act d.s₂ d.t₂ 0)^[l] ω₀) ∉ badSet μ hij F ∧
      (act d.s₁ d.t₁ (-1))^[m] ((act d.s₂ d.t₂ 0)^[l] ω₁) ∉ badSet μ hij F ∧
      (act d.s₁ d.t₁ (-1))^[(K + m).toNat] ω₀ ∉ H := by
  obtain ⟨M, hM⟩ := exists_isScale hα hne 0 0
  have hMm : ((8 * (n₁ + 1) : ℕ) : ℤ) ≤ M := le_of_isScale hα hM hαs
  push_cast at hMm
  set N : ℕ := (M / 8).toNat with hN
  have hNz : (N : ℤ) = M / 8 := by rw [hN]; omega
  have hcount : ∀ ω, IsGood μ hij d K₀ F H ω →
      ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (2 * N),
        {c : ℕ × ℕ | (act d.s₁ d.t₁ (-1))^[c.1] ((act d.s₂ d.t₂ 0)^[c.2] ω) ∈
          badSet μ hij F}.indicator (fun _ ↦ (1 : ℝ)) (m, l) ≤ (N : ℝ) ^ 2 / 16 := by
    intro ω hω
    calc _ = ∑ l ∈ Finset.range N, birkhoffSum (act d.s₁ d.t₁ (-1))
          ((badSet μ hij F).indicator fun _ ↦ (1 : ℝ)) (2 * N) ((act d.s₂ d.t₂ 0)^[l] ω) := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases h : (act d.s₁ d.t₁ (-1))^[m] ((act d.s₂ d.t₂ 0)^[l] ω) ∈ badSet μ hij F <;>
            simp [h]
      _ ≤ _ := hω.sum_visits_le (2 * N) N
      _ = _ := by push_cast; ring
  have hHc : ∑ v ∈ Finset.range (2 * M).toNat,
      {v : ℕ | (act d.s₁ d.t₁ (-1))^[v] ω₀ ∈ H}.indicator (fun _ ↦ (1 : ℝ)) v ≤ 2 * M / 600 := by
    have h5 : (((2 * M).toNat : ℕ) : ℝ) = 2 * M := by
      have : (((2 * M).toNat : ℕ) : ℤ) = 2 * M := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    calc _ = birkhoffSum (act d.s₁ d.t₁ (-1)) (H.indicator fun _ ↦ (1 : ℝ)) (2 * M).toNat ω₀ := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases h : (act d.s₁ d.t₁ (-1))^[v] ω₀ ∈ H <;> simp [h]
      _ ≤ _ := h₀.visits_le _
      _ = _ := by rw [h5]; ring
  obtain ⟨m, l, K, hl, hm1, -, hKs, hKM, hU, hV, hW⟩ := exists_good_scale hα hne (N := N)
    (by omega) (by omega) (by omega) hM (hcount ω₀ h₀) (hcount ω₁ h₁) hHc
  exact ⟨m, l, K, by omega, by omega, hKs, hU, hV, hW⟩

/-- **Three separated times.** Let `ω` be good, `F` measurable and `v ≥ 0`. Assume that both
products with powers `(m, l, 0)` and `(m, l, n)` send `ω` outside `badSet μ hij F`, that the `v`-th
iterate of the first adapted action sends it outside `H`, and that off `H` every depth-`jj` cylinder
has scale-zero conditional mass at most `1 / 64`. There are three times of absolute value at most
`2 ^ v`, separated by at least `2 ^ (-jj) * 2 ^ v`, for which both diagonal products send
`u_{ij}(r) ω.1` into `F`. -/
private theorem exists_three_times {d : AdaptedDiag i j k} {ω : X × (ℤ → Bool)}
    (hω : IsGood μ hij d K₀ F H ω) (hF : MeasurableSet F) {jj : ℕ} (hH : ∀ ω ∉ H, ∀ w : ℕ → Bool,
      gridKernel μ (rootFlow hij) 0 (gridMap (rootFlow hij) 0 ω) (cylinder 0 jj w) ≤
        ENNReal.ofReal (1 / 64)) {m l n : ℕ} {v : ℤ} (hv : 0 ≤ v)
    (hU : act (d.S m l 0) (d.T m l 0) (-(m : ℤ)) ω ∉ badSet μ hij F)
    (hV : act (d.S m l n) (d.T m l n) (-(m : ℤ)) ω ∉ badSet μ hij F)
    (hW : (act d.s₁ d.t₁ (-1))^[v.toNat] ω ∉ H) :
    ∃ r : Fin 3 → ℝ, (∀ a, |r a| ≤ (2 : ℝ) ^ v) ∧
      (∀ a b, a ≠ b → ((2 : ℝ) ^ jj)⁻¹ * (2 : ℝ) ^ v ≤ |r a - r b|) ∧
      ∀ a, aG (d.S m l 0) (d.T m l 0) • rootG hij (r a) • ω.1 ∈ F ∧
        aG (d.S m l n) (d.T m l n) • rootG hij (r a) • ω.1 ∈ F := by
  set φ : ℝ → X → X := rootFlow hij with hφ
  set κ := gridKernel μ φ v (gridMap φ v ω) with hκ
  have hκF : ∀ n' : ℕ, act (d.S m l n') (d.T m l n') (-(m : ℤ)) ω ∉ badSet μ hij F →
      κ {ω' | aG (d.S m l n') (d.T m l n') • ω'.1 ∉ F} ≤ ENNReal.ofReal (1 / 8) := by
    intro n' h
    have h4 := not_lt.1 fun h' ↦ h ⟨v + -(m : ℤ), h'⟩
    rw [hω.gridKernel_eq m l n' v, Measure.map_apply (measurable_gridAct_aG _ _ _)
      (measurable_fst hF.compl)] at h4
    exact h4
  have hκcyl : ∀ w, κ (cylinder v jj w) ≤ ENNReal.ofReal (1 / 64) := by
    intro w
    have e3 := d.iterate_eq v.toNat 0 0 ω
    simp only [Function.iterate_zero, id_eq] at e3
    have e4 : v + -(v.toNat : ℤ) = 0 := by omega
    have h4 := hH _ hW w
    have h5 := hω.gridKernel_eq v.toNat 0 0 v
    rw [e4, ← e3] at h5
    rw [h5, Measure.map_apply (measurable_gridAct_aG _ _ _) (measurableSet_cylinder _ _ _)] at h4
    refine le_trans (le_of_eq ?_) h4
    congr 1
    ext ω'
    simp only [GridKernels.cylinder, mem_preimage, act, gridAct,
      mem_ofPred_eq]
    refine forall₂_congr fun a _ ↦ ?_
    have : 0 - 1 - (a : ℤ) - -(v.toNat : ℤ) = v - 1 - a := by omega
    rw [shiftBy_apply, this]
  set Q : Set (X × (ℤ → Bool)) := {ω' | aG (d.S m l 0) (d.T m l 0) • ω'.1 ∈ F ∧
    aG (d.S m l n) (d.T m l n) • ω'.1 ∈ F ∧ gridMap φ v ω' = gridMap φ v ω} with hQ
  have hκQ : κ Qᶜ ≤ ENNReal.ofReal (1 / 4) := by
    have hsub : Qᶜ ⊆ ({ω' | aG (d.S m l 0) (d.T m l 0) • ω'.1 ∉ F} ∪
        {ω' | aG (d.S m l n) (d.T m l n) • ω'.1 ∉ F}) ∪
        {ω' | gridMap φ v ω' ≠ gridMap φ v ω} := by
      intro ω' hω'
      by_contra hno
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
      exact hω' ⟨hno.1.1, hno.1.2, hno.2⟩
    calc κ Qᶜ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) + 0 :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
            ((measure_union_le _ _).trans (add_le_add (hκF 0 hU) (hκF n hV)))
            (hω.gridKernel_fiber v).le))
      _ = ENNReal.ofReal (1 / 4) := by
          rw [add_zero, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  obtain ⟨ω', hω'Q, hsep⟩ := exists_three_separated hκcyl hκQ
  have hx : ∀ a, (ω' a).1 = rootG hij (pos v (ω' a).2 - pos v ω.2) • ω.1 := fun a ↦
    eq_of_gridMap_eq (fun x ↦ by simp [rootFlow]) (rootFlow_add hij) (hω'Q a).2.2
  refine ⟨fun a ↦ pos v (ω' a).2 - pos v ω.2, fun a ↦ ?_, fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · rw [abs_le]
    constructor <;> linarith [pos_nonneg v (ω' a).2, pos_le v (ω' a).2, pos_nonneg v ω.2,
      pos_le v ω.2]
  · have h4 := hsep a b hab
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, div_eq_inv_mul] at h4
    rw [sub_sub_sub_cancel_right]
    exact h4
  · rw [← hx a]
    exact ⟨(hω'Q a).1, (hω'Q a).2.1⟩

end Good

/-! ### The coefficients of a return -/

private theorem setOf_entry_lt_mem_nhds {ε : ℝ} (hε : 0 < ε) :
    {g : G | ∀ l m, |(g : Matrix (Fin 3) (Fin 3) ℝ) l m - (1 : Matrix (Fin 3) (Fin 3) ℝ) l m| < ε} ∈
      𝓝 (1 : G) := by
  refine Filter.eventually_all.2 fun l ↦ Filter.eventually_all.2 fun m ↦ ?_
  have hc : ContinuousAt (fun g : G ↦ |(g : Matrix (Fin 3) (Fin 3) ℝ) l m -
      (1 : Matrix (Fin 3) (Fin 3) ℝ) l m|) 1 :=
    ((continuous_entry l m).sub continuous_const).abs.continuousAt
  refine hc.eventually (gt_mem_nhds ?_)
  change |((1 : G) : Matrix (Fin 3) (Fin 3) ℝ) l m - (1 : Matrix (Fin 3) (Fin 3) ℝ) l m| < ε
  rw [Matrix.SpecialLinearGroup.coe_one, sub_self, abs_zero]
  exact hε

section Coeff

variable {i j k : Fin 3} {g : G} {ε : ℝ}

private theorem shearCoeff_nonneg (a : Fin 4) : 0 ≤ shearCoeff i j k g a := by
  fin_cases a <;> exact abs_nonneg _

private theorem shearCoeff_le (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    (hg : ∀ l m, |(g : Matrix (Fin 3) (Fin 3) ℝ) l m - (1 : Matrix (Fin 3) (Fin 3) ℝ) l m| < ε)
    (a : Fin 4) : shearCoeff i j k g a ≤ 2 * ε := by
  have hε : 0 < ε := (abs_nonneg _).trans_lt (hg 0 0)
  have hd : ∀ l, |(g : Matrix (Fin 3) (Fin 3) ℝ) l l - 1| < ε := fun l ↦ by
    have := hg l l
    rwa [Matrix.one_apply_eq] at this
  have ho : ∀ {l m : Fin 3}, l ≠ m → |(g : Matrix (Fin 3) (Fin 3) ℝ) l m| ≤ 2 * ε := by
    intro l m h
    have := hg l m
    rw [Matrix.one_apply_ne h, sub_zero] at this
    linarith
  fin_cases a
  · change |(g : Matrix (Fin 3) (Fin 3) ℝ) j j - (g : Matrix (Fin 3) (Fin 3) ℝ) i i| ≤ _
    have h4 := abs_lt.1 (hd i)
    have h5 := abs_lt.1 (hd j)
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  · exact ho hij.symm
  · exact ho hkj.symm
  · exact ho hik.symm

/-- For a return `aⁿ x = g x`, `n ≠ 0`, under the third adapted element with `|g_{ii} - 1| < 1 / 2`,
some shear coefficient is nonzero. -/
private theorem exists_shearCoeff_ne_zero (d : AdaptedDiag i j k) (hij : i ≠ j) (hik : i ≠ k)
    (hkj : k ≠ j) (hg : |(g : Matrix (Fin 3) (Fin 3) ℝ) i i - 1| < 1 / 2) {n : ℕ} (hn : n ≠ 0)
    {x : X} (hx : aG (n * d.s₀) (n * d.t₀) • x = g • x) : ∃ a, shearCoeff i j k g a ≠ 0 := by
  by_contra! hno
  have hii := abs_lt.1 hg
  refine shear_ne_zero (s := d.s₀) (t := d.t₀) hij hik hkj (by rw [d.e₀i, d.e₀j])
    (by rw [d.e₀i]; norm_num) (Nat.one_le_iff_ne_zero.2 hn) (x := x) (g := g) ?_ ?_ ?_
    ⟨abs_eq_zero.1 (hno 1), abs_eq_zero.1 (hno 3), abs_eq_zero.1 (hno 2),
      sub_eq_zero.1 (abs_eq_zero.1 (hno 0))⟩
  · rw [aG_pow, hx]
  · linarith [hii.1]
  · rw [d.e₀i]
    linarith [hii.2, Real.add_one_le_exp (1 : ℝ)]

end Coeff

/-! ### The main argument -/

/-- For an ergodic diagonal-invariant probability measure and nontrivial `U_{ij}`, some diagonal
element doubles root time, and the event that all the point's own scale-zero cylinders have
conditional mass one has product measure zero. -/
private theorem measure_own_eq_zero {μ : Measure X} [IsProbabilityMeasure μ] (hinv : AInv μ)
    (herg : AErg μ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    (hnt : ¬ IsTrivialRoot μ hij) : ∃ S T : ℝ, ex S T i - ex S T j = ((1 : ℤ) : ℝ) * Real.log 2 ∧
      (μ.prod digitMeasure) {ω | ∀ n, own μ (rootFlow hij) 0 n ω = 1} = 0 := by
  obtain ⟨S, T, hi, -, hj⟩ := exists_ex_eq hik hkj hij
    (show Real.log 2 / 3 + Real.log 2 / 3 + (-(2 * Real.log 2 / 3)) = 0 by ring)
  have hST : ex S T i - ex S T j = ((1 : ℤ) : ℝ) * Real.log 2 := by
    rw [hi, hj]
    push_cast
    ring
  refine ⟨S, T, hST, ?_⟩
  by_contra hne
  obtain ⟨X₁, Z, hX₁m, hX₁, hZ, hal⟩ := exists_alone_on_orbit (measurable_rootFlow hij)
    (rootFlow_add hij) (hinv S T) (c := fun x ↦ aG (-S) (-T) • x) (hinv (-S) (-T)).measurable
    (fun x ↦ by rw [smul_smul, aG_neg_mul, one_smul]) (aG_smul_rootFlow hij hST) hne
  exact hnt (isTrivialRoot_of_alone μ hinv herg hij hX₁m hX₁ hZ hal)

/-- **The low entropy case.** For an ergodic diagonal-invariant probability measure carried by a
compact diagonal-invariant set of lattices without nonzero vectors shorter than some `δ > 0`, the
root subgroup `U_{ij}` is trivial when `U_{ik}` and `U_{kj}` are, `k` being the third index. -/
theorem isTrivialRoot_of_trivial {δ : ℝ} (hδ : 0 < δ) (μ : Measure X) [IsProbabilityMeasure μ]
    (hinv : AInv μ) (herg : AErg μ) {K₀ : Set X} (hK₀ : IsCompact K₀) (hKδ : K₀ ⊆ K δ)
    (hμK : μ K₀ = 1) (hmaps : ∀ s t, ∀ x ∈ K₀, aG s t • x ∈ K₀) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hkj : k ≠ j) (h1 : IsTrivialRoot μ hik) (h2 : IsTrivialRoot μ hkj) :
    IsTrivialRoot μ hij := by
  by_contra hnt
  obtain ⟨d⟩ := nonempty_adapted hij hik hkj
  obtain ⟨S₃, T₃, h3, hown⟩ := measure_own_eq_zero hinv herg hij hik hkj hnt
  -- typical points, good points and the parameters
  obtain ⟨F, -, hFc, hFμ, hFt⟩ := exists_isCompact_typical_pairs hδ μ hinv hK₀ hKδ hμK hmaps hij
    hik hkj h1 h2 (η := ENNReal.ofReal ((1 / 8) * ((1 / 64) * ((1 / 64) * (1 / 4)))))
    (ofReal_ne_zero_of_pos (by norm_num))
  have hFm : MeasurableSet F := hFc.isClosed.measurableSet
  obtain ⟨jj, H, hHm, hHμ, hH⟩ := exists_measurableSet_cylinder_le (measurable_rootFlow hij)
    (rootFlow_add hij) (hinv S₃ T₃) (c := fun x ↦ aG (-S₃) (-T₃) • x) (hinv (-S₃) (-T₃)).measurable
    (fun x ↦ by rw [smul_smul, aG_neg_mul, one_smul]) (aG_smul_rootFlow hij h3) hown
    (lam := ENNReal.ofReal (1 / 64)) (ε := ENNReal.ofReal ((1 / 600) * (1 / 4)))
    (ofReal_ne_zero_of_pos (by norm_num)) (ofReal_ne_zero_of_pos (by norm_num))
  obtain ⟨Y, hYm, hY0, hY⟩ :=
    exists_measurableSet_isGood (hij := hij) (d := d) hinv hK₀ hμK hFm hFμ hHm hHμ
  set ρ : ℝ := ((2 : ℝ) ^ jj)⁻¹ with hρdef
  have hρ : 0 < ρ := by positivity
  obtain ⟨τ, hτ, hτF⟩ := hFt 4 (ρ ^ 2 / 32) (by positivity)
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (half_pos hτ) (by norm_num : (1 / 2 : ℝ) < 1)
  set c₀ : ℝ := ((2 : ℝ) ^ (2 * (8 * (n₁ + 1))))⁻¹ with hc₀
  set ε : ℝ := min (min (τ / 2) (1 / 2)) (c₀ / 2) with hεdef
  have hε : 0 < ε := lt_min (lt_min (half_pos hτ) (by norm_num)) (by positivity)
  have hετ : ε ≤ τ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεh : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεc : ε ≤ c₀ / 2 := min_le_right _ _
  -- a good point that returns close to itself, and the scale at which the return is sheared
  obtain ⟨ω, hωY, n, hn, hωY', g, hgW, hg⟩ := exists_return hinv hK₀ hYm hY0
    (fun ω hω ↦ (hY ω hω).mem) (setOf_entry_lt_mem_nhds hε) d.s₀ d.t₀
  have hgi : |(g : Matrix (Fin 3) (Fin 3) ℝ) i i - 1| < 1 / 2 := by
    have := hgW i i
    rw [Matrix.one_apply_eq] at this
    exact this.trans_le hεh
  obtain ⟨m, l, Kk, hKn, hlm, hKs, hU, hV, hW⟩ := exists_good_powers (hY ω hωY) (hY _ hωY')
    (α := shearCoeff i j k g) shearCoeff_nonneg (exists_shearCoeff_ne_zero d hij hik hkj hgi hn hg)
    (n₁ := n₁) fun a ↦ (shearCoeff_le hij hik hkj hgW a).trans (by linarith)
  have hU' := d.iterate_eq m l 0 ω
  rw [Function.iterate_zero, id_eq] at hU'
  rw [hU'] at hU
  rw [d.iterate_eq m l n ω] at hV
  obtain ⟨r, hrb, hrs, hrF⟩ := exists_three_times (hY ω hωY) hFm hH (v := Kk + m) (by omega) hU hV
    hW
  have hvK : Kk - -(m : ℤ) = Kk + m := sub_neg_eq_add _ _
  rw [← hvK] at hrb hrs
  refine false_of_three_sheared hij hik hkj (d.ex_sub_ij m l 0) (d.ex_sub_ik m l) hKs hρ hrb hrs
    fun a ↦ ?_
  -- the two typical points
  have hfy := d.sheared_smul hij (m := m) (l := l) (r := r a) hg
  have hKτ : (2 : ℝ) ^ (-Kk) ≤ τ / 2 := by
    calc (2 : ℝ) ^ (-Kk) ≤ (2 : ℝ) ^ (-(n₁ : ℤ)) :=
          zpow_le_zpow_right₀ one_le_two (neg_le_neg hKn)
      _ = (1 / 2) ^ n₁ := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      _ ≤ τ / 2 := hn₁.le
  obtain ⟨hbd, hnear⟩ := sheared_near hij hik hkj (d.ex_sub_ij m l 0) (d.ex_sub_ik m l) hKs
    (by omega) (by omega) (by omega) (hrb a) hKτ (fun l m ↦ (hgW l m).le.trans hετ)
    (fun l m ↦ (hgW l m).le.trans (hεh.trans (by norm_num)))
  refine hτF _ (hrF a).1 _ ?_ (fun r' ↦ ?_) hbd hnear
  · rw [hfy, smul_smul, d.aG_mul]
    exact (hrF a).2
  · rw [hfy, d.rootG_smul hij]
    constructor
    · exact hmaps _ _ _
    · intro h
      have := hmaps (-(n * d.s₀)) (-(n * d.t₀)) _ h
      rwa [smul_smul, aG_neg_mul, one_smul] at this

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal
