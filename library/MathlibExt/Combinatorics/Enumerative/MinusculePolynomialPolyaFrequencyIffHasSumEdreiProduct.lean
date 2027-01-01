/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import MathlibExt.LinearAlgebra.Matrix.NonnegativeMinors
import Mathlib.Algebra.Polynomial.Splits
import MathlibExt.Algebra.Polynomial.RealRooted
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Instances.Matrix
import MathlibExt.LinearAlgebra.Matrix.Compound
import MathlibExt.LinearAlgebra.Matrix.TotallyPositiveInitialMinors

/-!
# The Aissen–Schoenberg–Whitney–Edrei theorem

A sequence of non-negative reals with nonzero initial term is a Pólya frequency sequence, that is,
all minors of its infinite lower-triangular Toeplitz matrix are non-negative, exactly when its
generating function is `a₀ exp (γ x) ∏ (1 + αᵢ x) / ∏ (1 - βᵢ x)` near `0`, with `γ`, `αᵢ`, `βᵢ`
non-negative and `∑ (αᵢ + βᵢ)` finite.

## Main results

* `MetaMathlibExt.polyaFrequency_iff_hasSum_edrei_product`: the equivalence.

## Proof

Series are handled through their Toeplitz minors.

* Products of series with non-negative minors have non-negative minors (Cauchy–Binet), and so do
  coefficientwise limits. Minors with initial columns are enough: multiplying by a strictly totally
  positive Gaussian kernel makes all initial minors positive, and the kernel tends to the identity.
* If `p` has non-negative minors and `p 0 = 1`, so has `1 / p (-x)`, by Jacobi's complementary minor
  theorem. The sign in that theorem does not depend on `p`, so it is read off from `exp x`.
* If the ratios of consecutive coefficients of `p` tend to `β`, then `(1 - β x) p` keeps its
  non-negative minors with initial columns. Repeating this removes all poles and leaves an entire
  series; doing the same to the dual series removes all zeros.
* What is left is an entire series `h` whose dual is entire, so `h = exp w`. The even section of
  `h ^ m exp (c x)` has only negative zeros, which forces the odd part of `w` to have non-negative
  real part on the right half-plane, hence to be linear, by its Fourier coefficients on circles.
  Since `h` and its dual have non-negative coefficients, `Re w` on a circle of radius `r` lies
  between `w (-r)` and `w r`, and the same Fourier coefficients show that `w` is linear.

The converse follows from the closure properties and uniqueness of power series coefficients.

Source: Ming-Jian Ding and Jiang Zeng, *Some New Results on the Minuscule Polynomials of Type A*,
Journal of Integer Sequences 28 (2025), Article 25.1.2, arXiv:2308.16782v3 (not read; unverified);
M. Aissen, I. J. Schoenberg and A. M. Whitney (1952); A. Edrei (1953) (not read; unverified).
-/

namespace MetaMathlibExt

open Polynomial Filter Topology

namespace EdreiProduct

/-- The entry `(i, j)` of the lower-triangular Toeplitz matrix of the coefficients of `p`. -/
private noncomputable def entry (p : PowerSeries ℝ) (i j : ℕ) : ℝ :=
  if j ≤ i then PowerSeries.coeff (i - j) p else 0

/-- The minor of the Toeplitz matrix of `p` with rows `r` and columns `c`. -/
private noncomputable def minor {k : ℕ} (p : PowerSeries ℝ) (r c : Fin k → ℕ) : ℝ :=
  (Matrix.of fun a b => entry p (r a) (c b)).det

/-- All minors of the Toeplitz matrix of `p` are nonnegative. -/
private def TP (p : PowerSeries ℝ) : Prop :=
  ∀ (k : ℕ) (r c : Fin k → ℕ), StrictMono r → StrictMono c → 0 ≤ minor p r c

/-- All minors with initial columns of the Toeplitz matrix of `p` are nonnegative. -/
private def CP (p : PowerSeries ℝ) : Prop :=
  ∀ (k : ℕ) (r : Fin k → ℕ), StrictMono r → 0 ≤ minor p r (fun b => (b : ℕ))

private theorem TP.cp {p : PowerSeries ℝ} (h : TP p) : CP p :=
  fun k r hr => h k r _ hr (fun _ _ hab => hab)

private theorem entry_eq (p : PowerSeries ℝ) (i j : ℕ) :
    entry p i j = PowerSeries.coeff i (PowerSeries.X ^ j * p) := by
  rw [PowerSeries.coeff_X_pow_mul', entry]

private theorem entry_mul (p q : PowerSeries ℝ) {N i : ℕ} (hi : i < N) (j : ℕ) :
    entry (p * q) i j = ∑ k : Fin N, entry p i k * entry q k j := by
  rw [entry_eq, show PowerSeries.X ^ j * (p * q) = (PowerSeries.X ^ j * q) * p by ring,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (PowerSeries.X ^ j * q) * PowerSeries.coeff b p),
    Fin.sum_univ_eq_sum_range (fun k => entry p i k * entry q k j) N]
  have hsub : Finset.range (i + 1) ⊆ Finset.range N := by
    intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [entry_eq q, entry, ite_eq_left (by omega : (k : ℕ) ≤ i), mul_comm]
  · intro k _ hk
    rw [Finset.mem_range] at hk
    rw [entry, ite_eq_right (by omega : ¬ k ≤ i), zero_mul]

/-- Cauchy–Binet for Toeplitz minors. -/
private theorem minor_mul_nonneg {p q : PowerSeries ℝ} {k : ℕ} (r c : Fin k → ℕ)
    (hp : ∀ s : Fin k → ℕ, StrictMono s → 0 ≤ minor p r s)
    (hq : ∀ s : Fin k → ℕ, StrictMono s → 0 ≤ minor q s c) : 0 ≤ minor (p * q) r c := by
  set N := Finset.univ.sup r + 1 with hN
  have hr : ∀ a, r a < N := fun a => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))
  have hM : (Matrix.of fun a b => entry (p * q) (r a) (c b)) =
      (Matrix.of fun (a : Fin k) (x : Fin N) => entry p (r a) x) *
        (Matrix.of fun (x : Fin N) (b : Fin k) => entry q x (c b)) := by
    ext a b
    rw [Matrix.mul_apply]
    exact entry_mul p q (hr a) (c b)
  rw [minor, hM, Matrix.det_mul_eq_sum_minors]
  refine Finset.sum_nonneg fun s _ => mul_nonneg ?_ ?_
  · exact hp (fun x => ((Set.powersetCard.ofFinEmbEquiv.symm s) x : Fin N))
      (fun a b hab => (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono hab)
  · exact hq (fun x => ((Set.powersetCard.ofFinEmbEquiv.symm s) x : Fin N))
      (fun a b hab => (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono hab)

private theorem TP.mul {p q : PowerSeries ℝ} (hp : TP p) (hq : TP q) : TP (p * q) :=
  fun k r c hr hc => minor_mul_nonneg r c (fun s hs => hp k r s hr hs) (fun s hs => hq k s c hs hc)

private theorem entry_one (i j : ℕ) : entry 1 i j = if i = j then 1 else 0 := by
  rw [entry_eq, mul_one, PowerSeries.coeff_X_pow]

private theorem tendsto_minor {q : ℕ → PowerSeries ℝ} {p : PowerSeries ℝ}
    (h : ∀ n, Tendsto (fun k => PowerSeries.coeff n (q k)) atTop (𝓝 (PowerSeries.coeff n p)))
    {k : ℕ} (r c : Fin k → ℕ) : Tendsto (fun n => minor (q n) r c) atTop (𝓝 (minor p r c)) := by
  have hc : Continuous fun M : Matrix (Fin k) (Fin k) ℝ => M.det := continuous_id.matrix_det
  refine (hc.tendsto _).comp ?_
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  simp only [Matrix.of_apply, entry]
  split_ifs
  · exact h _
  · exact tendsto_const_nhds

private theorem TP.limit {q : ℕ → PowerSeries ℝ} {p : PowerSeries ℝ}
    (h : ∀ n, Tendsto (fun k => PowerSeries.coeff n (q k)) atTop (𝓝 (PowerSeries.coeff n p)))
    (hq : ∀ k, TP (q k)) : TP p :=
  fun _ r c hr hc => ge_of_tendsto' (tendsto_minor h r c) fun n => hq n _ r c hr hc

private theorem CP.limit {q : ℕ → PowerSeries ℝ} {p : PowerSeries ℝ}
    (h : ∀ n, Tendsto (fun k => PowerSeries.coeff n (q k)) atTop (𝓝 (PowerSeries.coeff n p)))
    (hq : ∀ k, CP (q k)) : CP p :=
  fun _ r hr => ge_of_tendsto' (tendsto_minor h r _) fun n => hq n _ r hr

/-! ### Linear factors -/

private theorem entry_linear (α : ℝ) (i j : ℕ) :
    entry (1 + PowerSeries.C α * PowerSeries.X) i j =
      if i = j then 1 else if i = j + 1 then α else 0 := by
  rw [entry_eq, show (PowerSeries.X ^ j * (1 + PowerSeries.C α * PowerSeries.X) :
      PowerSeries ℝ) = PowerSeries.X ^ j + PowerSeries.C α * PowerSeries.X ^ (j + 1) by ring,
    map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  split_ifs <;> first | omega | simp

private theorem tp_linear {α : ℝ} (hα : 0 ≤ α) :
    TP (1 + PowerSeries.C α * PowerSeries.X) := by
  intro k
  induction k with
  | zero =>
    intro r c _ _
    rw [minor, Matrix.det_fin_zero]
    exact zero_le_one
  | succ k ih =>
    intro r c hr hc
    have h0 : 0 ≤ entry (1 + PowerSeries.C α * PowerSeries.X) (r 0) (c 0) := by
      rw [entry_linear]
      split_ifs
      exacts [zero_le_one, hα, le_rfl]
    have hrec : 0 ≤ minor (1 + PowerSeries.C α * PowerSeries.X) (r ∘ Fin.succ) (c ∘ Fin.succ) :=
      ih _ _ (hr.comp (Fin.strictMono_succ)) (hc.comp (Fin.strictMono_succ))
    suffices minor (1 + PowerSeries.C α * PowerSeries.X) r c =
        entry (1 + PowerSeries.C α * PowerSeries.X) (r 0) (c 0) *
          minor (1 + PowerSeries.C α * PowerSeries.X) (r ∘ Fin.succ) (c ∘ Fin.succ) by
      rw [this]
      exact mul_nonneg h0 hrec
    rcases le_or_gt (r 0) (c 0) with h | h
    · rw [minor, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
      · simp [minor, Matrix.submatrix]
      · intro j _
        have h1 : c 0 < c j.succ := hc (Fin.succ_pos j)
        rw [Matrix.of_apply, entry_linear, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        simp
    · rw [minor, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
      · simp [minor, Matrix.submatrix]
      · intro j _
        have h1 : r 0 < r j.succ := hr (Fin.succ_pos j)
        rw [Matrix.of_apply, entry_linear, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        simp

private theorem tp_one : TP 1 := by
  have h := tp_linear (le_refl (0 : ℝ))
  rwa [map_zero, zero_mul, add_zero] at h

private theorem TP.pow {p : PowerSeries ℝ} (hp : TP p) (n : ℕ) : TP (p ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using tp_one
  | succ n ih => simpa only [pow_succ] using ih.mul hp

private theorem tp_prod {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i) (n : ℕ) :
    TP (∏ i ∈ Finset.range n, (1 + PowerSeries.C (α i) * PowerSeries.X)) := by
  induction n with
  | zero => simpa only [Finset.prod_range_zero] using tp_one
  | succ n ih => simpa only [Finset.prod_range_succ] using ih.mul (tp_linear (hα n))

/-- The exponential series `exp (γ X)`. -/
private noncomputable def expS (γ : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => γ ^ n / n.factorial

private theorem coeff_linear_pow (a : ℝ) (n k : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.C a * PowerSeries.X) ^ n) = n.choose k * a ^ k := by
  have h : ((1 + PowerSeries.C a * PowerSeries.X) ^ n : PowerSeries ℝ) =
      PowerSeries.rescale a (((1 + Polynomial.X : ℝ[X]) ^ n : ℝ[X]) : PowerSeries ℝ) := by
    simp [PowerSeries.rescale_X]
  rw [h, PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow,
    mul_comm]

private theorem tp_expS {γ : ℝ} (hγ : 0 ≤ γ) : TP (expS γ) := by
  refine TP.limit (q := fun n => (1 + PowerSeries.C (γ / n) * PowerSeries.X) ^ n) ?_
    (fun n => (tp_linear (by positivity)).pow n)
  intro k
  simp only [coeff_linear_pow, expS, PowerSeries.coeff_mk]
  refine ProbabilityTheory.tendsto_choose_mul_pow_atTop (p := fun n : ℕ => γ / n) k ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### Initial columns suffice -/

private theorem entry_shift (p : PowerSeries ℝ) {i j : ℕ} (b : ℕ) (h : j ≤ i) :
    entry p i (j + b) = entry p (i - j) b := by
  rw [entry, entry]
  by_cases hb : j + b ≤ i
  · rw [ite_eq_left hb, ite_eq_left (by omega),
      Nat.sub_add_eq]
  · rw [ite_eq_right hb, ite_eq_right (by omega)]

private theorem CP.consecutive {p : PowerSeries ℝ} (hp : CP p) {k : ℕ} (r : Fin k → ℕ)
    (hr : StrictMono r) (j : ℕ) : 0 ≤ minor p r (fun b => j + b) := by
  by_cases h : ∀ a, j ≤ r a
  · have e : minor p r (fun b => j + b) = minor p (fun a => r a - j) (fun b => (b : ℕ)) := by
      rw [minor, minor]
      congr 1
      ext a b
      exact entry_shift p b (h a)
    rw [e]
    refine hp k _ fun a b hab => ?_
    have h1 := hr hab
    have h2 := h a
    change r a - j < r b - j
    omega
  · push Not at h
    obtain ⟨a, ha⟩ := h
    refine le_of_eq (Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_).symm
    rw [Matrix.of_apply, entry, ite_eq_right (by dsimp only; omega)]

/-- A kernel tending to the identity as `y → ∞`, strictly totally positive for `1 < y`. -/
private noncomputable def kern (y : ℝ) (i j : ℕ) : ℝ :=
  (y ^ (i ^ 2))⁻¹ * (y ^ (j ^ 2))⁻¹ * y ^ (2 * i * j)

private theorem kern_eq {y : ℝ} (hy : 0 < y) (i j : ℕ) :
    kern y i j = (y ^ ((max i j - min i j) ^ 2))⁻¹ := by
  have key : y ^ (i ^ 2) * y ^ (j ^ 2) = y ^ (2 * i * j) * y ^ ((max i j - min i j) ^ 2) := by
    rw [← pow_add, ← pow_add]
    congr 1
    rcases le_total i j with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [max_eq_right h, min_eq_left h, Nat.add_sub_cancel_left]
      ring
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [max_eq_left h, min_eq_right h, Nat.add_sub_cancel_left]
      ring
  have h1 : y ^ (2 * i * j) ≠ 0 := by positivity
  rw [kern, ← mul_inv, key, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]

private theorem tendsto_kern (i j : ℕ) :
    Tendsto (fun n : ℕ => kern ((n : ℝ) + 2) i j) atTop (𝓝 (if i = j then 1 else 0)) := by
  have h : ∀ n : ℕ, kern ((n : ℝ) + 2) i j =
      (((n : ℝ) + 2) ^ ((max i j - min i j) ^ 2))⁻¹ := fun n => kern_eq (by positivity) i j
  simp only [h]
  split_ifs with hij
  · subst hij
    simp
  · refine tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop ?_).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    have : max i j - min i j ≠ 0 := by omega
    positivity

private theorem kern_minor_pos {y : ℝ} (hy : 1 < y) {k : ℕ} (i₀ j₀ : ℕ) :
    0 < (Matrix.of fun a b : Fin k => kern y (i₀ + a) (j₀ + b)).det := by
  have hy0 : 0 < y := by linarith
  have e : (Matrix.of fun a b : Fin k => kern y (i₀ + a) (j₀ + b)) =
      Matrix.of fun a b : Fin k => (y ^ ((j₀ + (b : ℕ)) ^ 2))⁻¹ *
        (Matrix.of fun a b : Fin k => ((y ^ ((i₀ + (a : ℕ)) ^ 2))⁻¹ *
          y ^ (2 * (i₀ + (a : ℕ)) * j₀)) *
            Matrix.vandermonde (fun a : Fin k => y ^ (2 * (i₀ + (a : ℕ)))) a b) a b := by
    ext a b
    simp only [Matrix.of_apply, Matrix.vandermonde_apply, kern, ← pow_mul]
    rw [show 2 * (i₀ + (a : ℕ)) * (j₀ + b) = 2 * (i₀ + (a : ℕ)) * j₀ + 2 * (i₀ + (a : ℕ)) * b by
      ring, pow_add]
    ring
  rw [e, Matrix.det_mul_row, Matrix.det_mul_column, Matrix.det_vandermonde]
  refine mul_pos (Finset.prod_pos fun _ _ => by positivity)
    (mul_pos (Finset.prod_pos fun _ _ => by positivity)
      (Finset.prod_pos fun a _ => Finset.prod_pos fun b hb => ?_))
  have hab' : a < b := Finset.mem_Ioi.1 hb
  have hab : (a : ℕ) < b := hab'
  exact sub_pos.2 (pow_lt_pow_right₀ hy (by omega))

private theorem kern_hasPositiveMinors {y : ℝ} (hy : 1 < y) (N : ℕ) :
    Matrix.HasPositiveMinors (Matrix.of fun i j : Fin N => kern y i j) := by
  rw [hasPositiveMinors_iff_initial_minors_pos]
  intro k i₀ j₀ hi hj _
  exact kern_minor_pos hy i₀ j₀

private theorem CP.tp {p : PowerSeries ℝ} (hp : CP p) (h0 : PowerSeries.coeff 0 p = 1) :
    TP p := by
  intro k r c hr hc
  set N := (Finset.univ.sup r + 1) + (Finset.univ.sup c + 1) with hN
  have hrN : ∀ a, r a < N := fun a => by
    have := Finset.le_sup (f := r) (Finset.mem_univ a)
    omega
  have hcN : ∀ a, c a < N := fun a => by
    have := Finset.le_sup (f := c) (Finset.mem_univ a)
    omega
  set A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => entry p i j with hA
  have hpos : ∀ n : ℕ, Matrix.HasPositiveMinors
      ((Matrix.of fun i j : Fin N => kern ((n : ℝ) + 2) i j) * A) := by
    intro n
    have hG := kern_hasPositiveMinors (y := (n : ℝ) + 2)
      (by have : (0 : ℝ) ≤ n := by positivity
          linarith) N
    rw [hasPositiveMinors_iff_initial_minors_pos]
    intro m i₀ j₀ hi hj _
    set I : Fin m → Fin N := fun r => ⟨i₀ + r, by omega⟩ with hI
    set J : Fin m → Fin N := fun r => ⟨j₀ + r, by omega⟩ with hJ
    have hImono : StrictMono I := fun a b hab => Fin.mk_lt_mk.2 (Nat.add_lt_add_left hab i₀)
    have hJmono : StrictMono J := fun a b hab => Fin.mk_lt_mk.2 (Nat.add_lt_add_left hab j₀)
    change 0 < (((Matrix.of fun i j : Fin N => kern ((n : ℝ) + 2) i j) * A).submatrix I J).det
    have hsplit : ((Matrix.of fun i j : Fin N => kern ((n : ℝ) + 2) i j) * A).submatrix I J =
        ((Matrix.of fun i j : Fin N => kern ((n : ℝ) + 2) i j).submatrix I id) *
          (A.submatrix id J) := by
      rw [Matrix.submatrix_mul _ _ I id J Function.bijective_id]
    rw [hsplit, Matrix.det_mul_eq_sum_minors]
    set S : Set.powersetCard (Fin N) m :=
      Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono J hJmono) with hS
    refine Finset.sum_pos' (fun s _ => mul_nonneg ?_ ?_) ⟨S, Finset.mem_univ _, ?_⟩
    · exact (hG m I _ hImono (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono).le
    · exact hp.consecutive (fun x => ((Set.powersetCard.ofFinEmbEquiv.symm s) x : Fin N))
        (fun a b hab => (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono hab) j₀
    · have hSJ : (⇑(Set.powersetCard.ofFinEmbEquiv.symm S) : Fin m → Fin N) = J := by
        rw [hS, Equiv.symm_apply_apply]
        rfl
      rw [hSJ]
      refine mul_pos (hG m I J hImono hJmono) ?_
      have hdet : ((A.submatrix id J).submatrix J id).det = 1 := by
        rw [Matrix.det_of_isLowerTriangular]
        · refine Finset.prod_eq_one fun a _ => ?_
          simp [hA, entry, h0]
        · intro a b hab
          have hab' : (a : ℕ) < b := hab
          simp only [Matrix.submatrix_apply, id, hA, Matrix.of_apply, hJ, entry]
          rw [ite_eq_right (by omega)]
      rw [hdet]
      exact zero_lt_one
  have hlim : Tendsto (fun n : ℕ => (((Matrix.of fun i j : Fin N => kern ((n : ℝ) + 2) i j) *
      A).submatrix (fun a => (⟨r a, hrN a⟩ : Fin N)) (fun a => (⟨c a, hcN a⟩ : Fin N))).det)
      atTop (𝓝 (minor p r c)) := by
    have hc' : Continuous fun M : Matrix (Fin k) (Fin k) ℝ => M.det := continuous_id.matrix_det
    refine (hc'.tendsto _).comp ?_
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.of_apply, hA]
    have e : entry p (r a) (c b) =
        ∑ x : Fin N, (if r a = (x : ℕ) then (1 : ℝ) else 0) * entry p x (c b) := by
      rw [Finset.sum_eq_single (⟨r a, hrN a⟩ : Fin N)]
      · simp
      · intro x _ hx
        have : r a ≠ (x : ℕ) := fun h => hx (Fin.ext h.symm)
        simp [this]
      · simp
    rw [e]
    exact tendsto_finsetSum _ fun x _ => (tendsto_kern (r a) x).mul_const _
  exact ge_of_tendsto' hlim fun n => ((hpos n) k _ _ (fun a b hab => hr hab)
    (fun a b hab => hc hab)).le

/-! ### Evaluation of real power series at complex points -/

/-- Absolute convergence of the power series `p` at `z`. -/
private def Sm (p : PowerSeries ℝ) (z : ℂ) : Prop :=
  Summable fun n => ‖((PowerSeries.coeff n p : ℝ) : ℂ) * z ^ n‖

/-- The sum of the power series `p` at `z`. -/
private noncomputable def ev (p : PowerSeries ℝ) (z : ℂ) : ℂ :=
  ∑' n, ((PowerSeries.coeff n p : ℝ) : ℂ) * z ^ n

private theorem Sm.hasSum {p : PowerSeries ℝ} {z : ℂ} (h : Sm p z) :
    HasSum (fun n => ((PowerSeries.coeff n p : ℝ) : ℂ) * z ^ n) (ev p z) :=
  h.of_norm.hasSum

private theorem coeff_mul_term (p q : PowerSeries ℝ) (z : ℂ) (n : ℕ) :
    ((PowerSeries.coeff n (p * q) : ℝ) : ℂ) * z ^ n =
      ∑ kl ∈ Finset.antidiagonal n, (((PowerSeries.coeff kl.1 p : ℝ) : ℂ) * z ^ kl.1) *
        (((PowerSeries.coeff kl.2 q : ℝ) : ℂ) * z ^ kl.2) := by
  rw [PowerSeries.coeff_mul, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [← Finset.mem_antidiagonal.1 hkl, pow_add, Complex.ofReal_mul]
  ring

private theorem Sm.mul {p q : PowerSeries ℝ} {z : ℂ} (hp : Sm p z) (hq : Sm q z) :
    Sm (p * q) z := by
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hp hq).congr fun n => ?_
  rw [coeff_mul_term]

private theorem ev_mul {p q : PowerSeries ℝ} {z : ℂ} (hp : Sm p z) (hq : Sm q z) :
    ev (p * q) z = ev p z * ev q z := by
  rw [ev, ev, ev, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp hq]
  exact tsum_congr (coeff_mul_term p q z)

private theorem Sm.of_le {p q : PowerSeries ℝ} {z w : ℂ} (hp : Sm p w) (hz : ‖z‖ ≤ ‖w‖)
    (hq : ∀ n, |PowerSeries.coeff n q| ≤ |PowerSeries.coeff n p|) : Sm q z := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hp
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real]
  exact mul_le_mul (hq n) (pow_le_pow_left₀ (norm_nonneg _) hz n) (by positivity) (by positivity)

private theorem Sm.neg {p : PowerSeries ℝ} {z : ℂ} (hp : Sm p z) : Sm p (-z) :=
  hp.of_le (by rw [norm_neg]) fun _ => le_rfl

private theorem Sm.rescale {p : PowerSeries ℝ} {z : ℂ} (hp : Sm p z) :
    Sm (PowerSeries.rescale (-1) p) z :=
  hp.of_le le_rfl fun n => by
    rw [PowerSeries.coeff_rescale, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private theorem ev_rescale (p : PowerSeries ℝ) (z : ℂ) :
    ev (PowerSeries.rescale (-1) p) z = ev p (-z) := by
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_rescale, neg_pow z n]
  push_cast
  ring

private theorem ev_zero (p : PowerSeries ℝ) : ev p 0 = ((PowerSeries.coeff 0 p : ℝ) : ℂ) := by
  rw [ev, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

private theorem ev_one (z : ℂ) : ev 1 z = 1 := by
  rw [ev, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [PowerSeries.coeff_one, hn]

private theorem norm_ev_le {p : PowerSeries ℝ} (h0 : ∀ n, 0 ≤ PowerSeries.coeff n p)
    {z : ℂ} (hp : Sm p z) : ‖ev p z‖ ≤ ‖ev p (‖z‖ : ℂ)‖ := by
  have h1 : ev p (‖z‖ : ℂ) = ((∑' n, PowerSeries.coeff n p * ‖z‖ ^ n : ℝ) : ℂ) := by
    rw [ev, Complex.ofReal_tsum]
    exact tsum_congr fun n => by push_cast; rfl
  have h2 : ∀ n, ‖((PowerSeries.coeff n p : ℝ) : ℂ) * z ^ n‖ = PowerSeries.coeff n p * ‖z‖ ^ n :=
    fun n => by rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (h0 n)]
  calc ‖ev p z‖ ≤ ∑' n, ‖((PowerSeries.coeff n p : ℝ) : ℂ) * z ^ n‖ := norm_tsum_le_tsum_norm hp
    _ = ∑' n, PowerSeries.coeff n p * ‖z‖ ^ n := tsum_congr h2
    _ ≤ ‖ev p (‖z‖ : ℂ)‖ := by
        rw [h1, Complex.norm_real]
        exact le_abs_self _

/-- The formal derivative of `p`. -/
private noncomputable def dS (p : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 1) p * (n + 1)

private theorem deriv_ev {p : PowerSeries ℝ} (hp : ∀ z, Sm p z) (z : ℂ) :
    Sm (dS p) z ∧ HasDerivAt (ev p) (ev (dS p) z) z := by
  set R : ℝ := ‖z‖ + 1 with hR
  have hR1 : 1 ≤ R := by linarith [norm_nonneg z]
  set u : ℕ → ℝ := fun n => ‖((PowerSeries.coeff n p : ℝ) : ℂ) * ((2 * R : ℝ) : ℂ) ^ n‖ with hu
  have hsu : Summable u := hp _
  set F : ℕ → ℂ → ℂ := fun n y => ((PowerSeries.coeff n p : ℝ) : ℂ) * ((n : ℂ) * y ^ (n - 1))
    with hF
  have hbound : ∀ n y, y ∈ Metric.ball (0 : ℂ) R → ‖F n y‖ ≤ u n := by
    intro n y hy
    have hy' : ‖y‖ ≤ R := (mem_ball_zero_iff.1 hy).le
    simp only [hF, hu, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have h2 : ‖y‖ ^ (n - 1) ≤ R ^ n :=
      (pow_le_pow_left₀ (norm_nonneg _) hy' _).trans (pow_le_pow_right₀ hR1 (Nat.sub_le n 1))
    have h3 : ‖(2 : ℝ)‖ * ‖R‖ = 2 * R := by
      rw [Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ R), Real.norm_of_nonneg zero_le_two]
    rw [h3, mul_pow]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hz : z ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    linarith
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun n (y : ℂ) =>
    ((PowerSeries.coeff n p : ℝ) : ℂ) * y ^ n) (g' := F) hsu Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (fun n y _ => (hasDerivAt_pow n y).const_mul _) hbound hz
    (hp z).of_norm hz
  have hFn : Summable fun n => ‖F n z‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbound n z hz) hsu
  have hshift : ∀ n, F (n + 1) z = ((PowerSeries.coeff n (dS p) : ℝ) : ℂ) * z ^ n := by
    intro n
    simp only [hF, dS, PowerSeries.coeff_mk, Nat.add_sub_cancel]
    push_cast
    ring
  refine ⟨((summable_nat_add_iff 1).2 hFn).congr fun n => by rw [hshift], ?_⟩
  have e : ∑' n, F n z = ev (dS p) z := by
    rw [hFn.of_norm.tsum_eq_zero_add, ev]
    simp only [hshift]
    simp [hF]
  rw [← e]
  exact hd

/-! ### Fourier coefficients of the real part -/

private theorem integral_cos_int (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (m * θ) = if m = 0 then 2 * Real.pi else 0 := by
  split_ifs with h
  · subst h
    simp
  · have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hm, integral_cos,
      mul_zero, Real.sin_zero, sub_zero,
      show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi, smul_zero]

private theorem integral_cos_mul_cos (j n : ℕ) (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (j * θ) * Real.cos (n * θ) =
      if j = n then Real.pi else 0 := by
  have h : ∀ θ : ℝ, Real.cos (j * θ) * Real.cos (n * θ) =
      (1 / 2) * (Real.cos (((j : ℤ) - n : ℤ) * θ) + Real.cos (((j : ℤ) + n : ℤ) * θ)) := by
    intro θ
    push_cast
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    ring
  simp only [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos_int, integral_cos_int]
  have h2 : ((j : ℤ) + n) ≠ 0 := by omega
  by_cases hj : j = n
  · subst hj
    simp only [sub_self, h2, ite_true, ite_false]
    ring
  · have h1 : ((j : ℤ) - n) ≠ 0 := by omega
    simp [h1, h2, hj]

private theorem circle_term (a r θ : ℝ) (j : ℕ) :
    ((a : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ j).re =
      a * r ^ j * Real.cos (j * θ) := by
  have : (a : ℂ) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ j =
      ((a * r ^ j : ℝ) : ℂ) * Complex.exp (((j * θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem fourier {p : PowerSeries ℝ} (hp : ∀ z, Sm p z) {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (ev p ((r : ℂ) * Complex.exp (θ * Complex.I))).re * Real.cos (n * θ) =
        Real.pi * (PowerSeries.coeff n p * r ^ n) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
    (F := fun (j : ℕ) (θ : ℝ) =>
      PowerSeries.coeff j p * r ^ j * Real.cos (j * θ) * Real.cos (n * θ))
    (f := fun θ : ℝ =>
      (ev p ((r : ℂ) * Complex.exp (θ * Complex.I))).re * Real.cos (n * θ))
    (fun j _ => ‖((PowerSeries.coeff j p : ℝ) : ℂ) * (r : ℂ) ^ j‖)
    (fun j => (by fun_prop : Continuous fun θ : ℝ =>
      PowerSeries.coeff j p * r ^ j * Real.cos (j * θ) * Real.cos (n * θ)).aestronglyMeasurable)
    (fun j => Eventually.of_forall fun θ _ => ?_)
    (Eventually.of_forall fun θ _ => hp r) intervalIntegrable_const
    (Eventually.of_forall fun θ _ => ?_)
  · have h2 : ∀ j : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        PowerSeries.coeff j p * r ^ j * Real.cos (j * θ) * Real.cos (n * θ) =
          if j = n then Real.pi * (PowerSeries.coeff n p * r ^ n) else 0 := by
      intro j
      simp only [mul_assoc]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_mul_cos j n hn]
      split_ifs with hj
      · subst hj
        ring
      · ring
    simp only [h2] at h
    exact h.unique (hasSum_ite_eq n _)
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, norm_pow, norm_pow,
      Complex.norm_real]
    have h1 : ‖Real.cos (j * θ)‖ ≤ 1 := Real.abs_cos_le_one _
    have h2 : ‖Real.cos (n * θ)‖ ≤ 1 := Real.abs_cos_le_one _
    calc _ ≤ ‖PowerSeries.coeff j p‖ * ‖r‖ ^ j * 1 * 1 := by gcongr
      _ = _ := by ring
  · have h1 := (Complex.reCLM.hasSum (hp ((r : ℂ) * Complex.exp (θ * Complex.I))).hasSum).mul_right
      (Real.cos (n * θ))
    refine h1.congr_fun ?_ |> id
    intro j
    simp only [Complex.reCLM_apply, circle_term]

private theorem abs_cos_odd_le (k : ℕ) (θ : ℝ) :
    |Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ)| ≤ ((2 * k + 1 : ℕ) : ℝ) * |Real.cos θ| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ((2 * (k + 1) + 1 : ℕ) : ℝ) * θ = ((2 * k + 1 : ℕ) : ℝ) * θ + 2 * θ := by
      push_cast
      ring
    rw [e, Real.cos_add, Real.sin_two_mul]
    have h1 : |Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ) * Real.cos (2 * θ)| ≤
        |Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 : |Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) * (2 * Real.sin θ * Real.cos θ)| ≤
        2 * |Real.cos θ| := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      have a1 := Real.abs_sin_le_one (((2 * k + 1 : ℕ) : ℝ) * θ)
      have a2 := Real.abs_sin_le_one θ
      have a3 := abs_nonneg (Real.cos θ)
      calc _ ≤ 1 * (2 * 1 * |Real.cos θ|) := by gcongr
        _ = _ := by ring
    refine (abs_sub _ _).trans ((add_le_add (h1.trans ih) h2).trans (le_of_eq ?_))
    push_cast
    ring

private theorem eq_zero_of_growth {a C : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ r : ℝ, 0 < r → |a| * r ^ n ≤ C * r) : a = 0 := by
  by_contra ha
  have ha' : 0 < |a| := abs_pos.2 ha
  have hC : 0 ≤ C := by
    have := h 1 one_pos
    simp only [one_pow, mul_one] at this
    linarith
  set r : ℝ := 1 + C / |a| with hr
  have hr1 : 1 ≤ r := by
    have : 0 ≤ C / |a| := by positivity
    linarith
  have h1 := h r (by linarith)
  have h2 : r ^ 2 ≤ r ^ n := pow_le_pow_right₀ hr1 hn
  have h3 : |a| * r = |a| + C := by
    rw [hr]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h2 ha'.le]

/-! ### Entire zero-free series are exponentials -/

private theorem exp_odd_pi (n : ℤ) :
    Complex.exp ((((2 * n + 1) * Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
  have : (((2 * n + 1) * Real.pi : ℝ) : ℂ) * Complex.I =
      n * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
    push_cast
    ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- If an odd entire function `D` with `0 ≤ (D 1).re` avoids every odd multiple of `π i` in the
open right half-plane under `m D z + 2 c z`, then `0 ≤ (D z).re` for `0 < z.re`. -/
private theorem re_nonneg_of_key {D : ℂ → ℂ} (hD : Differentiable ℂ D) (hD0 : D 0 = 0)
    (hD1 : 0 ≤ (D 1).re)
    (key : ∀ (m : ℕ) (c : ℝ) (z : ℂ) (n : ℤ), 0 ≤ c →
      m * D z + 2 * c * z = (((2 * n + 1) * Real.pi : ℝ) : ℂ) * Complex.I → z.re = 0)
    (z₀ : ℂ) (hz₀ : 0 < z₀.re) : 0 ≤ (D z₀).re := by
  by_contra hneg
  push Not at hneg
  have hcont := hD.continuous
  have hU : IsOpen {z : ℂ | 0 < z.re ∧ (D z).re < 0} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (Complex.continuous_re.comp hcont) continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU z₀ ⟨hz₀, hneg⟩
  set ψ : ℂ → ℝ := fun z => (D z).im - (D z).re / z.re * z.im with hψ
  have hψc : ContinuousOn ψ (Metric.ball z₀ δ) := by
    refine ContinuousOn.sub (Complex.continuous_im.comp hcont).continuousOn
      (ContinuousOn.mul (ContinuousOn.div (Complex.continuous_re.comp hcont).continuousOn
        Complex.continuous_re.continuousOn fun z hz => ?_) Complex.continuous_im.continuousOn)
    exact (hball hz).1.ne'
  have h1 : ∀ z ∈ Metric.ball z₀ δ, ∀ (m : ℕ) (n : ℤ), (m : ℝ) * ψ z ≠ (2 * n + 1) * Real.pi := by
    intro z hz m n he
    obtain ⟨hzre, hDre⟩ := hball hz
    have hzre' : 0 < z.re := hzre
    have hDre' : (D z).re < 0 := hDre
    set c : ℝ := -(m * (D z).re / (2 * z.re)) with hcd
    have hc2 : 2 * c * z.re = -(m * (D z).re) := by
      rw [hcd]
      field_simp
    have hc3 : 2 * c * z.im = -(m * ((D z).re / z.re * z.im)) := by
      rw [hcd]
      field_simp
    have hc : 0 ≤ c := by
      have : m * (D z).re / (2 * z.re) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hDre'.le) (by positivity)
      linarith
    refine hzre'.ne' (key m c z n hc (Complex.ext ?_ ?_))
    · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
        Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      linear_combination hc2
    · rw [← he]
      simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
        Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat, hψ]
      linear_combination hc3
  have h2 : ∀ z₁ ∈ Metric.ball z₀ δ, ∀ z₂ ∈ Metric.ball z₀ δ, ¬ ψ z₁ < ψ z₂ := by
    intro z₁ hz₁ z₂ hz₂ hlt
    have hd : 0 < ψ z₂ - ψ z₁ := sub_pos.2 hlt
    have hpi := Real.pi_pos
    set m : ℕ := ⌈2 * Real.pi / (ψ z₂ - ψ z₁)⌉₊ with hm
    have hm1 : 2 * Real.pi / (ψ z₂ - ψ z₁) ≤ m := Nat.le_ceil _
    have hm2 : 2 * Real.pi ≤ m * (ψ z₂ - ψ z₁) := (div_le_iff₀ hd).1 hm1
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm1
    set n : ℤ := ⌈(m * ψ z₁ / Real.pi - 1) / 2⌉ with hn
    have hn1 : (m * ψ z₁ / Real.pi - 1) / 2 ≤ n := Int.le_ceil _
    have hn2 : (n : ℝ) < (m * ψ z₁ / Real.pi - 1) / 2 + 1 := Int.ceil_lt_add_one _
    have hx : m * ψ z₁ / Real.pi * Real.pi = m * ψ z₁ := div_mul_cancel₀ _ hpi.ne'
    have hn3 : m * ψ z₁ ≤ (2 * n + 1) * Real.pi := by
      rw [← hx]
      exact mul_le_mul_of_nonneg_right (by linarith) hpi.le
    have hn4 : (2 * n + 1) * Real.pi ≤ m * ψ z₂ := by
      have : (2 * (n : ℝ) + 1) * Real.pi ≤ (m * ψ z₁ / Real.pi + 2) * Real.pi :=
        mul_le_mul_of_nonneg_right (by linarith) hpi.le
      have hx' : (m * ψ z₁ / Real.pi + 2) * Real.pi = m * ψ z₁ + 2 * Real.pi := by
        rw [add_mul, hx]
      rw [hx'] at this
      linarith
    have hmem : (2 * n + 1) * Real.pi / m ∈ Set.Icc (ψ z₁) (ψ z₂) :=
      ⟨(le_div_iff₀ hm0).2 (by linarith), (div_le_iff₀ hm0).2 (by linarith)⟩
    obtain ⟨z, hz, hzeq⟩ :=
      (convex_ball z₀ δ).isPreconnected.intermediate_value hz₁ hz₂ hψc hmem
    refine h1 z hz m n ?_
    rw [hzeq]
    field_simp
  have hz₀m : z₀ ∈ Metric.ball z₀ δ := Metric.mem_ball_self hδ
  have h3 : ∀ z ∈ Metric.ball z₀ δ, ψ z = ψ z₀ := fun z hz =>
    le_antisymm (not_lt.1 (h2 z₀ hz₀m z hz)) (not_lt.1 (h2 z hz z₀ hz₀m))
  set C : ℝ := ψ z₀ with hC
  have hne : ∀ z ∈ Metric.ball z₀ δ, z ≠ 0 := by
    intro z hz h0
    have : 0 < z.re := (hball hz).1
    rw [h0] at this
    exact lt_irrefl _ this
  have hF : AnalyticOnNhd ℂ (fun z => (D z - C * Complex.I) / z) (Metric.ball z₀ δ) :=
    ((hD.differentiableOn.sub_const _).div differentiableOn_id hne).analyticOnNhd
      Metric.isOpen_ball
  have him : ∀ z ∈ Metric.ball z₀ δ, ((D z - C * Complex.I) / z).im = 0 := by
    intro z hz
    have hzre : 0 < z.re := (hball hz).1
    have h4 := h3 z hz
    simp only [hψ] at h4
    have h5 : (D z).im - C = (D z).re / z.re * z.im := by linarith
    have h6 : ((D z).im - C) * z.re = (D z).re * z.im := by
      rw [h5]
      field_simp
    rw [Complex.div_im]
    simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero,
      add_zero]
    rw [h6, sub_self]
  obtain ⟨l, hl⟩ := hF.eq_const_of_im_eq_const him Metric.isOpen_ball
    ⟨⟨z₀, hz₀m⟩, (convex_ball z₀ δ).isPreconnected⟩
  have hl0 : l.im = 0 := by rw [← hl z₀ hz₀m]; exact him z₀ hz₀m
  have hloc : D =ᶠ[𝓝 z₀] fun z => l * z + C * Complex.I := by
    filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
    have := hl z hz
    rw [div_eq_iff (hne z hz)] at this
    rw [← this]
    ring
  have hglob : D = fun z => l * z + C * Complex.I :=
    AnalyticOnNhd.eq_of_eventuallyEq
      (fun z _ => hD.analyticAt z)
      (fun z _ => (by fun_prop : Differentiable ℂ fun z => l * z + C * Complex.I).analyticAt z)
      hloc
  have hC0 : (C : ℂ) * Complex.I = 0 := by
    have := congrFun hglob 0
    rw [hD0, mul_zero, zero_add] at this
    exact this.symm
  have hlre : 0 ≤ l.re := by
    have := congrFun hglob 1
    simp only [hC0, mul_one, add_zero] at this
    rwa [this] at hD1
  have hfin : (D z₀).re = l.re * z₀.re := by
    have := congrFun hglob z₀
    simp only [hC0, add_zero] at this
    rw [this, Complex.mul_re, hl0, zero_mul, sub_zero]
  rw [hfin] at hneg
  exact absurd (mul_nonneg hlre hz₀.le) (not_le.2 hneg)

private theorem exp_of_zero_free {h k : PowerSeries ℝ} (hh : ∀ z, Sm h z) (hk : ∀ z, Sm k z)
    (hh0 : ∀ n, 0 ≤ PowerSeries.coeff n h) (hk0 : ∀ n, 0 ≤ PowerSeries.coeff n k)
    (hone : PowerSeries.coeff 0 h = 1) (hinv : h * PowerSeries.rescale (-1) k = 1)
    (key : ∀ (m : ℕ) (c : ℝ) (z : ℂ), 0 ≤ c → ev h z ^ m * Complex.exp (c * z) =
      -(ev h (-z) ^ m * Complex.exp (-(c * z))) → z.re = 0) :
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ n, PowerSeries.coeff n h = γ ^ n / n.factorial := by
  set l : PowerSeries ℝ := dS h * PowerSeries.rescale (-1) k with hl
  set W : PowerSeries ℝ := PowerSeries.mk fun n =>
    Nat.casesOn n 0 fun j => PowerSeries.coeff j l / (j + 1) with hW
  have hW0 : PowerSeries.coeff 0 W = 0 := by simp [hW]
  have hWs : ∀ n, PowerSeries.coeff (n + 1) W = PowerSeries.coeff n l / (n + 1) := fun n => by
    simp [hW]
  have hdW : dS W = l := by
    ext n
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [dS, PowerSeries.coeff_mk, hWs]
    field_simp
  have hlS : ∀ z, Sm l z := fun z => (deriv_ev hh z).1.mul (hk z).rescale
  have hWS : ∀ z, Sm W z := by
    intro z
    refine (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => ?_) ((hlS z).mul_right ‖z‖))
    rw [hWs, norm_mul, norm_mul, pow_succ, norm_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (norm_nonneg _)
    rw [Complex.norm_real, Complex.norm_real, norm_div]
    refine div_le_self (norm_nonneg _) ?_
    rw [Real.norm_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hHK : ∀ z, ev h z * ev k (-z) = 1 := by
    intro z
    rw [← ev_rescale, ← ev_mul (hh z) (hk z).rescale, hinv, ev_one]
  have hWd : ∀ z, HasDerivAt (ev W) (ev l z) z := fun z => by
    have := (deriv_ev hWS z).2
    rwa [hdW] at this
  have hE : ∀ z, HasDerivAt (fun z => ev h z * Complex.exp (-ev W z)) 0 z := by
    intro z
    have h1 := (deriv_ev hh z).2.mul (hWd z).neg.cexp
    have h2 : ev l z = ev (dS h) z * ev k (-z) := by
      rw [hl, ev_mul (deriv_ev hh z).1 (hk z).rescale, ev_rescale]
    convert h1 using 1
    rw [h2]
    linear_combination (ev (dS h) z * Complex.exp (-ev W z)) * hHK z
  have hHW : ∀ z, ev h z = Complex.exp (ev W z) := by
    intro z
    have h1 := is_const_of_deriv_eq_zero (fun z => (hE z).differentiableAt)
      (fun z => (hE z).deriv) z 0
    simp only [ev_zero, hone, hW0, Complex.ofReal_zero, Complex.ofReal_one, neg_zero,
      Complex.exp_zero, mul_one] at h1
    rw [Complex.exp_neg] at h1
    field_simp at h1
    exact h1
  have hKW : ∀ z, ev k (-z) = Complex.exp (-ev W z) := by
    intro z
    have h1 := hHK z
    rw [hHW] at h1
    rw [Complex.exp_neg]
    exact eq_inv_of_mul_eq_one_right h1
  have hup : ∀ z : ℂ, (ev W z).re ≤ (ev W (‖z‖ : ℂ)).re := by
    intro z
    have h1 := norm_ev_le hh0 (hh z)
    rw [hHW, hHW, Complex.norm_exp, Complex.norm_exp] at h1
    exact Real.exp_le_exp.1 h1
  have hlow : ∀ z : ℂ, (ev W (-(‖z‖ : ℂ))).re ≤ (ev W z).re := by
    intro z
    have h1 := norm_ev_le hk0 (hk (-z))
    have h2 := hKW (-(‖z‖ : ℂ))
    rw [neg_neg] at h2
    rw [hKW, norm_neg, h2, Complex.norm_exp, Complex.norm_exp] at h1
    have h3 := Real.exp_le_exp.1 h1
    simp only [Complex.neg_re] at h3
    linarith
  have hWdiff : Differentiable ℂ (ev W) := fun z => (hWd z).differentiableAt
  set V : PowerSeries ℝ := W - PowerSeries.rescale (-1) W with hV
  have hVc : ∀ n, PowerSeries.coeff n V = (1 - (-1) ^ n) * PowerSeries.coeff n W := fun n => by
    rw [hV, map_sub, PowerSeries.coeff_rescale]
    ring
  have hVsum : ∀ z, Sm V z ∧ ev V z = ev W z - ev W (-z) := by
    intro z
    have e : ∀ n, ((PowerSeries.coeff n V : ℝ) : ℂ) * z ^ n =
        ((PowerSeries.coeff n W : ℝ) : ℂ) * z ^ n -
          ((PowerSeries.coeff n (PowerSeries.rescale (-1) W) : ℝ) : ℂ) * z ^ n := fun n => by
      rw [hV, map_sub]
      push_cast
      ring
    constructor
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        ((hWS z).add (hWS z).rescale)
      rw [e]
      exact norm_sub_le _ _
    · rw [← ev_rescale]
      have h1 := (hWS z).hasSum.sub (hWS z).rescale.hasSum
      rw [ev]
      simp only [e]
      exact h1.tsum_eq
  have hVdiff : Differentiable ℂ (ev V) := fun z =>
    (deriv_ev (fun z => (hVsum z).1) z).2.differentiableAt
  have hpos : ∀ z : ℂ, 0 < z.re → 0 ≤ (ev V z).re := by
    refine re_nonneg_of_key hVdiff ?_ ?_ ?_
    · rw [(hVsum 0).2, neg_zero, sub_self]
    · rw [(hVsum 1).2, Complex.sub_re]
      have h1 := hup (-1)
      rw [norm_neg, norm_one, Complex.ofReal_one] at h1
      linarith
    · intro m c z n hc he
      refine key m c z hc ?_
      rw [(hVsum z).2] at he
      rw [hHW, hHW, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
        ← Complex.exp_add]
      have : (m : ℂ) * ev W z + c * z = (m * ev W (-z) + -(c * z)) +
          (((2 * n + 1) * Real.pi : ℝ) : ℂ) * Complex.I := by
        rw [← he]
        ring
      rw [this, Complex.exp_add, exp_odd_pi]
      ring
  have hneg : ∀ z : ℂ, z.re < 0 → (ev V z).re ≤ 0 := by
    intro z hz
    have h1 := hpos (-z) (by simpa using hz)
    rw [(hVsum _).2, neg_neg, Complex.sub_re] at h1
    rw [(hVsum _).2, Complex.sub_re]
    linarith
  have hVcont : ∀ r : ℝ, Continuous fun θ : ℝ =>
      (ev V ((r : ℂ) * Complex.exp (θ * Complex.I))).re := fun r =>
    Complex.continuous_re.comp (hVdiff.continuous.comp (by fun_prop))
  have hWcont : ∀ r : ℝ, Continuous fun θ : ℝ =>
      (ev W ((r : ℂ) * Complex.exp (θ * Complex.I))).re := fun r =>
    Complex.continuous_re.comp (hWdiff.continuous.comp (by fun_prop))
  have hodd : ∀ j : ℕ, PowerSeries.coeff (2 * (j + 1) + 1) V = 0 := by
    intro j
    set n := 2 * (j + 1) + 1 with hn
    refine eq_zero_of_growth (C := n * PowerSeries.coeff 1 V) (by omega : 2 ≤ n) fun r hr => ?_
    have h1 := fourier (fun z => (hVsum z).1) (by omega : 1 ≤ n) r
    have h2 := fourier (fun z => (hVsum z).1) le_rfl r
    have hpt : ∀ θ : ℝ, |(ev V ((r : ℂ) * Complex.exp (θ * Complex.I))).re * Real.cos (n * θ)| ≤
        n * ((ev V ((r : ℂ) * Complex.exp (θ * Complex.I))).re * Real.cos ((1 : ℕ) * θ)) := by
      intro θ
      have hre : ((r : ℂ) * Complex.exp (θ * Complex.I)).re = r * Real.cos θ := by
        rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have hsign : (ev V ((r : ℂ) * Complex.exp (θ * Complex.I))).re * Real.cos θ =
          |(ev V ((r : ℂ) * Complex.exp (θ * Complex.I))).re| * |Real.cos θ| := by
        rcases lt_trichotomy (Real.cos θ) 0 with hc | hc | hc
        · rw [abs_of_neg hc,
            abs_of_nonpos (hneg _ (by rw [hre]; exact mul_neg_of_pos_of_neg hr hc))]
          ring
        · rw [hc, abs_zero, mul_zero, mul_zero]
        · rw [abs_of_pos hc, abs_of_nonneg (hpos _ (by rw [hre]; exact mul_pos hr hc))]
      rw [Nat.cast_one, one_mul, hsign, abs_mul]
      calc _ ≤ |(ev V ((r : ℂ) * Complex.exp (θ * Complex.I))).re| * (n * |Real.cos θ|) :=
            mul_le_mul_of_nonneg_left (abs_cos_odd_le (j + 1) θ) (abs_nonneg _)
        _ = _ := by ring
    have h3 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
      (f := fun θ : ℝ => (ev V ((r : ℂ) * Complex.exp (θ * Complex.I))).re * Real.cos (n * θ))
      Real.two_pi_pos.le
    have h4 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (f := fun θ : ℝ =>
        |(ev V ((r : ℂ) * Complex.exp (θ * Complex.I))).re * Real.cos (n * θ)|)
      (g := fun θ : ℝ =>
        n * ((ev V ((r : ℂ) * Complex.exp (θ * Complex.I))).re * Real.cos ((1 : ℕ) * θ)))
      Real.two_pi_pos.le
      (Continuous.intervalIntegrable (((hVcont r).mul (by fun_prop :
        Continuous fun θ : ℝ => Real.cos (n * θ))).abs) _ _)
      (Continuous.intervalIntegrable (continuous_const.mul ((hVcont r).mul (by fun_prop :
        Continuous fun θ : ℝ => Real.cos ((1 : ℕ) * θ)))) _ _)
      (fun θ _ => hpt θ)
    rw [intervalIntegral.integral_const_mul, h2] at h4
    rw [h1] at h3
    have h5 := h3.trans h4
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_mul, abs_of_pos (pow_pos hr n)] at h5
    have h6 : Real.pi * (|PowerSeries.coeff n V| * r ^ n) ≤
        Real.pi * (n * PowerSeries.coeff 1 V * r) := by
      refine h5.trans (le_of_eq ?_)
      ring
    exact le_of_mul_le_mul_left h6 Real.pi_pos
  have hVlin : ∀ z, ev V z = PowerSeries.coeff 1 V * z := by
    intro z
    rw [ev, tsum_eq_single 1, pow_one]
    intro n hn
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · rw [hVc, pow_mul]
      simp
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hodd, Complex.ofReal_zero, zero_mul]
  have hWn : ∀ n, 2 ≤ n → PowerSeries.coeff n W = 0 := by
    intro n hn
    refine eq_zero_of_growth (C := 2 * PowerSeries.coeff 1 V) hn fun r hr => ?_
    have h1 := fourier hWS (by omega : 1 ≤ n) r
    have h0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (n * θ) = 0 := by
      have := integral_cos_int n
      rw [ite_eq_right (by omega)] at this
      exact_mod_cast this
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((ev W ((r : ℂ) * Complex.exp (θ * Complex.I))).re - (ev W (-(r : ℂ))).re) *
          Real.cos (n * θ) = Real.pi * (PowerSeries.coeff n W * r ^ n) := by
      simp only [sub_mul]
      have hi1 : IntervalIntegrable (fun θ : ℝ =>
          (ev W ((r : ℂ) * Complex.exp (θ * Complex.I))).re * Real.cos (n * θ))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable ((hWcont r).mul (by fun_prop :
          Continuous fun θ : ℝ => Real.cos (n * θ))) _ _
      have hi2 : IntervalIntegrable (fun θ : ℝ => (ev W (-(r : ℂ))).re * Real.cos (n * θ))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral.integral_sub hi1 hi2, h1,
        intervalIntegral.integral_const_mul, h0, mul_zero, sub_zero]
    have h3 : ∀ θ : ℝ, ‖((ev W ((r : ℂ) * Complex.exp (θ * Complex.I))).re -
        (ev W (-(r : ℂ))).re) * Real.cos (n * θ)‖ ≤ PowerSeries.coeff 1 V * r := by
      intro θ
      have hnorm : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr.le]
      have a1 := hup ((r : ℂ) * Complex.exp (θ * Complex.I))
      have a2 := hlow ((r : ℂ) * Complex.exp (θ * Complex.I))
      rw [hnorm] at a1 a2
      have a3 : (ev W (r : ℂ)).re - (ev W (-(r : ℂ))).re = PowerSeries.coeff 1 V * r := by
        rw [← Complex.sub_re, ← (hVsum _).2, hVlin, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      calc _ ≤ ((ev W ((r : ℂ) * Complex.exp (θ * Complex.I))).re - (ev W (-(r : ℂ))).re) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by linarith)
        _ ≤ _ := by linarith
    have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (fun θ _ => h3 θ)
    rw [h2, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos, abs_mul,
      abs_of_pos (pow_pos hr n), abs_of_pos Real.two_pi_pos] at h4
    have h6 : Real.pi * (|PowerSeries.coeff n W| * r ^ n) ≤
        Real.pi * (2 * PowerSeries.coeff 1 V * r) := by
      refine h4.trans (le_of_eq ?_)
      ring
    exact le_of_mul_le_mul_left h6 Real.pi_pos
  have hode : dS h = h * l := by
    rw [hl, mul_left_comm, hinv, mul_one]
  have hlC : l = PowerSeries.C (PowerSeries.coeff 1 W) := by
    ext n
    rw [← hdW, dS, PowerSeries.coeff_mk, PowerSeries.coeff_C]
    split_ifs with hn
    · subst hn
      simp
    · rw [hWn _ (by omega), zero_mul]
  have hstep : ∀ n, PowerSeries.coeff (n + 1) h * (n + 1) =
      PowerSeries.coeff n h * PowerSeries.coeff 1 W := by
    intro n
    have := congrArg (PowerSeries.coeff n) hode
    rwa [hlC, PowerSeries.coeff_mul_C, dS, PowerSeries.coeff_mk] at this
  refine ⟨PowerSeries.coeff 1 W, ?_, ?_⟩
  · have := hstep 0
    rw [hone] at this
    have h1 := hh0 1
    norm_num at this
    rw [← this]
    exact h1
  · intro n
    induction n with
    | zero => simp [hone]
    | succ n ih =>
      have h1 := hstep n
      rw [ih] at h1
      have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      field_simp at h1
      linear_combination h1

/-! ### Removing the dominant pole -/

private theorem coeff_linear (a : ℝ) (n : ℕ) :
    PowerSeries.coeff n (1 + PowerSeries.C a * PowerSeries.X) =
      if n = 0 then 1 else if n = 1 then a else 0 := by
  have h := entry_linear a n 0
  rw [entry_eq, pow_zero, one_mul] at h
  rw [h]

private theorem entry_zero_col (p : PowerSeries ℝ) (n : ℕ) :
    entry p n 0 = PowerSeries.coeff n p := by
  rw [entry_eq, pow_zero, one_mul]

private theorem CP.coeff_nonneg {p : PowerSeries ℝ} (hp : CP p) (n : ℕ) :
    0 ≤ PowerSeries.coeff n p := by
  have h := hp 1 (fun _ => n) (Subsingleton.strictMono _)
  rw [minor, Matrix.det_fin_one, Matrix.of_apply] at h
  rw [← entry_zero_col]
  exact h

private theorem CP.two_minor {p : PowerSeries ℝ} (hp : CP p) (i s : ℕ) :
    PowerSeries.coeff i p * PowerSeries.coeff (i + s + 2) p ≤
      PowerSeries.coeff (i + 1) p * PowerSeries.coeff (i + s + 1) p := by
  have hmono : StrictMono (![i + 1, i + s + 2] : Fin 2 → ℕ) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd hab (lt_irrefl _)
    · change i + 1 < i + s + 2
      omega
    · exact absurd hab (by decide)
    · exact absurd hab (lt_irrefl _)
  have h := hp 2 _ hmono
  rw [minor, Matrix.det_fin_two] at h
  have e1 : entry p (i + 1) 0 = PowerSeries.coeff (i + 1) p := entry_zero_col _ _
  have e2 : entry p (i + s + 2) 0 = PowerSeries.coeff (i + s + 2) p := entry_zero_col _ _
  have e3 : entry p (i + 1) 1 = PowerSeries.coeff i p := by
    rw [entry, ite_eq_left (by omega), Nat.add_sub_cancel]
  have e4 : entry p (i + s + 2) 1 = PowerSeries.coeff (i + s + 1) p := by
    rw [entry, ite_eq_left (by omega)]
    rfl
  have h' : 0 ≤ entry p (i + 1) 0 * entry p (i + s + 2) 1 -
      entry p (i + 1) 1 * entry p (i + s + 2) 0 := h
  rw [e1, e2, e3, e4] at h'
  linarith

private theorem entry_sub (p : PowerSeries ℝ) (β : ℝ) (i b : ℕ) :
    entry ((1 - PowerSeries.C β * PowerSeries.X) * p) i b =
      entry p i b - entry p i (b + 1) * β := by
  rw [entry_eq, entry_eq, entry_eq,
    show PowerSeries.X ^ b * ((1 - PowerSeries.C β * PowerSeries.X) * p) =
      PowerSeries.X ^ b * p - PowerSeries.C β * (PowerSeries.X ^ (b + 1) * p) by ring,
    map_sub, PowerSeries.coeff_C_mul, mul_comm β]

private theorem tendsto_ratio_pow {p : PowerSeries ℝ} {β : ℝ}
    (hpos : ∀ n, 0 < PowerSeries.coeff n p)
    (hβ : Tendsto (fun n => PowerSeries.coeff (n + 1) p / PowerSeries.coeff n p) atTop (𝓝 β))
    (d : ℕ) : Tendsto (fun n => PowerSeries.coeff (n + d) p / PowerSeries.coeff n p) atTop
      (𝓝 (β ^ d)) := by
  induction d with
  | zero =>
    refine tendsto_const_nhds.congr fun n => ?_
    rw [add_zero, div_self (hpos n).ne', pow_zero]
  | succ d ih =>
    rw [pow_succ']
    refine ((hβ.comp (tendsto_add_atTop_nat d)).mul ih).congr fun n => ?_
    have h1 := (hpos (n + d)).ne'
    have h2 := (hpos n).ne'
    simp only [Function.comp_apply]
    rw [add_assoc n d 1] at *
    field_simp

private theorem CP.remove_pole {p : PowerSeries ℝ} (hp : CP p) {β : ℝ}
    (hpos : ∀ n, 0 < PowerSeries.coeff n p)
    (hβ : Tendsto (fun n => PowerSeries.coeff (n + 1) p / PowerSeries.coeff n p) atTop (𝓝 β)) :
    CP ((1 - PowerSeries.C β * PowerSeries.X) * p) := by
  intro k r hr
  set M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of
    (Fin.snoc (α := fun _ => Fin (k + 1) → ℝ) (fun a b => entry p (r a) b)
      (fun b => β ^ (k - (b : ℕ)))) with hM
  have hMc : ∀ (a : Fin k) b, M a.castSucc b = entry p (r a) b := fun a b => by
    simp [hM]
  have hMl : ∀ b, M (Fin.last k) b = β ^ (k - (b : ℕ)) := fun b => by simp [hM]
  have hMnn : 0 ≤ M.det := by
    set MN : ℕ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun n => Matrix.of fun i j =>
      (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin k => (1 : ℝ)) (PowerSeries.coeff n p)⁻¹ :
        Fin (k + 1) → ℝ) i *
      (Matrix.of fun a (b : Fin (k + 1)) =>
        entry p ((Fin.snoc (α := fun _ => ℕ) r (n + k) : Fin (k + 1) → ℕ) a) b) i j with hMN
    have hlim : Tendsto (fun n => (MN n).det) atTop (𝓝 M.det) := by
      have hc : Continuous fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ => M.det :=
        continuous_id.matrix_det
      refine (hc.tendsto _).comp ?_
      refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
      induction a using Fin.lastCases with
      | last =>
        rw [hMl]
        refine (tendsto_ratio_pow hpos hβ (k - (b : ℕ))).congr fun n => ?_
        have hb : (b : ℕ) ≤ k := Nat.lt_succ_iff.1 b.2
        simp only [hMN, Matrix.of_apply, Fin.snoc_last]
        rw [entry, ite_eq_left (by omega : (b : ℕ) ≤ n + k), Nat.add_sub_assoc hb, div_eq_inv_mul]
      | cast a =>
        rw [hMc]
        refine tendsto_const_nhds.congr fun n => ?_
        simp only [hMN, Matrix.of_apply, Fin.snoc_castSucc, one_mul]
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (Finset.univ.sup r + 1)] with n hn
    have hmono : StrictMono (Fin.snoc (α := fun _ => ℕ) r (n + k) : Fin (k + 1) → ℕ) := by
      intro a b hab
      induction b using Fin.lastCases with
      | last =>
        induction a using Fin.lastCases with
        | last => exact absurd hab (lt_irrefl _)
        | cast a =>
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          have := Finset.le_sup (f := r) (Finset.mem_univ a)
          omega
      | cast b =>
        induction a using Fin.lastCases with
        | last => exact absurd hab (not_lt.2 (Fin.le_last _))
        | cast a =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hr (Fin.castSucc_lt_castSucc_iff.1 hab)
    simp only [hMN]
    rw [Matrix.det_mul_column]
    refine mul_nonneg (Finset.prod_nonneg fun a _ => ?_) (hp (k + 1) _ hmono)
    induction a using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact inv_nonneg.2 (hpos n).le
    | cast a =>
      rw [Fin.snoc_castSucc]
      exact zero_le_one
  set U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun x j =>
    (if x = j then 1 else 0) - (if (x : ℕ) = j + 1 then β else 0) with hU
  have hUdet : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun a _ => ?_
      simp [hU]
    · intro a b hab
      have hab' : (a : ℕ) < b := hab
      have h1 : a ≠ b := fun h => by
        rw [h] at hab'
        exact lt_irrefl _ hab'
      have h2 : (a : ℕ) ≠ b + 1 := by omega
      simp [hU, h1, h2]
  have hMU : ∀ i (j : Fin k), (M * U) i j.castSucc = M i j.castSucc - M i j.succ * β := by
    intro i j
    rw [Matrix.mul_apply]
    simp only [hU, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp
    · rw [Finset.sum_eq_single j.succ]
      · simp
      · intro x _ hx
        have : (x : ℕ) ≠ (j.castSucc : Fin (k + 1)) + 1 := fun h => hx (Fin.ext (by simpa using h))
        rw [ite_eq_right this, mul_zero]
      · simp
  have hMUl : (M * U) (Fin.last k) (Fin.last k) = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last k)]
    · simp [hU, hMl]
    · intro x _ hx
      have h2 : (x : ℕ) ≠ (Fin.last k : Fin (k + 1)) + 1 := by
        have := x.2
        simp only [Fin.val_last]
        omega
      simp only [hU, Matrix.of_apply]
      rw [ite_eq_right hx, ite_eq_right h2, sub_zero, mul_zero]
    · simp
  have hfinal : M.det = minor ((1 - PowerSeries.C β * PowerSeries.X) * p) r
      (fun b => (b : ℕ)) := by
    rw [← mul_one M.det, ← hUdet, ← Matrix.det_mul, Matrix.det_succ_row _ (Fin.last k),
      Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add, hMUl]
    · have hsign : (-1 : ℝ) ^ (((Fin.last k : Fin (k + 1)) : ℕ) + ((Fin.last k : Fin (k + 1)) : ℕ))
          = 1 := Even.neg_one_pow ⟨_, rfl⟩
      rw [hsign, one_mul, one_mul, minor]
      congr 1
      ext a b
      rw [Matrix.submatrix_apply, Fin.succAbove_last, hMU, hMc, hMc, Matrix.of_apply, entry_sub]
      simp
    · intro j _
      have hj : k - (j : ℕ) = (k - (j + 1)) + 1 := by omega
      rw [hMU, hMl, hMl, Fin.val_castSucc, Fin.val_succ, hj, pow_succ, sub_self, mul_zero, zero_mul]
  rw [← hfinal]
  exact hMnn

private theorem CP.exists_ratio {p : PowerSeries ℝ} (hp : CP p)
    (h0 : PowerSeries.coeff 0 p = 1) :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ PowerSeries.coeff 1 p ∧
      CP ((1 - PowerSeries.C β * PowerSeries.X) * p) ∧ ∀ z : ℂ, β * ‖z‖ < 1 → Sm p z := by
  have hn := hp.coeff_nonneg
  by_cases hz : ∃ n, PowerSeries.coeff n p = 0
  · classical
    set N := Nat.find hz with hN
    have hNz : PowerSeries.coeff N p = 0 := Nat.find_spec hz
    have hN0 : N ≠ 0 := by
      intro h
      rw [h, h0] at hNz
      exact one_ne_zero hNz
    obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero hN0
    have hKpos : 0 < PowerSeries.coeff K p :=
      lt_of_le_of_ne (hn K) (Ne.symm (Nat.find_min hz (by omega : K < Nat.find hz)))
    have hzero : ∀ s, PowerSeries.coeff (s + N) p = 0 := by
      intro s
      cases s with
      | zero => rw [zero_add, hNz]
      | succ s =>
        have h1 := hp.two_minor K s
        rw [show K + 1 = N from hK.symm, hNz, zero_mul] at h1
        rw [show s + 1 + N = K + s + 2 by omega]
        have h2 := hn (K + s + 2)
        by_contra hne
        have h3 : 0 < PowerSeries.coeff (K + s + 2) p := lt_of_le_of_ne h2 (Ne.symm hne)
        exact absurd h1 (not_le.2 (mul_pos hKpos h3))
    refine ⟨0, le_rfl, hn 1, ?_, fun z _ => ?_⟩
    · rwa [map_zero, zero_mul, sub_zero, one_mul]
    · refine (summable_nat_add_iff N).1 (summable_zero.congr fun n => ?_)
      rw [hzero, Complex.ofReal_zero, zero_mul, norm_zero]
  · push Not at hz
    have hpos : ∀ n, 0 < PowerSeries.coeff n p := fun n => lt_of_le_of_ne (hn n) (Ne.symm (hz n))
    set r : ℕ → ℝ := fun n => PowerSeries.coeff (n + 1) p / PowerSeries.coeff n p with hr
    have hrn : ∀ n, 0 ≤ r n := fun n => div_nonneg (hn _) (hn _)
    have hanti : Antitone r := by
      refine antitone_nat_of_succ_le fun n => ?_
      simp only [hr]
      rw [div_le_div_iff₀ (hpos _) (hpos _)]
      have := hp.two_minor n 0
      simp only [add_zero] at this
      linarith
    have hbdd : BddBelow (Set.range r) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hrn n⟩
    have hlim : Tendsto r atTop (𝓝 (⨅ n, r n)) := tendsto_atTop_ciInf hanti hbdd
    refine ⟨⨅ n, r n, le_ciInf hrn, ?_, hp.remove_pole hpos hlim, fun z hz1 => ?_⟩
    · refine (ciInf_le hbdd 0).trans (le_of_eq ?_)
      simp only [hr, zero_add, h0, div_one]
    · by_cases hz0 : z = 0
      · subst hz0
        refine (summable_nat_add_iff 1).1 (summable_zero.congr fun n => ?_)
        simp
      · have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
        refine summable_of_ratio_test_tendsto_lt_one hz1
          (Eventually.of_forall fun n => ?_) ((hlim.mul_const ‖z‖).congr fun n => ?_)
        · have := (hpos n).ne'
          simp [this, hz0]
        · simp only [hr, norm_mul, norm_pow, norm_norm, Complex.norm_real,
            Real.norm_of_nonneg (hn _)]
          have := (hpos n).ne'
          field_simp
          ring

/-! ### Duality -/

private theorem entry_rescale (q : PowerSeries ℝ) (i j : ℕ) :
    entry (PowerSeries.rescale (-1) q) i j = (-1) ^ i * ((-1) ^ j * entry q i j) := by
  rw [entry, entry]
  split_ifs with h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [PowerSeries.coeff_rescale, Nat.add_sub_cancel_left, pow_add]
    have : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(-1 : ℝ) ^ d * PowerSeries.coeff d q) * this
  · ring

private theorem jacobi_blocks {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (A B : Matrix (n ⊕ m) (n ⊕ m) ℝ) (h : A * B = 1) :
    A.det * B.toBlocks₁₁.det = A.toBlocks₂₂.det := by
  have e : A * Matrix.fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ 1 =
      Matrix.fromBlocks 1 A.toBlocks₁₂ 0 A.toBlocks₂₂ := by
    rw [← Matrix.fromBlocks_toBlocks A, ← Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at h
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks A]
    rw [Matrix.fromBlocks_multiply, h.1, h.2.2.1]
    simp
  have h2 := congrArg Matrix.det e
  rwa [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at h2

/-- Jacobi's complementary minor theorem for Toeplitz matrices, with an unspecified sign that
does not depend on the series. -/
private theorem jacobi {k m : ℕ} (I : Fin k → ℕ) (hI : StrictMono I) (hIN : ∀ a, I a < k + m) :
    ∃ (s : ℝ) (r c : Fin m → ℕ), s ≠ 0 ∧ StrictMono r ∧ StrictMono c ∧
      ∀ p q : PowerSeries ℝ, PowerSeries.coeff 0 p = 1 → p * PowerSeries.rescale (-1) q = 1 →
        s * minor q I (fun b => (b : ℕ)) = minor p r c := by
  set I' : Fin k → Fin (k + m) := fun a => ⟨I a, hIN a⟩ with hI'
  have hI'm : StrictMono I' := fun a b hab => hI hab
  set S : Finset (Fin (k + m)) := Finset.univ.image I' with hS
  have hSc : S.card = k := by
    rw [hS, Finset.card_image_of_injective _ hI'm.injective, Finset.card_univ, Fintype.card_fin]
  have hSc' : Sᶜ.card = m := by
    rw [Finset.card_compl, hSc, Fintype.card_fin, Nat.add_sub_cancel_left]
  set eI := finSumEquivOfFinset hSc hSc' with heI
  have heIl : ∀ a, eI (Sum.inl a) = I' a := by
    intro a
    rw [heI, finSumEquivOfFinset_inl,
      ← congrFun (Finset.orderEmbOfFin_unique hSc (f := I')
        (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)) hI'm) a]
  set σ : Equiv.Perm (Fin k ⊕ Fin m) := eI.trans finSumFinEquiv.symm with hσ
  refine ⟨((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((∏ a, (-1 : ℝ) ^ (I a)) * ∏ b : Fin k, (-1 : ℝ) ^ (b : ℕ)),
    fun b => k + b, fun b => (Sᶜ.orderEmbOfFin hSc' b : ℕ), ?_, ?_, ?_, ?_⟩
  · refine mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) (mul_ne_zero ?_ ?_)
    · exact Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (by norm_num)
    · exact Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (by norm_num)
  · exact fun a b hab => Nat.add_lt_add_left hab k
  · exact fun a b hab => (Sᶜ.orderEmbOfFin hSc').strictMono hab
  · intro p q hp0 hpq
    set A : Matrix (Fin (k + m)) (Fin (k + m)) ℝ := Matrix.of fun i j => entry p i j with hA
    set B : Matrix (Fin (k + m)) (Fin (k + m)) ℝ :=
      Matrix.of fun i j => entry (PowerSeries.rescale (-1) q) i j with hB
    have hAB : A * B = 1 := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [hA, hB, Matrix.of_apply]
      rw [← entry_mul p _ i.2, hpq, entry_one, Matrix.one_apply]
      simp only [Fin.ext_iff]
    have hAdet : A.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular]
      · refine Finset.prod_eq_one fun a _ => ?_
        simp [hA, entry, hp0]
      · intro a b hab
        have hab' : (a : ℕ) < b := hab
        simp only [hA, Matrix.of_apply, entry]
        exact ite_eq_right (by omega)
    have h1 := jacobi_blocks (A.submatrix finSumFinEquiv eI) (B.submatrix eI finSumFinEquiv) (by
      rw [Matrix.submatrix_mul_equiv, hAB, Matrix.submatrix_one_equiv])
    have hdet : (A.submatrix finSumFinEquiv eI).det = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
      have e : A.submatrix finSumFinEquiv eI =
          (A.submatrix finSumFinEquiv finSumFinEquiv).submatrix id σ := by
        ext i j
        simp [hσ]
      rw [e, Matrix.det_permute', Matrix.det_submatrix_equiv_self, hAdet, mul_one]
    have hB11 : (B.submatrix eI finSumFinEquiv).toBlocks₁₁.det =
        ((∏ a, (-1 : ℝ) ^ (I a)) * ∏ b : Fin k, (-1 : ℝ) ^ (b : ℕ)) *
          minor q I (fun b => (b : ℕ)) := by
      have e : (B.submatrix eI finSumFinEquiv).toBlocks₁₁ = Matrix.of fun a b : Fin k =>
          (-1 : ℝ) ^ (I a) * (Matrix.of fun a b : Fin k => (-1 : ℝ) ^ (b : ℕ) *
            (Matrix.of fun a b : Fin k => entry q (I a) b) a b) a b := by
        ext a b
        simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply, hB, heIl, hI']
        rw [entry_rescale]
        simp
      rw [e, Matrix.det_mul_column, Matrix.det_mul_row, minor, mul_assoc]
    have hA22 : (A.submatrix finSumFinEquiv eI).toBlocks₂₂.det =
        minor p (fun b : Fin m => k + b) (fun b => (Sᶜ.orderEmbOfFin hSc' b : ℕ)) := by
      rw [minor]
      congr 1
    rw [hdet, hB11, hA22] at h1
    rw [mul_assoc]
    exact h1

private theorem expS_dual : expS 1 * PowerSeries.rescale (-1) (expS 1) = 1 := by
  have h : expS 1 = PowerSeries.exp ℝ := by
    ext n
    simp [expS, PowerSeries.coeff_exp]
  rw [h]
  exact PowerSeries.exp_mul_exp_neg_eq_one

private theorem expS_minor_pos {k : ℕ} (I : Fin k → ℕ) (hI : StrictMono I) :
    0 < minor (expS 1) I (fun b => (b : ℕ)) := by
  have e : (Matrix.of fun a b : Fin k => entry (expS 1) (I a) b) = Matrix.of fun a b : Fin k =>
      ((I a).factorial : ℝ)⁻¹ * (Matrix.of fun a b : Fin k =>
        ((descPochhammer ℝ (b : ℕ)).eval ((I a : ℕ) : ℝ))) a b := by
    ext a b
    simp only [Matrix.of_apply, entry, expS, PowerSeries.coeff_mk, one_pow]
    rw [descPochhammer_eval_eq_descFactorial]
    split_ifs with h
    · have h1 := Nat.factorial_mul_descFactorial h
      have h2 : ((I a - (b : ℕ)).factorial : ℝ) * ((I a).descFactorial b : ℝ) =
          (I a).factorial := by exact_mod_cast h1
      have h3 : ((I a - (b : ℕ)).factorial : ℝ) ≠ 0 := by positivity
      have h4 : ((I a).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), Nat.cast_zero, mul_zero]
  rw [minor, e, Matrix.det_mul_column,
    ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun b : Fin k =>
      descPochhammer ℝ (b : ℕ)) (fun b => descPochhammer_natDegree _ _)
      (fun b => monic_descPochhammer _ _), Matrix.det_vandermonde]
  refine mul_pos (Finset.prod_pos fun _ _ => by positivity)
    (Finset.prod_pos fun a _ => Finset.prod_pos fun b hb => ?_)
  have hab : I a < I b := hI (Finset.mem_Ioi.1 hb)
  exact sub_pos.2 (by exact_mod_cast hab)

private theorem TP.dual {p q : PowerSeries ℝ} (hp : TP p) (h0 : PowerSeries.coeff 0 p = 1)
    (hpq : p * PowerSeries.rescale (-1) q = 1) : CP q := by
  intro k r hr
  obtain ⟨s, r', c', hs, hr', hc', H⟩ := jacobi (m := Finset.univ.sup r + 1) r hr (fun a => by
    have := Finset.le_sup (f := r) (Finset.mem_univ a)
    omega)
  have h1 := H (expS 1) (expS 1) (by simp [expS]) expS_dual
  have h2 := tp_expS zero_le_one _ r' c' hr' hc'
  rw [← h1] at h2
  have hs' : 0 < s := lt_of_le_of_ne (nonneg_of_mul_nonneg_left h2 (expS_minor_pos r hr)) hs.symm
  have h3 := hp _ r' c' hr' hc'
  rw [← H p q h0 hpq] at h3
  exact nonneg_of_mul_nonneg_right h3 hs'

private theorem rescale_twice (p : PowerSeries ℝ) :
    PowerSeries.rescale (-1) (PowerSeries.rescale (-1) p) = p := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, ← mul_assoc, ← mul_pow]
  norm_num

private theorem coeff_zero_mul' (p q : PowerSeries ℝ) :
    PowerSeries.coeff 0 (p * q) = PowerSeries.coeff 0 p * PowerSeries.coeff 0 q := by
  simp [PowerSeries.coeff_mul]

private theorem coeff_zero_rescale (p : PowerSeries ℝ) :
    PowerSeries.coeff 0 (PowerSeries.rescale (-1) p) = PowerSeries.coeff 0 p := by
  rw [PowerSeries.coeff_rescale, pow_zero, one_mul]

private theorem TP.exists_dual {p : PowerSeries ℝ} (hp : TP p) (h0 : PowerSeries.coeff 0 p = 1) :
    ∃ q, TP q ∧ PowerSeries.coeff 0 q = 1 ∧ p * PowerSeries.rescale (-1) q = 1 ∧
      q * PowerSeries.rescale (-1) p = 1 := by
  have hc : PowerSeries.constantCoeff p ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
    exact one_ne_zero
  have h1 : p * PowerSeries.rescale (-1) (PowerSeries.rescale (-1) p⁻¹) = 1 := by
    rw [rescale_twice, PowerSeries.mul_inv_cancel p hc]
  have h2 : PowerSeries.coeff 0 (PowerSeries.rescale (-1) p⁻¹) = 1 := by
    have := congrArg (PowerSeries.coeff 0) h1
    rw [coeff_zero_mul', coeff_zero_rescale, h0, one_mul] at this
    rw [this]
    simp
  refine ⟨PowerSeries.rescale (-1) p⁻¹, (hp.dual h0 h1).tp h2, h2, h1, ?_⟩
  rw [← map_mul, mul_comm, PowerSeries.mul_inv_cancel p hc, map_one]

/-! ### Infinite products -/

/-- The partial products `∏ i < k, (1 + α i X)`. -/
private noncomputable def PP (α : ℕ → ℝ) (k : ℕ) : PowerSeries ℝ :=
  ∏ i ∈ Finset.range k, (1 + PowerSeries.C (α i) * PowerSeries.X)

/-- `Q` is the infinite product `∏ i, (1 + α i X)`, coefficientwise. -/
private def IsProd (α : ℕ → ℝ) (Q : PowerSeries ℝ) : Prop :=
  ∀ n, Tendsto (fun k => PowerSeries.coeff n (PP α k)) atTop (𝓝 (PowerSeries.coeff n Q))

private theorem coeff_zero_PP (α : ℕ → ℝ) (k : ℕ) : PowerSeries.coeff 0 (PP α k) = 1 := by
  induction k with
  | zero => simp [PP]
  | succ k ih =>
    rw [PP, Finset.prod_range_succ, coeff_zero_mul', ← PP, ih, coeff_linear, one_mul]
    simp

private theorem IsProd.coeff_zero {α : ℕ → ℝ} {Q : PowerSeries ℝ} (h : IsProd α Q) :
    PowerSeries.coeff 0 Q = 1 :=
  tendsto_nhds_unique (h 0) (by simp only [coeff_zero_PP]; exact tendsto_const_nhds)

private theorem IsProd.tp {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i) {Q : PowerSeries ℝ}
    (h : IsProd α Q) : TP Q :=
  TP.limit h (tp_prod hα)

private theorem coeff_succ_PP (α : ℕ → ℝ) (k n : ℕ) :
    PowerSeries.coeff (n + 1) (PP α (k + 1)) =
      PowerSeries.coeff (n + 1) (PP α k) + α k * PowerSeries.coeff n (PP α k) := by
  rw [PP, Finset.prod_range_succ, ← PP,
    show PP α k * (1 + PowerSeries.C (α k) * PowerSeries.X) =
      PP α k + PowerSeries.C (α k) * (PowerSeries.X * PP α k) by ring,
    map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

private theorem coeff_PP_le {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i) {R : ℝ} (hR : 0 ≤ R) (k n : ℕ) :
    PowerSeries.coeff n (PP α k) * R ^ n ≤ Real.exp (R * ∑ i ∈ Finset.range k, α i) := by
  induction k generalizing n with
  | zero =>
    rw [PP, Finset.prod_range_zero, PowerSeries.coeff_one, Finset.sum_range_zero, mul_zero,
      Real.exp_zero]
    split_ifs with h
    · simp [h]
    · simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, Real.exp_add]
    have hE := Real.exp_pos (R * ∑ i ∈ Finset.range k, α i)
    have h1 : 0 ≤ R * α k := mul_nonneg hR (hα k)
    have h2 : R * α k + 1 ≤ Real.exp (R * α k) := Real.add_one_le_exp _
    cases n with
    | zero =>
      have h3 := ih 0
      rw [coeff_zero_PP] at h3 ⊢
      nlinarith
    | succ n =>
      rw [coeff_succ_PP]
      have h3 := ih (n + 1)
      have h4 := mul_le_mul_of_nonneg_left (ih n) h1
      calc _ = PowerSeries.coeff (n + 1) (PP α k) * R ^ (n + 1) +
            R * α k * (PowerSeries.coeff n (PP α k) * R ^ n) := by ring
        _ ≤ Real.exp (R * ∑ i ∈ Finset.range k, α i) +
            R * α k * Real.exp (R * ∑ i ∈ Finset.range k, α i) := add_le_add h3 h4
        _ = Real.exp (R * ∑ i ∈ Finset.range k, α i) * (R * α k + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hE.le

private theorem ev_linear (a : ℝ) (z : ℂ) :
    Sm (1 + PowerSeries.C a * PowerSeries.X) z ∧
      ev (1 + PowerSeries.C a * PowerSeries.X) z = 1 + a * z := by
  constructor
  · refine (summable_nat_add_iff 2).1 (summable_zero.congr fun n => ?_)
    rw [coeff_linear]
    simp
  · rw [ev, tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, coeff_linear]
    · intro n hn
      rw [Finset.mem_range] at hn
      rw [coeff_linear, ite_eq_right (by omega), ite_eq_right (by omega)]
      simp

private theorem ev_PP (α : ℕ → ℝ) (k : ℕ) (z : ℂ) :
    Sm (PP α k) z ∧ ev (PP α k) z = ∏ i ∈ Finset.range k, (1 + (α i : ℂ) * z) := by
  induction k with
  | zero =>
    have h := ev_linear 0 z
    rw [map_zero, zero_mul, add_zero, Complex.ofReal_zero, zero_mul, add_zero] at h
    rw [PP, Finset.prod_range_zero, Finset.prod_range_zero]
    exact h
  | succ k ih =>
    have h := ev_linear (α k) z
    rw [PP, Finset.prod_range_succ, ← PP, Finset.prod_range_succ, ← ih.2, ← h.2]
    exact ⟨ih.1.mul h.1, ev_mul ih.1 h.1⟩

private theorem term_le {c R B : ℝ} (hc : 0 ≤ c) (hR : 0 < R) {n : ℕ} (h : c * R ^ n ≤ B)
    (z : ℂ) : ‖(c : ℂ) * z ^ n‖ ≤ B * (‖z‖ / R) ^ n := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc]
  calc c * ‖z‖ ^ n = c * R ^ n * (‖z‖ / R) ^ n := by
        rw [div_pow]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

private theorem multipliable_factors {α : ℕ → ℝ} (hs : Summable α) (z : ℂ) :
    Multipliable fun i => 1 + (α i : ℂ) * z :=
  Complex.multipliable_one_add_of_summable ((Complex.summable_ofReal.2 hs).mul_right z)

private theorem exists_isProd {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i) (hs : Summable α) :
    ∃ Q, IsProd α Q ∧ ∀ z : ℂ, Sm Q z ∧ ev Q z = ∏' i, (1 + (α i : ℂ) * z) := by
  have hnn : ∀ k n, 0 ≤ PowerSeries.coeff n (PP α k) := fun k n =>
    (tp_prod hα k).cp.coeff_nonneg n
  have hbound : ∀ R : ℝ, 0 ≤ R → ∀ k n,
      PowerSeries.coeff n (PP α k) * R ^ n ≤ Real.exp (R * ∑' i, α i) := fun R hR k n =>
    (coeff_PP_le hα hR k n).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum _ fun i _ => hα i) hR))
  have hmono : ∀ n, Monotone fun k => PowerSeries.coeff n (PP α k) := by
    intro n
    refine monotone_nat_of_le_succ fun k => ?_
    cases n with
    | zero => rw [coeff_zero_PP, coeff_zero_PP]
    | succ n =>
      rw [coeff_succ_PP]
      exact le_add_of_nonneg_right (mul_nonneg (hα k) (hnn k n))
  set Q : PowerSeries ℝ := PowerSeries.mk fun n => ⨆ k, PowerSeries.coeff n (PP α k) with hQ
  have hlim : IsProd α Q := by
    intro n
    rw [hQ, PowerSeries.coeff_mk]
    refine tendsto_atTop_ciSup (hmono n) ⟨Real.exp (1 * ∑' i, α i), ?_⟩
    rintro _ ⟨k, rfl⟩
    simpa only [one_pow, mul_one] using hbound 1 zero_le_one k n
  have hQn : ∀ n, 0 ≤ PowerSeries.coeff n Q := fun n => ge_of_tendsto' (hlim n) fun k => hnn k n
  refine ⟨Q, hlim, fun z => ?_⟩
  set R : ℝ := 2 * ‖z‖ + 1 with hR
  have hz := norm_nonneg z
  have hR0 : 0 < R := by linarith
  have hQb : ∀ n, PowerSeries.coeff n Q * R ^ n ≤ Real.exp (R * ∑' i, α i) := fun n =>
    le_of_tendsto' ((hlim n).mul_const _) fun k => hbound R hR0.le k n
  have hgeom : Summable fun n => Real.exp (R * ∑' i, α i) * (‖z‖ / R) ^ n := by
    refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
    rw [div_lt_one hR0]
    linarith
  have hSm : Sm Q z := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => term_le (hQn n) hR0 (hQb n) z) hgeom
  refine ⟨hSm, ?_⟩
  have h1 : Tendsto (fun k => ev (PP α k) z) atTop (𝓝 (ev Q z)) := by
    refine tendsto_tsum_of_dominated_convergence hgeom (fun n => ?_)
      (Eventually.of_forall fun k n => term_le (hnn k n) hR0 (hbound R hR0.le k n) z)
    exact ((Complex.continuous_ofReal.tendsto _).comp (hlim n)).mul_const _
  have h2 := (multipliable_factors hs z).hasProd.tendsto_prod_nat
  refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
  rw [(ev_PP α k z).2]

private theorem tendsto_coeff_mul {q : ℕ → PowerSeries ℝ} {Q : PowerSeries ℝ}
    (h : ∀ n, Tendsto (fun k => PowerSeries.coeff n (q k)) atTop (𝓝 (PowerSeries.coeff n Q)))
    (a : PowerSeries ℝ) (n : ℕ) :
    Tendsto (fun k => PowerSeries.coeff n (a * q k)) atTop (𝓝 (PowerSeries.coeff n (a * Q))) := by
  simp only [PowerSeries.coeff_mul]
  exact tendsto_finsetSum _ fun x _ => tendsto_const_nhds.mul (h _)

private theorem tendsto_coeff_rescale {q : ℕ → PowerSeries ℝ} {Q : PowerSeries ℝ}
    (h : ∀ n, Tendsto (fun k => PowerSeries.coeff n (q k)) atTop (𝓝 (PowerSeries.coeff n Q)))
    (n : ℕ) : Tendsto (fun k => PowerSeries.coeff n (PowerSeries.rescale (-1) (q k))) atTop
      (𝓝 (PowerSeries.coeff n (PowerSeries.rescale (-1) Q))) := by
  simp only [PowerSeries.coeff_rescale]
  exact tendsto_const_nhds.mul (h n)

private theorem rescale_linear (a : ℝ) :
    PowerSeries.rescale (-1) (1 + PowerSeries.C a * PowerSeries.X) =
      1 - PowerSeries.C a * PowerSeries.X := by
  have e : (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℝ) =
      1 + PowerSeries.C (-a) * PowerSeries.X := by
    rw [map_neg]
    ring
  rw [e]
  ext n
  rw [PowerSeries.coeff_rescale, coeff_linear, coeff_linear]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp

/-- All poles can be removed at once. -/
private theorem CP.poles {p : PowerSeries ℝ} (hp : CP p) (h0 : PowerSeries.coeff 0 p = 1) :
    ∃ β : ℕ → ℝ, (∀ i, 0 ≤ β i) ∧ Summable β ∧ ∀ Q, IsProd β Q →
      CP (p * PowerSeries.rescale (-1) Q) ∧ ∀ z, Sm (p * PowerSeries.rescale (-1) Q) z := by
  have step : ∀ x : {p : PowerSeries ℝ // CP p ∧ PowerSeries.coeff 0 p = 1}, ∃ β : ℝ, 0 ≤ β ∧
      β ≤ PowerSeries.coeff 1 x.1 ∧ CP ((1 - PowerSeries.C β * PowerSeries.X) * x.1) ∧
        ∀ z : ℂ, β * ‖z‖ < 1 → Sm x.1 z := fun x => x.2.1.exists_ratio x.2.2
  choose b hb0 hb1 hb2 hb3 using step
  have hc0 : ∀ (β : ℝ) (q : PowerSeries ℝ), PowerSeries.coeff 0 q = 1 →
      PowerSeries.coeff 0 ((1 - PowerSeries.C β * PowerSeries.X) * q) = 1 := by
    intro β q hq
    rw [← rescale_linear, coeff_zero_mul', coeff_zero_rescale, hq, coeff_linear]
    simp
  let nxt : {p : PowerSeries ℝ // CP p ∧ PowerSeries.coeff 0 p = 1} →
      {p : PowerSeries ℝ // CP p ∧ PowerSeries.coeff 0 p = 1} := fun x =>
    ⟨(1 - PowerSeries.C (b x) * PowerSeries.X) * x.1, hb2 x, hc0 _ _ x.2.2⟩
  let s : ℕ → {p : PowerSeries ℝ // CP p ∧ PowerSeries.coeff 0 p = 1} := fun k =>
    nxt^[k] ⟨p, hp, h0⟩
  have hsucc : ∀ k, (s (k + 1)).1 = (1 - PowerSeries.C (b (s k)) * PowerSeries.X) * (s k).1 := by
    intro k
    change (nxt^[k + 1] ⟨p, hp, h0⟩).1 = _
    rw [Function.iterate_succ_apply']
  set β : ℕ → ℝ := fun k => b (s k) with hβ
  have hs : ∀ k, (s k).1 = p * PowerSeries.rescale (-1) (PP β k) := by
    intro k
    induction k with
    | zero =>
      rw [PP, Finset.prod_range_zero, map_one, mul_one]
      rfl
    | succ k ih =>
      have hβk : b (s k) = β k := rfl
      rw [hsucc, hβk, ih, show PP β (k + 1) = PP β k *
        (1 + PowerSeries.C (β k) * PowerSeries.X) from Finset.prod_range_succ _ _, map_mul,
        rescale_linear]
      ring
  have hsum : ∀ k, ∑ i ∈ Finset.range k, β i =
      PowerSeries.coeff 1 p - PowerSeries.coeff 1 (s k).1 := by
    intro k
    induction k with
    | zero =>
      rw [Finset.sum_range_zero]
      exact (sub_self _).symm
    | succ k ih =>
      have e : PowerSeries.coeff 1 (s (k + 1)).1 = PowerSeries.coeff 1 (s k).1 - β k := by
        rw [hsucc, show (1 - PowerSeries.C (b (s k)) * PowerSeries.X) * (s k).1 =
          (s k).1 - PowerSeries.C (b (s k)) * (PowerSeries.X * (s k).1) by ring, map_sub,
          PowerSeries.coeff_C_mul, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
          (s k).2.2, mul_one]
      rw [Finset.sum_range_succ, ih, e]
      ring
  have hβ0 : ∀ i, 0 ≤ β i := fun i => hb0 _
  have hβs : Summable β := summable_of_sum_range_le hβ0 (c := PowerSeries.coeff 1 p) fun k => by
    rw [hsum]
    linarith [(s k).2.1.coeff_nonneg 1]
  refine ⟨β, hβ0, hβs, fun Q hQ => ⟨?_, fun z => ?_⟩⟩
  · refine CP.limit (q := fun k => (s k).1) (fun n => ?_) fun k => (s k).2.1
    simp only [hs]
    exact tendsto_coeff_mul (tendsto_coeff_rescale hQ) p n
  · have h1 : Tendsto (fun k => β k * ‖z‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using hβs.tendsto_atTop_zero.mul_const ‖z‖
    obtain ⟨k, hk⟩ := (h1.eventually (gt_mem_nhds zero_lt_one)).exists
    obtain ⟨Q', hQ', hQe⟩ := exists_isProd (α := fun i => β (k + i)) (fun i => hβ0 _)
      (hβs.comp_injective (add_right_injective k))
    have hQQ : Q = PP β k * Q' := by
      ext n
      refine tendsto_nhds_unique ((hQ n).comp (tendsto_add_atTop_nat k))
        ((tendsto_coeff_mul hQ' (PP β k) n).congr fun j => ?_)
      simp only [Function.comp_apply]
      rw [PP, PP, PP, add_comm j k, Finset.prod_range_add]
    have e : p * PowerSeries.rescale (-1) Q = (s k).1 * PowerSeries.rescale (-1) Q' := by
      rw [hs, hQQ, map_mul, mul_assoc]
    rw [e]
    exact (hb3 (s k) z hk).mul (hQe z).1.rescale

/-! ### Zeros of an entire Pólya frequency series -/

private theorem TP.zeros {F : PowerSeries ℝ} (hF : TP F) (h0 : PowerSeries.coeff 0 F = 1)
    (hS : ∀ z, Sm F z) {z : ℂ} (hz : ev F z = 0) : z.im = 0 ∧ z.re < 0 := by
  obtain ⟨G, hG, hG0, hFG, -⟩ := hF.exists_dual h0
  obtain ⟨α, hα, hαs, H⟩ := hG.cp.poles hG0
  obtain ⟨Q, hQ, hQe⟩ := exists_isProd hα hαs
  obtain ⟨-, hK⟩ := H Q hQ
  have e : F * PowerSeries.rescale (-1) (G * PowerSeries.rescale (-1) Q) = Q := by
    rw [map_mul, rescale_twice, ← mul_assoc, hFG, one_mul]
  have h1 : ∏' i, (1 + (α i : ℂ) * z) = 0 := by
    rw [← (hQe z).2, ← e, ev_mul (hS z) (hK z).rescale, hz, zero_mul]
  have h2 : ∃ i, 1 + (α i : ℂ) * z = 0 := by
    by_contra hne
    push Not at hne
    exact tprod_one_add_ne_zero_of_summable hne
      (((Complex.summable_ofReal.2 hαs).mul_right z).norm) h1
  obtain ⟨i, hi⟩ := h2
  have hre := congrArg Complex.re hi
  have him := congrArg Complex.im hi
  simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.zero_re] at hre
  simp only [Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, Complex.zero_im,
    zero_add] at him
  have hαi : α i ≠ 0 := fun h => by
    rw [h, zero_mul, add_zero] at hre
    exact one_ne_zero hre
  have hαp : 0 < α i := lt_of_le_of_ne (hα i) hαi.symm
  refine ⟨(mul_eq_zero.1 him).resolve_left hαi, ?_⟩
  by_contra hge
  push Not at hge
  linarith [mul_nonneg hαp.le hge]

private theorem ev_expS (c : ℝ) (z : ℂ) :
    Sm (expS c) z ∧ ev (expS c) z = Complex.exp (c * z) := by
  have e : ∀ n, ((PowerSeries.coeff n (expS c) : ℝ) : ℂ) * z ^ n =
      ((c : ℂ) * z) ^ n / n.factorial := fun n => by
    rw [expS, PowerSeries.coeff_mk, mul_pow]
    push_cast
    ring
  constructor
  · refine (NormedSpace.norm_expSeries_div_summable ((c : ℂ) * z)).congr fun n => ?_
    rw [e]
  · rw [ev, Complex.exp_eq_exp_ℂ]
    simp only [e]
    exact (NormedSpace.expSeries_div_hasSum_exp ((c : ℂ) * z)).tsum_eq

/-- The even section. -/
private noncomputable def evenS (R : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => PowerSeries.coeff (2 * n) R

private theorem TP.even {R : PowerSeries ℝ} (hR : TP R) : TP (evenS R) := by
  intro k r c hr hc
  have h := hR k (fun a => 2 * r a) (fun a => 2 * c a)
    (fun a b hab => Nat.mul_lt_mul_of_pos_left (hr hab) two_pos)
    (fun a b hab => Nat.mul_lt_mul_of_pos_left (hc hab) two_pos)
  have e : minor (evenS R) r c = minor R (fun a => 2 * r a) (fun a => 2 * c a) := by
    rw [minor, minor]
    congr 1
    ext a b
    simp only [Matrix.of_apply, entry, evenS, PowerSeries.coeff_mk, Nat.mul_sub]
    by_cases hab : c b ≤ r a
    · rw [ite_eq_left hab, ite_eq_left (by omega)]
    · rw [ite_eq_right hab, ite_eq_right (by omega)]
  rw [e]
  exact h

private theorem ev_even {R : PowerSeries ℝ} {z : ℂ} (hR : Sm R z) :
    Sm (evenS R) (z ^ 2) ∧ 2 * ev (evenS R) (z ^ 2) = ev R z + ev R (-z) := by
  have hinj : Function.Injective fun n : ℕ => 2 * n := fun a b h => by
    simp only at h
    omega
  have hinj' : Function.Injective fun n : ℕ => 2 * n + 1 := fun a b h => by
    simp only at h
    omega
  have e1 : ∀ n, ((PowerSeries.coeff n (evenS R) : ℝ) : ℂ) * (z ^ 2) ^ n =
      ((PowerSeries.coeff (2 * n) R : ℝ) : ℂ) * z ^ (2 * n) := fun n => by
    rw [evenS, PowerSeries.coeff_mk, pow_mul]
  have e2 : ∀ n, ((PowerSeries.coeff (2 * n) R : ℝ) : ℂ) * (-z) ^ (2 * n) =
      ((PowerSeries.coeff (2 * n) R : ℝ) : ℂ) * z ^ (2 * n) := fun n => by
    rw [(even_two_mul n).neg_pow]
  have e3 : ∀ n, ((PowerSeries.coeff (2 * n + 1) R : ℝ) : ℂ) * (-z) ^ (2 * n + 1) =
      -(((PowerSeries.coeff (2 * n + 1) R : ℝ) : ℂ) * z ^ (2 * n + 1)) := fun n => by
    rw [(odd_two_mul_add_one n).neg_pow, mul_neg]
  constructor
  · refine (hR.comp_injective hinj).congr fun n => ?_
    rw [e1]
    rfl
  · have key : ∀ w : ℂ, Sm R w →
        (∑' n : ℕ, ((PowerSeries.coeff (2 * n) R : ℝ) : ℂ) * w ^ (2 * n)) +
          ∑' n : ℕ, ((PowerSeries.coeff (2 * n + 1) R : ℝ) : ℂ) * w ^ (2 * n + 1) = ev R w := by
      intro w hw
      have a1 : Summable fun n : ℕ => ((PowerSeries.coeff n R : ℝ) : ℂ) * w ^ n :=
        Summable.of_norm hw
      exact tsum_even_add_odd (f := fun n : ℕ => ((PowerSeries.coeff n R : ℝ) : ℂ) * w ^ n)
        (a1.comp_injective hinj) (a1.comp_injective hinj')
    have h1 := key z hR
    have h2 := key (-z) hR.neg
    simp only [e2, e3, tsum_neg] at h2
    rw [← h1, ← h2, ev]
    simp only [e1]
    ring

private theorem IsProd.coeff_nonneg {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i) {Q : PowerSeries ℝ}
    (h : IsProd α Q) (n : ℕ) : 0 ≤ PowerSeries.coeff n Q :=
  (h.tp hα).cp.coeff_nonneg n

/-- The factorization of a normalized Pólya frequency series. -/
private theorem TP.factor {p : PowerSeries ℝ} (hp : TP p) (h0 : PowerSeries.coeff 0 p = 1) :
    ∃ (γ : ℝ) (α β : ℕ → ℝ) (Qα Qβ : PowerSeries ℝ), 0 ≤ γ ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧
      Summable α ∧ Summable β ∧
      (∀ z : ℂ, Sm Qα z ∧ ev Qα z = ∏' i, (1 + (α i : ℂ) * z)) ∧
      (∀ z : ℂ, Sm Qβ z ∧ ev Qβ z = ∏' i, (1 + (β i : ℂ) * z)) ∧
      p * PowerSeries.rescale (-1) Qβ = expS γ * Qα := by
  obtain ⟨β, hβ, hβs, Hβ⟩ := hp.cp.poles h0
  obtain ⟨Qβ, hQβ, hQβe⟩ := exists_isProd hβ hβs
  obtain ⟨hgC, hgS⟩ := Hβ Qβ hQβ
  set g := p * PowerSeries.rescale (-1) Qβ with hg
  have hg0 : PowerSeries.coeff 0 g = 1 := by
    rw [hg, coeff_zero_mul', coeff_zero_rescale, h0, hQβ.coeff_zero, one_mul]
  obtain ⟨d, hd, hd0, hgd, -⟩ := (hgC.tp hg0).exists_dual hg0
  obtain ⟨α, hα, hαs, Hα⟩ := hd.cp.poles hd0
  obtain ⟨Qα, hQα, hQαe⟩ := exists_isProd hα hαs
  obtain ⟨hkC, hkS⟩ := Hα Qα hQα
  set k := d * PowerSeries.rescale (-1) Qα with hk
  have hk0 : PowerSeries.coeff 0 k = 1 := by
    rw [hk, coeff_zero_mul', coeff_zero_rescale, hd0, hQα.coeff_zero, one_mul]
  obtain ⟨h, hh, hh0, -, hhk⟩ := (hkC.tp hk0).exists_dual hk0
  have hgh : g = h * Qα := by
    have h1 : h * (PowerSeries.rescale (-1) d * Qα) = 1 := by
      rw [← hhk, hk, map_mul, rescale_twice]
    linear_combination (-g) * h1 + h * Qα * hgd
  have hhS : ∀ z, Sm h z := by
    intro z
    refine (hgS z).of_le le_rfl fun n => ?_
    have h1 := hh.cp.coeff_nonneg
    have h2 := hQα.coeff_nonneg hα
    rw [abs_of_nonneg (h1 n), hgh, PowerSeries.coeff_mul]
    have h3 := Finset.single_le_sum (f := fun x : ℕ × ℕ =>
      PowerSeries.coeff x.1 h * PowerSeries.coeff x.2 Qα)
      (fun x _ => mul_nonneg (h1 x.1) (h2 x.2))
      (Finset.mem_antidiagonal.2 (add_zero n) : ((n, 0) : ℕ × ℕ) ∈ Finset.antidiagonal n)
    simp only [hQα.coeff_zero, mul_one] at h3
    exact h3.trans (le_abs_self _)
  obtain ⟨γ, hγ, hγh⟩ := exp_of_zero_free hhS hkS hh.cp.coeff_nonneg hkC.coeff_nonneg hh0 hhk (by
    intro m c z hc he
    set R := h ^ m * expS c with hR
    have hRT : TP R := (hh.pow m).mul (tp_expS hc)
    have hpow : ∀ (m : ℕ) w, Sm (h ^ m) w ∧ ev (h ^ m) w = ev h w ^ m := by
      intro m w
      induction m with
      | zero =>
        have h1 := (ev_PP (fun _ => 0) 0 w).1
        rw [PP, Finset.prod_range_zero] at h1
        rw [pow_zero, pow_zero]
        exact ⟨h1, ev_one w⟩
      | succ m ih =>
        rw [pow_succ, pow_succ, ← ih.2]
        exact ⟨ih.1.mul (hhS w), ev_mul ih.1 (hhS w)⟩
    have hRe : ∀ w, Sm R w ∧ ev R w = ev h w ^ m * Complex.exp (c * w) := fun w => by
      rw [hR, ← (hpow m w).2, ← (ev_expS c w).2]
      exact ⟨(hpow m w).1.mul (ev_expS c w).1, ev_mul (hpow m w).1 (ev_expS c w).1⟩
    have hR0 : PowerSeries.coeff 0 (evenS R) = 1 := by
      have h1 : ∀ m : ℕ, PowerSeries.coeff 0 (h ^ m) = 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, coeff_zero_mul', ih, hh0, one_mul]
      rw [evenS, PowerSeries.coeff_mk, mul_zero, hR, coeff_zero_mul', h1, one_mul]
      simp [expS]
    have hSq : ∀ w, Sm (evenS R) w := by
      intro w
      obtain ⟨v, hv⟩ := IsSquare.exists_sq w (IsAlgClosed.isSquare w)
      rw [hv]
      exact (ev_even (hRe v).1).1
    have hzero : ev (evenS R) (z ^ 2) = 0 := by
      have h1 := (ev_even (hRe z).1).2
      rw [(hRe z).2, (hRe (-z)).2, he, mul_neg, neg_add_cancel] at h1
      exact (mul_eq_zero.1 h1).resolve_left two_ne_zero
    obtain ⟨hi, hr⟩ := hRT.even.zeros hR0 hSq hzero
    rw [pow_two, Complex.mul_im] at hi
    rw [pow_two, Complex.mul_re] at hr
    have h1 : z.re * z.im = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact h2
    · rw [h2] at hr
      nlinarith [mul_self_nonneg z.re])
  refine ⟨γ, α, β, Qα, Qβ, hγ, hα, hβ, hαs, hβs, hQαe, hQβe, ?_⟩
  have : h = expS γ := by
    ext n
    rw [hγh, expS, PowerSeries.coeff_mk]
  rw [← this, ← hgh]

/-! ### Assembly -/

private theorem TP.smul {p : PowerSeries ℝ} (hp : TP p) {c : ℝ} (hc : 0 ≤ c) :
    TP (PowerSeries.C c * p) := by
  intro k r s hr hs
  have e : (Matrix.of fun a b => entry (PowerSeries.C c * p) (r a) (s b)) =
      Matrix.of fun a b => (fun _ : Fin k => c) a *
        (Matrix.of fun a b => entry p (r a) (s b)) a b := by
    ext a b
    simp only [Matrix.of_apply, entry, PowerSeries.coeff_C_mul, mul_ite, mul_zero]
  rw [minor, e, Matrix.det_mul_column]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => hc) (hp k r s hr hs)

private theorem cast_tprod {α : ℕ → ℝ} (hs : Summable α) (x : ℝ) :
    ((∏' i, (1 + α i * x) : ℝ) : ℂ) = ∏' i, (1 + (α i : ℂ) * (x : ℂ)) := by
  have h := (Real.multipliable_one_add_of_summable (hs.mul_right x)).hasProd.map
    Complex.ofRealHom Complex.continuous_ofReal
  rw [← Complex.ofRealHom_eq_coe, ← h.tprod_eq]
  refine tprod_congr fun i => ?_
  simp

private theorem tprod_one_sub_ne_zero {β : ℕ → ℝ} (hβ : ∀ i, 0 ≤ β i) (hs : Summable β) {x : ℝ}
    (hx : |x| < 1 / (∑' i, β i + 1)) : ∏' i, (1 - β i * x) ≠ 0 := by
  have hS : 0 ≤ ∑' i, β i := tsum_nonneg hβ
  have e : ∏' i, (1 - β i * x) = ∏' i, (1 + -(β i * x)) := tprod_congr fun i => by ring
  rw [e]
  refine tprod_one_add_ne_zero_of_summable (fun i => ?_) (hs.mul_right x).neg.norm
  have h1 : β i ≤ ∑' i, β i := hs.le_tsum i fun j _ => hβ j
  rw [lt_div_iff₀ (by linarith)] at hx
  have h2 : β i * x ≤ (∑' i, β i) * |x| :=
    (mul_le_mul_of_nonneg_left (le_abs_self x) (hβ i)).trans
      (mul_le_mul_of_nonneg_right h1 (abs_nonneg x))
  have h3 := abs_nonneg x
  have : 0 < 1 + -(β i * x) := by nlinarith
  exact this.ne'

private theorem ps_ext {F G : PowerSeries ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ x : ℝ, |x| < δ → Sm F x) (hG : ∀ x : ℝ, |x| < δ → Sm G x)
    (h : ∀ x : ℝ, |x| < δ → ev F x = ev G x) : F = G := by
  have key : ∀ P : PowerSeries ℝ, (∀ x : ℝ, |x| < δ → Sm P x) →
      HasFPowerSeriesAt (fun x : ℝ => (ev P x).re)
        (FormalMultilinearSeries.ofScalars ℝ fun n => PowerSeries.coeff n P) 0 := by
    intro P hP
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with x hx
    have hx' : |x| < δ := by simpa using hx
    have h1 := Complex.reCLM.hasSum (hP x hx').hasSum
    simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add]
    refine h1.congr_fun ?_
    intro n
    rw [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
      mul_comm]
  have hFG : (fun x : ℝ => (ev F x).re) =ᶠ[𝓝 0] fun x : ℝ => (ev G x).re := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with x hx
    rw [h x (by simpa using hx)]
  have h1 := ((key F hF).congr hFG).eq_formalMultilinearSeries (key G hG)
  ext n
  have hn := congrArg (fun p => p.coeff n) h1
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using hn

private theorem tp_iff (a : ℕ → ℝ) :
    Matrix.HasNonnegativeMinors (Matrix.of fun n k : ℕ => if k ≤ n then a (n - k) else 0) ↔
      TP (PowerSeries.mk a) := by
  have e : ∀ {k : ℕ} (r c : Fin k → ℕ),
      ((Matrix.of fun n k : ℕ => if k ≤ n then a (n - k) else 0).submatrix r c).det =
        minor (PowerSeries.mk a) r c := by
    intro k r c
    rw [minor]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, entry, PowerSeries.coeff_mk]
  constructor
  · intro h k r c hr hc
    rw [← e]
    exact h k r c hr hc
  · intro h k r c hr hc
    rw [e]
    exact h k r c hr hc

end EdreiProduct

@[expose] public section

/-- **Aissen–Schoenberg–Whitney–Edrei theorem.** Let $a_0, a_1, \dots$ be non-negative real
numbers with $a_0 \ne 0$. All minors of the infinite lower-triangular Toeplitz matrix
$(a_{n-k})_{n,k \ge 0}$, with zeros above the diagonal, are non-negative (that is, the sequence is
a Pólya frequency sequence) if and only if there are a real $\gamma \ge 0$, non-negative reals
$\alpha_0, \alpha_1, \dots$ and $\beta_0, \beta_1, \dots$ with
$\sum_i (\alpha_i + \beta_i) < \infty$, and a real $\varepsilon > 0$ such that for every real $x$
with $|x| < \varepsilon$ the series $\sum_{n \ge 0} a_n x^n$ converges to
$a_0 e^{\gamma x} \prod_{i \ge 0} (1 + \alpha_i x) / \prod_{i \ge 0} (1 - \beta_i x)$.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, Lemma 16 (Schoenberg–Edrei Theorem, Karlin p. 154). -/
public theorem polyaFrequency_iff_hasSum_edrei_product (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (ha0 : a 0 ≠ 0) :
    Matrix.HasNonnegativeMinors (Matrix.of fun n k : ℕ => if k ≤ n then a (n - k) else 0) ↔
      ∃ (γ : ℝ) (α β : ℕ → ℝ), 0 ≤ γ ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧
        Summable (fun i => α i + β i) ∧ ∃ ε > 0, ∀ x : ℝ, |x| < ε →
          HasSum (fun n => a n * x ^ n)
            (a 0 * Real.exp (γ * x) * (∏' i, (1 + α i * x)) / ∏' i, (1 - β i * x))
    := by
  have ha0' : 0 < a 0 := lt_of_le_of_ne (ha 0) ha0.symm
  have hneg : ∀ (β : ℕ → ℝ) (x : ℝ), ∏' i, (1 - β i * x) = ∏' i, (1 + β i * (-x)) :=
    fun β x => tprod_congr fun i => by ring
  rw [EdreiProduct.tp_iff]
  constructor
  · intro H
    set p : PowerSeries ℝ := PowerSeries.C (a 0)⁻¹ * PowerSeries.mk a with hp
    have hpT : EdreiProduct.TP p := H.smul (inv_nonneg.2 ha0'.le)
    have hp0 : PowerSeries.coeff 0 p = 1 := by
      rw [hp, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, inv_mul_cancel₀ ha0]
    obtain ⟨b, hb0, -, -, hbS⟩ := hpT.cp.exists_ratio hp0
    obtain ⟨γ, α, β, Qα, Qβ, hγ, hα, hβ, hαs, hβs, hQα, hQβ, hfac⟩ := hpT.factor hp0
    have hS : 0 ≤ ∑' i, β i := tsum_nonneg hβ
    refine ⟨γ, α, β, hγ, hα, hβ, hαs.add hβs, min (1 / (b + 1)) (1 / (∑' i, β i + 1)),
      lt_min (by positivity) (by positivity), fun x hx => ?_⟩
    have hx1 : |x| < 1 / (b + 1) := hx.trans_le (min_le_left _ _)
    have hx2 : |x| < 1 / (∑' i, β i + 1) := hx.trans_le (min_le_right _ _)
    have hne := EdreiProduct.tprod_one_sub_ne_zero hβ hβs hx2
    have hpS : EdreiProduct.Sm p x := by
      refine hbS x ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      rw [lt_div_iff₀ (by linarith)] at hx1
      nlinarith [abs_nonneg x]
    have h1 : EdreiProduct.ev p x * ((∏' i, (1 - β i * x) : ℝ) : ℂ) =
        ((Real.exp (γ * x) * ∏' i, (1 + α i * x) : ℝ) : ℂ) := by
      rw [hneg, EdreiProduct.cast_tprod hβs, Complex.ofReal_neg, ← (hQβ _).2,
        ← EdreiProduct.ev_rescale, ← EdreiProduct.ev_mul hpS (hQβ _).1.rescale, hfac,
        EdreiProduct.ev_mul (EdreiProduct.ev_expS γ x).1 (hQα x).1, (EdreiProduct.ev_expS γ x).2,
        (hQα x).2, Complex.ofReal_mul, EdreiProduct.cast_tprod hαs, Complex.ofReal_exp,
        Complex.ofReal_mul]
    have h2 : EdreiProduct.ev p x =
        ((Real.exp (γ * x) * (∏' i, (1 + α i * x)) / ∏' i, (1 - β i * x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, ← h1, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hne)]
    have h3 := hpS.hasSum
    rw [h2] at h3
    have h4 : HasSum (fun n => PowerSeries.coeff n p * x ^ n)
        (Real.exp (γ * x) * (∏' i, (1 + α i * x)) / ∏' i, (1 - β i * x)) := by
      rw [← Complex.hasSum_ofReal]
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using h3
    have h5 := h4.mul_left (a 0)
    have e : a 0 * Real.exp (γ * x) * (∏' i, (1 + α i * x)) / ∏' i, (1 - β i * x) =
        a 0 * (Real.exp (γ * x) * (∏' i, (1 + α i * x)) / ∏' i, (1 - β i * x)) := by ring
    rw [e]
    refine h5.congr_fun ?_
    intro n
    rw [hp, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    field_simp
  · rintro ⟨γ, α, β, hγ, hα, hβ, hs, ε, hε, H⟩
    have hαs : Summable α := hs.of_nonneg_of_le hα fun i => le_add_of_nonneg_right (hβ i)
    have hβs : Summable β := hs.of_nonneg_of_le hβ fun i => le_add_of_nonneg_left (hα i)
    obtain ⟨Qα, hQα, hQαe⟩ := EdreiProduct.exists_isProd hα hαs
    obtain ⟨Qβ, hQβ, hQβe⟩ := EdreiProduct.exists_isProd hβ hβs
    have hS : 0 ≤ ∑' i, β i := tsum_nonneg hβ
    set δ : ℝ := min (ε / 2) (1 / (∑' i, β i + 1)) with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hSmA : ∀ x : ℝ, |x| < δ → EdreiProduct.Sm (PowerSeries.mk a) x := by
      intro x hx
      have h1 : EdreiProduct.Sm (PowerSeries.mk a) ((ε / 2 : ℝ) : ℂ) := by
        refine (H (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)).summable.congr
          fun n => ?_
        rw [PowerSeries.coeff_mk, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (ha n) (by positivity))]
      refine h1.of_le ?_ fun _ => le_rfl
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < ε / 2)]
      exact (hx.trans_le (min_le_left _ _)).le
    have hid : PowerSeries.mk a * PowerSeries.rescale (-1) Qβ =
        PowerSeries.C (a 0) * (EdreiProduct.expS γ * Qα) := by
      have hCe : ∀ (c : ℝ) (P : PowerSeries ℝ) (z : ℂ), EdreiProduct.Sm P z →
          EdreiProduct.Sm (PowerSeries.C c * P) z ∧
            EdreiProduct.ev (PowerSeries.C c * P) z = c * EdreiProduct.ev P z := by
        intro c P z hP
        have e : ∀ n, ((PowerSeries.coeff n (PowerSeries.C c * P) : ℝ) : ℂ) * z ^ n =
            (c : ℂ) * (((PowerSeries.coeff n P : ℝ) : ℂ) * z ^ n) := fun n => by
          rw [PowerSeries.coeff_C_mul, Complex.ofReal_mul, mul_assoc]
        have h1 := hP.hasSum.mul_left (c : ℂ)
        constructor
        · refine (hP.mul_left ‖(c : ℂ)‖).congr fun n => ?_
          rw [e, norm_mul (c : ℂ)]
        · rw [EdreiProduct.ev]
          simp only [e]
          exact h1.tsum_eq
      have hR : ∀ z : ℂ, EdreiProduct.Sm (EdreiProduct.expS γ * Qα) z := fun z =>
        (EdreiProduct.ev_expS γ z).1.mul (hQαe z).1
      refine EdreiProduct.ps_ext hδ0 (fun x hx => (hSmA x hx).mul (hQβe _).1.rescale)
        (fun x _ => (hCe _ _ _ (hR x)).1) fun x hx => ?_
      have hx1 : |x| < ε := by
        have := hx.trans_le (min_le_left _ _)
        linarith
      have hne := EdreiProduct.tprod_one_sub_ne_zero hβ hβs (hx.trans_le (min_le_right _ _))
      have h1 : EdreiProduct.ev (PowerSeries.mk a) x =
          ((a 0 * Real.exp (γ * x) * (∏' i, (1 + α i * x)) / ∏' i, (1 - β i * x) : ℝ) : ℂ) := by
        have h2 := Complex.hasSum_ofReal.2 (H x hx1)
        rw [← h2.tsum_eq, EdreiProduct.ev]
        refine tsum_congr fun n => ?_
        rw [PowerSeries.coeff_mk, Complex.ofReal_mul, Complex.ofReal_pow]
      have h3 : EdreiProduct.ev (PowerSeries.rescale (-1) Qβ) x =
          ((∏' i, (1 - β i * x) : ℝ) : ℂ) := by
        rw [EdreiProduct.ev_rescale, (hQβe _).2, hneg, EdreiProduct.cast_tprod hβs,
          Complex.ofReal_neg]
      rw [EdreiProduct.ev_mul (hSmA x hx) (hQβe _).1.rescale, h1, h3, (hCe _ _ _ (hR x)).2,
        EdreiProduct.ev_mul (EdreiProduct.ev_expS γ x).1 (hQαe x).1, (EdreiProduct.ev_expS γ x).2,
        (hQαe x).2, ← EdreiProduct.cast_tprod hαs, ← Complex.ofReal_mul, div_mul_cancel₀ _ hne]
      push_cast
      ring
    obtain ⟨D, hD, -, hQD, -⟩ := (hQβ.tp hβ).exists_dual hQβ.coeff_zero
    have hD' : PowerSeries.rescale (-1) Qβ * D = 1 := by
      have := congrArg (PowerSeries.rescale (-1 : ℝ)) hQD
      rwa [map_mul, EdreiProduct.rescale_twice, map_one] at this
    have hmk : PowerSeries.mk a = PowerSeries.C (a 0) * (EdreiProduct.expS γ * Qα * D) := by
      linear_combination D * hid - PowerSeries.mk a * hD'
    rw [hmk]
    exact (((EdreiProduct.tp_expS hγ).mul (hQα.tp hα)).mul hD).smul ha0'.le

end

end MetaMathlibExt
