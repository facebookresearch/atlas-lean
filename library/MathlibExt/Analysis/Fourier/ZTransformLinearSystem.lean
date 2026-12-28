/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MathlibExt.Analysis.Fourier.ZTransform
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# The z-transform of the state of a discrete-time linear system

For complex matrices `A`, `B`, `C`, `D`, an initial state `x₀` and an input sequence `u`, the
state of the discrete-time system `x 0 = x₀`, `x (k + 1) = A x k + B u k` and its output
`y k = C x k + D u k` have one-sided z-transforms
`X(z) = (zI - A)⁻¹ (z x₀ + B U(z))` and `Y(z) = C X(z) + D U(z)` wherever `|z|` exceeds the
geometric growth rates of `Aⁿ` and of the input, and there `zI - A` is invertible with inverse
`∑ Aⁿ z^(-n-1)`.

Vectors carry the supremum norm and matrices the operator norm it induces
(`Matrix.Norms.Operator`). The transforms are taken componentwise, with the one-sided transform
and its region of absolute convergence from `MathlibExt.Analysis.Fourier.ZTransform`. The state
has the closed form `x k = A^k x₀ + ∑ j < k, A^(k-1-j) B u j`, which bounds `‖x k‖` by
`M_A ρ^k ‖x₀‖ + k M_A ‖B‖ M_u ρ^(k-1)` for `ρ = max r_A r_u`. The resolvent series telescopes,
and the advance rule turns the state recursion into `z (X(z) - x₀) = A X(z) + B U(z)`.

## Main results

* `MathlibExt.Analysis.Fourier.ZTransform.zTransformOneSided_linearSystem`: absolute
  convergence of the transforms of the input, state and output, the resolvent series, and the
  transforms of the state and output.

## References

* M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*, Cambridge
  University Press, 2014, free version v1.1, Section 3.5: Definition 3.12 (the z-transform and
  its region of convergence) and the shift property (3.137).
-/

@[expose] public section

open Filter Finset
open scoped Matrix Matrix.Norms.Operator Topology

namespace MathlibExt.Analysis.Fourier.ZTransform

variable {n m p : Type*} [Fintype n] [Fintype m] [Finite p] [DecidableEq n]

/-- The weighted norms of a sequence decide membership in the one-sided region of absolute
convergence. -/
private theorem mem_oneSidedRoc_of_summable {f : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (h : Summable fun k : ℕ => ‖f k‖ * (‖z‖ ^ k)⁻¹) : z ∈ oneSidedRoc f := by
  refine mem_oneSidedRoc_iff.mpr ⟨hz, h.congr fun k => ?_⟩
  rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast]

/-- On its region of absolute convergence, the one-sided transform is the sum of its series. -/
private theorem hasSum_zTransformOneSided {f : ℕ → ℂ} {z : ℂ} (hz : z ∈ oneSidedRoc f) :
    HasSum (fun k : ℕ => z ^ (-(k : ℤ)) * f k) (zTransformOneSided f z) := by
  rw [zTransformOneSided_eq_tsum hz]
  have hs : Summable fun k : ℕ => f k * z ^ (-(k : ℤ)) := (mem_oneSidedRoc_iff.mp hz).2.of_norm
  simpa only [mul_comm] using hs.hasSum

/-- `∑ k q^(k-1)` converges for `0 ≤ q < 1`. -/
private theorem summable_nat_mul_pow_pred {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun k : ℕ => (k : ℝ) * q ^ (k - 1) := by
  refine (summable_nat_add_iff 1).mp ?_
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
    (by rwa [Real.norm_of_nonneg hq0] : ‖q‖ < 1)
  refine (h1.add (summable_geometric_of_lt_one hq0 hq1)).congr fun k => ?_
  simp only [pow_one, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  ring

/-- The state of `x 0 = x₀`, `x (k + 1) = A x k + B u k` in closed form. -/
private theorem state_closedForm (A : Matrix n n ℂ) (B : Matrix n m ℂ) {x₀ : n → ℂ}
    {u : ℕ → m → ℂ} {x : ℕ → n → ℂ} (hx0 : x 0 = x₀)
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) (k : ℕ) :
    x k = A ^ k *ᵥ x₀ + ∑ j ∈ range k, A ^ (k - 1 - j) *ᵥ (B *ᵥ u j) := by
  induction k with
  | zero => simp [hx0]
  | succ k ih =>
    rw [hx, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum,
      sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec, add_assoc]
    congr 2
    refine sum_congr rfl fun j hj => ?_
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    congr 2
    have := mem_range.mp hj
    omega

/-- A componentwise bound by summable weighted norms puts every component in the one-sided
region of absolute convergence. -/
private theorem mem_oneSidedRoc_component {ι : Type*} [Fintype ι] {v : ℕ → ι → ℂ} {z : ℂ}
    (hz : z ≠ 0) (h : Summable fun k : ℕ => ‖v k‖ * (‖z‖ ^ k)⁻¹) (i : ι) :
    z ∈ oneSidedRoc fun k => v k i :=
  mem_oneSidedRoc_of_summable hz (h.of_nonneg_of_le (fun k => by positivity)
    (fun k => mul_le_mul_of_nonneg_right (norm_le_pi_norm (v k) i) (by positivity)))

/-- Matrix–vector multiplication carries sums of vectors to sums. -/
private theorem hasSum_mulVec {k₁ k₂ : Type*} [Fintype k₂] (M : Matrix k₁ k₂ ℂ)
    {f : ℕ → k₂ → ℂ} {a : k₂ → ℂ} (h : HasSum f a) :
    HasSum (fun k => M *ᵥ f k) (M *ᵥ a) :=
  h.map (Matrix.mulVecLin M) (Matrix.mulVecLin M).continuous_of_finiteDimensional

/-- **The z-transform of the state of a discrete-time linear system.** Let $A$, $B$, $C$ and $D$
be complex matrices of sizes $N \times N$, $N \times m$, $p \times N$ and $p \times m$, let
$x_0 \in \mathbb{C}^N$, and let $(u(k))_{k \ge 0}$ be a sequence in $\mathbb{C}^m$. Let the state
$x$ and the output $y$ satisfy $x(0) = x_0$, $x(k+1) = A\,x(k) + B\,u(k)$ and
$y(k) = C\,x(k) + D\,u(k)$ for every $k \ge 0$. For a sequence $v$ indexed by $k \ge 0$, write
$V(z) = \sum_{k \ge 0} v(k) z^{-k}$ for its one-sided z-transform, taken componentwise; it
converges absolutely when every component series does. Vectors carry the supremum norm
$\|v\| = \max_i |v_i|$, and matrices the operator norm it induces, the largest absolute row sum.
Suppose that $M_A, M_u \in \mathbb{R}$ and $r_A, r_u \ge 0$ satisfy $\|A^k\| \le M_A r_A^k$
and $\|u(k)\| \le M_u r_u^k$ for every $k \ge 0$, and let $z \in \mathbb{C}$ with
$|z| > \max(r_A, r_u)$, and let $I$ be the $N \times N$ identity matrix. Then:

1. the series $U(z)$, $X(z)$ and $Y(z)$ converge absolutely;
2. $zI - A$ is invertible, with $(zI - A)^{-1} = \sum_{k \ge 0} A^k z^{-k-1}$;
3. $X(z) = (zI - A)^{-1}\big(z\,x_0 + B\,U(z)\big)$ and $Y(z) = C\,X(z) + D\,U(z)$;
4. if $x_0 = 0$, then $Y(z) = \big(C(zI - A)^{-1}B + D\big)U(z)$.

Source: derived here from Definition 3.12 and the shift property (3.137) of M. Vetterli,
J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*, Cambridge University Press,
2014, Section 3.5 (the version read: the free version v1.1), which are stated there for
sequences indexed by all integers: the z-transform with its region of absolute convergence, and
the transform of a sequence shifted in time. -/
public theorem zTransformOneSided_linearSystem (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix p n ℂ) (D : Matrix p m ℂ) (x₀ : n → ℂ) (u : ℕ → m → ℂ) (x : ℕ → n → ℂ)
    (y : ℕ → p → ℂ) (hx0 : x 0 = x₀) (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hy : ∀ k, y k = C *ᵥ x k + D *ᵥ u k) {MA Mu rA ru : ℝ} (hrA : 0 ≤ rA) (hru : 0 ≤ ru)
    (hA : ∀ k : ℕ, ‖A ^ k‖ ≤ MA * rA ^ k) (hu : ∀ k, ‖u k‖ ≤ Mu * ru ^ k) {z : ℂ}
    (hz : max rA ru < ‖z‖) :
    ((∀ j, z ∈ oneSidedRoc fun k => u k j) ∧ (∀ i, z ∈ oneSidedRoc fun k => x k i) ∧
      ∀ l, z ∈ oneSidedRoc fun k => y k l) ∧
    (IsUnit (z • (1 : Matrix n n ℂ) - A) ∧
      HasSum (fun k : ℕ => (z ^ (k + 1))⁻¹ • A ^ k) (z • (1 : Matrix n n ℂ) - A)⁻¹) ∧
    ((fun i => zTransformOneSided (fun k => x k i) z) =
        (z • (1 : Matrix n n ℂ) - A)⁻¹ *ᵥ
          (z • x₀ + B *ᵥ fun j => zTransformOneSided (fun k => u k j) z) ∧
      (fun l => zTransformOneSided (fun k => y k l) z) =
        C *ᵥ (fun i => zTransformOneSided (fun k => x k i) z) +
          D *ᵥ fun j => zTransformOneSided (fun k => u k j) z) ∧
    (x₀ = 0 → (fun l => zTransformOneSided (fun k => y k l) z) =
      (C * (z • (1 : Matrix n n ℂ) - A)⁻¹ * B + D) *ᵥ
        fun j => zTransformOneSided (fun k => u k j) z) := by
  have := Fintype.ofFinite p
  have hMA : 0 ≤ MA := by simpa using (norm_nonneg _).trans (hA 0)
  have hMu : 0 ≤ Mu := by simpa using (norm_nonneg _).trans (hu 0)
  set U := fun j => zTransformOneSided (fun k => u k j) z with hUdef
  set X := fun i => zTransformOneSided (fun k => x k i) z with hXdef
  set Y := fun l => zTransformOneSided (fun k => y k l) z with hYdef
  set ρ := max rA ru with hρdef
  have hρ0 : 0 ≤ ρ := le_max_of_le_left hrA
  have hzpos : 0 < ‖z‖ := hρ0.trans_lt hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  set q := ρ / ‖z‖ with hqdef
  have hq0 : 0 ≤ q := div_nonneg hρ0 hzpos.le
  have hq1 : q < 1 := (div_lt_one hzpos).2 hz
  have hAρ : ∀ k : ℕ, ‖A ^ k‖ ≤ MA * ρ ^ k := fun k =>
    (hA k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrA (le_max_left _ _) k) hMA)
  have hub : ∀ k, ‖u k‖ ≤ Mu * ρ ^ k := fun k =>
    (hu k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hru (le_max_right _ _) k) hMu)
  -- Absolute convergence of the input, state and output transforms.
  have hU : Summable fun k : ℕ => ‖u k‖ * (‖z‖ ^ k)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left Mu)
    calc ‖u k‖ * (‖z‖ ^ k)⁻¹ ≤ Mu * ρ ^ k * (‖z‖ ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_right (hub k) (by positivity)
      _ = Mu * q ^ k := by rw [hqdef, div_pow]; ring
  have hxb : ∀ k : ℕ, ‖x k‖ ≤ MA * ρ ^ k * ‖x₀‖ + k * (MA * ‖B‖ * Mu * ρ ^ (k - 1)) := by
    intro k
    rw [state_closedForm A B hx0 hx k]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
    · exact (Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right (hAρ k) (norm_nonneg _))
    · calc ∑ j ∈ range k, ‖A ^ (k - 1 - j) *ᵥ (B *ᵥ u j)‖
          ≤ ∑ _j ∈ range k, MA * ‖B‖ * Mu * ρ ^ (k - 1) := sum_le_sum fun j hj => ?_
        _ = k * (MA * ‖B‖ * Mu * ρ ^ (k - 1)) := by rw [sum_const, card_range, nsmul_eq_mul]
      have hjk : j < k := mem_range.mp hj
      calc ‖A ^ (k - 1 - j) *ᵥ (B *ᵥ u j)‖ ≤ ‖A ^ (k - 1 - j)‖ * (‖B‖ * ‖u j‖) :=
            (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_left
              (Matrix.linfty_opNorm_mulVec _ _) (norm_nonneg _))
        _ ≤ MA * ρ ^ (k - 1 - j) * (‖B‖ * (Mu * ρ ^ j)) :=
            mul_le_mul (hAρ _) (mul_le_mul_of_nonneg_left (hub j) (norm_nonneg _))
              (by positivity) (mul_nonneg hMA (pow_nonneg hρ0 _))
        _ = MA * ‖B‖ * Mu * (ρ ^ (k - 1 - j) * ρ ^ j) := by ring
        _ = MA * ‖B‖ * Mu * ρ ^ (k - 1) := by
            rw [← pow_add, show k - 1 - j + j = k - 1 by omega]
  have hX : Summable fun k : ℕ => ‖x k‖ * (‖z‖ ^ k)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (((summable_geometric_of_lt_one hq0 hq1).mul_left (MA * ‖x₀‖)).add
        ((summable_nat_mul_pow_pred hq0 hq1).mul_left (MA * ‖B‖ * Mu * ‖z‖⁻¹)))
    refine (mul_le_mul_of_nonneg_right (hxb k) (by positivity)).trans_eq ?_
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hqdef, div_pow]
      field_simp
      ring
  have hY : Summable fun k : ℕ => ‖y k‖ * (‖z‖ ^ k)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((hX.mul_left ‖C‖).add (hU.mul_left ‖D‖))
    have hyk : ‖y k‖ ≤ ‖C‖ * ‖x k‖ + ‖D‖ * ‖u k‖ := by
      rw [hy k]
      exact (norm_add_le _ _).trans
        (add_le_add (Matrix.linfty_opNorm_mulVec _ _) (Matrix.linfty_opNorm_mulVec _ _))
    calc ‖y k‖ * (‖z‖ ^ k)⁻¹ ≤ (‖C‖ * ‖x k‖ + ‖D‖ * ‖u k‖) * (‖z‖ ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_right hyk (by positivity)
      _ = ‖C‖ * (‖x k‖ * (‖z‖ ^ k)⁻¹) + ‖D‖ * (‖u k‖ * (‖z‖ ^ k)⁻¹) := by ring
  have hrocU := mem_oneSidedRoc_component hz0 hU
  have hrocX := mem_oneSidedRoc_component hz0 hX
  have hrocY := mem_oneSidedRoc_component hz0 hY
  -- The resolvent series.
  set w : Matrix n n ℂ := z⁻¹ • A with hwdef
  have hwk : ∀ k : ℕ, ‖w ^ k‖ ≤ MA * q ^ k := fun k => by
    rw [hwdef, smul_pow, norm_smul, norm_pow, norm_inv]
    calc ‖z‖⁻¹ ^ k * ‖A ^ k‖ ≤ ‖z‖⁻¹ ^ k * (MA * ρ ^ k) :=
          mul_le_mul_of_nonneg_left (hAρ k) (by positivity)
      _ = MA * q ^ k := by rw [hqdef, div_pow, inv_pow]; ring
  have hsw : Summable fun k : ℕ => ‖w ^ k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hwk
      ((summable_geometric_of_lt_one hq0 hq1).mul_left MA)
  set S := ∑' k : ℕ, w ^ k with hSdef
  have hS : HasSum (fun k : ℕ => w ^ k) S := hsw.of_norm.hasSum
  have hpow0 : Tendsto (fun k : ℕ => w ^ k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hsw.tendsto_atTop_zero
  have hlim : Tendsto (fun K : ℕ => (1 : Matrix n n ℂ) - w ^ K) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : Matrix n n ℂ))).sub hpow0
  have hright : (1 - w) * S = 1 := by
    refine tendsto_nhds_unique (hS.mul_left (1 - w)).tendsto_sum_nat ?_
    simpa only [← mul_sum, mul_neg_geom_sum] using hlim
  have hleft : S * (1 - w) = 1 := by
    refine tendsto_nhds_unique (hS.mul_right (1 - w)).tendsto_sum_nat ?_
    simpa only [← sum_mul, geom_sum_mul_neg] using hlim
  have hfac : z • (1 : Matrix n n ℂ) - A = z • (1 - w) := by
    rw [hwdef, smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul]
  have hRT : (z • (1 : Matrix n n ℂ) - A) * (z⁻¹ • S) = 1 := by
    rw [hfac, smul_mul_smul_comm, mul_inv_cancel₀ hz0, one_smul, hright]
  have hTR : (z⁻¹ • S) * (z • (1 : Matrix n n ℂ) - A) = 1 := by
    rw [hfac, smul_mul_smul_comm, inv_mul_cancel₀ hz0, one_smul, hleft]
  have hinv : (z • (1 : Matrix n n ℂ) - A)⁻¹ = z⁻¹ • S := Matrix.inv_eq_right_inv hRT
  have hres : HasSum (fun k : ℕ => (z ^ (k + 1))⁻¹ • A ^ k) (z • (1 : Matrix n n ℂ) - A)⁻¹ := by
    rw [hinv]
    convert hS.const_smul z⁻¹ using 1
    funext k
    rw [hwdef, smul_pow, smul_smul, ← pow_succ', inv_pow]
  -- The transforms of the state and output.
  have hsumU : HasSum (fun k : ℕ => z ^ (-(k : ℤ)) • u k) U :=
    Pi.hasSum.2 fun j => hasSum_zTransformOneSided (hrocU j)
  have hsumX : HasSum (fun k : ℕ => z ^ (-(k : ℤ)) • x k) X :=
    Pi.hasSum.2 fun i => hasSum_zTransformOneSided (hrocX i)
  have hsumY : HasSum (fun k : ℕ => z ^ (-(k : ℤ)) • y k) Y :=
    Pi.hasSum.2 fun l => hasSum_zTransformOneSided (hrocY l)
  have hadv : HasSum (fun k : ℕ => z ^ (-(k : ℤ)) • x (k + 1)) (z • (X - x₀)) :=
    Pi.hasSum.2 fun i => by
      have h := hasSum_zTransformOneSided (mem_oneSidedRoc_advance (hrocX i))
      rw [zTransformOneSided_advance (hrocX i), hx0] at h
      exact h
  have hrec : HasSum (fun k : ℕ => z ^ (-(k : ℤ)) • x (k + 1)) (A *ᵥ X + B *ᵥ U) := by
    convert (hasSum_mulVec A hsumX).add (hasSum_mulVec B hsumU) using 1
    funext k
    rw [hx k, smul_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hkey : (z • (1 : Matrix n n ℂ) - A) *ᵥ X = z • x₀ + B *ᵥ U := by
    have h := hadv.unique hrec
    rw [smul_sub, sub_eq_iff_eq_add] at h
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h]
    abel
  have hX3 : X = (z • (1 : Matrix n n ℂ) - A)⁻¹ *ᵥ (z • x₀ + B *ᵥ U) := by
    rw [← hkey, Matrix.mulVec_mulVec, hinv, hTR, Matrix.one_mulVec]
  have hY3 : Y = C *ᵥ X + D *ᵥ U := by
    refine hsumY.unique ?_
    convert (hasSum_mulVec C hsumX).add (hasSum_mulVec D hsumU) using 1
    funext k
    rw [hy k, smul_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  refine ⟨⟨hrocU, hrocX, hrocY⟩, ⟨isUnit_iff_exists.2 ⟨_, hRT, hTR⟩, hres⟩, ⟨hX3, hY3⟩,
    fun h0 => ?_⟩
  rw [hY3, hX3, h0, smul_zero, zero_add]
  simp only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

end MathlibExt.Analysis.Fourier.ZTransform
