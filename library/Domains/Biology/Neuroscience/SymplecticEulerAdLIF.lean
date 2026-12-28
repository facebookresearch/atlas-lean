/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.Analysis.ODE.LinearDifferenceStability
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symplectic-Euler discretization of the adaptive LIF neuron

We consider the homogeneous subthreshold step: there is no input, spike, or reset.
Updating voltage before adaptation makes the determinant independent of the coupling.
The trace then determines both the strict stability window and the oscillation frequency.
At the two ends of the frequency band the eigenvalue is real and repeated.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.SymplecticEulerAdLIF

open Set Filter Matrix MathlibExt.Analysis.ODE.LinearDifferenceStability
open scoped Topology

/-- For real decay factors `α, β` and real coupling `a`, the homogeneous voltage-first
step has rows `(α, -(1-α))` and `(a(1-β)α, β-a(1-β)(1-α))`, in voltage/current order.
Sources: Baronig, Ferrand, Sabathiel & Legenstein, Nat. Commun. 16, 5776 (2025), Eq. (11),
<https://doi.org/10.1038/s41467-025-60878-z>. -/
noncomputable def stepMatrix (α β a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![α, -(1 - α); a * (1 - β) * α, β - a * (1 - β) * (1 - α)]

/-- For any real factors `α, β`, coupling `a`, voltage `u` and adaptation current `w`,
with zero input and no spike, the matrix first updates `u` to `v = αu-(1-α)w`, then updates
`w` to `βw+(1-β)av`, using the **new** voltage.
Sources: Baronig, Ferrand, Sabathiel & Legenstein, Nat. Commun. 16, 5776 (2025), Eqs. (10–11),
<https://doi.org/10.1038/s41467-025-60878-z>. -/
theorem stepMatrix_mulVec (α β a u w : ℝ) :
    (stepMatrix α β a).mulVec ![u, w] =
      let v := α * u - (1 - α) * w
      ![v, β * w + (1 - β) * a * v] := by
  ext i
  fin_cases i <;> simp [stepMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- For real decay factors `α, β` and coupling `a`, half the trace is
`(α+β-a(1-α)(1-β))/2`.
Sources: Baronig, Ferrand, Sabathiel & Legenstein, Nat. Commun. 16, 5776 (2025), Eq. (47),
<https://doi.org/10.1038/s41467-025-60878-z>. -/
noncomputable def halfTrace (α β a : ℝ) : ℝ := (α + β - a * ((1 - α) * (1 - β))) / 2

/-- For all real `α, β, a`, the homogeneous step has trace twice `halfTrace` and
coupling-independent determinant `αβ`.
Sources: Baronig, Ferrand, Sabathiel & Legenstein, Nat. Commun. 16, 5776 (2025), Eqs. (46–47),
<https://doi.org/10.1038/s41467-025-60878-z>. -/
theorem trace_det (α β a : ℝ) : (stepMatrix α β a).trace = 2 * halfTrace α β a ∧
    (stepMatrix α β a).det = α * β := by
  constructor <;> simp [stepMatrix, halfTrace, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

private theorem root_iff (α β a : ℝ) (z : ℂ) :
    ((stepMatrix α β a).map Complex.ofReal).charpoly.IsRoot z ↔
      z ^ 2 - ↑(2 * halfTrace α β a) * z + ↑(α * β) = 0 := by
  change ((stepMatrix α β a).map Complex.ofRealHom).charpoly.IsRoot z ↔ _
  rw [Matrix.charpoly_map, Matrix.charpoly_fin_two, (trace_det α β a).1, (trace_det α β a).2]
  simp [Polynomial.IsRoot]

private theorem root_parts (h d : ℝ) (z : ℂ) :
    z ^ 2 - ↑(2 * h) * z + ↑d = 0 ↔
      z.re ^ 2 - z.im ^ 2 - 2 * h * z.re + d = 0 ∧ (z.re - h) * z.im = 0 := by
  rw [Complex.ext_iff]
  simp only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
    Complex.zero_im, zero_mul, sub_zero, add_zero]
  constructor <;> rintro ⟨hr, hi⟩ <;> constructor <;> nlinarith only [hr, hi]

private theorem real_root_lt_one {x h d : ℝ} (hd : d < 1) (ht : 2 * h < 1 + d)
    (hx : x ^ 2 - 2 * h * x + d = 0) : x < 1 := by
  by_contra! hbig
  have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbig) (show d - x ≤ 0 by linarith)
  have hp := mul_pos (show 0 < x by linarith) (show 0 < 1 + d - 2 * h by linarith)
  nlinarith only [hm, hp, hx]

private theorem jury_inside {h d : ℝ} (hd : d < 1) (ht : -(1 + d) < 2 * h ∧ 2 * h < 1 + d)
    {z : ℂ} (hz : z ^ 2 - ↑(2 * h) * z + ↑d = 0) : ‖z‖ < 1 := by
  obtain ⟨hx, hy⟩ := (root_parts h d z).mp hz
  have hn := Complex.sq_norm_sub_sq_re z
  rcases mul_eq_zero.mp hy with hr | hi
  · have he : z.re = h := sub_eq_zero.mp hr
    rw [← he] at hx
    have hab : ‖z‖ ^ 2 < (1 : ℝ) ^ 2 := by nlinarith only [hx, hn, hd]
    simpa using (abs_lt_of_sq_lt_sq hab zero_le_one)
  · rw [hi] at hx hn
    have hp := real_root_lt_one hd ht.2 (x := z.re) (by nlinarith only [hx])
    have hm := real_root_lt_one hd (h := -h) (x := -z.re) (by linarith [ht.1])
      (by nlinarith only [hx])
    have hs := sq_lt_sq' (b := (1 : ℝ)) (by linarith : -1 < z.re) hp
    have hab : ‖z‖ ^ 2 < (1 : ℝ) ^ 2 := by nlinarith only [hn, hs]
    simpa using (abs_lt_of_sq_lt_sq hab zero_le_one)

private theorem right_root {h d : ℝ} (ht : 1 + d ≤ 2 * h) :
    ∃ x : ℝ, x ^ 2 - 2 * h * x + d = 0 ∧ 1 ≤ x ∧ (1 + d < 2 * h → 1 < x) := by
  have hs : (1 - h) ^ 2 ≤ h ^ 2 - d := by linarith only [ht]
  have hs' := Real.sq_sqrt ((sq_nonneg (1 - h)).trans hs)
  refine ⟨h + √(h ^ 2 - d), by nlinarith only [hs'], ?_, ?_⟩
  · linarith only [Real.le_sqrt_of_sq_le hs]
  · intro hh
    have hlt : (1 - h) ^ 2 < h ^ 2 - d := by linarith only [hh]
    linarith only [Real.lt_sqrt_of_sq_lt hlt]

private theorem exterior_root {h d : ℝ} (hd : 0 ≤ d)
    (ht : 2 * h ≤ -(1 + d) ∨ 1 + d ≤ 2 * h) :
    ∃ z : ℂ, (z ^ 2 - ↑(2 * h) * z + ↑d = 0) ∧ 1 ≤ ‖z‖ ∧
      ((2 * h < -(1 + d) ∨ 1 + d < 2 * h) → 1 < ‖z‖) := by
  rcases ht with hl | hr
  · obtain ⟨x, hx, hb, hs⟩ := right_root (h := -h) (d := d) (by linarith)
    have hnorm : ‖((-x : ℝ) : ℂ)‖ = x := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
    refine ⟨((-x : ℝ) : ℂ), (root_parts ..).mpr ?_, hb.trans_eq hnorm.symm, ?_⟩
    · simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, and_true]
      nlinarith only [hx]
    · rintro (hh | hh) <;> rw [hnorm] <;> apply hs <;> linarith
  · obtain ⟨x, hx, hb, hs⟩ := right_root hr
    have hnorm := Complex.norm_of_nonneg (show 0 ≤ x by linarith)
    refine ⟨(x : ℂ), (root_parts ..).mpr ?_, hb.trans_eq hnorm.symm, ?_⟩
    · simpa using hx
    · rintro (hh | hh) <;> rw [hnorm] <;> apply hs <;> linarith

private theorem jury_iff {h d : ℝ} (hd : d ∈ Ico 0 1) :
    (∀ z : ℂ, z ^ 2 - ↑(2 * h) * z + ↑d = 0 → ‖z‖ < 1) ↔
      -(1 + d) < 2 * h ∧ 2 * h < 1 + d := by
  refine ⟨fun H => ?_, fun ht _ hz => jury_inside hd.2 ht hz⟩
  by_contra! hb
  have he : 2 * h ≤ -(1 + d) ∨ 1 + d ≤ 2 * h := by grind
  obtain ⟨z, hz, hn, _⟩ := exterior_root hd.1 he
  exact (not_lt_of_ge hn) (H z hz)

private theorem product_lt_one {α β : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) :
    α * β < 1 := (mul_lt_mul_of_pos_left hβ.2 hα.1).trans_le (by simpa using hα.2.le)

private theorem scale_pos {α β : ℝ} (hα : α < 1) (hβ : β < 1) : 0 < (1 - α) * (1 - β) :=
  mul_pos (sub_pos.mpr hα) (sub_pos.mpr hβ)

/-- For real decay factors `0 < α, β < 1` and real coupling `a`, every homogeneous trajectory
from an initial state tends to zero exactly when `-1 < a < (1+α)(1+β)/((1-α)(1-β))`.
Here the two strict Jury trace inequalities exclude the unit eigenvalues at the endpoints.
Sources: Baronig, Ferrand, Sabathiel & Legenstein, Nat. Commun. 16, 5776 (2025), Lemmas 1.5–1.6,
Corollary 1.6.1, Eqs. (63–68), <https://doi.org/10.1038/s41467-025-60878-z>. -/
theorem asymptoticallyStable_iff {α β : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (a : ℝ) :
    (∀ v : Fin 2 → ℝ, Tendsto (fun n : ℕ => ((stepMatrix α β a) ^ n).mulVec v) atTop (𝓝 0)) ↔
      -1 < a ∧ a < (1 + α) * (1 + β) / ((1 - α) * (1 - β)) := by
  rw [← hasGeometricPowerBound_iff_tendsto_pow_mulVec, ← real_roots_iff_hasGeometricPowerBound]
  simp only [root_iff]
  rw [jury_iff ⟨(mul_pos hα.1 hβ.1).le, product_lt_one hα hβ⟩]
  have hk := scale_pos hα.2 hβ.2
  have hmul : -1 * ((1 - α) * (1 - β)) < a * ((1 - α) * (1 - β)) ↔ -1 < a :=
    mul_lt_mul_iff_of_pos_right hk
  rw [lt_div_iff₀ hk, ← hmul]
  unfold halfTrace
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]

/-- With `0 < α, β < 1`, a coupling strictly below `-1` or strictly above
`(1+α)(1+β)/((1-α)(1-β))` gives an eigenvalue of the homogeneous step of modulus **above** one.
Sources: Baronig, Ferrand, Sabathiel & Legenstein, Nat. Commun. 16, 5776 (2025), Lemma 1.6,
Eqs. (61–68), <https://doi.org/10.1038/s41467-025-60878-z>. -/
theorem exists_expanding_mode {α β a : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (ha : a < -1 ∨ (1 + α) * (1 + β) / ((1 - α) * (1 - β)) < a) :
    ∃ z ∈ spectrum ℂ ((stepMatrix α β a).map Complex.ofReal), 1 < ‖z‖ := by
  have hk := scale_pos hα.2 hβ.2
  have he : 2 * halfTrace α β a < -(1 + α * β) ∨ 1 + α * β < 2 * halfTrace α β a := by
    rcases ha with h | h
    · right
      unfold halfTrace
      linarith only [mul_lt_mul_of_pos_right h hk]
    · left
      unfold halfTrace
      linarith only [(div_lt_iff₀ hk).mp h]
  obtain ⟨z, hz, _, hs⟩ := exterior_root (mul_pos hα.1 hβ.1).le (he.imp le_of_lt le_of_lt)
  exact ⟨z, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr ((root_iff ..).mpr hz), hs he⟩

/-- For real decay factors `α, β`, the inverse trace parameter for cosine `c` is
`(α+β-2√(αβ)c)/((1-α)(1-β))`. It represents an intrinsic angle for `0<α,β<1` and `-1≤c≤1`;
outside those assumptions this is just the formula, with real division by zero equal to zero.
Sources: Baronig, Ferrand, Sabathiel & Legenstein, Nat. Commun. 16, 5776 (2025), proof of
Theorem 1.1, Eq. (69); inverse obtained by solving Eq. (47),
<https://doi.org/10.1038/s41467-025-60878-z>. -/
noncomputable def couplingAtCos (α β c : ℝ) : ℝ :=
  (α + β - 2 * √(α * β) * c) / ((1 - α) * (1 - β))

/-- For nonnegative `α, β`, cosine `1` gives `(√β-√α)²/((1-α)(1-β))` and cosine `-1` gives
`(√β+√α)²/((1-α)(1-β))`. These algebraic equalities include a zero denominator (total division).
Sources: Baronig, Ferrand, Sabathiel & Legenstein, Nat. Commun. 16, 5776 (2025), Eq. (51),
<https://doi.org/10.1038/s41467-025-60878-z>. -/
theorem critical_couplings {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    couplingAtCos α β 1 = (√β - √α) ^ 2 / ((1 - α) * (1 - β)) ∧
    couplingAtCos α β (-1) = (√β + √α) ^ 2 / ((1 - α) * (1 - β)) := by
  unfold couplingAtCos
  rw [Real.sqrt_mul hα]
  constructor <;> congr 1 <;> nlinarith only [Real.sq_sqrt hα, Real.sq_sqrt hβ]

private theorem band_iff {α β a : ℝ} (hk : 0 < (1 - α) * (1 - β)) :
    a ∈ Icc (couplingAtCos α β 1) (couplingAtCos α β (-1)) ↔
      -√(α * β) ≤ halfTrace α β a ∧ halfTrace α β a ≤ √(α * β) := by
  simp only [mem_Icc, couplingAtCos, halfTrace, div_le_iff₀ hk, le_div_iff₀ hk]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]

private theorem openBand_iff {α β a : ℝ} (hk : 0 < (1 - α) * (1 - β)) :
    a ∈ Ioo (couplingAtCos α β 1) (couplingAtCos α β (-1)) ↔
      -√(α * β) < halfTrace α β a ∧ halfTrace α β a < √(α * β) := by
  simp only [mem_Ioo, couplingAtCos, halfTrace, div_lt_iff₀ hk, lt_div_iff₀ hk]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]

/-- For any real `α, β, a`, put `h = (α+β-a(1-α)(1-β))/2`; this defines `h + i√(αβ-h²)`.
If `0 < α < 1`, `0 < β < 1`, and `couplingAtCos α β 1 ≤ a ≤ couplingAtCos α β (-1)`, it is the
eigenvalue with nonnegative imaginary part (the repeated real eigenvalue at either endpoint).
Outside these hypotheses the formula is total, with the real square root of a negative number
equal to zero, but it need not be an eigenvalue.
Sources: Baronig, Ferrand, Sabathiel & Legenstein, Nat. Commun. 16, 5776 (2025), Eqs. (52,59–60),
<https://doi.org/10.1038/s41467-025-60878-z>. -/
noncomputable def upperMode (α β a : ℝ) : ℂ :=
  ⟨halfTrace α β a, √(α * β - (halfTrace α β a) ^ 2)⟩

private theorem pair_of_band {α β a : ℝ} (hd : 0 ≤ α * β)
    (hb : -√(α * β) ≤ halfTrace α β a ∧ halfTrace α β a ≤ √(α * β)) :
    spectrum ℂ ((stepMatrix α β a).map Complex.ofReal) =
      {upperMode α β a, star (upperMode α β a)} ∧ ‖upperMode α β a‖ = √(α * β) := by
  let h := halfTrace α β a
  let y := √(α * β - h ^ 2)
  let u := upperMode α β a
  have hh := sq_le_sq' hb.1 hb.2
  rw [Real.sq_sqrt hd] at hh
  have hy : y ^ 2 = α * β - h ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hh)
  have hs : u + star u = ↑(2 * h) := by
    apply Complex.ext <;> simp [u, upperMode, h, two_mul]
  have hn : Complex.normSq u = α * β := by
    rw [Complex.normSq_apply]
    change h * h + y * y = α * β
    nlinarith only [hy]
  have hp : u * star u = ↑(α * β) := by
    rw [Complex.star_def, Complex.mul_conj, hn]
  constructor
  · ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, root_iff]
    have hf : (z - u) * (z - star u) = z ^ 2 - ↑(2 * h) * z + ↑(α * β) := by
      rw [← hs, ← hp]
      ring
    rw [← hf, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    rfl
  · exact (Complex.norm_def u).trans (congrArg Real.sqrt hn)

/-- For `0<α,β<1` and a coupling in the closed interval from `couplingAtCos α β 1` to
`couplingAtCos α β (-1)`, the complex spectrum is the upper mode and its conjugate, and the
upper mode has modulus `√(αβ)<1`. At the endpoints the pair coalesces into one real mode.
Sources: Baronig, Ferrand, Sabathiel & Legenstein, Nat. Commun. 16, 5776 (2025), Lemmas 1.5–1.6,
Eqs. (52–55,59–60), <https://doi.org/10.1038/s41467-025-60878-z>. -/
theorem spectrum_on_band {α β a : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (ha : a ∈ Icc (couplingAtCos α β 1) (couplingAtCos α β (-1))) :
    spectrum ℂ ((stepMatrix α β a).map Complex.ofReal) =
      {upperMode α β a, star (upperMode α β a)} ∧
      ‖upperMode α β a‖ = √(α * β) ∧ √(α * β) < 1 := by
  have hd := mul_pos hα.1 hβ.1
  obtain ⟨hs, hn⟩ := pair_of_band hd.le ((band_iff (scale_pos hα.2 hβ.2)).mp ha)
  exact ⟨hs, hn, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using product_lt_one hα hβ)⟩

/-- For real `0<α,β<1` and any real coupling `a`, the step has a nonreal eigenvalue exactly
when `a` is strictly between the two critical couplings for cosines `1` and `-1`. Thus all
modes outside the open band, including its two endpoints, are real.
Sources: Baronig, Ferrand, Sabathiel & Legenstein, Nat. Commun. 16, 5776 (2025), Lemmas 1.5–1.6,
Eqs. (48–52), <https://doi.org/10.1038/s41467-025-60878-z>. -/
theorem nonreal_mode_iff {α β : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) (a : ℝ) :
    (∃ z ∈ spectrum ℂ ((stepMatrix α β a).map Complex.ofReal), z.im ≠ 0) ↔
      a ∈ Ioo (couplingAtCos α β 1) (couplingAtCos α β (-1)) := by
  have hd := mul_pos hα.1 hβ.1
  rw [openBand_iff (scale_pos hα.2 hβ.2)]
  constructor
  · rintro ⟨z, hz, hi⟩
    obtain ⟨hx, hy⟩ := (root_parts ..).mp ((root_iff ..).mp
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz))
    have hr := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hi)
    rw [hr] at hx
    apply abs_lt_of_sq_lt_sq' _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hd.le]
    nlinarith only [hx, sq_pos_of_ne_zero hi]
  · intro ht
    obtain ⟨hs, _⟩ := pair_of_band hd.le ⟨ht.1.le, ht.2.le⟩
    refine ⟨upperMode α β a, hs ▸ Set.mem_insert _ _, ?_⟩
    have hh := sq_lt_sq' ht.1 ht.2
    rw [Real.sq_sqrt hd.le] at hh
    exact (Real.sqrt_pos.2 (sub_pos.mpr hh)).ne'

private theorem mode_arg {α β a : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (ha : a ∈ Icc (couplingAtCos α β 1) (couplingAtCos α β (-1))) :
    (upperMode α β a).arg = Real.arccos (halfTrace α β a / √(α * β)) := by
  have hn := (spectrum_on_band hα hβ ha).2.1
  have hr := Real.sqrt_pos.2 (mul_pos hα.1 hβ.1)
  have hu : upperMode α β a ≠ 0 := norm_pos_iff.mp (hn ▸ hr)
  rw [Complex.arg_of_im_nonneg_of_ne_zero (Real.sqrt_nonneg _) hu, hn]
  rfl

private theorem halfTrace_inverse {α β : ℝ} (hk : 0 < (1 - α) * (1 - β)) (c : ℝ) :
    halfTrace α β (couplingAtCos α β c) = √(α * β) * c := by
  simp [halfTrace, couplingAtCos, hk.ne']
  ring

/-- For `0<α,β<1` and any angle `0≤θ≤π`, the coupling
`(α+β-2√(αβ) cos θ)/((1-α)(1-β))` is in the closed oscillation band and the upper mode
has principal argument exactly `θ`. This includes the real modes at `θ=0` and `θ=π`.
Sources: Baronig, Ferrand, Sabathiel & Legenstein, Nat. Commun. 16, 5776 (2025), Theorem 1.1,
Eq. (69); explicit inverse derived from Eq. (47), <https://doi.org/10.1038/s41467-025-60878-z>. -/
theorem angle_at_coupling {α β θ : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hθ : θ ∈ Icc 0 Real.pi) :
    let a := couplingAtCos α β (Real.cos θ)
    a ∈ Icc (couplingAtCos α β 1) (couplingAtCos α β (-1)) ∧ (upperMode α β a).arg = θ := by
  intro a
  have hk := scale_pos hα.2 hβ.2
  have hr := Real.sqrt_pos.2 (mul_pos hα.1 hβ.1)
  have ht : halfTrace α β a = √(α * β) * Real.cos θ := halfTrace_inverse hk _
  have ha : a ∈ Icc (couplingAtCos α β 1) (couplingAtCos α β (-1)) := by
    rw [band_iff hk, ht]
    exact ⟨by simpa using mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hr.le,
      by simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hr.le⟩
  refine ⟨ha, ?_⟩
  rw [mode_arg hα hβ ha, ht, mul_div_cancel_left₀ _ hr.ne', Real.arccos_cos hθ.1 hθ.2]

private theorem frequency_bijection {α β dt : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hdt : 0 < dt) : BijOn (fun a => (upperMode α β a).arg / (2 * Real.pi * dt))
      (Icc (couplingAtCos α β 1) (couplingAtCos α β (-1))) (Icc 0 (1 / (2 * dt))) := by
  let C := 2 * Real.pi * dt
  have hC : 0 < C := mul_pos (mul_pos (by norm_num) Real.pi_pos) hdt
  have hk := scale_pos hα.2 hβ.2
  have hr := Real.sqrt_pos.2 (mul_pos hα.1 hβ.1)
  have hπ : 1 / (2 * dt) * C = Real.pi := by
    dsimp [C]
    field_simp
  have hc {a} (ha : a ∈ Icc (couplingAtCos α β 1) (couplingAtCos α β (-1))) :
      halfTrace α β a / √(α * β) ∈ Icc (-1) 1 := by
    obtain ⟨hl, hu⟩ := (band_iff hk).mp ha
    exact ⟨(le_div_iff₀ hr).mpr (by linarith), (div_le_iff₀ hr).mpr (by linarith)⟩
  refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_, fun f hf => ?_⟩
  · change (upperMode α β a).arg / C ∈ Icc 0 (1 / (2 * dt))
    rw [mode_arg hα hβ ha]
    exact ⟨div_nonneg (Real.arccos_nonneg _) hC.le,
      (div_le_iff₀ hC).mpr ((Real.arccos_le_pi _).trans_eq hπ.symm)⟩
  · change (upperMode α β a).arg / C = (upperMode α β b).arg / C at hab
    rw [mode_arg hα hβ ha, mode_arg hα hβ hb] at hab
    have he := Real.arccos_injOn (hc ha) (hc hb) ((div_left_inj₀ hC.ne').mp hab)
    have ht := (div_left_inj₀ hr.ne').mp he
    have he' : a * ((1 - α) * (1 - β)) = b * ((1 - α) * (1 - β)) := by
      unfold halfTrace at ht
      linarith only [ht]
    exact mul_right_cancel₀ hk.ne' he'
  · let θ := f * C
    have hθ₀ : 0 ≤ θ := mul_nonneg hf.1 hC.le
    have hθπ : θ ≤ Real.pi := (mul_le_mul_of_nonneg_right hf.2 hC.le).trans_eq hπ
    obtain ⟨ha, harg⟩ := angle_at_coupling hα hβ ⟨hθ₀, hθπ⟩
    refine ⟨couplingAtCos α β (Real.cos θ), ha, ?_⟩
    change (upperMode α β (couplingAtCos α β (Real.cos θ))).arg / C = f
    rw [harg]
    exact mul_div_cancel_right₀ _ hC.ne'

/-- For a positive step `dt` and positive time constants `τu, τw`, let `α=exp(-dt/τu)` and
`β=exp(-dt/τw)`. On the closed interval of couplings between the critical values at cosines
`1` and `-1`, the principal argument of the upper eigenvalue divided by `2π dt` is a bijection
onto `[0,1/(2dt)]`. Throughout that interval its modulus is `√(αβ)<1` and every homogeneous
trajectory from a real initial state tends to zero. The endpoints are included, not oscillatory
nonreal pairs.
Sources: Baronig, Ferrand, Sabathiel & Legenstein, Nat. Commun. 16, 5776 (2025), Theorem 1.1,
Eqs. (51–55,59–60,69), <https://doi.org/10.1038/s41467-025-60878-z>. -/
theorem full_frequency_band {dt τu τw : ℝ} (hdt : 0 < dt) (hu : 0 < τu) (hw : 0 < τw) :
    let α := Real.exp (-dt / τu)
    let β := Real.exp (-dt / τw)
    let band := Icc (couplingAtCos α β 1) (couplingAtCos α β (-1))
    BijOn (fun a => (upperMode α β a).arg / (2 * Real.pi * dt)) band (Icc 0 (1 / (2 * dt))) ∧
      ∀ a ∈ band, ‖upperMode α β a‖ = √(α * β) ∧ √(α * β) < 1 ∧
        ∀ v : Fin 2 → ℝ, Tendsto (fun n : ℕ => ((stepMatrix α β a) ^ n).mulVec v) atTop (𝓝 0) := by
  intro α β band
  have decay {τ : ℝ} (hτ : 0 < τ) : Real.exp (-dt / τ) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hdt) hτ)⟩
  have hα : α ∈ Ioo 0 1 := decay hu
  have hβ : β ∈ Ioo 0 1 := decay hw
  refine ⟨frequency_bijection hα hβ hdt, fun a ha => ?_⟩
  obtain ⟨hs, hn, hr⟩ := spectrum_on_band hα hβ ha
  refine ⟨hn, hr, ?_⟩
  apply (hasGeometricPowerBound_iff_tendsto_pow_mulVec _).mp
  apply (real_roots_iff_hasGeometricPowerBound _).mp
  intro z hz
  have hm := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz
  rw [hs, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl
  · exact hn ▸ hr
  · simpa using hn ▸ hr

/-- For `dt, τu, τw > 0`, take `α=exp(-dt/τu)`, `β=exp(-dt/τw)` and any coupling in the closed
band between cosines `1` and `-1`. The upper mode's modulus is `exp(-dt(1/τu+1/τw)/2)`:
the sampled half-trace decay factor of the continuous subthreshold system. This compares
modal moduli, not powers at a repeated eigenvalue.
Sources: Baronig, Ferrand, Sabathiel & Legenstein, Nat. Commun. 16, 5776 (2025), Eqs. (19,22,55),
Theorem 1.1, <https://doi.org/10.1038/s41467-025-60878-z>. -/
theorem modulus_eq_sampled_decay {dt τu τw a : ℝ} (hdt : 0 < dt) (hu : 0 < τu) (hw : 0 < τw) :
    let α := Real.exp (-dt / τu)
    let β := Real.exp (-dt / τw)
    a ∈ Icc (couplingAtCos α β 1) (couplingAtCos α β (-1)) →
      ‖upperMode α β a‖ = Real.exp (-dt * (1 / τu + 1 / τw) / 2) := by
  intro α β ha
  have hn := ((full_frequency_band hdt hu hw).2 a ha).1
  rw [hn]
  change √(Real.exp (-dt / τu) * Real.exp (-dt / τw)) = _
  rw [← Real.exp_add, ← Real.exp_half]
  congr 1
  ring

end Domains.Biology.Neuroscience.SymplecticEulerAdLIF
