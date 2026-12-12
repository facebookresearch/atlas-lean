/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import MathlibExt.LinearAlgebra.Matrix.MoorePenrose

/-!
# Elfving's theorem for finite single-response experimental design

For a nonempty family of regressors, the convex hull of the signed regressors is the image of the
coefficient unit ball for the sum of absolute values. A representation of a nonzero estimable
contrast with least coefficient mass identifies the last point on its ray in this hull. A weighted
sum of squares proves the variance bound and characterizes every optimal choice of design weights,
without requiring invertible information.
-/

open Matrix Finset LinearMap

namespace ElfvingDesign

variable {ι : Type*} [Fintype ι] {d : ℕ}

private abbrev Prob (w : ι → ℝ) := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1
private noncomputable abbrev gram (x : ι → Fin d → ℝ) (w : ι → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i, w i • vecMulVec (x i) (x i)
private noncomputable abbrev synth (x : ι → Fin d → ℝ) (b : ι → ℝ) : Fin d → ℝ := ∑ i, b i • x i
private noncomputable abbrev mass (b : ι → ℝ) : ℝ := ∑ i, |b i|

/-- **The Elfving set of a finite regression family.** This is the convex hull of the design
vectors together with their negatives; repeated vectors are allowed.

Source: G. Sagnol, *Computing optimal designs of multiresponse experiments reduces to
second-order cone programming*, J. Statist. Plann. Inference 141 (2011), no. 5, 1684–1708,
[DOI](https://doi.org/10.1016/j.jspi.2010.11.031), read in arXiv:0912.5467v3,
[§2, before Theorem 2.1, p. 6](https://arxiv.org/pdf/0912.5467v3#page=6). -/
@[expose] public def elfvingSet (x : ι → Fin d → ℝ) : Set (Fin d → ℝ) :=
  convexHull ℝ (Set.range x ∪ Set.range (fun i => -x i))

/-- **Normalized variance of an estimable contrast.** The contrast must belong to the image of
the information matrix $M$; the variance is $c^\top Gc$ for an inner inverse $G$ with $MGM=M$.
For a symmetric information matrix this value does not depend on $G$. This is normalized per
unit of design mass, without the observation-count or noise-variance multiplier.

Source: G. Sagnol, *Computing optimal designs of multiresponse experiments reduces to
second-order cone programming*, J. Statist. Plann. Inference 141 (2011), no. 5, 1684–1708,
[DOI](https://doi.org/10.1016/j.jspi.2010.11.031), read in arXiv:0912.5467v3,
[§2, before (3), p. 5](https://arxiv.org/pdf/0912.5467v3#page=5). -/
@[expose] public def HasVariance (M : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) (q : ℝ) : Prop :=
  c ∈ range M.mulVecLin ∧ ∃ G : Matrix (Fin d) (Fin d) ℝ, M * G * M = M ∧ c ⬝ᵥ (G *ᵥ c) = q
private abbrev Signed (x : ι → Fin d → ℝ) (w : ι → ℝ) (c : Fin d → ℝ) (t : ℝ) :=
  ∃ e : ι → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧ synth x (fun i => w i * e i) = t • c

end ElfvingDesign

namespace ElfvingDesign

variable {d : ℕ} {M G : Matrix (Fin d) (Fin d) ℝ} {c : Fin d → ℝ} {q : ℝ}

private theorem mulVec_innerInverse_of_mem_range (hG : M * G * M = M)
    (hc : c ∈ range M.mulVecLin) : M *ᵥ (G *ᵥ c) = c := by
  obtain ⟨x, hx⟩ := hc
  change M *ᵥ x = c at hx
  rw [← hx, mulVec_mulVec (M *ᵥ x) M G, mulVec_mulVec x (M * G) M, hG]

private theorem dotProduct_eq_of_solutions (hM : M.IsSymm) {y z : Fin d → ℝ}
    (hy : M *ᵥ y = c) (hz : M *ᵥ z = c) : c ⬝ᵥ y = c ⬝ᵥ z := by
  calc
    c ⬝ᵥ y = y ⬝ᵥ c := dotProduct_comm _ _
    _ = z ⬝ᵥ c := by simpa only [hM.eq, hz, hy] using M.dotProduct_transpose_mulVec y z
    _ = c ⬝ᵥ z := dotProduct_comm _ _

/-- For symmetric `M`, a solution of `M *ᵥ y = c` evaluates the generalized-inverse variance. -/
private theorem hasVariance_iff_exists_solution (hM : M.IsSymm) :
    HasVariance M c q ↔ ∃ y : Fin d → ℝ, M *ᵥ y = c ∧ c ⬝ᵥ y = q := by
  constructor
  · rintro ⟨hc, G, hG, hq⟩
    exact ⟨G *ᵥ c, mulVec_innerInverse_of_mem_range hG hc, hq⟩
  · rintro ⟨y, hy, hq⟩
    have hc : c ∈ range M.mulVecLin := ⟨y, hy⟩
    have hG := (isMoorePenroseInverse_moorePenrose M).1
    exact ⟨hc, M.moorePenrose, hG,
      (dotProduct_eq_of_solutions hM (mulVec_innerInverse_of_mem_range hG hc) hy).trans hq⟩

/-- **An estimable contrast has a unique normalized variance.** If $M$ is symmetric and $c$
lies in its image, $c^\top Gc$ is well defined even when $M$ is singular.

Source: G. Sagnol, *Computing optimal designs of multiresponse experiments reduces to
second-order cone programming*, J. Statist. Plann. Inference 141 (2011), no. 5, 1684–1708,
[DOI](https://doi.org/10.1016/j.jspi.2010.11.031), read in arXiv:0912.5467v3,
[§2, before (3), p. 5](https://arxiv.org/pdf/0912.5467v3#page=5). -/
public theorem existsUnique_hasVariance (hM : M.IsSymm) (hc : c ∈ range M.mulVecLin) :
    ∃! q : ℝ, HasVariance M c q := by
  obtain ⟨y, hy⟩ := hc
  refine ⟨c ⬝ᵥ y, (hasVariance_iff_exists_solution hM).2 ⟨y, hy, rfl⟩, ?_⟩
  intro q hq
  obtain ⟨z, hz, hzq⟩ := (hasVariance_iff_exists_solution hM).1 hq
  exact hzq.symm.trans (dotProduct_eq_of_solutions hM hz hy)

/-- **Variance is independent of the generalized inverse.** For symmetric information $M$ and
an estimable contrast $c$, every $G$ with $MGM=M$ yields the same $c^\top Gc$. The inner inverse
need not itself be symmetric.

Source: G. Sagnol, *Computing optimal designs of multiresponse experiments reduces to
second-order cone programming*, J. Statist. Plann. Inference 141 (2011), no. 5, 1684–1708,
[DOI](https://doi.org/10.1016/j.jspi.2010.11.031), read in arXiv:0912.5467v3,
[§2, before (3), p. 5](https://arxiv.org/pdf/0912.5467v3#page=5). -/
public theorem HasVariance.eq_of_innerInverse (hv : HasVariance M c q) (hM : M.IsSymm)
    (hG : M * G * M = M) : c ⬝ᵥ (G *ᵥ c) = q := by
  obtain ⟨y, hy, hq⟩ := (hasVariance_iff_exists_solution hM).1 hv
  exact (dotProduct_eq_of_solutions hM (mulVec_innerInverse_of_mem_range hG hv.1) hy).trans hq

/-- Symmetry of the Gram matrix requires no sign condition on the weights. -/
private theorem gram_isSymm {ι : Type*} [Fintype ι] (x : ι → Fin d → ℝ) (w : ι → ℝ) :
    (gram x w).IsSymm := by
  change (gram x w)ᵀ = gram x w
  simp only [gram, transpose_sum, transpose_smul, transpose_vecMulVec]

end ElfvingDesign

namespace ElfvingDesign

variable {ι : Type*} [Fintype ι] {d : ℕ}

private lemma gram_mulVec (x : ι → Fin d → ℝ) (w : ι → ℝ) (y : Fin d → ℝ) :
    gram x w *ᵥ y = synth x (fun i => w i * (x i ⬝ᵥ y)) := by
  simp only [gram, synth, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, smul_smul]

/-- A weighted synthesis with nonnegative weights is estimable even if the design Gram matrix is
singular. -/
private theorem exists_gram_mulVec_eq_synth (x : ι → Fin d → ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (a : ι → ℝ) :
    ∃ y : Fin d → ℝ, gram x w *ᵥ y = synth x (fun i => w i * a i) := by
  let X : Matrix ι (Fin d) ℝ := fun i j => Real.sqrt (w i) * x i j
  have hscale (i : ι) (u v : ℝ) :
      (Real.sqrt (w i) * u) * (Real.sqrt (w i) * v) = w i * (u * v) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i)]
  have hgram : gram x w = Xᵀ * X := by
    ext j k
    rw [Matrix.mul_apply]
    simp only [gram, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    exact Finset.sum_congr rfl fun i _ => (hscale i (x i j) (x i k)).symm
  have hrange : range (Xᵀ * X).mulVecLin = range Xᵀ.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨y, rfl⟩
      exact ⟨X *ᵥ y, Matrix.mulVec_mulVec y Xᵀ X⟩
    · exact X.rank_transpose_mul_self.trans X.rank_transpose.symm
  change synth x (fun i => w i * a i) ∈ range (gram x w).mulVecLin
  rw [hgram, hrange]
  refine ⟨fun i => Real.sqrt (w i) * a i, ?_⟩
  funext j
  simp only [mulVecLin_apply, mulVec, dotProduct, synth, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact (hscale i (x i j) (a i)).trans (by ac_rfl)

end ElfvingDesign

namespace ElfvingDesign

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- For a nonempty family of regressors, the Elfving set consists exactly of signed syntheses with
mass at most one. -/
private theorem mem_body_iff [Nonempty ι] (x : ι → Fin d → ℝ) (z : Fin d → ℝ) :
    z ∈ elfvingSet x ↔ ∃ b : ι → ℝ, mass b ≤ 1 ∧ synth x b = z := by
  classical
  let S : Set (Fin d → ℝ) := {y | ∃ b : ι → ℝ, mass b ≤ 1 ∧ synth x b = y}
  constructor
  · apply convexHull_min (t := S)
    · have atom (i : ι) (r : ℝ) (hr : |r| ≤ 1) : r • x i ∈ S := by
        refine ⟨fun j => if j = i then r else 0, ?_, ?_⟩
        · simpa [mass, apply_ite abs] using hr
        · simp [synth, ite_smul]
      rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · simpa using atom i 1 (by simp)
      · simpa using atom i (-1) (by simp)
    · rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ u v hu hv huv
      refine ⟨fun i => u * b i + v * c i, ?_, ?_⟩
      · calc
          ∑ i, |u * b i + v * c i| ≤ ∑ i, (u * |b i| + v * |c i|) := by
            apply Finset.sum_le_sum
            intro i _
            simpa only [abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] using
              abs_add_le (u * b i) (v * c i)
          _ = u * mass b + v * mass c := by
            simp only [mass, Finset.mul_sum, Finset.sum_add_distrib]
          _ ≤ u * 1 + v * 1 := add_le_add (mul_le_mul_of_nonneg_left hb hu)
              (mul_le_mul_of_nonneg_left hc hv)
          _ = 1 := by simpa using huv
      · simp only [synth, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  · rintro ⟨b, hb, rfl⟩
    have hconv : Convex ℝ (elfvingSet x) := convex_convexHull _ _
    have hpos (i : ι) : x i ∈ elfvingSet x := subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)
    have hneg (i : ι) : -x i ∈ elfvingSet x := subset_convexHull ℝ _ (Or.inr ⟨i, rfl⟩)
    have hzero : 0 ∈ elfvingSet x := by
      let i : ι := Classical.arbitrary ι
      let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
      simpa only [midpoint_self_neg] using hconv.midpoint_mem (hpos i) (hneg i)
    -- The extra index carries the unused weight at the origin.
    let w : Option ι → ℝ
      | none => 1 - mass b
      | some i => |b i|
    let p : Option ι → Fin d → ℝ
      | none => 0
      | some i => if 0 ≤ b i then x i else -x i
    have hw (i : Option ι) : 0 ≤ w i := by
      cases i with
      | none => exact sub_nonneg.mpr hb
      | some i => exact abs_nonneg _
    have hp (i : Option ι) : p i ∈ elfvingSet x := by
      cases i with
      | none => exact hzero
      | some i =>
        by_cases hi : 0 ≤ b i
        · simpa [p, hi] using hpos i
        · simpa [p, hi] using hneg i
    have hsum : ∑ i, w i = 1 := by simp [Fintype.sum_option, w, mass]
    have hterm (i : ι) : w (some i) • p (some i) = b i • x i := by
      by_cases hi : 0 ≤ b i
      · simp [w, p, hi, abs_of_nonneg hi]
      · simp [w, p, hi, abs_of_neg (lt_of_not_ge hi)]
    have hmem := hconv.sum_mem (t := Finset.univ) (fun i _ => hw i) hsum (fun i _ => hp i)
    simpa only [Fintype.sum_option, hterm, show p none = 0 from rfl, smul_zero, zero_add, synth]
      using hmem

end ElfvingDesign

namespace ElfvingDesign

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- For spanning regressors, a nonzero vector has a representation of least coefficient mass, and
this mass is positive. -/
private lemma exists_pos_min_mass (x : ι → Fin d → ℝ)
    (hx : Submodule.span ℝ (Set.range x) = ⊤) {c : Fin d → ℝ} (hc : c ≠ 0) :
    ∃ b : ι → ℝ, synth x b = c ∧ 0 < mass b ∧
      ∀ a : ι → ℝ, synth x a = c → mass b ≤ mass a := by
  classical
  have hspan : c ∈ Submodule.span ℝ (Set.range x) := hx ▸ Submodule.mem_top
  obtain ⟨b₀, hb₀⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  have hcoord (a : ι → ℝ) (i : ι) : |a i| ≤ mass a :=
    Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
  have hm : Continuous (mass : (ι → ℝ) → ℝ) := by
    unfold mass
    fun_prop
  have hs : Continuous (synth x) := by
    unfold synth
    fun_prop
  let K : Set (ι → ℝ) := {a | synth x a = c ∧ mass a ≤ mass b₀}
  have hclosed : IsClosed K :=
    (isClosed_eq hs continuous_const).inter (isClosed_le hm continuous_const)
  have hcompact : IsCompact K := by
    apply (isCompact_Icc (a := fun _ : ι => -mass b₀)
      (b := fun _ => mass b₀)).of_isClosed_subset hclosed
    intro a ha
    have h (i : ι) := abs_le.mp ((hcoord a i).trans ha.2)
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  have h₀ : b₀ ∈ K := ⟨hb₀, le_rfl⟩
  obtain ⟨b, hb, hmin⟩ := hcompact.exists_isMinOn ⟨b₀, h₀⟩ hm.continuousOn
  refine ⟨b, hb.1, ?_, ?_⟩
  · by_contra! hn
    have hz : b = 0 := funext fun i => abs_nonpos_iff.mp ((hcoord b i).trans hn)
    exact hc (by simpa [hz, synth] using hb.1.symm)
  · intro a ha
    by_cases h : mass a ≤ mass b₀
    · exact hmin ⟨ha, h⟩
    · exact hb.2.trans (le_of_not_ge h)

end ElfvingDesign

namespace ElfvingDesign

variable {ι : Type*} [Fintype ι]

/-- Lower bound on the weighted second moment, with rigidity and a choice of signs
on attaining the bound. The weights need not have full support. -/
private theorem weighted_sq_lower_and_eq {w z : ι → ℝ} (hw : Prob w) {m : ℝ}
    (hm : 0 < m) (hmean : m ≤ ∑ i, w i * |z i|) :
    m ^ 2 ≤ ∑ i, w i * (z i) ^ 2 ∧
      (m ^ 2 = ∑ i, w i * (z i) ^ 2 →
        (∀ i, 0 < w i → |z i| = m) ∧
        ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
          ∀ i, w i * z i = m * (w i * ε i)) := by
  classical
  have hterm (i : ι) : 0 ≤ w i * (|z i| - m) ^ 2 :=
    mul_nonneg (hw.1 i) (sq_nonneg _)
  have hnonneg := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hterm i)
  have hexpand : ∑ i, w i * (|z i| - m) ^ 2 =
      (∑ i, w i * (z i) ^ 2) - (2 * m) * (∑ i, w i * |z i|) + m ^ 2 := by
    calc
      _ = ∑ i, (w i * (z i) ^ 2 - (2 * m) * (w i * |z i|) + w i * m ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← sq_abs (z i)]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, hw.2, one_mul]
  have hscaled := mul_le_mul_of_nonneg_left hmean hm.le
  constructor
  · linarith only [hnonneg, hexpand, hscaled]
  intro heq
  have hzero : ∑ i, w i * (|z i| - m) ^ 2 = 0 := by
    linarith only [hnonneg, hexpand, hscaled, heq]
  have habs (i : ι) (hi : 0 < w i) : |z i| = m := by
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm j)).mp hzero i
      (Finset.mem_univ i)
    have hs := (mul_eq_zero.mp hi0).resolve_left hi.ne'
    nlinarith only [hs]
  refine ⟨habs, (fun i => if 0 ≤ z i then 1 else -1), ?_, ?_⟩
  · intro i
    by_cases hz : 0 ≤ z i <;> simp [hz]
  · intro i
    by_cases hw0 : w i = 0
    · simp [hw0]
    have ha := habs i (lt_of_le_of_ne (hw.1 i) (Ne.symm hw0))
    by_cases hz : 0 ≤ z i
    · rw [abs_of_nonneg hz] at ha
      simp only [hz, ↓reduceIte, mul_one]
      rw [ha, mul_comm]
    · rw [abs_of_neg (lt_of_not_ge hz)] at ha
      simp only [hz, ↓reduceIte, mul_neg_one]
      rw [← ha]
      ring

end ElfvingDesign

namespace ElfvingDesign
variable {ι : Type*} [Fintype ι] {d : ℕ} {x : ι → Fin d → ℝ} {c : Fin d → ℝ}

private lemma synth_scale (x : ι → Fin d → ℝ) (a : ℝ) (b : ι → ℝ) :
    synth x (fun i => a * b i) = a • synth x b := by simp [synth, mul_smul, Finset.smul_sum]

private lemma mass_scale (a : ℝ) (b : ι → ℝ) :
    mass (fun i => a * b i) = |a| * mass b := by simp [mass, abs_mul, Finset.mul_sum]

private lemma synth_dot (x : ι → Fin d → ℝ) (b : ι → ℝ) (y : Fin d → ℝ) :
    synth x b ⬝ᵥ y = ∑ i, b i * (x i ⬝ᵥ y) := by
  simp only [synth, sum_dotProduct, smul_dotProduct, smul_eq_mul]

/-- The reciprocal of minimum coefficient mass is the radial parameter. -/
private lemma radial_min [Nonempty ι] {b : ι → ℝ} (hb : synth x b = c) (hm : 0 < mass b)
    (hmin : ∀ a, synth x a = c → mass b ≤ mass a) :
    IsGreatest {u : ℝ | u • c ∈ elfvingSet x} (mass b)⁻¹ := by
  let m := mass b
  refine ⟨(mem_body_iff _ _).mpr ⟨fun i => m⁻¹ * b i, ?_, ?_⟩, ?_⟩
  · rw [mass_scale, abs_of_pos (inv_pos.mpr hm), inv_mul_cancel₀ hm.ne']
  · rw [synth_scale, hb]
  intro u hu
  by_cases hp : 0 < u
  · obtain ⟨a, ha, he⟩ := (mem_body_iff _ _).mp hu
    have hc : synth x (fun i => u⁻¹ * a i) = c := by
      rw [synth_scale, he, inv_smul_smul₀ hp.ne']
    have hl := hmin _ hc
    rw [mass_scale, abs_of_pos (inv_pos.mpr hp)] at hl
    have hmul : m * u ≤ 1 := calc
      _ ≤ (u⁻¹ * mass a) * u := mul_le_mul_of_nonneg_right hl hp.le
      _ = mass a := by field_simp
      _ ≤ 1 := ha
    rw [← one_div]; exact (le_div_iff₀ hm).mpr (mul_comm u m ▸ hmul)
  · exact (le_of_not_gt hp).trans (inv_pos.mpr hm).le

private lemma signed_from_min {b : ι → ℝ} (hb : synth x b = c) (hm : 0 < mass b) :
    ∃ w, Prob w ∧ Signed x w c (mass b)⁻¹ := by
  let m := mass b
  let w (i : ι) := m⁻¹ * |b i|
  let e (i : ι) : ℝ := if 0 ≤ b i then 1 else -1
  refine ⟨w, ⟨fun i => mul_nonneg (inv_pos.mpr hm).le (abs_nonneg _), ?_⟩, e, ?_, ?_⟩
  · change ∑ i, m⁻¹ * |b i| = 1
    rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hm.ne'
  · intro i; dsimp [e]; split <;> simp
  · have he (i : ι) : w i * e i = m⁻¹ * b i := by
      by_cases h : 0 ≤ b i
      · simp [w, e, h, abs_of_nonneg h]
      · simp [w, e, h, abs_of_neg (lt_of_not_ge h)]
    simp_rw [he]; rw [synth_scale, hb]

/-- The normal equation converts the variance to a weighted second moment. -/
private lemma moments_of_solution {w : ι → ℝ} {y : Fin d → ℝ} (hy : gram x w *ᵥ y = c) :
    synth x (fun i => w i * (x i ⬝ᵥ y)) = c ∧
      ∑ i, w i * (x i ⬝ᵥ y) ^ 2 = c ⬝ᵥ y := by
  have hz := (gram_mulVec x w y).symm.trans hy
  refine ⟨hz, ?_⟩
  rw [← hz, synth_dot]; apply Finset.sum_congr rfl; intro i _; ring

private lemma variance_bound {b w : ι → ℝ} (hm : 0 < mass b)
    (hmin : ∀ a, synth x a = c → mass b ≤ mass a) (hw : Prob w) {q : ℝ}
    (hv : HasVariance (gram x w) c q) :
    mass b ^ 2 ≤ q ∧ (q = mass b ^ 2 → Signed x w c (mass b)⁻¹) := by
  obtain ⟨y, hy, hq⟩ := (hasVariance_iff_exists_solution (gram_isSymm x w)).mp hv
  let z i := x i ⬝ᵥ y
  obtain ⟨hz, hs⟩ := moments_of_solution hy
  have hmean := hmin _ hz
  simp only [mass, abs_mul, abs_of_nonneg (hw.1 _)] at hmean
  obtain ⟨hlo, hsign⟩ := weighted_sq_lower_and_eq (z := z) hw hm hmean
  have heq : ∑ i, w i * z i ^ 2 = q := hs.trans hq
  refine ⟨hlo.trans_eq heq, fun h => ?_⟩
  obtain ⟨_, e, he, hz'⟩ := hsign (h.symm.trans heq.symm)
  refine ⟨e, he, ?_⟩
  change synth x (fun i => w i * z i) = c at hz
  simp_rw [hz'] at hz
  rw [synth_scale] at hz
  rw [← hz, inv_smul_smul₀ hm.ne']

/-- A signed boundary representation makes the contrast estimable and attains the lower bound. -/
private lemma variance_of_signed {b w : ι → ℝ} (hm : 0 < mass b)
    (hmin : ∀ a, synth x a = c → mass b ≤ mass a) (hw : Prob w)
    (hsign : Signed x w c (mass b)⁻¹) : HasVariance (gram x w) c (mass b ^ 2) := by
  obtain ⟨e, he, hrepr⟩ := hsign
  let m := mass b
  let a i := m * (w i * e i)
  have ha : synth x a = c := by
    change synth x (fun i => m * (w i * e i)) = c
    rw [synth_scale, hrepr, smul_inv_smul₀ hm.ne']
  obtain ⟨y, hy⟩ := exists_gram_mulVec_eq_synth x w hw.1 (fun i => m * e i)
  have hc : gram x w *ᵥ y = c := by
    rw [hy, ← ha]; congr 1; funext i; dsimp [a]; ring
  let z i := x i ⬝ᵥ y
  let q := c ⬝ᵥ y
  have hv := (hasVariance_iff_exists_solution (gram_isSymm x w)).mpr ⟨y, hc, rfl⟩
  have hlo : m ^ 2 ≤ q := (variance_bound hm hmin hw hv).1
  have hs : ∑ i, w i * (z i) ^ 2 = q := (moments_of_solution hc).2
  have hcross : ∑ i, m * (w i * e i) * z i = q :=
    (synth_dot x a y).symm.trans (congrArg (· ⬝ᵥ y) ha)
  have hcalc : ∑ i, w i * (z i - m * e i) ^ 2 = m ^ 2 - q := by
    calc
      _ = ∑ i, (w i * z i ^ 2 - 2 * (m * (w i * e i) * z i) + w i * m ^ 2) := by
        apply Finset.sum_congr rfl; intro i _; rcases he i with h | h <;> rw [h] <;> ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hw.2, one_mul, hs, hcross]
        ring
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_nonneg (hw.1 i)
    (sq_nonneg (z i - m * e i)))
  rw [hcalc] at hn
  exact le_antisymm (sub_nonneg.mp hn) hlo ▸ hv

end ElfvingDesign

namespace ElfvingDesign
variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- **Elfving's theorem for finite designs, including singular information matrices.** Suppose the
real regressors $x_i$ span $\mathbb R^d$ and the contrast $c$ is nonzero. A design gives the
regressors nonnegative weights $w_i$ that sum to one. Let $t$ be the largest scalar for which $tc$
belongs to the convex hull of the signed regressors. Then $t>0$, and the minimum normalized variance
of an estimable design is $t^{-2}$. A design attains this value exactly when its own weights $w_i$
give $tc=\sum_i w_i\varepsilon_i x_i$ for a choice of signs $\varepsilon_i\in\{-1,1\}$. Weights may
be zero. The variance uses a generalized inverse of $M(w)=\sum_i w_i x_i x_i^\top$ and requires $c$
in its image, not full matrix rank.

Source: G. Sagnol, *Computing optimal designs of multiresponse experiments reduces to
second-order cone programming*, J. Statist. Plann. Inference 141 (2011), no. 5, 1684–1708,
[DOI](https://doi.org/10.1016/j.jspi.2010.11.031), read in arXiv:0912.5467v3,
[§2, Theorem 2.1, p. 6](https://arxiv.org/pdf/0912.5467v3#page=6). Sagnol attributes the
single-response theorem to G. Elfving (1952), whose paper was not read. Here the design set is
finite and the boundary point is specified as the farthest point on the contrast ray. -/
public theorem elfving (x : ι → Fin d → ℝ) (hx : Submodule.span ℝ (Set.range x) = ⊤)
    (c : Fin d → ℝ) (hc : c ≠ 0) :
    let M := fun w : ι → ℝ => ∑ i, w i • vecMulVec (x i) (x i)
    ∃ t : ℝ, 0 < t ∧ IsGreatest {u : ℝ | u • c ∈ elfvingSet x} t ∧
      IsLeast {q : ℝ | ∃ w : ι → ℝ, ((∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) ∧ HasVariance (M w) c q}
        (t⁻¹ ^ 2) ∧
      ∀ w : ι → ℝ, ((∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) → (HasVariance (M w) c (t⁻¹ ^ 2) ↔
        ∃ e : ι → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧ ∑ i, (w i * e i) • x i = t • c) := by
  obtain ⟨b, hb, hm, hmin⟩ := exists_pos_min_mass x hx hc
  have : Nonempty ι := by
    by_contra! h
    simp [mass] at hm
  refine ⟨(mass b)⁻¹, inv_pos.mpr hm, radial_min hb hm hmin, ?_, ?_⟩
  · obtain ⟨w, hw, he⟩ := signed_from_min hb hm
    refine ⟨⟨w, hw, ?_⟩, ?_⟩
    · simpa only [inv_inv] using variance_of_signed hm hmin hw he
    · rintro q ⟨v, hv, hq⟩
      simpa only [inv_inv] using (variance_bound hm hmin hv hq).1
  · intro w hw
    simp only [inv_inv]
    exact ⟨fun h => (variance_bound hm hmin hw h).2 rfl, variance_of_signed hm hmin hw⟩

end ElfvingDesign
