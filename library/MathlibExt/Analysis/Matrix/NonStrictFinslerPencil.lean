/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The non-strict Finsler lemma for a real symmetric pencil

Nonnegativity on the quadratic null cone is necessary but can be insufficient: a zero of
the restricted form on the linear kernel must also be killed by the other matrix.
-/

open Finset

namespace Matrix.NonStrictFinsler

variable {ι : Type*} [Fintype ι]

private abbrev V (ι : Type*) := ι → ℝ
private abbrev Mat (ι : Type*) := Matrix ι ι ℝ
private noncomputable abbrev q (A : Mat ι) (x : V ι) := x ⬝ᵥ (A *ᵥ x)

private lemma scale (A : Mat ι) (a : ℝ) (x : V ι) : q A (a • x) = a ^ 2 * q A x := by
  simp only [q, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

private lemma pencil (A B : Mat ι) (a : ℝ) (x : V ι) :
    q (A + a • B) x = q A x + a * q B x := by
  simp only [q, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

private lemma mixed (A : Mat ι) (u v : V ι) (s : ℝ) :
    q A (u + s • v) = q A u + s * ((u ⬝ᵥ A *ᵥ v) + (v ⬝ᵥ A *ᵥ u)) + s ^ 2 * q A v := by
  simp only [q, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]; ring

private lemma psd (A : Mat ι) (ha : A.IsSymm) : A.PosSemidef ↔ ∀ x, 0 ≤ q A x := by
  simp [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm, ha, q]

private lemma null_iff (A : Mat ι) (ha : A.PosSemidef) (x : V ι) : q A x = 0 ↔ A *ᵥ x = 0 := by
  simpa [q] using (ha.dotProduct_mulVec_zero_iff (x := x))

private lemma normalized (M N : Mat ι) (hnull : ∀ x, q N x = 0 → 0 ≤ q M x) (u v : V ι)
    (hu : q N u = 1) (hv : q N v = -1) : 0 ≤ q M u + q M v := by
  let b := ((u ⬝ᵥ N *ᵥ v) + (v ⬝ᵥ N *ᵥ u)) / 2
  let s := b + Real.sqrt (1 + b ^ 2)
  have root : 1 + 2 * b * s - s ^ 2 = 0 := by
    dsimp only [s]; nlinarith [Real.sq_sqrt (show 0 ≤ 1 + b ^ 2 by positivity)]
  have cross : (u ⬝ᵥ N *ᵥ v) + (v ⬝ᵥ N *ᵥ u) = 2 * b := by dsimp [b]; ring
  -- Both combinations are null for N; adding their M-forms cancels the mixed terms.
  have h₁ := hnull (u + s • v) (by rw [mixed, hu, hv, cross]; linarith [root])
  have h₂ := hnull (v + (-s) • u) (by rw [mixed, hu, hv, add_comm (v ⬝ᵥ N *ᵥ u), cross];
                                       nlinarith [root])
  rw [mixed] at h₁ h₂
  have e : 0 ≤ (1 + s ^ 2) * (q M u + q M v) := by linarith only [h₁, h₂]
  exact nonneg_of_mul_nonneg_right e (by positivity : 0 < 1 + s ^ 2)

private lemma ratio_le (M N : Mat ι) (h : ∀ x, q N x = 0 → 0 ≤ q M x) (u v : V ι)
    (hu : 0 < q N u) (hv : q N v < 0) : -(q M u) / q N u ≤ -(q M v) / q N v := by
  let r := Real.sqrt (q N u); let s := Real.sqrt (-q N v)
  have hr : 0 < r := Real.sqrt_pos.mpr hu
  have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hv)
  have er : r ^ 2 = q N u := Real.sq_sqrt hu.le
  have es : s ^ 2 = -q N v := Real.sq_sqrt (neg_nonneg.mpr hv.le)
  have mu : q N (r⁻¹ • u) = 1 := by
    rw [scale, ← er, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]
  have mv : q N (s⁻¹ • v) = -1 := by
    rw [scale, show q N v = -s ^ 2 by linarith [es], inv_pow, mul_neg,
      inv_mul_cancel₀ (pow_ne_zero _ hs.ne')]
  have e := normalized M N h _ _ mu mv
  rw [scale, scale, inv_pow, inv_pow, er, es] at e
  rw [neg_div, neg_div, neg_le_neg_iff]; apply sub_nonneg.mp
  simpa [div_eq_mul_inv, mul_comm, sub_eq_add_neg] using e

private lemma indefinite (M N : Mat ι) (hM : M.IsSymm) (hN : N.IsSymm)
    (h : ∀ x, q N x = 0 → 0 ≤ q M x) (hp : ∃ x, 0 < q N x) (hn : ∃ x, q N x < 0) :
    ∃ a : ℝ, (M + a • N).PosSemidef := by
  let L := {r : ℝ | ∃ x, 0 < q N x ∧ r = -(q M x) / q N x}
  obtain ⟨u, hu⟩ := hp; obtain ⟨v, hv⟩ := hn
  have nonempty : L.Nonempty := ⟨_, u, hu, rfl⟩
  have bound (w) (hw : q N w < 0) : ∀ r ∈ L, r ≤ -(q M w) / q N w :=
    fun _ ⟨z, hz, eq⟩ ↦ eq ▸ ratio_le M N h z w hz hw
  refine ⟨sSup L, (psd _ (hM.add (hN.smul _))).mpr ?_⟩
  intro x; rw [pencil]; rcases lt_trichotomy (q N x) 0 with hx | hx | hx
  · have := (le_div_iff_of_neg hx).mp (csSup_le nonempty (bound x hx)); linarith
  · simpa [hx] using h x hx
  · have := (div_le_iff₀ hx).mp (le_csSup (show BddAbove L from ⟨_, bound v hv⟩)
        (show -(q M x) / q N x ∈ L from ⟨x, hx, rfl⟩)); linarith

private lemma qcont (A : Mat ι) : Continuous (q A) := by
  change Continuous (fun x : V ι ↦ ∑ i, x i * ∑ j, A i j * x j); fun_prop

private lemma remove_kernel (A : Mat ι) (hA : A.IsSymm) (k y : V ι) (hk : A *ᵥ k = 0) :
    q A (k + y) = q A y := by
  have sym := dotProduct_transpose_mulVec A k y
  rw [hA.eq, hk, dotProduct_zero] at sym
  simp [q, mulVec_add, hk, add_dotProduct, sym]

private lemma semipos (M N : Mat ι) (hM : M.IsSymm) (pn : N.PosSemidef)
    (h0 : ∀ x, q N x = 0 → 0 ≤ q M x) (hk : ∀ x, N *ᵥ x = 0 → q M x = 0 → M *ᵥ x = 0) :
    ∃ a : ℝ, 0 < a ∧ (M + a • N).PosSemidef := by
  classical
  let K := M.mulVecLin.ker ⊓ N.mulVecLin.ker
  obtain ⟨S, compl⟩ := K.exists_isCompl
  let F := (Metric.sphere (0 : V ι) 1 ∩ (S : Set (V ι))) ∩ {x | q M x ≤ 0}
  have compact : IsCompact F :=
    ((isCompact_sphere _ _).inter_right S.isClosed_of_finiteDimensional).inter_right
      (isClosed_le (qcont M) continuous_const)
  have valN := (psd N pn.isHermitian.isSymm).mp pn
  -- NS3 excludes every zero of N from this compact part of a complementary unit sphere.
  have strict (x) (hx : x ∈ F) : 0 < q N x := by
    refine (valN x).lt_of_ne' (fun eq ↦ ?_)
    have n0 := (null_iff N pn x).mp eq
    have m0 := hk x n0 (le_antisymm hx.2 (h0 x eq))
    have x0 := Submodule.disjoint_def.mp compl.disjoint x (show x ∈ K from ⟨m0, n0⟩) hx.1.2
    have := hx.1.1; simp [x0] at this
  obtain ⟨a, ha, good⟩ : ∃ a : ℝ, 0 < a ∧ ∀ x ∈ F, 0 ≤ q M x + a * q N x := by
    by_cases hf : F.Nonempty
    · obtain ⟨u, hu, minN⟩ := compact.exists_isMinOn hf (qcont N).continuousOn
      obtain ⟨v, hv, minM⟩ := compact.exists_isMinOn hf (qcont M).continuousOn
      have d := strict u hu; have C : 0 ≤ -(q M v) := neg_nonneg.mpr hv.2
      let a := 1 + -(q M v) / q N u
      have ha : 0 < a := by dsimp [a]; positivity
      refine ⟨a, ha, fun x hx ↦ ?_⟩
      have mul := mul_le_mul_of_nonneg_left (minN hx) ha.le
      have atMin : a * q N u = q N u - q M v := by dsimp [a]; field_simp; ring
      rw [atMin] at mul; have boundM : q M v ≤ q M x := minM hx; linarith only [boundM, mul, d]
    · exact ⟨1, one_pos, fun x hx ↦ (hf ⟨x, hx⟩).elim⟩
  refine ⟨a, ha, (psd _ (hM.add (pn.isHermitian.isSymm.smul _))).mpr ?_⟩
  intro x; rw [pencil]
  have memSup : x ∈ K ⊔ S := by rw [compl.sup_eq_top]; trivial
  obtain ⟨k, hmk, y, hys, rfl⟩ := Submodule.mem_sup.mp memSup
  rw [remove_kernel M hM k y hmk.1, remove_kernel N pn.isHermitian.isSymm k y hmk.2]
  by_cases h : q M y ≤ 0
  · by_cases yz : y = 0
    · simp [yz, q]
    · let t := ‖y‖⁻¹
      have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr yz)
      have hy : t • y ∈ F := by
        refine ⟨⟨?_, S.smul_mem t hys⟩, ?_⟩
        · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr yz)]
        · change q M (t • y) ≤ 0; rw [scale]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h
      have s := good _ hy; rw [scale, scale] at s
      exact nonneg_of_mul_nonneg_right (show 0 ≤ t ^ 2 * (q M y + a * q N y) by linarith only [s])
        (sq_pos_of_pos ht)
  · exact add_nonneg (le_of_not_ge h) (mul_nonneg ha.le (valN y))

private lemma nec (M N : Mat ι) (a : ℝ) (h : (M + a • N).PosSemidef) :
    (∀ x, q N x = 0 → 0 ≤ q M x) ∧ (∀ x, N *ᵥ x = 0 → q M x = 0 → M *ᵥ x = 0) := by
  constructor
  · intro x hx; have r := (psd _ h.isHermitian.isSymm).mp h x; simpa [pencil, hx] using r
  · intro x hn hm
    have en : q N x = 0 := by simp [q, hn]
    have e := (null_iff _ h x).mp (by simp [pencil, hm, en])
    simpa [add_mulVec, smul_mulVec, hn] using e

/-- **A real symmetric pencil has a positive semidefinite member exactly under two conditions.**

Let $M,N$ be real symmetric matrices. There is a real $a$ with $M+aN$ positive semidefinite
if and only if both conditions hold:

* $x^\top Mx\ge0$ for every $x$ with $x^\top Nx=0$;
* $Mx=0$ whenever $Nx=0$ and $x^\top Mx=0$.

The first condition concerns the quadratic null cone; the second concerns the linear kernel.
For a feasible pencil one may choose $a>0$ if $N$ is positive semidefinite and $a<0$ if
$-N$ is positive semidefinite. If $N=0$, these are two separate choices.

Source: T. J. Meijer, K. J. A. Scheres, S. van den Eijnden, T. Holicki, C. W. Scherer
and W. P. M. H. Heemels, *A Unified Non-Strict Finsler Lemma*,
IEEE Control Systems Letters 8 (2024), 1955–1960,
[DOI](https://doi.org/10.1109/LCSYS.2024.3415473), read in
[arXiv:2403.10306v2](https://arxiv.org/pdf/2403.10306v2#page=2), Theorem 1, (NS1)–(NS3),
p. 2; proof in Appendix A, p. 5. The empty-index case is proved here. -/
public theorem exists_posSemidef_iff (M N : Matrix ι ι ℝ) (hM : M.IsSymm) (hN : N.IsSymm) :
    let conditions := (∀ x : ι → ℝ, x ⬝ᵥ (N *ᵥ x) = 0 → 0 ≤ x ⬝ᵥ (M *ᵥ x)) ∧
      (∀ x : ι → ℝ, N *ᵥ x = 0 → x ⬝ᵥ (M *ᵥ x) = 0 → M *ᵥ x = 0)
    ((∃ a : ℝ, (M + a • N).PosSemidef) ↔ conditions) ∧
      (conditions → (N.PosSemidef → ∃ a : ℝ, 0 < a ∧ (M + a • N).PosSemidef) ∧
        ((-N).PosSemidef → ∃ a : ℝ, a < 0 ∧ (M + a • N).PosSemidef)) := by
  dsimp only
  have signed (h0 : ∀ x, q N x = 0 → 0 ≤ q M x)
      (hk : ∀ x, N *ᵥ x = 0 → q M x = 0 → M *ᵥ x = 0) :
      (N.PosSemidef → ∃ a : ℝ, 0 < a ∧ (M + a • N).PosSemidef) ∧
        ((-N).PosSemidef → ∃ a : ℝ, a < 0 ∧ (M + a • N).PosSemidef) := by
    constructor
    · exact fun pn ↦ semipos M N hM pn h0 hk
    · intro nn
      obtain ⟨a, ha, e⟩ := semipos M (-N) hM nn (by simpa [q, neg_mulVec] using h0)
        (by simpa [neg_mulVec] using hk)
      exact ⟨-a, neg_lt_zero.mpr ha, by simpa [neg_smul, smul_neg] using e⟩
  refine ⟨⟨fun ⟨a, ha⟩ ↦ nec M N a ha, ?_⟩, fun ⟨h0, hk⟩ ↦ signed h0 hk⟩
  rintro ⟨h0, hk⟩
  by_cases pn : N.PosSemidef
  · obtain ⟨a, _, e⟩ := (signed h0 hk).1 pn; exact ⟨a, e⟩
  by_cases nn : (-N).PosSemidef
  · obtain ⟨a, _, e⟩ := (signed h0 hk).2 nn; exact ⟨a, e⟩
  apply indefinite M N hM hN h0
  · by_contra! nope; apply nn; apply (psd _ hN.neg).mpr; intro x; simpa [q, neg_mulVec] using nope x
  · by_contra! nope; exact pn ((psd _ hN).mpr nope)

end Matrix.NonStrictFinsler
