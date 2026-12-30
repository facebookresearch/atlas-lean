/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Ensemble
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Pure ensembles with a prescribed diagonal

## i. Splitting on the support

A density state of rank at least two on at most three basis labels admits a nonzero Hermitian
perturbation on its support that preserves each diagonal entry. Moving to the two singular
endpoints of the resulting segment reduces the rank on both sides.

## ii. The four-coordinate obstruction

A two-dimensional range can contain no vector with constant nonzero coordinate modulus,
even though the normalized Gram matrix defining the state has constant diagonal.
-/

noncomputable section
open Matrix Ensemble Set
open scoped Matrix MatrixOrder ComplexOrder
namespace PhyslibExt.QuantumInfo.FixedDiagonalEnsemble

variable {d r : Type} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]

/-- **Fixed-diagonal pure ensemble.** A finite ensemble mixes to the given density state,
and every member has exactly that state's computational-basis diagonal, including labels
of weight zero.

Source: B. Regula, L. Lami and A. Streltsov, *Non-asymptotic assisted distillation of
quantum coherence*, Phys. Rev. A 98 (2018), 052329,
[DOI](https://doi.org/10.1103/PhysRevA.98.052329), read in
[arXiv:1807.04705v2, Cor. 4, p. 4](https://arxiv.org/pdf/1807.04705v2#page=4). -/
@[expose] public def HasFixedDiagonalEnsemble (ρ : MState d) : Prop :=
  ∃ (n : ℕ) (E : PEnsemble d (Fin n)), mix (toMEnsemble E) = ρ ∧
    ∀ i j, (MState.pure (E.states i)).m j j = ρ.m j j

private lemma pack {α : Type} [Fintype α] (ρ : MState d) (E : PEnsemble d α)
    (hm : mix (toMEnsemble E) = ρ) (hd : ∀ i j, (MState.pure (E.states i)).m j j = ρ.m j j) :
    HasFixedDiagonalEnsemble ρ := by
  let e := Fintype.equivFin α
  exact ⟨_, congrPEnsemble e E, (mix_congrPEnsemble_eq_mix e E).trans hm, fun i ↦ hd (e.symm i)⟩

private lemma combine (ρ σ τ : MState d) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (he : ρ.m = a • σ.m + b • τ.m) (hs : σ.m.diag = ρ.m.diag) (ht : τ.m.diag = ρ.m.diag)
    (s : HasFixedDiagonalEnsemble σ) (t : HasFixedDiagonalEnsemble τ) :
    HasFixedDiagonalEnsemble ρ := by
  obtain ⟨k, E, hE, dE⟩ := s; obtain ⟨l, F, hF, dF⟩ := t
  let p : Fin k ⊕ Fin l → ℝ := Sum.elim (fun i ↦ a * (E.distr i : ℝ)) (fun i ↦ b * (F.distr i : ℝ))
  have hp (i) : 0 ≤ p i := by cases i with
    | inl i => exact mul_nonneg ha (E.distr i).2.1
    | inr i => exact mul_nonneg hb (F.distr i).2.1
  have norm : ∑ i, p i = 1 := by simpa [p, Fintype.sum_sum_type, ← Finset.mul_sum] using hab
  let G : PEnsemble d (Fin k ⊕ Fin l) :=
    ⟨Sum.elim E.states F.states, ProbDistribution.mk' p hp norm⟩
  apply pack ρ G
  · apply MState.ext_m; rw [he, ← hE, ← hF, mix_of, mix_of, mix_of]
    change (∑ i, p i • (MState.pure (Sum.elim E.states F.states i)).m) = _
    simp [p, Fintype.sum_sum_type, Finset.smul_sum, mul_smul, toMEnsemble]; rfl
  · intro i j; cases i with
    | inl i => exact (dE i j).trans (congrFun hs j)
    | inr i => exact (dF i j).trans (congrFun ht j)

private lemma support_factor (ρ : MState d) :
    ∃ (r : Type) (_ : Fintype r) (_ : DecidableEq r) (V : Matrix r d ℂ),
      Fintype.card r = ρ.m.rank ∧ Vᴴ * V = ρ.m ∧ Function.Surjective V.mulVec := by
  classical
  let l := ρ.Hermitian.eigenvalues; let U := ρ.Hermitian.eigenvectorUnitary.val
  let V : Matrix {i // l i ≠ 0} d ℂ := of fun a j ↦ (Real.sqrt (l a) : ℂ) * star (U j a)
  have cg : Fintype.card {i // l i ≠ 0} = ρ.m.rank := ρ.Hermitian.rank_eq_card_non_zero_eigs.symm
  have gram : Vᴴ * V = ρ.m := by
    have spec : ρ.m = U * diagonal (fun i ↦ (l i : ℂ)) * Uᴴ := ρ.Hermitian.spectral_theorem
    ext i j; rw [spec, Matrix.mul_apply, Matrix.mul_apply,
      ← Fintype.sum_subtype_add_sum_subtype (fun a ↦ l a ≠ 0),
      Fintype.sum_eq_zero (fun a : {a // ¬ l a ≠ 0} ↦ _) (fun a ↦ by simp [not_not.mp a.2]),
      add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have sq := congrArg Complex.ofReal (Real.mul_self_sqrt (ρ.eigenvalue_nonneg a.val))
    push_cast at sq
    simp [V, l, ← sq]; ring
  refine ⟨_, inferInstance, inferInstance, V, cg, gram, ?_⟩
  rw [Matrix.mulVec_surjective_iff_rank_eq_card, ← Matrix.rank_conjTranspose_mul_self V, gram, cg]

omit [DecidableEq d] [DecidableEq r] in
private lemma invisible (V : Matrix r d ℂ) (hr : 2 ≤ Fintype.card r) (hd : Fintype.card d ≤ 3) :
    ∃ H : Matrix r r ℂ, H.IsHermitian ∧ H ≠ 0 ∧ ∀ i, (Vᴴ * H * V) i i = 0 := by
  let L : Matrix r r ℂ →ₗ[ℂ] (d → ℂ) :=
    diagLinearMap d ℂ ℂ ∘ₗ mulRightLinearMap d ℂ V ∘ₗ mulLeftLinearMap r ℂ Vᴴ
  have dim : Fintype.card d < Fintype.card r * Fintype.card r := by nlinarith
  obtain ⟨X, hX, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker L)
    (LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_matrix] using dim))
  have z i : (Vᴴ * X * V) i i = 0 := congrFun hX i
  have zs i : (Vᴴ * Xᴴ * V) i i = 0 := by
    rw [show Vᴴ * Xᴴ * V = (Vᴴ * X * V)ᴴ by simp [Matrix.mul_assoc], conjTranspose_apply, z,
      star_zero]
  -- One of the two Hermitian parts of a nonzero invisible matrix is nonzero.
  by_cases h : X + Xᴴ = 0
  · refine ⟨Complex.I • X, ?_, smul_ne_zero Complex.I_ne_zero nz, fun i ↦ by simp [z]⟩
    simp [IsHermitian, conjTranspose_smul, eq_neg_of_add_eq_zero_right h]
  · exact ⟨X + Xᴴ, isHermitian_add_transpose_self X, h, fun i ↦ by
      simp [Matrix.mul_add, Matrix.add_mul, z, zs]⟩

omit [DecidableEq d] [DecidableEq r] in
private lemma nonsign (V : Matrix r d ℂ) (sur : Function.Surjective V.mulVec) (H : Matrix r r ℂ)
    (nz : H ≠ 0) (hz : ∀ i, (Vᴴ * H * V) i i = 0) : ¬ H.PosSemidef := by
  classical
  intro h
  have z := (h.conjTranspose_mul_mul_same V).trace_eq_zero_iff.mp (by simp [Matrix.trace, hz])
  obtain ⟨R, vr⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp sur
  have hrv : Rᴴ * Vᴴ = 1 := by rw [← conjTranspose_mul, vr, conjTranspose_one]
  apply nz
  calc H = Rᴴ * Vᴴ * H * (V * R) := by rw [hrv, vr, Matrix.one_mul, Matrix.mul_one]
    _ = Rᴴ * (Vᴴ * H * V) * R := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [z, Matrix.mul_zero, Matrix.zero_mul]

private lemma endpoint (H : Matrix r r ℂ) (hh : H.IsHermitian) (k : r)
    (nz : hh.eigenvalues k ≠ 0) (le : (hh.eigenvalues k)⁻¹ • H ≤ 1) :
    let K := (1 : Matrix r r ℂ) - (hh.eigenvalues k)⁻¹ • H
    K.PosSemidef ∧ K.rank < Fintype.card r := by
  intro K
  refine ⟨Matrix.le_iff.mp le, K.rank_le_card_width.lt_of_ne fun full ↦ ?_⟩
  have unit := Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr full)
  have ker : K *ᵥ hh.eigenvectorBasis k = K *ᵥ 0 := by
    simp [K, Matrix.sub_mulVec, Matrix.smul_mulVec, hh.mulVec_eigenvectorBasis, smul_smul, nz]
  exact hh.eigenvectorBasis.toBasis.ne_zero k
    (by simpa using Matrix.mulVec_injective_of_isUnit unit ker)

private lemma split_state (ρ : MState d) (hd : Fintype.card d ≤ 3) (hr : 1 < ρ.m.rank) :
    ∃ (σ τ : MState d) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ ρ.m = a • σ.m + b • τ.m ∧
      σ.m.diag = ρ.m.diag ∧ τ.m.diag = ρ.m.diag ∧ σ.m.rank < ρ.m.rank ∧ τ.m.rank < ρ.m.rank := by
  classical
  obtain ⟨r, fr, dr, V, card, gram, sur⟩ := support_factor ρ
  have r2 : 2 ≤ Fintype.card r := card.symm ▸ hr
  let : Nonempty r := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨H, hh, nz, zero⟩ := invisible V r2 hd; let l := hh.eigenvalues
  -- A semidefinite invisible direction would have a positive sandwich of trace zero.
  have notp := nonsign V sur H nz zero
  have notm := nonsign V sur (-H) (neg_ne_zero.mpr nz) (fun i ↦ by simp [zero])
  obtain ⟨u, max⟩ := Finite.exists_max l
  obtain ⟨v, min⟩ := Finite.exists_min l
  have hv : l v < 0 := by
    by_contra! c
    exact notp (hh.posSemidef_iff_eigenvalues_nonneg.mpr (fun i ↦ c.trans (min i)))
  have top := (PosSemidef.le_smul_one_of_eigenvalues_iff hh (l u)).mp max
  have hu : 0 < l u := by
    by_contra! c
    have h := (PosSemidef.le_smul_one_of_eigenvalues_iff hh 0).mp fun i ↦ (max i).trans c
    exact notm (by simpa [Matrix.le_iff] using h)
  -- The two singular endpoints keep the original diagonal and bracket the original state.
  let K (s : ℝ) : Matrix r r ℂ := (1 : Matrix r r ℂ) - s⁻¹ • H; let M (s : ℝ) := Vᴴ * K s * V
  have hg s : M s = ρ.m - s⁻¹ • (Vᴴ * H * V) := by
    simp [M, K, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, gram]
  have diag s : (M s).diag = ρ.m.diag := by ext j; simp [hg, diag_apply, zero]
  let state (s : ℝ) (h : (K s).PosSemidef) : MState d := ⟨⟨M s, (h.conjTranspose_mul_mul_same V).1⟩,
    HermitianMat.zero_le_iff.mpr (h.conjTranspose_mul_mul_same V), by
      change (M s).trace.re = 1
      have tr : (M s).trace = ρ.m.trace :=
        congrArg (fun w : d → ℂ ↦ ∑ j, w j) (diag s)
      rw [tr, ρ.tr']; rfl⟩
  have up := endpoint H hh u hu.ne' ((inv_smul_le_iff_of_pos hu).mpr top)
  have low := endpoint H hh v hv.ne ((inv_smul_le_iff_of_neg hv).mpr
    ((PosSemidef.smul_one_le_of_eigenvalues_iff hh (l v)).mp min))
  let a := l u / (l u - l v); let b := -l v / (l u - l v); have dpos : 0 < l u - l v := by linarith
  have ab : a + b = 1 := by dsimp [a, b]; field_simp; ring
  have az : a * (l u)⁻¹ + b * (l v)⁻¹ = 0 := by dsimp [a, b]; field_simp [hu.ne', hv.ne]; ring
  have mixEq : a • M (l u) + b • M (l v) = ρ.m := by
    rw [hg, hg, smul_sub, smul_sub, smul_smul, smul_smul, sub_add_sub_comm,
      ← add_smul, ← add_smul, ab, az, one_smul, zero_smul, sub_zero]
  have rank (s) : (M s).rank ≤ (K s).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  exact ⟨state _ up.1, state _ low.1, a, b, div_nonneg hu.le dpos.le,
    div_nonneg (neg_nonneg.mpr hv.le) dpos.le, ab, mixEq.symm, diag _, diag _,
    (rank _).trans_lt (up.2.trans_eq card), (rank _).trans_lt (low.2.trans_eq card)⟩


/-- **Fixed-diagonal decomposition in dimensions at most three.** Every density state on at
most three computational-basis labels admits a finite pure-state ensemble in which each
member has the same diagonal as the original state. This includes zero diagonal entries.

Source: B. Regula, L. Lami and A. Streltsov, *Non-asymptotic assisted distillation of
quantum coherence*, Phys. Rev. A 98 (2018), 052329,
[DOI](https://doi.org/10.1103/PhysRevA.98.052329), read in
[arXiv:1807.04705v2, Thm. 3 and Cor. 4, p. 4](https://arxiv.org/pdf/1807.04705v2#page=4).
They attribute the correlation-matrix extremality results to [52–54] (not read). -/
public theorem exists_ensemble_of_card_le_three (ρ : MState d) (hd : Fintype.card d ≤ 3) :
    HasFixedDiagonalEnsemble ρ := by
  classical
  induction h : ρ.m.rank using Nat.strong_induction_on generalizing ρ with
  | ind k ih =>
    have pos : 0 < ρ.m.rank := Nat.pos_of_ne_zero fun zero ↦ by
      simpa [zero_rank_eq_zero zero] using ρ.tr'
    by_cases one : ρ.m.rank = 1
    · obtain ⟨ψ, hψ⟩ := (MState.pure_iff_rank_eq_one ρ).mpr one
      rw [hψ]; exact ⟨1, trivial_pEnsemble ψ 0, trivial_pEnsemble_mix ψ _, fun _ _ ↦ rfl⟩
    · obtain ⟨σ, τ, a, b, ha, hb, hab, he, hs, ht, rs, rt⟩ := split_state ρ hd (by omega)
      exact combine ρ σ τ a b ha hb hab he hs ht (ih _ (by omega) σ rfl) (ih _ (by omega) τ rfl)

/-- Matrix of the subnormalized pure-state columns of an ensemble. -/
private def amplitudes {α : Type} [Fintype α] (E : PEnsemble d α) : Matrix d α ℂ :=
  of fun j i ↦ (Real.sqrt (E.distr i : ℝ) : ℂ) * E.states i j
private lemma amplitude_gram {α : Type} [Fintype α] (E : PEnsemble d α) :
    amplitudes E * (amplitudes E)ᴴ = (mix (toMEnsemble E)).m := by
  rw [mix_of]; ext j k; simp only [Matrix.sum_apply, Matrix.smul_apply]
  change (∑ i, amplitudes E j i * star (amplitudes E k i)) =
    ∑ i, (E.distr i : ℝ) • (MState.pure (E.states i)).m j k
  apply Finset.sum_congr rfl; intro i _
  simp only [amplitudes, of_apply, star_mul', MState.pure_apply,
    Complex.real_smul, RCLike.star_def, Complex.conj_ofReal]
  have sq := congrArg Complex.ofReal (Real.sq_sqrt (E.distr i).2.1); push_cast at sq
  linear_combination (E.states i j * (starRingEnd ℂ) (E.states i k)) * sq

/-- Rows are adjoints of two coordinate vectors and two unit superpositions. Any extra
basis labels repeat the first coordinate vector. -/
private def frame (e : Fin 4 ↪ d) : Matrix d (Fin 2) ℂ := of fun j ↦
  if j = e 1 then ![0, 1]
  else if j = e 2 then ![3 / 5, 4 / 5]
  else if j = e 3 then ![3 / 5, -4 * Complex.I / 5] else ![1, 0]
omit [Fintype d] in
private lemma frame_diag (e : Fin 4 ↪ d) (i : d) : (frame e * (frame e)ᴴ) i i = 1 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, frame, of_apply]
  split_ifs <;> norm_num [RCLike.star_def, Complex.I_sq]; ring_nf; norm_num [Complex.I_sq]
private lemma norm_sq (a : ℂ) : Complex.normSq a = a.re ^ 2 + a.im ^ 2 := by
  rw [Complex.normSq_apply]; ring
omit [Fintype d] in
private lemma not_flat (e : Fin 4 ↪ d) (z : Fin 2 → ℂ) (s : ℝ) (hs : 0 < s)
    (hz : ∀ i, Complex.normSq ((frame e *ᵥ z) i) = s) : False := by
  let a := z 0; let b := z 1
  have h (i : Fin 4) := hz (e i)
  have h0 : Complex.normSq a = s := by
    simpa [a, frame, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 0
  have h1 : Complex.normSq b = s := by
    simpa [b, frame, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 1
  have h2 : Complex.normSq ((3 / 5 : ℂ) * a + (4 / 5 : ℂ) * b) = s := by
    simpa [a, b, frame, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 2
  have h3 : Complex.normSq ((3 / 5 : ℂ) * a + (-4 * Complex.I / 5) * b) = s := by
    simpa [a, b, frame, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 3
  rw [norm_sq] at h0 h1 h2 h3
  norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at h2 h3
  -- Flatness on the two superpositions forces both components of the cross term to vanish.
  have re : a.re * b.re + a.im * b.im = 0 := by nlinarith [h0, h1, h2]
  have im : a.re * b.im - a.im * b.re = 0 := by nlinarith [h0, h1, h3]
  have ident : (a.re * b.re + a.im * b.im) ^ 2 + (a.re * b.im - a.im * b.re) ^ 2 =
      (a.re ^ 2 + a.im ^ 2) * (b.re ^ 2 + b.im ^ 2) := by ring
  rw [re, im, h0, h1] at ident; nlinarith [sq_pos_of_pos hs]

omit [DecidableEq d] in
private lemma range_cols {α : Type} [Fintype α] (C : Matrix d r ℂ) (L : Matrix r d ℂ)
    (lc : L * C = 1)
    (X : Matrix d α ℂ) (c : ℝ) (g : X * Xᴴ = c • (C * Cᴴ)) :
    ∀ k, ∃ z : r → ℂ, X.col k = C *ᵥ z := by
  classical
  let P := (1 : Matrix d d ℂ) - C * L
  have kill : P * C = 0 := by simp [P, Matrix.sub_mul, Matrix.mul_assoc, lc]
  have h : (P * X) * (P * X)ᴴ = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X Xᴴ, g,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      kill, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
  have z := Matrix.self_mul_conjTranspose_eq_zero.mp h
  change (1 - C * L) * X = 0 at z
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, Matrix.mul_assoc] at z
  intro k; exact ⟨(L * X).col k, (congrArg (Matrix.col · k) z).trans Matrix.col_mul_eq_mulVec_col⟩

/-- **Obstruction from four dimensions onward.** In every dimension at least four there is
a rank-two density state with the uniform computational-basis diagonal that admits no pure-state
ensemble all of whose members have that same diagonal.

Source: B. Regula, L. Lami and A. Streltsov, *Non-asymptotic assisted distillation of
quantum coherence*, Phys. Rev. A 98 (2018), 052329,
[DOI](https://doi.org/10.1103/PhysRevA.98.052329), read in
[arXiv:1807.04705v2, Thm. 3, p. 4](https://arxiv.org/pdf/1807.04705v2#page=4) and the
[proof of Prop. 7, p. 6](https://arxiv.org/pdf/1807.04705v2#page=6). They cite extremal points
of rank at least two; the explicit rank-two example is proved here. -/
public theorem exists_uniform_diagonal_obstruction (hd : 4 ≤ Fintype.card d) :
    ∃ ρ : MState d, ρ.m.rank = 2 ∧ (∀ i, ρ.m i i = ((Fintype.card d : ℂ)⁻¹)) ∧
      ¬ HasFixedDiagonalEnsemble ρ := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 4) (β := d) (by simpa using hd)
  let C := frame e; let c := (Fintype.card d : ℝ)⁻¹
  have pos : 0 < c := inv_pos.mpr (by exact_mod_cast (show 0 < Fintype.card d by omega))
  have ps : (c • (C * Cᴴ)).PosSemidef := (posSemidef_self_mul_conjTranspose C).smul pos.le
  have diag (i) : (c • (C * Cᴴ)) i i = (c : ℂ) := by
    simp only [Matrix.smul_apply, frame_diag, C, Complex.real_smul, mul_one]
  let ρ : MState d := ⟨⟨_, ps.1⟩, HermitianMat.zero_le_iff.mpr ps, by
    change (∑ i, (c • (C * Cᴴ)) i i).re = 1
    simp [diag, c, show (Fintype.card d : ℝ) ≠ 0 by positivity]⟩
  let L : Matrix (Fin 2) d ℂ :=
    of fun j i ↦ if i = e (Fin.castLE (by decide : 2 ≤ 4) j) then 1 else 0
  have lc : L * C = 1 := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (e (Fin.castLE (by decide : 2 ≤ 4) a)) _ (by simp)]
    · fin_cases a <;> fin_cases b <;> simp [L, C, frame]
    · intro j _ ne; simp [L, ne]
  have rankC : C.rank = 2 := by
    have h := Matrix.rank_mul_le_right L C; rw [lc, Matrix.rank_one, Fintype.card_fin] at h
    exact le_antisymm (C.rank_le_card_width.trans_eq (Fintype.card_fin 2)) h
  have rankρ : ρ.m.rank = 2 := by
    change ((c : ℂ) • (C * Cᴴ)).rank = 2
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast pos.ne')),
      Matrix.rank_self_mul_conjTranspose, rankC]
  refine ⟨ρ, rankρ, fun i ↦ (diag i).trans (by simp [c]), ?_⟩
  rintro ⟨n, E, hm, he⟩
  have g : amplitudes E * (amplitudes E)ᴴ = c • (C * Cᴴ) :=
    (amplitude_gram E).trans (congrArg MState.m hm)
  -- A positive-weight column has constant nonzero modulus on every physical label.
  have positive : ∃ k, 0 < (E.distr k : ℝ) := by
    by_contra! null
    have h := Finset.sum_nonpos (s := Finset.univ) (fun i _ ↦ null i)
    rw [E.distr.normalized] at h; linarith
  obtain ⟨k, hk⟩ := positive
  obtain ⟨z, eq⟩ := range_cols C L lc _ c g k
  apply not_flat e z ((E.distr k : ℝ) * c) (mul_pos hk pos); intro i
  have ket := (he k i).trans (diag i)
  change E.states k i * (starRingEnd ℂ) (E.states k i) = (c : ℂ) at ket
  have kk : Complex.normSq (E.states k i) = c := by
    simpa [Complex.mul_conj] using congrArg Complex.re ket
  rw [← congrFun eq i]; change Complex.normSq ((Real.sqrt (E.distr k : ℝ) : ℂ) * E.states k i) = _
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hk.le, kk]

end PhyslibExt.QuantumInfo.FixedDiagonalEnsemble
