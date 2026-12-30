/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Ensemble
import Mathlib.Analysis.Matrix.PosDef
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

/-- Positive spectral coordinates, indexed without padding. -/
private abbrev active (l : d → ℝ) := {i // l i ≠ 0}
/-- Positive square-root eigenvalues included in the full coordinate space. -/
private def roots (l : d → ℝ) : Matrix d (active l) ℂ :=
  of fun i j ↦ if i = j.val then (Real.sqrt (l i) : ℂ) else 0
private lemma roots_gram (l : d → ℝ) (hl : ∀ i, 0 ≤ l i) :
    roots l * (roots l)ᴴ = diagonal (fun i ↦ (l i : ℂ)) := by
  classical
  ext i j; by_cases hi : l i ≠ 0
  · let a : active l := ⟨i, hi⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single a _ (by simp)]
    · by_cases e : i = j
      · subst j; simp [roots, a, ← Complex.ofReal_mul, Real.mul_self_sqrt (hl i)]
      · simp [roots, a, e, Ne.symm e]
    · intro b _ hn; have ne : i ≠ b.val := fun e ↦ hn (Subtype.ext e.symm); simp [roots, ne]
  · have z : l i = 0 := not_not.mp hi
    rw [Matrix.mul_apply, Finset.sum_eq_zero (fun a _ ↦ ?_)]; swap
    · have ne : i ≠ a.val := by rintro rfl; exact a.property z
      simp [roots, ne]
    by_cases e : i = j
    · subst j; simp [z]
    · simp [e]

private lemma support_factor (ρ : MState d) :
    ∃ (r : Type) (_ : Fintype r) (_ : DecidableEq r) (V : Matrix r d ℂ),
      Fintype.card r = ρ.m.rank ∧ Vᴴ * V = ρ.m ∧ Function.Surjective V.mulVec := by
  classical
  let l := ρ.Hermitian.eigenvalues; let U := ρ.Hermitian.eigenvectorUnitary.val
  let V := (U * roots l)ᴴ
  have cg : Fintype.card (active l) = ρ.m.rank := ρ.Hermitian.rank_eq_card_non_zero_eigs.symm
  have gram : Vᴴ * V = ρ.m := by
    dsimp only [V]; rw [conjTranspose_conjTranspose, conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (roots l) (roots l)ᴴ, roots_gram l ρ.eigenvalue_nonneg,
      ← Matrix.mul_assoc]; exact ρ.Hermitian.spectral_theorem.symm
  refine ⟨active l, inferInstance, inferInstance, V, cg, gram, ?_⟩
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
  rw [← Matrix.rank_conjTranspose_mul_self V, gram, cg]


/-- Real coordinates for the Hermitian two-by-two block on two support indices. -/
private def block (u v : r) (x : Fin 4 → ℝ) : Matrix r r ℂ := of fun i j ↦
  if i = u then
    (if j = u then (x 0 : ℂ) else if j = v then (x 2 : ℂ) + Complex.I * (x 3 : ℂ) else 0)
  else if i = v then
    (if j = u then (x 2 : ℂ) - Complex.I * (x 3 : ℂ) else if j = v then (x 1 : ℂ) else 0)
  else 0
omit [Fintype r] in
private lemma block_herm (u v : r) (x : Fin 4 → ℝ) : (block u v x).IsHermitian := by
  ext i j; by_cases iu : i = u <;> by_cases iv : i = v <;>
    by_cases ju : j = u <;> by_cases jv : j = v <;>
    simp_all [block, conjTranspose_apply, RCLike.star_def]; ring
omit [Fintype r] in
private lemma block_ne (u v : r) (ne : u ≠ v) (x : Fin 4 → ℝ) (hx : x ≠ 0) : block u v x ≠ 0 := by
  intro z; apply hx; funext i
  have h₀ := congrArg Complex.re (congrFun₂ z u u); have h₁ := congrArg Complex.re (congrFun₂ z v v)
  have h₂ := congrArg Complex.re (congrFun₂ z u v); have h₃ := congrArg Complex.im (congrFun₂ z u v)
  simp [block, Ne.symm ne] at h₀ h₁ h₂ h₃; fin_cases i <;> simp_all
omit [Fintype r] in
private def blockMap (u v : r) : (Fin 4 → ℝ) →ₗ[ℝ] Matrix r r ℂ where
  toFun := block u v
  map_add' x y := by
    ext i j
    simp only [block, of_apply, Matrix.add_apply, Pi.add_apply, Complex.ofReal_add]
    split_ifs <;> (first | rfl | ring)
  map_smul' a x := by
    ext i j
    simp only [block, of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul, Complex.ofReal_mul, RingHom.id_apply]
    split_ifs <;> ring
omit [DecidableEq d] [DecidableEq r] in
private lemma invisible (V : Matrix r d ℂ) (hr : 2 ≤ Fintype.card r) (hd : Fintype.card d ≤ 3) :
    ∃ H : Matrix r r ℂ, H.IsHermitian ∧ H ≠ 0 ∧ ∀ i, (Vᴴ * H * V) i i = 0 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 2) (β := r) (by simpa using hr)
  let u := e 0; let v := e 1; have ne : u ≠ v := e.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (d → ℝ) := {
    toFun := fun x i ↦ ((Vᴴ * blockMap u v x * V) i i).re
    map_add' := by intro x y; ext i; simp [Matrix.mul_add, Matrix.add_mul]
    map_smul' := by intro a x; ext i; simp [Matrix.mul_smul, Matrix.smul_mul, Complex.real_smul] }
  have noninj : ¬ Function.Injective L := by
    intro hj; have h := LinearMap.finrank_le_finrank_of_injective hj
    simp only [Module.finrank_pi, Fintype.card_fin] at h; omega
  obtain ⟨a, b, eq, neab⟩ := Function.not_injective_iff.mp noninj
  let x := a - b; have hx : x ≠ 0 := sub_ne_zero.mpr neab
  have z : L x = 0 := by rw [show x = a - b from rfl, map_sub, eq, sub_self]
  let H := block u v x; have herm := block_herm u v x
  refine ⟨H, herm, block_ne u v ne x hx, fun i ↦ ?_⟩
  have h := (isHermitian_conjTranspose_mul_mul V herm).coe_re_apply_self i
  have dr : ((Vᴴ * H * V) i i).re = 0 := by
    simpa only [L, H, x, blockMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      using congrFun z i
  change ((((Vᴴ * H * V) i i).re : ℂ)) = (Vᴴ * H * V) i i at h; rw [← h, dr]; rfl

omit [DecidableEq d] [DecidableEq r] in
private lemma nonsign (V : Matrix r d ℂ) (sur : Function.Surjective V.mulVec) (H : Matrix r r ℂ)
    (nz : H ≠ 0) (hz : ∀ i, (Vᴴ * H * V) i i = 0) : ¬ H.PosSemidef := by
  classical
  intro h; have g := h.conjTranspose_mul_mul_same V
  have z := g.trace_eq_zero_iff.mp
    (show (Vᴴ * H * V).trace = 0 by simp [Matrix.trace, diag_apply, hz])
  choose col hc using fun i : r ↦ sur (Pi.single i 1); let R : Matrix d r ℂ := of fun j i ↦ col i j
  have vr : V * R = 1 := by
    ext i j; exact (congrFun (hc j) i).trans (by simp [Pi.single_apply, Matrix.one_apply])
  have hrv : Rᴴ * Vᴴ = 1 := by rw [← conjTranspose_mul, vr, conjTranspose_one]
  apply nz; have eq := congrArg (fun Z ↦ Rᴴ * Z * R) z
  change Rᴴ * (Vᴴ * H * V) * R = Rᴴ * 0 * R at eq
  rw [← Matrix.mul_assoc Rᴴ (Vᴴ * H) V, ← Matrix.mul_assoc Rᴴ Vᴴ H, hrv,
    Matrix.one_mul, Matrix.mul_assoc, vr, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at eq
  exact eq

/-- Diagonal matrix of a real-valued family in spectral coordinates. -/
private abbrev rd (l : r → ℝ) : Matrix r r ℂ := diagonal fun i ↦ (l i : ℂ)
private lemma endpoint (H : Matrix r r ℂ) (hh : H.IsHermitian) (k : r) (s : ℝ)
    (hs : s = hh.eigenvalues k) (nz : s ≠ 0) (le : ∀ j, 0 ≤ 1 - hh.eigenvalues j / s) :
    let K := (1 : Matrix r r ℂ) - s⁻¹ • H
    K.PosSemidef ∧ K.rank < Fintype.card r := by
  intro K; let U := hh.eigenvectorUnitary.val; let l := hh.eigenvalues
  have dec : H = U * rd l * Uᴴ := hh.spectral_theorem
  have id : U * (1 : Matrix r r ℂ) * Uᴴ = 1 := by
    rw [Matrix.mul_one]; exact mem_unitaryGroup_iff.mp hh.eigenvectorUnitary.2
  let D := rd (fun i ↦ 1 - l i / s)
  have e : D = 1 - s⁻¹ • rd l := by
    ext i j; by_cases ij : i = j <;> simp [D, rd, ij, Complex.real_smul, div_eq_inv_mul]
  have eq : U * D * Uᴴ = K := by
    rw [e, Matrix.mul_sub, Matrix.sub_mul, id, Matrix.mul_smul, Matrix.smul_mul, ← dec]
  have pd : D.PosSemidef := PosSemidef.diagonal (fun i ↦ by
    change (0 : ℂ) ≤ ((1 - l i / s : ℝ) : ℂ); exact_mod_cast le i)
  have drop : D.rank < Fintype.card r := by
    change (diagonal (fun i ↦ ((1 - l i / s : ℝ) : ℂ))).rank < _
    rw [Matrix.rank_diagonal]
    apply Fintype.card_subtype_lt (x := k)
    change ¬ ((1 - hh.eigenvalues k / s : ℝ) : ℂ) ≠ 0; rw [← hs]; simp [nz]
  refine ⟨eq ▸ pd.mul_mul_conjTranspose_same U, ?_⟩
  rw [← eq]; exact ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans_lt drop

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
  obtain ⟨u, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty l
  obtain ⟨v, _, lo⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty l
  have max (i) : l i ≤ l u := hi ▸ Finset.le_sup' l (Finset.mem_univ i)
  have min (i) : l v ≤ l i := lo ▸ Finset.inf'_le l (Finset.mem_univ i)
  have hv : l v < 0 := by
    by_contra! c
    exact notp (hh.posSemidef_iff_eigenvalues_nonneg.mpr (fun i ↦ c.trans (min i)))
  have hu : 0 < l u := by
    by_contra! c; apply notm
    let U := hh.eigenvectorUnitary.val
    have eq : H = U * rd l * Uᴴ := hh.spectral_theorem
    have dm : (rd (fun i ↦ -l i)).PosSemidef := PosSemidef.diagonal (fun i ↦ by
      change (0 : ℂ) ≤ ((-l i : ℝ) : ℂ)
      exact_mod_cast neg_nonneg.mpr ((max i).trans c))
    have e : rd (fun i ↦ -l i) = -rd l := by ext i j; by_cases h : i = j <;> simp [rd, h]
    have h := dm.mul_mul_conjTranspose_same U
    rw [e, Matrix.mul_neg, Matrix.neg_mul, ← eq] at h; exact h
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
  have up := endpoint H hh u (l u) rfl hu.ne' (fun j ↦ sub_nonneg.mpr ((div_le_one hu).mpr (max j)))
  have low := endpoint H hh v (l v) rfl hv.ne
    (fun j ↦ sub_nonneg.mpr ((div_le_one_of_neg hv).mpr (min j)))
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
    have pos : 0 < ρ.m.rank := by
      by_contra! zero; have cz : Fintype.card (active ρ.Hermitian.eigenvalues) = 0 := by
        rw [← ρ.Hermitian.rank_eq_card_non_zero_eigs]; omega
      let : IsEmpty (active ρ.Hermitian.eigenvalues) := Fintype.card_eq_zero_iff.mp cz
      have allz : ρ.Hermitian.eigenvalues = 0 := funext fun i ↦ by
        by_contra ne; exact isEmptyElim (⟨i, ne⟩ : active ρ.Hermitian.eigenvalues)
      have eq := ρ.Hermitian.eigenvalues_eq_zero_iff.mp allz
      have tr := ρ.tr'; rw [eq, trace_zero] at tr; exact zero_ne_one tr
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
