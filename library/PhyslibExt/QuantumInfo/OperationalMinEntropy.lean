/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Channels.CPTP
import QuantumInfo.ForMathlib.HermitianMat.Proj
import MathlibExt.Analysis.Convex.ConicDuality

/-!
# The operational value of conditional min-entropy

## i. The two optimizations

The domination problem minimizes the trace of a positive operator on Bob, not of a normalized
state. The recovery problem maximizes the overlap with a normalized maximally entangled ket when
only Bob may act. The target of Bob's channel is a copy of Alice's space.

## ii. Duality and normalization

Partial trace is adjoint to tensoring with the identity. Its positive unit fiber is compact and
contains a strictly positive matrix. In the output–input Choi convention the optimizer in that
fiber is the full transpose of the recovery channel's Choi matrix.
-/

noncomputable section
open Matrix Set
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace
namespace PhyslibExt.QuantumInfo.OperationalMinEntropy

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
/-- Hermitian operators as a real Hilbert space, with the trace inner product. -/
private abbrev H (n : Type*) := HermitianMat n ℂ
/-- The positive cone, using self-duality with respect to the trace pairing. -/
private def cone (n : Type*) [Fintype n] [DecidableEq n] : ProperCone ℝ (H n) :=
  ProperCone.innerDual {X : H n | 0 ≤ X}
private lemma mem_cone (X : H A) : X ∈ cone A ↔ 0 ≤ X :=
  .trans (forall₂_congr fun Y _ ↦ by rw [real_inner_comm]; rfl)
    (HermitianMat.nonneg_iff_inner_nonneg X).symm
private lemma dual_cone (X : H A) : X ∈ ProperCone.innerDual (cone A : Set (H A)) ↔ 0 ≤ X := by
  have eq : (cone A : Set (H A)) = {Y | 0 ≤ Y} := Set.ext fun y ↦ mem_cone y
  rw [eq]; exact mem_cone X
/-- Partial trace over Alice as a real linear map. -/
private def L (A B : Type*) [Fintype A] : H (A × B) →ₗ[ℝ] H B where
  toFun X := X.traceLeft
  map_add' := HermitianMat.traceLeft_add
  map_smul' := by intro r X; exact X.traceLeft_smul r
/-- Tensor an operator on Bob with the identity on Alice. -/
private abbrev lift (A : Type*) [DecidableEq A] (Y : H B) : H (A × B) :=
  HermitianMat.kronecker (1 : H A) Y
omit [DecidableEq B] in
private lemma adj (Y : H B) : (L A B).adjoint Y = lift A Y := by
  apply ext_inner_left ℝ; intro X; rw [LinearMap.adjoint_inner_right]
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]; apply congrArg Complex.re
  exact (Matrix.trace_mul_one_kron_right X.mat Y.mat).symm

omit [Fintype A] [Fintype B] [DecidableEq B] in
private lemma unlift_pos [Nonempty A] (Y : H B) (h : 0 ≤ lift A Y) : 0 ≤ Y := by
  let a : A := Classical.choice inferInstance
  have p := (HermitianMat.zero_le_iff.mp h).submatrix (fun j ↦ (a, j))
  apply HermitianMat.zero_le_iff.mpr; convert p using 1; ext i j; simp [lift, kroneckerMap_apply]
private lemma strict_point [Nonempty A] :
    ∃ X ∈ interior (cone (A × B) : Set (H (A × B))), L A B X = 1 := by
  let t := (Fintype.card A : ℝ)⁻¹; have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨t • 1, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨t, ht, ?_⟩), ?_⟩
  · intro Z hz; apply (mem_cone Z).2; simpa using (HermitianMat.ball_subset_Icc _ _ hz).1
  · change (t • (1 : H (A × B))).traceLeft = 1
    rw [← HermitianMat.kronecker_one_one, HermitianMat.traceLeft_smul,
      HermitianMat.traceLeft_kron, smul_smul]
    simp [t]

/-- Positive operators whose marginal on Bob is the identity. -/
private def fiber (A B : Type*) [Fintype A] [DecidableEq B] :=
  {X : H (A × B) | 0 ≤ X ∧ X.traceLeft = 1}
omit [DecidableEq A] [Fintype B] in
private lemma compact_fiber [Finite B] : IsCompact (fiber A B) := by
  classical
  let := Fintype.ofFinite B
  let t : ℝ := Fintype.card B
  have tf : ∀ X ∈ fiber A B, X.trace = t := by
    intro X h; rw [← X.traceLeft_trace, h.2]; simp [t]
  have eq : fiber A B = Icc 0 (t • (1 : H (A × B))) ∩ {X | L A B X = 1} := by
    ext X; constructor
    · intro h; refine ⟨⟨h.1, ?_⟩, h.2⟩; simpa only [tf X h] using HermitianMat.le_trace_smul_one h.1
    · rintro ⟨⟨hp, _⟩, eq⟩; exact ⟨hp, eq⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq (L A B).continuous_of_finiteDimensional
    continuous_const)

private lemma dual_pair [Nonempty A] (ρ : MState (A × B)) :
    ∃ (X : H (A × B)) (σ : H B), X ∈ fiber A B ∧ 0 ≤ σ ∧ ρ.M ≤ lift A σ ∧
      inner ℝ ρ.M X = σ.trace ∧ (∀ Z ∈ fiber A B, inner ℝ ρ.M Z ≤ σ.trace) ∧
      ∀ Y : H B, ρ.M ≤ lift A Y → σ.trace ≤ Y.trace := by
  let C := cone (A × B); let T := L A B; let f (X : H (A × B)) := inner ℝ ρ.M X
  obtain ⟨X₀, hint, h0⟩ := strict_point (A := A) (B := B)
  have hf : X₀ ∈ fiber A B := ⟨(mem_cone _).1 (interior_subset hint), h0⟩
  obtain ⟨X, hX, hbest⟩ := compact_fiber.exists_isMaxOn ⟨_, hf⟩
    (continuous_const.inner continuous_id).continuousOn (f := f)
  let p := f X; let P : Set (H (A × B)) := {Z | Z ∈ C ∧ T Z = 1}
  have pset : P = fiber A B := by ext Z; exact and_congr_left fun _ ↦ mem_cone Z
  obtain ⟨weak, strong⟩ :=
    MathlibExt.Analysis.Convex.ConicDuality.conic_weak_and_strong_duality C T
      (1 : H B) (-ρ.M)
  have glb : IsGLB ((fun Z ↦ inner ℝ (-ρ.M) Z) '' P) (-p) := by
    apply IsLeast.isGLB; refine ⟨⟨X, pset.symm ▸ hX, by simp [p, f]⟩, ?_⟩
    rintro z ⟨Z, hZ, rfl⟩; rw [pset] at hZ; simpa [p, f] using neg_le_neg (hbest hZ)
  obtain ⟨⟨y, hy, hyval⟩, _⟩ := strong (-p) glb ⟨X₀, hint, h0⟩
  have get (v : H B) : -ρ.M - T.adjoint (-v) ∈ ProperCone.innerDual (C : Set (H (A × B))) ↔
      ρ.M ≤ lift A v := by
    rw [dual_cone, LinearMap.map_neg, adj]; have e : -ρ.M - -lift A v = lift A v - ρ.M := by abel
    rw [e, sub_nonneg]
  let σ := -y
  have hσ : ρ.M ≤ lift A σ := (get σ).mp (by dsimp only [σ]; rw [neg_neg]; exact hy)
  have val : σ.trace = p := by
    change inner ℝ 1 y = -p at hyval; rw [HermitianMat.one_inner] at hyval; simp [σ, hyval]
  refine ⟨X, σ, hX, unlift_pos _ (ρ.nonneg.trans hσ), hσ, val.symm, fun Z hZ ↦ ?_, fun Y hY ↦ ?_⟩
  · rw [val]; exact hbest hZ
  · have w := weak X (show X ∈ P from pset.symm ▸ hX) (-Y) ((get Y).mpr hY)
    rw [HermitianMat.one_inner, HermitianMat.trace_neg, HermitianMat.inner_neg_left] at w
    rw [val]; exact neg_le_neg_iff.mp w

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
private lemma transpose_left (X : Matrix (A × B) (A × B) ℂ) : Xᵀ.traceLeft = X.traceLeftᵀ := by
  ext i j; rfl
omit [DecidableEq A] in
private lemma choi_fiber (Λ : CPTPMap B A) :
    (⟨Λ.choiᵀ, Λ.choi_PSD_of_CPTP.transpose.1⟩ : H (A × B)) ∈ fiber A B := by
  classical
  refine ⟨HermitianMat.zero_le_iff.mpr Λ.choi_PSD_of_CPTP.transpose, ?_⟩
  apply HermitianMat.ext; change Λ.choiᵀ.traceLeft = 1
  rw [transpose_left, Λ.map.IsTracePreserving_iff_trace_choi.mp Λ.TP, transpose_one]
omit [DecidableEq A] in
private lemma of_fiber (X : H (A × B)) (h : X ∈ fiber A B) :
    ∃ Λ : CPTPMap B A, Λ.choiᵀ = X.mat := by
  classical
  have tp : X.matᵀ.traceLeft = 1 := by
    rw [transpose_left, show X.mat.traceLeft = 1 from congrArg HermitianMat.mat h.2,
      transpose_one]
  let Λ := CPTPMap.CPTP_of_choi_PSD_Tr (HermitianMat.zero_le_iff.mp h.1).transpose tp
  exact ⟨Λ, by rw [show Λ.choi = X.matᵀ from CPTPMap.choi_of_CPTP_of_choi _]; rfl⟩
/-- Overlap with the normalized maximally entangled ket after Bob's channel. -/
private abbrev overlap [Nonempty A] (ρ : MState (A × B)) (Λ : CPTPMap B A) : ℝ :=
  ((((CPTPMap.id : CPTPMap A A).prod Λ) ρ).m * (MState.pure (Ket.MES A)).m).trace.re
private lemma mes_entry [Nonempty A] (i j k l : A) : (MState.pure (Ket.MES A)).m (i, j) (k, l) =
    if i = j ∧ k = l then (Fintype.card A : ℂ)⁻¹ else 0 := by
  rw [MState.pure_apply]; simp only [Ket.MES, Ket.apply]
  split_ifs <;> simp_all [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]
private lemma out_diag (ρ : MState (A × B)) (Λ : CPTPMap B A) (a b : A) :
    (((CPTPMap.id : CPTPMap A A).prod Λ) ρ).m (a, a) (b, b) =
    ∑ i : B, ∑ j : B, ρ.m (a, i) (b, j) * Λ.choi (a, i) (b, j) := by
  change (MatrixMap.kron (MatrixMap.id A ℂ) Λ.map ρ.m) (a, a) (b, b) = _
  rw [MatrixMap.kron_def]; simp [MatrixMap.id, Matrix.single, MatrixMap.choi_matrix, CPTPMap.choi,
    ite_and, mul_comm]
private lemma pairing [Nonempty A] (ρ : MState (A × B)) (Λ : CPTPMap B A) :
    (ρ.m * Λ.choiᵀ).trace.re = Fintype.card A * overlap ρ Λ := by
  have eq : (ρ.m * Λ.choiᵀ).trace = (Fintype.card A : ℝ) *
      ((((CPTPMap.id : CPTPMap A A).prod Λ) ρ).m * (MState.pure (Ket.MES A)).m).trace := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, mes_entry,
      ite_and, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero, out_diag, transpose_apply, ← Finset.sum_mul]
    rw [mul_comm, Complex.ofReal_natCast, inv_mul_cancel_right₀ (by simp)]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [eq, Complex.re_ofReal_mul]

/-- **Traces of dominating operators on Bob.** The positive operator $\sigma_B$ need not have unit
trace: its trace is the quantity minimized, subject to $I_A\otimes\sigma_B\ge\rho_{AB}$.

Source: R. König, R. Renner and C. Schaffner, *The operational meaning of min- and max-entropy*,
IEEE Trans. Inf. Theory 55, no. 9 (2009), 4337–4347,
[DOI](https://doi.org/10.1109/TIT.2009.2025545), read
in [arXiv:0807.1338v2, Lemma 4 (29), p. 8](https://arxiv.org/pdf/0807.1338v2#page=8). -/
@[expose] public def dominationTraces (ρ : MState (A × B)) : Set ℝ :=
  {t | ∃ σ : HermitianMat B ℂ,
    0 ≤ σ ∧ ρ.M ≤ HermitianMat.kronecker (1 : HermitianMat A ℂ) σ ∧ t = σ.trace}

/-- **Recoverable maximally entangled overlaps.** Only Bob applies a channel, whose output is a
copy of Alice's space. The objective is the trace against the normalized maximally entangled
projector, or equivalently the squared fidelity with that pure state.

Source: R. König, R. Renner and C. Schaffner, *The operational meaning of min- and max-entropy*,
IEEE Trans. Inf. Theory 55, no. 9 (2009), 4337–4347,
[DOI](https://doi.org/10.1109/TIT.2009.2025545), read
in [arXiv:0807.1338v2, Theorem 2, p. 9](https://arxiv.org/pdf/0807.1338v2#page=9). -/
@[expose] public def recoveryOverlaps [Nonempty A] (ρ : MState (A × B)) : Set ℝ :=
  {t | ∃ Λ : CPTPMap B A,
    t = ((((CPTPMap.id : CPTPMap A A).prod Λ) ρ).m * (MState.pure (Ket.MES A)).m).trace.re}

/-- **Operational conditional min-entropy, in exponentiated form.** For a finite bipartite state
there is a greatest recoverable overlap $t$. The least trace of a dominating operator on Bob is
$d_A t=2^{-H_{\min}(A|B)}$. Both extrema are attained; no full-rank condition is imposed.

Source: R. König, R. Renner and C. Schaffner, *The operational meaning of min- and max-entropy*,
IEEE Trans. Inf. Theory 55, no. 9 (2009), 4337–4347,
[DOI](https://doi.org/10.1109/TIT.2009.2025545), read
in [arXiv:0807.1338v2, Theorem 2 (32)–(33), p. 9](https://arxiv.org/pdf/0807.1338v2#page=9);
see also Definition 1 (3), p. 2, and Lemma 4 (29), p. 8. -/
public theorem exists_optimal_recovery [Nonempty A] (ρ : MState (A × B)) :
    ∃ t : ℝ, IsLeast (dominationTraces ρ) (Fintype.card A * t) ∧
      IsGreatest (recoveryOverlaps ρ) t := by
  obtain ⟨X, σ, hX, hσ, dom, val, upper, lower⟩ := dual_pair ρ
  obtain ⟨Λ, hΛ⟩ := of_fiber X hX
  have eq : σ.trace = Fintype.card A * overlap ρ Λ := by
    rw [← val, HermitianMat.inner_eq_re_trace, ← hΛ]; exact pairing ρ Λ
  refine ⟨overlap ρ Λ, ⟨⟨σ, hσ, dom, eq.symm⟩, ?_⟩, ⟨⟨Λ, rfl⟩, ?_⟩⟩
  · rintro _ ⟨Y, _, hY, rfl⟩; rw [← eq]; exact lower Y hY
  · rintro _ ⟨Γ, rfl⟩; have le := upper _ (choi_fiber Γ)
    change (ρ.m * Γ.choiᵀ).trace.re ≤ σ.trace at le
    rw [pairing, eq] at le; exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp le

end PhyslibExt.QuantumInfo.OperationalMinEntropy
