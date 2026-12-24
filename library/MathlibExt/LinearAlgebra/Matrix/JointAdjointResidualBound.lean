/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Uniform comparison of joint residuals with adjoint residuals

A finite family of complex operators admits a uniform bound on its adjoint residuals exactly
when every common eigenline is invariant under every adjoint. The shifts are arbitrary, and
the estimate does not divide by a residual that might vanish.
-/

namespace ContinuousLinearMap

open scoped InnerProduct ComplexConjugate
open Finset Submodule

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

/-- **Squared joint residual.** For a finite operator family $A_k$, shifts $z_k$, and a vector
$x$, this is the sum of $\|A_kx-z_kx\|^2$. Vanishing means every shifted equation holds.

Source: E. Malvetti, F. vom Ende, G. Dirr and T. Schulte-Herbrüggen, *Reachability,
coolability, and stabilizability of open Markovian quantum systems with fast unitary control*,
SIAM J. Control Optim. 63 (2025), no. 1, S53–S81,
[DOI](https://doi.org/10.1137/23M1594467), read in
[arXiv:2308.00561v1](https://arxiv.org/pdf/2308.00561v1#page=14), Lemma 4.5, (4.1)–(4.2),
pp. 14–16. They use shifts given by Rayleigh quotients; the all-shifts residual is defined here. -/
@[expose] public noncomputable def jointResidualSq (A : ι → E →L[ℂ] E) (z : ι → ℂ) (x : E) : ℝ :=
  ∑ k, ‖A k x - z k • x‖ ^ 2

namespace JointResidual

private abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E
private noncomputable abbrev adj [CompleteSpace E] (A : ι → Op E) := fun k => (A k)†
private abbrev bar (z : ι → ℂ) := fun k => conj (z k)
private noncomputable abbrev rq (A : ι → Op E) (x : E) := fun k => inner ℂ x (A k x)

private theorem nonneg (A : ι → Op E) (z : ι → ℂ) (x : E) : 0 ≤ jointResidualSq A z x :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem zero_iff (A : ι → Op E) (z : ι → ℂ) (x : E) :
    jointResidualSq A z x = 0 ↔ ∀ k, A k x = z k • x := by
  simp only [jointResidualSq, sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), mem_univ,
    true_imp_iff, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

private theorem scale (A : ι → Op E) (z : ι → ℂ) (x : E) (r : ℂ) :
    jointResidualSq A z (r • x) = ‖r‖ ^ 2 * jointResidualSq A z x := by
  simp only [jointResidualSq, mul_sum]; apply sum_congr rfl; intro k _
  rw [map_smul, smul_comm (z k) r, ← smul_sub, norm_smul, mul_pow]

private theorem centered (T : Op E) {x : E} (hx : ‖x‖ = 1) (z : ℂ) :
    ‖T x - z • x‖ ^ 2 = ‖T x - (inner ℂ x (T x)) • x‖ ^ 2 + ‖z - inner ℂ x (T x)‖ ^ 2 := by
  let μ := inner ℂ x (T x)
  have ho : inner ℂ x (T x - μ • x) = 0 := by
    simp [μ, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    ((μ - z) • x) (T x - μ • x) (by rw [inner_smul_left, ho, mul_zero])
  rw [sub_smul] at h; rw [show μ • x - z • x + (T x - μ • x) = T x - z • x by abel] at h
  rw [← sub_smul, norm_smul, hx, mul_one, norm_sub_rev μ z] at h
  simpa only [sq] using h.trans (add_comm ..)

private theorem center_le (A : ι → Op E) {x : E} (hx : ‖x‖ = 1) (z : ι → ℂ) :
    jointResidualSq A (rq A x) x ≤ jointResidualSq A z x := by
  apply sum_le_sum; intro k _; rw [centered (A k) hx (z k)]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable [CompleteSpace E]

private theorem defect (T : Op E) (x : E) (z : ℂ) :
    ‖(T†) x - conj z • x‖ ^ 2 - ‖T x - z • x‖ ^ 2 = ‖(T†) x‖ ^ 2 - ‖T x‖ ^ 2 := by
  rw [@norm_sub_sq ℂ, @norm_sub_sq ℂ, inner_smul_right, inner_smul_right, adjoint_inner_left,
    ← inner_conj_symm (T x) x, norm_smul, norm_smul, RCLike.norm_conj]
  simp only [RCLike.mul_re, RCLike.conj_re, RCLike.conj_im]; ring

private theorem joint_defect (A : ι → Op E) (x : E) (z : ι → ℂ) :
    jointResidualSq (adj A) (bar z) x - jointResidualSq A z x =
      ∑ k, (‖((A k)†) x‖ ^ 2 - ‖A k x‖ ^ 2) := by
  rw [jointResidualSq, jointResidualSq, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => defect _ _ _

private abbrev Joint (A : ι → Op E) := {x : E | ∃ z : ι → ℂ, ∀ k, A k x = z k • x}
private abbrev Lines (A : ι → Op E) :=
  ∀ (x : E) (z : ι → ℂ), (∀ k, A k x = z k • x) → ∀ k, ((A k)†) x = conj (z k) • x

-- Work with the span, not a list of eigenlines: repeated joint eigenvalues cause no change.
omit [Fintype ι] in
private theorem reducing (A : ι → Op E) (ha : Lines A) :
    let L := span ℂ (Joint A)
    ∀ k x, x ∈ L → A k x ∈ L ∧ ((A k)†) x ∈ L ∧ A k (((A k)†) x) = ((A k)†) (A k x) := by
  intro L k x hx
  induction hx using Submodule.span_induction with
  | mem x he =>
    obtain ⟨z, hz⟩ := he; have hv : x ∈ L := subset_span ⟨z, hz⟩
    have hd := ha x z hz k
    refine ⟨hz k ▸ L.smul_mem _ hv, hd ▸ L.smul_mem _ hv, ?_⟩
    rw [hd, map_smul, hz, map_smul, hd, smul_comm]
  | zero => simp
  | add x y _ _ ih jh =>
    simp only [map_add]; exact ⟨L.add_mem ih.1 jh.1, L.add_mem ih.2.1 jh.2.1,
      congrArg₂ (· + ·) ih.2.2 jh.2.2⟩
  | smul r x _ ih =>
    simp only [map_smul]; exact ⟨L.smul_mem _ ih.1, L.smul_mem _ ih.2.1, congrArg (r • ·) ih.2.2⟩

private theorem split_energy (T : Op E) (z : ℂ) {L : Submodule ℂ E}
    (h₁ : ∀ x ∈ L, T x ∈ L) (h₂ : ∀ x ∈ L, (T†) x ∈ L) {u w : E} (hu : u ∈ L) (hw : w ∈ Lᗮ) :
    ‖T (u + w) - z • (u + w)‖ ^ 2 = ‖T u - z • u‖ ^ 2 + ‖T w - z • w‖ ^ 2 := by
  have htw : T w ∈ Lᗮ := (L.mem_orthogonal _).mpr (fun v hv => by
    rw [← T.adjoint_inner_left]; exact (L.mem_orthogonal _).mp hw _ (h₂ _ hv))
  rw [map_add, smul_add, show T u + T w - (z • u + z • w) = (T u - z • u) + (T w - z • w) by abel]
  have orth := (L.mem_orthogonal _).mp (Lᗮ.sub_mem htw (Lᗮ.smul_mem z hw)) _
    (L.sub_mem (h₁ u hu) (L.smul_mem z hu))
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth

variable [FiniteDimensional ℂ E]

omit [CompleteSpace E] in
private theorem gap (A : ι → Op E) :
    let W := (span ℂ (Joint A))ᗮ
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ W, ∀ z, δ * ‖w‖ ^ 2 ≤ jointResidualSq A z w := by
  classical
  intro W
  let S := Metric.sphere (0 : W) 1
  let f (u : W) := jointResidualSq A (rq A (u : E)) (u : E)
  have hf : Continuous f := by unfold f jointResidualSq rq; fun_prop
  have hS : IsCompact S := isCompact_sphere _ _
  have aux : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ S, δ ≤ f u := by
    by_cases ne : S.Nonempty
    · obtain ⟨u, hu, hmin⟩ := hS.exists_isMinOn ne hf.continuousOn
      refine ⟨f u, lt_of_le_of_ne (nonneg ..) ?_, isMinOn_iff.mp hmin⟩
      intro hz; have he := (zero_iff A _ (u : E)).mp hz.symm
      have hm : (u : E) ∈ span ℂ (Joint A) := subset_span ⟨_, he⟩
      have horth := ((span ℂ (Joint A)).mem_orthogonal _).mp u.prop _ hm
      have hzero := (inner_self_eq_zero.mp horth)
      have hnorm : ‖(u : E)‖ = 1 := by simpa [S] using hu
      simp [hzero] at hnorm
    · exact ⟨1, one_pos, fun u hu => (ne ⟨u, hu⟩).elim⟩
  obtain ⟨δ, hδ, hd⟩ := aux
  refine ⟨δ, hδ,?_⟩; intro w hw z
  obtain rfl | hn := eq_or_ne w 0
  · simp [jointResidualSq]
  let u : W := (‖w‖⁻¹ : ℂ) • (⟨w, hw⟩ : W)
  have hu : ‖(u : E)‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hn
  have huS : u ∈ S := by simpa [S] using hu
  have hle := (hd u huS).trans (center_le A hu z)
  have hback : (‖w‖ : ℂ) • (u : E) = w := by
    change (‖w‖ : ℂ) • ((‖w‖⁻¹ : ℂ) • w) = w
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hn), one_smul]
  have hsc := scale A z (u : E) (‖w‖ : ℂ)
  rw [hback, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hsc
  rw [hsc, mul_comm δ]; exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

private theorem bound (A : ι → Op E) (ha : Lines A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x z, jointResidualSq (adj A) (bar z) x ≤ C * jointResidualSq A z x := by
  let L := span ℂ (Joint A)
  obtain ⟨δ, hδ, hgap⟩ := gap A
  let B := ∑ k, ‖A k‖ ^ 2
  have hB : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have hC := div_nonneg hB hδ.le
  refine ⟨1 + B / δ, by linarith, ?_⟩; intro x z
  let u := L.starProjection x
  let w := x - u
  have hu : u ∈ L := L.starProjection_apply_mem x
  have hw : w ∈ Lᗮ := L.sub_starProjection_mem_orthogonal x
  have hx : x = u + w := by dsimp [w]; abel
  have red := reducing A ha
  have hsplit (k) (t : ℂ) := split_energy (A k) t (fun y hy => (red k y hy).1)
    (fun y hy => (red k y hy).2.1) hu hw
  have hsplit' (k) (t : ℂ) := split_energy (adj A k) t (fun y hy => (red k y hy).2.1)
    (fun y hy => by simpa [adj] using (red k y hy).1) hu hw
  have hR : jointResidualSq A z x = jointResidualSq A z u + jointResidualSq A z w := by
    rw [hx]; unfold jointResidualSq; simp_rw [hsplit]; exact sum_add_distrib
  have hR' : jointResidualSq (adj A) (bar z) x =
      jointResidualSq (adj A) (bar z) u + jointResidualSq (adj A) (bar z) w := by
    rw [hx]; unfold jointResidualSq; simp_rw [hsplit']; exact sum_add_distrib
  have huEq : jointResidualSq (adj A) (bar z) u = jointResidualSq A z u := by
    apply sub_eq_zero.mp; rw [joint_defect]; apply sum_eq_zero; intro k _
    rw [((A k)†).apply_norm_sq_eq_inner_adjoint_right, (A k).apply_norm_sq_eq_inner_adjoint_right,
      adjoint_adjoint, comp_apply, comp_apply, (red k u hu).2.2, sub_self]
  have hwle : jointResidualSq (adj A) (bar z) w - jointResidualSq A z w ≤ B * ‖w‖ ^ 2 := by
    rw [joint_defect, show B * ‖w‖ ^ 2 = ∑ k, ‖A k‖ ^ 2 * ‖w‖ ^ 2 from sum_mul ..]
    apply sum_le_sum; intro k _; apply (sub_le_self _ (sq_nonneg _)).trans
    rw [← mul_pow]; apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [LinearIsometryEquiv.norm_map] using ((A k)†).le_opNorm w
  have hg : δ * ‖w‖ ^ 2 ≤ jointResidualSq A z x :=
    (hgap w hw z).trans (by rw [hR]; exact le_add_of_nonneg_left (nonneg ..))
  have hmul := mul_le_mul_of_nonneg_left hg hC
  rw [← mul_assoc, div_mul_cancel₀ B hδ.ne'] at hmul
  rw [hR', huEq]; linarith only [hwle, hmul, hR]

end JointResidual

open JointResidual

/-- **Shift-independent joint residual difference.** For a family and its adjoints, the
difference of the squared residuals with conjugate shifts equals the difference for zero
shifts. In particular, for a family of normal operators the two residuals agree for every
vector and every shift tuple; commutativity between different operators is not required.

Source: E. Malvetti, F. vom Ende, G. Dirr and T. Schulte-Herbrüggen, *Reachability,
coolability, and stabilizability of open Markovian quantum systems with fast unitary control*,
SIAM J. Control Optim. 63 (2025), no. 1, S53–S81,
[DOI](https://doi.org/10.1137/23M1594467), read in
[arXiv:2308.00561v1](https://arxiv.org/pdf/2308.00561v1#page=14), Lemma 4.5, (4.1)–(4.2),
pp. 14–16. The source compares centered residuals. The arbitrary-shift identity is proved here. -/
public theorem jointResidualSq_adjoint_sub [CompleteSpace E] (A : ι → E →L[ℂ] E) (z : ι → ℂ)
    (x : E) : jointResidualSq (fun k => (A k)†) (fun k => conj (z k)) x - jointResidualSq A z x =
      ∑ k, (‖((A k)†) x‖ ^ 2 - ‖A k x‖ ^ 2) ∧
    ((∀ k, IsStarNormal (A k)) → jointResidualSq (fun k => (A k)†) (fun k => conj (z k)) x =
      jointResidualSq A z x) := by
  refine ⟨joint_defect A x z, fun hn => sub_eq_zero.mp ?_⟩
  rw [joint_defect]; apply sum_eq_zero; intro k _
  rw [isStarNormal_iff_norm_eq_adjoint.mp (hn k), sub_self]

/-- **Common eigenlines and uniform adjoint residual bounds.** For a finite family on a
finite-dimensional complex inner product space, every common eigenline is invariant under the
adjoints if and only if there is a single $C\ge1$ such that for every vector $x$ and every
complex shift tuple $z$,

$$\sum_k\|A_k^*x-\overline{z_k}x\|^2\le C\sum_k\|A_kx-z_kx\|^2.$$

If $x$ has joint eigenvalues $z_k$, the adjoints then act on $x$ by $\overline{z_k}$.
Zero residuals are included; the assertion does not divide by their sum.

Source: E. Malvetti, F. vom Ende, G. Dirr and T. Schulte-Herbrüggen, *Reachability,
coolability, and stabilizability of open Markovian quantum systems with fast unitary control*,
SIAM J. Control Optim. 63 (2025), no. 1, S53–S81,
[DOI](https://doi.org/10.1137/23M1594467), read in
[arXiv:2308.00561v1](https://arxiv.org/pdf/2308.00561v1#page=14), Lemma 4.5, (4.1)–(4.2),
pp. 14–16. They bound the flow ratio using Rayleigh shifts for unit vectors. The equivalence
for all vectors and arbitrary shifts is derived here. -/
public theorem common_eigenlines_iff_jointResidualSq_bound [FiniteDimensional ℂ E]
    (A : ι → E →L[ℂ] E) :
    letI := FiniteDimensional.completeSpace ℂ E
    (∀ (x : E) (z : ι → ℂ), (∀ k, A k x = z k • x) → ∀ k, ((A k)†) x ∈ ℂ ∙ x) ↔
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x z, jointResidualSq (fun k => (A k)†) (fun k => conj (z k)) x ≤
      C * jointResidualSq A z x := by
  let _ := FiniteDimensional.completeSpace ℂ E
  constructor
  · intro h; apply JointResidual.bound; intro x z hz k
    obtain rfl | hx := eq_or_ne x 0
    · simp
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h x z hz k)
    have ht := (A k).adjoint_inner_right x x
    rw [← hc, hz k, inner_smul_right, inner_smul_left] at ht
    exact hc.symm.trans (congrArg (· • x) (mul_right_cancel₀ (inner_self_ne_zero.mpr hx) ht))
  · rintro ⟨C, _, h⟩ x z he k
    have hz := (zero_iff (adj A) (bar z) x).mp (le_antisymm (by
      simpa only [(zero_iff ..).mpr he, mul_zero] using h x z) (JointResidual.nonneg ..))
    exact Submodule.mem_span_singleton.mpr ⟨_, (hz k).symm⟩

end ContinuousLinearMap
