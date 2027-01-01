/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.ChannelRepresentations
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Choi's criterion for an extreme channel

## i. Overview

Use linearly independent Kraus matrices as the vectorized columns of $V$. The Choi
matrix is $VV^*$.
A channel in a strict convex decomposition has Choi matrix $VHV^*$; trace preservation then
constrains $H$ through the products of pairs of Kraus matrices. Conversely, scaling a
nonzero Hermitian perturbation with zero partial trace after multiplication by $V$ and
$V^*$ sufficiently small gives two distinct channels whose midpoint is the original channel.

## ii. Main result

`extreme_iff_linearIndependent_krausProducts` characterizes extremality in the real convex set
of channels with fixed input and output spaces. Its source is Watrous, Theorem 2.31.
-/

namespace PhyslibExt.QuantumInfo.Channels
namespace ChoiExtreme

open Matrix Set
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private abbrev M (ι : Type*) := Matrix ι ι ℂ
variable {α β κ : Type*}

private def columns (K : κ → Matrix β α ℂ) : Matrix (β × α) κ ℂ := of fun p i ↦ K i p.1 p.2
private def sandwich {γ : Type*} [Fintype κ] (V : Matrix γ κ ℂ) : M κ →ₗ[ℂ] M γ where
  toFun H := V * H * Vᴴ
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp [Matrix.mul_smul, Matrix.smul_mul]

private def moment [Fintype κ] [Fintype β] (K : κ → Matrix β α ℂ) : M κ →ₗ[ℂ] M α where
  toFun H := (sandwich (columns K) H).traceLeft
  map_add' _ _ := by rw [map_add, traceLeft_add]
  map_smul' _ _ := by rw [map_smul, traceLeft_smul]; rfl

private lemma moment_apply [Fintype κ] [Fintype β] (K : κ → Matrix β α ℂ) (H : M κ) :
    (moment K H)ᵀ = ∑ p : κ × κ, H p.2 p.1 • ((K p.1)ᴴ * K p.2) := by
  ext i j
  simp only [moment, sandwich, LinearMap.coe_mk, AddHom.coe_mk, transpose_apply, traceLeft,
    of_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    columns, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro k _; ring

private lemma moment_injective_iff [Fintype κ] [Fintype β] (K : κ → Matrix β α ℂ) :
    Function.Injective (moment K) ↔ LinearIndependent ℂ (fun p : κ × κ ↦ (K p.1)ᴴ * K p.2) := by
  classical
  rw [Fintype.linearIndependent_iff]; constructor
  · intro inj g hg p
    let H : M κ := of fun i j ↦ g (j, i)
    have tr : (moment K H)ᵀ = 0 := by simpa [moment_apply, H] using hg
    have h := inj (show moment K H = moment K 0 by simpa using congrArg transpose tr)
    exact congrFun (congrFun h p.2) p.1
  · intro li X Y eq
    have z : moment K (X - Y) = 0 := by rw [map_sub, eq, sub_self]
    have s := (moment_apply K (X - Y)).symm.trans (congrArg transpose z)
    have l := li (fun p ↦ (X - Y) p.2 p.1) (by simpa only [transpose_zero] using s)
    ext i j; exact sub_eq_zero.mp (l (j, i))

private lemma left_inv [Finite κ] [Fintype α] [Fintype β] [DecidableEq κ]
    (K : κ → Matrix β α ℂ) (li : LinearIndependent ℂ K) :
    ∃ L : Matrix κ (β × α) ℂ, L * columns K = 1 := by
  classical
  let := Fintype.ofFinite κ
  let V := columns K
  have inj : Function.Injective V.mulVec := by
    apply Matrix.mulVec_injective_iff.mpr; apply Fintype.linearIndependent_iff.mpr
    intro c h; apply Fintype.linearIndependent_iff.mp li
    ext i j; simpa [V, columns, Matrix.sum_apply, col_apply, Pi.smul_apply] using congrFun h (i, j)
  have unit := (isUnit_iff_isUnit_det _).mp (PosDef.conjTranspose_mul_self V inj).isUnit
  exact ⟨(Vᴴ * V)⁻¹ * Vᴴ, by rw [Matrix.mul_assoc, nonsing_inv_mul _ unit]⟩

private lemma cancel_sand {γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq κ]
    {V : Matrix γ κ ℂ} {L : Matrix κ γ ℂ} (hl : L * V = 1) : Function.Injective (sandwich V) := by
  have hr : Vᴴ * Lᴴ = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one] using congrArg conjTranspose hl
  have recover (H : M κ) : L * sandwich V H * Lᴴ = H := by
    change L * (V * H * Vᴴ) * Lᴴ = H
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.one_mul, Matrix.mul_assoc, hr,
      Matrix.mul_one]
  intro X Y eq; rw [← recover X, eq, recover]

-- The first endpoint of a strict Choi segment is supported on the Kraus column space.
private lemma supported {γ : Type*} [Fintype γ] [Fintype κ] [DecidableEq κ]
    (V : Matrix γ κ ℂ) (L : Matrix κ γ ℂ) (hl : L * V = 1) {X Y : M γ}
    (hx : X.PosSemidef) (hy : Y.PosSemidef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (rep : a • X + b • Y = V * Vᴴ) : ∃ H : M κ, X = sandwich V H := by
  classical
  let E : M γ := 1 - V * L
  have ev : E * V = 0 := by simp [E, Matrix.sub_mul, Matrix.mul_assoc, hl]
  have ker (w : γ → ℂ) (hw : Vᴴ *ᵥ w = 0) : X *ᵥ w = 0 := by
    apply hx.dotProduct_mulVec_zero_iff.mp
    have eq := congrArg (fun M : M γ ↦ star w ⬝ᵥ (M *ᵥ w)) rep
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, ← mulVec_mulVec, hw,
      mulVec_zero, dotProduct_zero] at eq
    have hle : a • (star w ⬝ᵥ (X *ᵥ w)) ≤ 0 := by
      rw [← eq]; exact le_add_of_nonneg_right (smul_nonneg hb.le (hy.dotProduct_mulVec_nonneg _))
    have zero := le_antisymm hle (smul_nonneg ha.le (hx.dotProduct_mulVec_nonneg _))
    exact (smul_eq_zero.mp zero).resolve_left ha.ne'
  have adj : Vᴴ * Eᴴ = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_zero] using congrArg conjTranspose ev
  have kill : X * Eᴴ = 0 := by
    apply ext_iff_mulVec.mpr; intro w; rw [zero_mulVec, ← mulVec_mulVec]; apply ker
    rw [mulVec_mulVec, adj, zero_mulVec]
  have kill' : E * X = 0 := by simpa [hx.isHermitian.eq] using congrArg conjTranspose kill
  have fixed : V * L * X = X := by
    change (1 - V * L) * X = 0 at kill'
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at kill'; exact kill'.symm
  have fixed' : X * (Lᴴ * Vᴴ) = X := by simpa [hx.isHermitian.eq] using congrArg conjTranspose fixed
  refine ⟨L * X * Lᴴ, ?_⟩
  change X = V * (L * X * Lᴴ) * Vᴴ
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fixed, Matrix.mul_assoc, fixed']

private lemma choi_rep [Fintype α] [Fintype β] [Fintype κ] [DecidableEq α]
    (Φ : CPTPMap α β) (K : κ → Matrix β α ℂ) (rep : Φ.map = MatrixMap.of_kraus K K) :
    Φ.choi = columns K * (columns K)ᴴ := by
  change Φ.map.choi_matrix = _; rw [rep, MatrixMap.choi_of_kraus]; ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply, columns]

private lemma adj_moment [Fintype κ] [Fintype β] (K : κ → Matrix β α ℂ) (H : M κ) :
    moment K Hᴴ = (moment K H)ᴴ := by
  have adj : sandwich (columns K) Hᴴ = (sandwich (columns K) H)ᴴ := by
    simp [sandwich, conjTranspose_mul, Matrix.mul_assoc]
  change (sandwich _ Hᴴ).traceLeft = (sandwich _ H).traceLeftᴴ
  rw [adj]; ext i j; simp [traceLeft, conjTranspose_apply]

-- A complex dependence has a nonzero Hermitian component. A positive rescaling fits it
-- between −I and I, making both signs feasible PSD perturbations.
private lemma perturb [Fintype κ] [Fintype β] [DecidableEq κ] (K : κ → Matrix β α ℂ)
    (dep : ¬ Function.Injective (moment K)) : ∃ H : M κ, H ≠ 0 ∧ moment K H = 0 ∧
      (1 + H).PosSemidef ∧ (1 - H).PosSemidef := by
  classical
  have nz : ∃ X : M κ, X ≠ 0 ∧ moment K X = 0 := by
    by_contra! no; apply dep; intro A B eq; apply sub_eq_zero.mp
    by_contra ne; apply no (A - B) ne; rw [map_sub, eq, sub_self]
  obtain ⟨X, ne, hx⟩ := nz
  have xadj : moment K Xᴴ = 0 := by rw [adj_moment, hx, conjTranspose_zero]
  have hh : ∃ G : M κ, G ≠ 0 ∧ G.IsHermitian ∧ moment K G = 0 := by
    by_cases zero : X + Xᴴ = 0
    · have adj : Xᴴ = -X := by rw [add_comm] at zero; exact eq_neg_of_add_eq_zero_left zero
      refine ⟨Complex.I • X, smul_ne_zero Complex.I_ne_zero ne, ?_, ?_⟩
      · change (Complex.I • X)ᴴ = _; simp [adj]
      · rw [map_smul, hx, smul_zero]
    · exact ⟨X + Xᴴ, zero, by change (X + Xᴴ)ᴴ = _; simp [add_comm],
        by rw [map_add, hx, xadj, add_zero]⟩
  obtain ⟨G, gn, gh, gm⟩ := hh
  let e : ℝ := (1 + ‖G‖)⁻¹
  have ep : 0 < e := by dsimp [e]; positivity
  let H := e • G
  have self : IsSelfAdjoint H := by simp [H, IsSelfAdjoint, Matrix.star_eq_conjTranspose, gh.eq]
  have bound : ‖H‖ ≤ 1 := by
    rw [show H = e • G from rfl, norm_smul, Real.norm_of_nonneg ep.le]; dsimp [e]
    rw [← div_eq_inv_mul, div_le_one (by positivity)]; linarith
  have top : algebraMap ℝ (M κ) ‖H‖ ≤ 1 := by
    simpa using (algebraMap_mono (β := M κ) bound)
  refine ⟨H, smul_ne_zero ep.ne' gn, ?_, ?_, ?_⟩
  · change (moment K).restrictScalars ℝ (e • G) = 0
    rw [map_smul]; simp [gm]
  · apply nonneg_iff_posSemidef.mp; have low := IsSelfAdjoint.neg_algebraMap_norm_le_self H self
    simpa only [add_comm] using neg_le_iff_add_nonneg.mp ((neg_le_neg top).trans low)
  · apply nonneg_iff_posSemidef.mp
    exact sub_nonneg.mpr ((IsSelfAdjoint.le_algebraMap_norm_self H self).trans top)

private abbrev slice (α β : Type*) [Fintype β] [DecidableEq α] : Set (M (β × α)) :=
  {P | P.PosSemidef ∧ P.traceLeft = 1}

private lemma slice_extreme [Finite α] [Fintype β] [Fintype κ] [DecidableEq α] [DecidableEq κ]
    (K : κ → Matrix β α ℂ) (li : LinearIndependent ℂ K) (htr : moment K 1 = 1) :
    sandwich (columns K) 1 ∈ (slice α β).extremePoints ℝ ↔ Function.Injective (moment K) := by
  classical
  let := Fintype.ofFinite α
  let V := columns K
  let f := sandwich V
  obtain ⟨L, hl⟩ := left_inv K li
  have cancel : Function.Injective f := cancel_sand hl
  have unit : f 1 = V * Vᴴ := by simp [f, sandwich]
  have pos {H : M κ} (h : H.PosSemidef) : (f H).PosSemidef := h.mul_mul_conjTranspose_same V
  change f 1 ∈ (slice α β).extremePoints ℝ ↔ _
  rw [mem_extremePoints_iff_left]; constructor
  · intro ext; by_contra dep; obtain ⟨H, hn, hm, plus, minus⟩ := perturb K dep
    have x : f (1 + H) ∈ slice α β := ⟨pos plus, by
      change moment K (1 + H) = 1; rw [map_add, htr, hm, add_zero]⟩
    have y : f (1 - H) ∈ slice α β := ⟨pos minus, by
      change moment K (1 - H) = 1; rw [map_sub, htr, hm, sub_zero]⟩
    have seg : f 1 ∈ openSegment ℝ (f (1 + H)) (f (1 - H)) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [map_add, map_sub]; module
    have h := cancel (ext.2 _ x _ y seg)
    apply hn; exact add_left_cancel (show 1 + H = 1 + 0 by simpa using h)
  · intro inj; refine ⟨⟨pos PosSemidef.one, htr⟩, ?_⟩
    rintro X ⟨hx, trx⟩ Y ⟨hy, -⟩ ⟨a, b, ha, hb, -, rep⟩
    obtain ⟨H, h⟩ := supported V L hl hx hy ha hb (rep.trans unit)
    have eq : moment K H = moment K 1 := (congrArg traceLeft h).symm.trans (trx.trans htr.symm)
    exact h.trans (congrArg f (inj eq))

end ChoiExtreme

open Matrix Set ChoiExtreme

/-- **Choi's extremality criterion for quantum channels.** A finite-dimensional complex channel
with linearly independent Kraus operators $K_i$ is an extreme point of the convex set of all
channels with the same input and output if and only if the matrices $K_i^*K_j$, indexed by
ordered pairs $(i,j)$, are linearly independent over $\mathbb C$. Extremality is over real
convex combinations of the underlying maps, not of the Kraus families.

Source: J. Watrous, *The Theory of Quantum Information*, Cambridge University Press (2018),
[Theorem 2.31, p. 97](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf#page=105),
(2.174)–(2.175), crediting Choi (original not read). Watrous writes $K_j^*K_i$; exchanging the
two indices gives the same indexed independence condition. The empty-index cases are proved here.
-/
public theorem extreme_iff_linearIndependent_krausProducts {α β κ : Type*}
    [Fintype α] [Fintype β] [Fintype κ] [DecidableEq α]
    (Φ : CPTPMap α β) (K : κ → Matrix β α ℂ) (rep : Φ.map = MatrixMap.of_kraus K K)
    (li : LinearIndependent ℂ K) :
    Φ.map ∈ (Set.range (fun Ψ : CPTPMap α β ↦ Ψ.map)).extremePoints ℝ ↔
      LinearIndependent ℂ (fun p : κ × κ ↦ (K p.1)ᴴ * K p.2) := by
  classical
  let E := (MatrixMap.choi_equiv (A := α) (B := β) (R := ℂ)).restrictScalars ℝ
  let S := Set.range fun Ψ : CPTPMap α β ↦ Ψ.map
  have image : E '' S = slice α β := by
    ext J; constructor
    · rintro ⟨_, ⟨Ψ, rfl⟩, rfl⟩
      exact ⟨Ψ.choi_PSD_of_CPTP, (MatrixMap.IsTracePreserving_iff_trace_choi _).mp Ψ.TP⟩
    · rintro ⟨h, t⟩; let Ψ := CPTPMap.CPTP_of_choi_PSD_Tr h t
      exact ⟨Ψ.map, ⟨Ψ, rfl⟩, CPTPMap.choi_of_CPTP_of_choi J (h₁ := h) (h₂ := t)⟩
  have choi : E Φ.map = sandwich (columns K) 1 := by
    change Φ.choi = _; rw [choi_rep Φ K rep]; simp [sandwich]
  have htr : moment K 1 = 1 := by
    change (sandwich (columns K) 1).traceLeft = 1; rw [← choi]
    exact (MatrixMap.IsTracePreserving_iff_trace_choi _).mp Φ.TP
  calc Φ.map ∈ S.extremePoints ℝ ↔ E Φ.map ∈ E '' S.extremePoints ℝ :=
          E.injective.mem_set_image.symm
       _ ↔ sandwich (columns K) 1 ∈ (slice α β).extremePoints ℝ := by
          rw [image_extremePoints E S, image, choi]
       _ ↔ _ := (slice_extreme K li htr).trans (moment_injective_iff K)

end PhyslibExt.QuantumInfo.Channels
