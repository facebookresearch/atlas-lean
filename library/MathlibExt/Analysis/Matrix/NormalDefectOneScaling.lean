/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import MathlibExt.LinearAlgebra.Matrix.ComplexSVD
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A one-coordinate scaling criterion for a normal completion

Removing one eigenvalue of a normal extension gives a diagonal factorization of the
compressed matrix up to a scalar shift. A single real two-by-two reflection gives the converse.
-/

open Finset
open scoped ComplexOrder

namespace Matrix.NormalBorder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev M (ι : Type*) := Matrix ι ι ℂ

private abbrev F (U : unitaryGroup ι ℂ) := Unitary.conjStarAlgAut ℂ (M ι) U

private abbrev pad (B : M ι) : M (ι ⊕ Unit) := fromBlocks B 0 0 0

private lemma norm_diag (d : ι → ℂ) : IsStarNormal (diagonal d) := by
  constructor; change (diagonal d)ᴴ * diagonal d = diagonal d * (diagonal d)ᴴ
  simp [diagonal_conjTranspose, diagonal_mul_diagonal, mul_comm]

private lemma norm_conj (U : unitaryGroup ι ℂ) {B : M ι} (h : IsStarNormal B) :
    IsStarNormal (F U B) := by
  constructor; change star (F U B) * F U B = F U B * star (F U B)
  rw [← map_star, ← map_mul, ← map_mul, h.star_comm_self.eq]

private lemma spectral {A : M ι} (h : IsStarNormal A) :
    ∃ (U : unitaryGroup ι ℂ) (d : ι → ℂ), A = F U (diagonal d) := by
  obtain ⟨P, hp, d, eq⟩ := exists_unitary_diagonal_of_isStarNormal h
  let U : unitaryGroup ι ℂ := ⟨P, hp⟩
  exact ⟨U, d, (F U).symm_apply_eq.mp eq⟩

private lemma shift (μ : ℂ) {A : M ι} (h : IsStarNormal A) : IsStarNormal (A + μ • 1) := by
  obtain ⟨U, d, rfl⟩ := spectral h
  have e : F U (diagonal d) + μ • 1 = F U (diagonal (fun i ↦ d i + μ)) := by
    rw [← diagonal_add, ← smul_one_eq_diagonal, map_add, map_smul, map_one]
  rw [e]; exact norm_conj U (norm_diag _)

private lemma top_conj (U : unitaryGroup (ι ⊕ Unit) ℂ) (D : M ι) :
    (F U (pad D)).toBlocks₁₁ = U.val.toBlocks₁₁ * D * U.val.toBlocks₁₁ᴴ := by
  rw [F, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  conv_lhs => rw [← U.val.fromBlocks_toBlocks]
  simp [pad, fromBlocks_conjTranspose, fromBlocks_multiply]

omit [Fintype ι] in
private lemma top_add (A : M (ι ⊕ Unit)) (μ : ℂ) :
    (A + μ • 1).toBlocks₁₁ = A.toBlocks₁₁ + μ • 1 := by
  ext i j; simp [toBlocks₁₁, Matrix.one_apply]

private lemma unit_block (U : unitaryGroup (ι ⊕ Unit) ℂ) :
    1 - U.val.toBlocks₁₁ᴴ * U.val.toBlocks₁₁ = U.val.toBlocks₂₁ᴴ * U.val.toBlocks₂₁ := by
  have e : U.valᴴ * U.val = 1 := U.property.1
  rw [← U.val.fromBlocks_toBlocks, fromBlocks_conjTranspose, fromBlocks_multiply,
    ← fromBlocks_one (l := ι) (m := Unit)] at e
  have v := (fromBlocks_inj.mp e).1; rw [← v, add_sub_cancel_left]

omit [Fintype ι] [DecidableEq ι] in
private lemma rank0 {j : Type*} [Fintype j] (A : Matrix ι j ℂ) (h : A.rank = 0) : A = 0 := by
  classical
  have hz : A.mulVecLin.range = ⊥ :=
    Submodule.finrank_eq_zero.mp ((Matrix.finrank_range_mulVecLin A).trans h)
  apply Matrix.toLin'.injective; rw [map_zero]; exact LinearMap.range_eq_bot.mp hz

private abbrev Completion (A : M ι) := ∃ B : M (ι ⊕ Unit), B.toBlocks₁₁ = A ∧ IsStarNormal B

private abbrev Factor (A : M ι) := ∃ (C : M ι) (d : ι → ℂ) (μ : ℂ),
  (1 - Cᴴ * C).PosSemidef ∧ (1 - Cᴴ * C).rank = 1 ∧ A = C * diagonal d * Cᴴ + μ • 1

private lemma extract {A : M ι} (hn : ¬IsStarNormal A) (h : Completion A) : Factor A := by
  obtain ⟨B, ba, hb⟩ := h; obtain ⟨U, l, bl⟩ := spectral hb
  -- Remove one eigenvalue from the diagonal spectrum before compressing.
  let μ := l (Sum.inr ()); let d := fun i ↦ l (Sum.inl i) - μ
  have eq : (diagonal l : M (ι ⊕ Unit)) = pad (diagonal d) + μ • 1 := by
    ext (i|i) (j|j) <;> simp [pad, diagonal_apply, Matrix.one_apply, d, μ] ; split_ifs <;> simp_all
  have rep : A = U.val.toBlocks₁₁ * diagonal d * U.val.toBlocks₁₁ᴴ + μ • 1 := by
    rw [← ba, bl, eq, map_add, map_smul, map_one, top_add, top_conj]
  let C := U.val.toBlocks₁₁; let r := U.val.toBlocks₂₁
  have defect : 1 - Cᴴ * C = rᴴ * r := unit_block U
  have h1 : (rᴴ * r).rank ≤ 1 := (rank_mul_le_right ..).trans (by simpa using r.rank_le_card_height)
  have nz : (rᴴ * r).rank ≠ 0 := by
    intro hz; have dd := (rank0 _ hz); rw [← defect, sub_eq_zero] at dd
    let W : unitaryGroup ι ℂ := ⟨C, mem_unitaryGroup_iff'.mpr dd.symm⟩
    apply hn; rw [rep]; exact shift μ (norm_conj W (norm_diag d))
  refine ⟨C, d, μ, ?_, ?_, rep⟩
  · rw [defect]; exact posSemidef_conjTranspose_mul_self _
  · rw [defect]; omega

variable {n : ℕ}

private abbrev scale (n : ℕ) (t : ℝ) : M (Fin (n + 1)) :=
  diagonal fun i ↦ if i = Fin.last n then (t : ℂ) else 1

private abbrev Scaled (A : M (Fin (n + 1))) :=
  ∃ (U : unitaryGroup (Fin (n + 1)) ℂ) (N : M (Fin (n + 1))) (t : ℝ) (μ : ℂ),
  IsStarNormal N ∧ 0 ≤ t ∧ t < 1 ∧ A = F U (scale n t * N * scale n t + μ • 1)

private lemma sigmas (σ : Fin (n + 1) → ℝ) (nonneg : ∀ i, 0 ≤ σ i) (anti : Antitone σ)
    (w : Fin (n + 1) → ℂ) (hwdef : ∀ i, w i = 1 - (σ i : ℂ) * (σ i : ℂ))
    (pw : (diagonal w).PosSemidef) (card : Fintype.card {i // w i ≠ 0} = 1) :
    σ (Fin.last n) < 1 ∧ ∀ i, i ≠ Fin.last n → σ i = 1 := by
  classical
  have le (i) : σ i ≤ 1 := by
    have h := pw.diag_nonneg (i := i); rw [diagonal_apply_eq] at h
    have eq : w i = ((1 - σ i * σ i : ℝ) : ℂ) := by simp [hwdef]
    rw [eq] at h; have h0 : 0 ≤ 1 - σ i * σ i := by exact_mod_cast h
    nlinarith [nonneg i]
  obtain ⟨u, only⟩ := Fintype.card_eq_one_iff.mp card
  have w0 (i) : w i = 0 ↔ σ i = 1 := by
    constructor
    · intro hw
      have hh : (1 - σ i * σ i : ℝ) = 0 := by
        exact_mod_cast (show (1 : ℂ) - (σ i : ℂ) * (σ i : ℂ) = 0 from (hwdef i).symm.trans hw)
      nlinarith [nonneg i]
    · intro hh; simp [hwdef, hh]
  have ult : σ u < 1 := lt_of_le_of_ne (le _) (fun e ↦ u.2 ((w0 _).2 e))
  -- The singular values are descending: the one strictly below one must be last.
  have lastlt := lt_of_le_of_lt (anti (Fin.le_last u.val)) ult
  have last : (Fin.last n) = u.val :=
    congrArg Subtype.val (only ⟨Fin.last n, fun h ↦ lastlt.ne ((w0 _).1 h)⟩)
  have other (i : Fin (n + 1)) (ne : i ≠ Fin.last n) : σ i = 1 := by
    apply (w0 i).1; by_contra s; exact ne ((congrArg Subtype.val (only ⟨i, s⟩)).trans last.symm)
  exact ⟨lastlt, other⟩

private lemma defect_singulars (U V : unitaryGroup (Fin (n + 1)) ℂ) (C S : M (Fin (n + 1)))
    (σ : Fin (n + 1) → ℝ) (nonneg : ∀ i, 0 ≤ σ i) (anti : Antitone σ)
    (se : S = diagonal (fun i ↦ (σ i : ℂ))) (ss : Sᴴ = S) (cv : C * V.val = U.val * S)
    (pos : (1 - Cᴴ * C).PosSemidef) (rk : (1 - Cᴴ * C).rank = 1) :
    σ (Fin.last n) < 1 ∧ ∀ i, i ≠ Fin.last n → σ i = 1 := by
  classical
  let K := 1 - Cᴴ * C
  let w := fun i ↦ 1 - (σ i : ℂ) * (σ i : ℂ)
  have base : 1 - S * S = diagonal w := by
    rw [← diagonal_one, se, diagonal_mul_diagonal, diagonal_sub]
  have rot : V.valᴴ * K * V.val = diagonal w := by
    dsimp only [K]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, show V.valᴴ * V.val = 1 from V.property.1]
    have e : V.valᴴ * (Cᴴ * C) * V.val = (C * V.val)ᴴ * (C * V.val) := by
      rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [e, cv, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ U.val,
      show U.valᴴ * U.val = 1 from U.property.1, Matrix.one_mul, ss, base]
  have vdet := UnitaryGroup.det_isUnit V
  have vsdet : IsUnit V.valᴴ.det := UnitaryGroup.det_isUnit (star V)
  have card : Fintype.card {i // w i ≠ 0}=1 := by
    rw [← rank_diagonal, ← rot, rank_mul_eq_left_of_isUnit_det _ _ vdet,
      rank_mul_eq_right_of_isUnit_det _ _ vsdet]; exact rk
  have pw : (diagonal w).PosSemidef := by rw [← rot]; exact pos.conjTranspose_mul_mul_same V.val
  exact sigmas σ nonneg anti w (fun _ ↦ rfl) pw card

private lemma scale_of_factor {A : M (Fin (n + 1))} (h : Factor A) : Scaled A := by
  classical
  obtain ⟨C, d, μ, pos, rk, rep⟩ := h
  obtain ⟨U, V, σ, nonneg, anti, _, svd⟩ := exists_unitaryGroup_mul_eq_rectangularDiagonal _ _ C
  let S : M (Fin (n + 1)) := diagonal fun i ↦ (σ i : ℂ)
  have cv : C * V.val = U.val * S := by
    rw [svd]; congr 1; ext i j; by_cases e : i = j
    · subst j; simp [S]
    · simp [S, diagonal_apply_ne _ e, show i.val ≠ j.val from fun h ↦ e (Fin.ext h)]
  have ss : Sᴴ = S := by
    dsimp only [S]; rw [diagonal_conjTranspose]; apply congrArg diagonal; funext i
    exact Complex.conj_ofReal _
  obtain ⟨lastlt, other⟩ := defect_singulars U V C S σ nonneg anti rfl ss cv pos rk
  have Se : S = scale n (σ (Fin.last n)) := by
    apply congrArg diagonal; funext i; by_cases e : i = Fin.last n <;> simp [e, other]
  let N := (F V).symm (diagonal d)
  have nn : IsStarNormal N := by
    dsimp only [N, F]; rw [Unitary.conjStarAlgAut_symm]
    exact norm_conj (star V) (norm_diag _)
  have c : C = U.val * S * V.valᴴ := by
    rw [← cv, Matrix.mul_assoc, show V.val * V.valᴴ = 1 from V.property.2, Matrix.mul_one]
  refine ⟨U, N, σ (Fin.last n), μ, nn, nonneg _, lastlt, ?_⟩
  rw [map_add, map_smul, map_one, rep, c, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, ss, ← Se]; congr 1
  change _ = U.val * (S * (V.valᴴ * diagonal d * V.val) * S) * U.valᴴ; simp only [Matrix.mul_assoc]

private lemma dilation (t : ℝ) (lo : 0 ≤ t) (hi : t < 1) :
    ∃ J : unitaryGroup (Fin (n + 1) ⊕ Unit) ℂ, J.val.toBlocks₁₁ = scale n t := by
  classical
  let a := Fin.last n
  let δ : ℝ := √(1 - t ^ 2)
  have sq : (δ : ℂ) * (δ : ℂ) = 1 - (t : ℂ) * (t : ℂ) := by
    exact_mod_cast (show δ * δ = 1 - t * t by
      rw [← pow_two, Real.sq_sqrt (by nlinarith), pow_two])
  let S := scale n t
  let b : Matrix (Fin (n + 1)) Unit ℂ := of fun i _ ↦ if i = a then δ else 0
  let z : M Unit := of fun _ _ ↦ -(t : ℂ)
  -- On the last coordinate and the border this is the real symmetric reflection.
  let J := fromBlocks S b bᴴ z
  have sh : Sᴴ = S := by
    dsimp only [S, scale]; rw [diagonal_conjTranspose]; apply congrArg diagonal; funext i
    by_cases e : i = Fin.last n <;> simp [e]
  have zh : zᴴ = z := by ext i j; simp [z, conjTranspose_apply]
  have jh : Jᴴ = J := by
    dsimp only [J]; rw [fromBlocks_conjTranspose, conjTranspose_conjTranspose, sh, zh]
  have tl : S * S + b * bᴴ = 1 := by
    ext i j; rw [Matrix.add_apply]; dsimp only [S, scale]
    rw [diagonal_mul_diagonal, Matrix.mul_apply, Fintype.sum_unique]
    by_cases e : i = j
    · subst j; by_cases q : i = a <;> simp [a] at q ⊢ <;> simp_all [a, b]
    · by_cases qi : i = a
      · have qj : j ≠ a := fun h ↦ e (qi.trans h.symm)
        subst i; simp [b, qj, qj.symm, conjTranspose_apply]
      · simp [b, e, qi, conjTranspose_apply]
  have tr : S * b + b * z = 0 := by
    ext i j; rw [Matrix.add_apply]; dsimp only [S, scale]
    rw [diagonal_mul, Matrix.mul_apply, Fintype.sum_unique]
    by_cases e : i = a <;> simp [e, a, b, z] at *; ring
  have bl : bᴴ * S + z * bᴴ = 0 := by
    simpa only [conjTranspose_add, conjTranspose_mul, sh, zh, conjTranspose_zero]
      using congrArg conjTranspose tr
  have br : bᴴ * b + z * z = 1 := by
    ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [b, z, conjTranspose_apply]; linear_combination sq
    · intro k _ ne; simp [b, conjTranspose_apply, ne]
    · simp
  have u : J ∈ unitaryGroup (Fin (n + 1) ⊕ Unit) ℂ := by
    apply mem_unitaryGroup_iff'.mpr; change Jᴴ * J = 1
    rw [jh]; dsimp only [J]; rw [fromBlocks_multiply, tl, tr, bl, br, fromBlocks_one]
  exact ⟨⟨J, u⟩, rfl⟩

private lemma scaled_complete {A : M (Fin (n + 1))} (h : Scaled A) : Completion A := by
  obtain ⟨U, N, t, μ, hn, lo, hi, rfl⟩ := h; obtain ⟨J, top⟩ := dilation (n := n) t lo hi
  let B := fromBlocks U.val (0 : Matrix _ Unit ℂ) 0 (1 : M Unit)
  have un : B ∈ unitaryGroup (Fin (n + 1) ⊕ Unit) ℂ := by
    apply mem_unitaryGroup_iff'.mpr; change Bᴴ * B = 1
    simp [B, fromBlocks_conjTranspose, fromBlocks_multiply,
      show U.valᴴ * U.val = 1 from U.property.1]
  let V : unitaryGroup (Fin (n + 1) ⊕ Unit) ℂ := ⟨B, un⟩*J
  have vtop : V.val.toBlocks₁₁ = U.val * scale n t := by
    change (B * J.val).toBlocks₁₁ = _; conv_lhs => rw [← J.val.fromBlocks_toBlocks]
    simp [B, fromBlocks_multiply, top]
  have extn : IsStarNormal (pad N) := by
    constructor; change (pad N)ᴴ * pad N = pad N * (pad N)ᴴ
    simp [pad, fromBlocks_conjTranspose, fromBlocks_multiply,
      show Nᴴ * N = N * Nᴴ from hn.star_comm_self.eq]
  let E := F V (pad N) + μ • 1
  refine ⟨E, ?_, shift μ (norm_conj V extn)⟩
  dsimp only [E]; rw [top_add, top_conj, vtop, map_add, map_smul, map_one]; congr 1
  have ss : (scale n t)ᴴ = scale n t := by
    rw [scale, diagonal_conjTranspose]; apply congrArg diagonal; funext i
    by_cases e : i = Fin.last n <;> simp [e]
  rw [conjTranspose_mul, ss]; change _ = U.val * (scale n t * N * scale n t) * U.valᴴ
  simp only [Matrix.mul_assoc]

/-- **A one-dimensional normal extension is equivalent to scaling one singular direction.**

Let $A$ be a nonnormal complex square matrix of positive size. The following are equivalent:

* $A$ is the leading principal block of a normal matrix with one extra row and column.
* $A=CDC^*+\mu I$, with $D$ diagonal, $I-C^*C\succeq0$, and $\operatorname{rank}(I-C^*C)=1$.
* $A$ is unitarily similar to $MNM+\mu I$, with $N$ normal and
  $M=\operatorname{diag}(1,\ldots,1,t)$ for some real $0\le t<1$.

Nonnormality makes a one-row extension minimal; a normal matrix already has normal defect zero.

Source: D. S. Kaliuzhnyi-Verbovetskyi, I. M. Spitkovsky and H. J. Woerdeman, *Matrices with
normal defect one*, Operators and Matrices 3 (2009), no. 3, 401–438,
[DOI 10.7153/oam-03-24](https://doi.org/10.7153/oam-03-24), read in
[arXiv:0903.0090v1](https://arxiv.org/pdf/0903.0090v1#page=4), Theorem 2.1 (2.1)–(2.2),
proof (2.3)–(2.7), p. 4. The authors' unitary defect on p. 1 counts singular values different
from the largest one, allowing scalar multiples of unitaries. In the middle factorization
one may divide $C$ by its largest singular value $s>0$ and multiply $D$ by $s^2$; the
rank condition here is for that normalized contraction, not for an arbitrary scalar multiple. -/
public theorem completion_iff_factor_and_scaling {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hn : ¬IsStarNormal A) :
    let complete := ∃ E : Matrix (Fin (k + 1) ⊕ Unit) (Fin (k + 1) ⊕ Unit) ℂ,
      E.toBlocks₁₁ = A ∧ IsStarNormal E
    let factor := ∃ (C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (d : Fin (k + 1) → ℂ) (μ : ℂ),
      (1 - Cᴴ * C).PosSemidef ∧ (1 - Cᴴ * C).rank = 1 ∧ A = C * diagonal d * Cᴴ + μ • 1
    let scaled := ∃ (U : unitaryGroup (Fin (k + 1)) ℂ) (N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
        (t : ℝ) (μ : ℂ), IsStarNormal N ∧ 0 ≤ t ∧ t < 1 ∧
      let M := diagonal (fun i : Fin (k + 1) ↦ if i = Fin.last k then (t : ℂ) else 1)
      A = U.val * (M * N * M + μ • 1) * U.valᴴ
    (complete ↔ factor) ∧ (complete ↔ scaled) := by
  change (Completion A ↔ Factor A) ∧ (Completion A ↔ Scaled A)
  exact ⟨⟨extract hn, scaled_complete ∘ scale_of_factor⟩,
    ⟨scale_of_factor ∘ extract hn, scaled_complete⟩⟩

end Matrix.NormalBorder
