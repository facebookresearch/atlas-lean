/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Simultaneous triangularization from a rank-one commutator

Consider the kernel and image of a singular shift of one operator. If the commutator has
one-dimensional range, one of these subspaces is invariant under the other operator too.
Induction on a common invariant subspace and its quotient then produces a single ordered
basis for both operators.

## Main result

* `Matrix.exists_common_upperTriangular_basis_of_rank_commutator_le_one`: Laffey's pair theorem.
-/

public section

namespace Matrix

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private abbrev Op (V : Type*) [AddCommGroup V] [Module ℂ V] := Module.End ℂ V
private abbrev commut (A B : Op V) := A * B - B * A
private abbrev Low (A B : Op V) := finrank ℂ (commut A B).range ≤ 1

private theorem line_invariant (f : Op V) (a : ℂ) (x : V) (h : f x = a • x) :
    ℂ ∙ x ≤ (ℂ ∙ x).comap f := by
  rw [Submodule.span_singleton_le_iff_mem]; change f x ∈ ℂ ∙ x; rw [h]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)

-- Write F = A − aI. For x in ker F, the commutator sends x to F(Bx), in the image of F.
-- If the commutator direction is outside that image, this forces F(Bx) = 0. In the other
-- case B(Fx) = F(Bx) − [A,B]x is in the image of F for every x.
private theorem reducing_space [FiniteDimensional ℂ V] (hn : 1 < finrank ℂ V) (A B : Op V)
    (h : Low A B) : ∃ W : Submodule ℂ V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ W ≤ W.comap A ∧ W ≤ W.comap B := by
  have : Nontrivial V := Module.finrank_pos_iff.mp (lt_trans zero_lt_one hn)
  obtain ⟨a, ha⟩ := A.exists_eigenvalue
  let F := A - a • 1
  have hk : F.ker ≠ ⊥ := by
    simpa only [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def] using ha
  by_cases hf : F = 0
  · have he : A = a • 1 := sub_eq_zero.mp hf
    obtain ⟨b, hb⟩ := B.exists_eigenvalue
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hb
    have hd : finrank ℂ (ℂ ∙ x) = 1 := finrank_span_singleton hx0
    refine ⟨_, (Submodule.ne_bot_iff _).mpr ⟨x, Submodule.mem_span_singleton_self x, hx0⟩,
      (Submodule.lt_top_of_finrank_lt_finrank (hd ▸ hn)).ne, line_invariant A a x (by rw [he]; rfl),
      line_invariant B b x (Module.End.mem_eigenspace_iff.mp hx)⟩
  have shift (x : V) : F (B x) - B (F x) = commut A B x := by
    change (A (B x) - a • B x) - B (A x - a • x) = A (B x) - B (A x)
    rw [map_sub, map_smul]; abel
  have commute_shift (x : V) : A (F x) = F (A x) := by
    change A (A x - a • x) = A (A x) - a • A x; simp
  obtain ⟨u, hu⟩ := (finrank_le_one_iff (K := ℂ) (V := (commut A B).range)).mp h
  have direction (x : V) : ∃ c : ℂ, c • u.val = commut A B x := by
    obtain ⟨c, hc⟩ := hu ⟨_, LinearMap.mem_range_self _ x⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  by_cases hr : u.val ∈ F.range
  · refine ⟨F.range, fun he ↦ hf (LinearMap.range_eq_bot.mp he),
      fun he ↦ hk (LinearMap.ker_eq_bot_iff_range_eq_top.mpr he), ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨A x, (commute_shift x).symm⟩
    · rintro _ ⟨x, rfl⟩; obtain ⟨c, hc⟩ := direction x
      have hd : commut A B x ∈ F.range := hc ▸ F.range.smul_mem c hr
      have hbx : F (B x) - commut A B x = B (F x) := by rw [← shift]; abel
      change B (F x) ∈ F.range
      exact hbx ▸ F.range.sub_mem (LinearMap.mem_range_self _ _) hd
  · refine ⟨F.ker, hk, fun he ↦ hf (LinearMap.ker_eq_top.mp he), ?_, ?_⟩
    · intro x hx; change F x = 0 at hx; change F (A x) = 0; rw [← commute_shift, hx, map_zero]
    · intro x hx; change F x = 0 at hx; change F (B x) = 0
      have eq := shift x; rw [hx, map_zero, sub_zero] at eq
      obtain ⟨c, hc⟩ := direction x
      by_cases hz : c = 0
      · simpa [hz] using eq.trans hc.symm
      · exfalso; apply hr
        have mem : c • u.val ∈ F.range := (eq.trans hc.symm) ▸ LinearMap.mem_range_self F (B x)
        simpa [smul_smul, hz] using F.range.smul_mem c⁻¹ mem

private theorem low_restrict [FiniteDimensional ℂ V] {A B : Op V} (h : Low A B)
    (W : Submodule ℂ V) (ha : W ≤ W.comap A) (hb : W ≤ W.comap B) :
    Low (A.restrict ha) (B.restrict hb) := by
  let D := commut (A.restrict ha) (B.restrict hb)
  have inc : D.range.map W.subtype ≤ (commut A B).range := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x.val, rfl⟩
  exact (D.range.equivMapOfInjective W.subtype W.injective_subtype).finrank_eq.le.trans
    ((Submodule.finrank_mono inc).trans h)

private theorem low_quotient [FiniteDimensional ℂ V] {A B : Op V} (h : Low A B)
    (W : Submodule ℂ V) (ha : W ≤ W.comap A) (hb : W ≤ W.comap B) :
    Low (W.mapQ W A ha) (W.mapQ W B hb) := by
  have inc : (commut (W.mapQ W A ha) (W.mapQ W B hb)).range ≤ (commut A B).range.map W.mkQ := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := W.mkQ_surjective x
    exact ⟨commut A B v, LinearMap.mem_range_self _ _, rfl⟩
  exact (Submodule.finrank_mono inc).trans ((Submodule.finrank_map_le _ _).trans h)

-- List the basis of W first and then the lifts of a basis of the quotient. The diagonal
-- blocks are the restriction and quotient matrices; the lower-left block vanishes.
private theorem combine {r s n : ℕ} (hn : r + s = n) {W : Submodule ℂ V}
    (w : Basis (Fin r) ℂ W) (q : Basis (Fin s) ℂ (V ⧸ W)) (f : Op V) (hf : W ≤ W.comap f)
    (hw : (LinearMap.toMatrix w w (f.restrict hf)).IsUpperTriangular)
    (hq : (LinearMap.toMatrix q q (W.mapQ W f hf)).IsUpperTriangular) :
    let b := (w.sumQuot q).reindex (finSumFinEquiv.trans (finCongr hn))
    (LinearMap.toMatrix b b f).IsUpperTriangular := by
  dsimp only
  let e : Fin r ⊕ Fin s ≃ Fin n := finSumFinEquiv.trans (finCongr hn)
  change (LinearMap.toMatrix ((w.sumQuot q).reindex e)
    ((w.sumQuot q).reindex e) f).IsUpperTriangular
  intro i j hji
  obtain ⟨i | i, rfl⟩ := e.surjective i
  · obtain ⟨j | j, rfl⟩ := e.surjective j
    · have hj : j < i := hji
      simp only [LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
        Equiv.symm_apply_apply, Basis.sumQuot_inl]
      rw [Basis.sumQuot_repr_inl_of_mem w q _ (hf (w j).property)]
      simpa only [LinearMap.toMatrix_apply, LinearMap.restrict_apply] using hw hj
    · change r + j.val < i.val at hji; omega
  · obtain ⟨j | j, rfl⟩ := e.surjective j
    · simp only [LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
        Equiv.symm_apply_apply, Basis.sumQuot_inl]
      exact w.sumQuot_repr_inr_of_mem q _ (hf (w j).property) i
    · have hj : j < i := by change r + j.val < r + i.val at hji; omega
      simp only [LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
        Equiv.symm_apply_apply, Basis.sumQuot_repr_inr, Submodule.mkQ_apply]
      rw [← Submodule.mapQ_apply W W f (h := hf), Basis.sumQuot_inr]
      simpa only [LinearMap.toMatrix_apply] using hq hj

private theorem triangular {n : ℕ} [FiniteDimensional ℂ V] (hd : finrank ℂ V = n) {A B : Op V}
    (h : Low A B) : ∃ b : Basis (Fin n) ℂ V, (LinearMap.toMatrix b b A).IsUpperTriangular ∧
      (LinearMap.toMatrix b b B).IsUpperTriangular := by
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hn : 1 < n
    · obtain ⟨W, hW, hWt, ha, hb⟩ := reducing_space (hd ▸ hn) A B h
      have hsum := W.finrank_quotient_add_finrank
      have hwpos : 0 < finrank ℂ W :=
        Nat.pos_of_ne_zero fun hz ↦ hW (Submodule.finrank_eq_zero.mp hz)
      have hquot : 0 < finrank ℂ (V ⧸ W) := by
        by_contra! hz
        exact hWt (Submodule.eq_top_of_finrank_eq (by omega))
      obtain ⟨w, hwa, hwb⟩ := ih (finrank ℂ W) (by omega) rfl (low_restrict h W ha hb)
      obtain ⟨q, hqa, hqb⟩ := ih (finrank ℂ (V ⧸ W)) (by omega) rfl (low_quotient h W ha hb)
      have he : finrank ℂ W + finrank ℂ (V ⧸ W) = n := by omega
      exact ⟨_, combine he w q A ha hwa hqa, combine he w q B hb hwb hqb⟩
    · let b := finBasisOfFinrankEq ℂ V hd
      exact ⟨b, fun {i j} hj ↦ False.elim (by change j.val < i.val at hj; omega),
        fun {i j} hj ↦ False.elim (by change j.val < i.val at hj; omega)⟩

/-- **Laffey's rank-one commutator criterion.** If $A,B$ are complex $n\times n$ matrices and
$AB-BA$ has rank at most one, there is a single ordered basis of $\mathbb C^n$ in which both
matrices are upper triangular.

Source: M. Omladič, H. Radjavi and K. Šivic, *On approximate commutativity of spaces of matrices*,
Linear Algebra Appl. 676 (2023), 251–266, DOI 10.1016/j.laa.2023.06.026; read in
[arXiv:2209.08074v2](https://arxiv.org/pdf/2209.08074v2), Theorem 6 and its introduction, p. 7.
They describe their complex matrix-space theorem as extending a result of Laffey, independently
found by Barth and Elencwajg. The pair case follows by taking the span of $A,B$: the commutator
of $aA+bB$ and $cA+dB$ is $(ad-bc)(AB-BA)$. -/
theorem exists_common_upperTriangular_basis_of_rank_commutator_le_one {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (h : (A * B - B * A).rank ≤ 1) :
    ∃ b : Basis (Fin n) ℂ (Fin n → ℂ), (LinearMap.toMatrix b b A.mulVecLin).IsUpperTriangular ∧
      (LinearMap.toMatrix b b B.mulVecLin).IsUpperTriangular := by
  apply triangular (by simp : finrank ℂ (Fin n → ℂ) = n)
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Op (Fin n → ℂ) := toLinAlgEquiv'
  have he : e (A * B - B * A) = e A * e B - e B * e A := by rw [map_sub, map_mul, map_mul]
  rw [← Matrix.finrank_range_mulVecLin] at h
  change finrank ℂ (e (A * B - B * A)).range ≤ 1 at h
  rw [he] at h
  exact h

end Matrix
