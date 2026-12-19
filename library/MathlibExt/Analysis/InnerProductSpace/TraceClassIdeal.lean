/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import MathlibExt.Analysis.InnerProductSpace.TraceClass
import MathlibExt.Analysis.InnerProductSpace.DouglasLemma

/-!
# The trace-class ideal and its cyclic trace

We use absolutely convergent sums of rank-one operators. Douglas' lemma lets us pass
between an operator and its modulus; expanding the square root of the modulus in a Hilbert
basis then identifies finite trace mass with the existence of such a sum.

## References

- [J. Peterson, *Notes on von Neumann algebras* (§2.1 and Theorem 2.3.1)][peterson2013vonneumann].
-/

open scoped ENNReal InnerProductSpace
open InnerProductSpace

noncomputable section

namespace ContinuousLinearMap

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

-- Absolute convergence in the rank-one norm gives an operator-norm expansion.
private structure Expansion (A : H →L[ℂ] H) where
  ι : Type u
  x : ι → H
  y : ι → H
  summable : Summable fun i => ‖x i‖ * ‖y i‖
  hasSum : HasSum (fun i => rankOne ℂ (x i) (y i)) A

private def Expansion.left {A : H →L[ℂ] H} (e : Expansion A) (B : H →L[ℂ] H) :
    Expansion (B * A) where
  ι := e.ι
  x i := B (e.x i)
  y := e.y
  summable := .of_nonneg_of_le (fun _ => by positivity) (fun i =>
    (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)).trans_eq (mul_assoc ..))
    (e.summable.mul_left ‖B‖)
  hasSum := by simpa only [mul_def, comp_rankOne] using e.hasSum.mul_left B

variable [CompleteSpace H]

private def Expansion.right {A : H →L[ℂ] H} (e : Expansion A) (B : H →L[ℂ] H) :
    Expansion (A * B) where
  ι := e.ι
  x := e.x
  y i := B.adjoint (e.y i)
  summable := .of_nonneg_of_le (fun _ => by positivity) (fun i => calc
    ‖e.x i‖ * ‖B.adjoint (e.y i)‖ ≤ ‖e.x i‖ * (‖B.adjoint‖ * ‖e.y i‖) := by
      gcongr; exact B.adjoint.le_opNorm _
    _ = ‖B.adjoint‖ * (‖e.x i‖ * ‖e.y i‖) := mul_left_comm ..)
    (e.summable.mul_left ‖B.adjoint‖)
  hasSum := by simpa only [mul_def, rankOne_comp] using e.hasSum.mul_right B

private def Expansion.starred {A : H →L[ℂ] H} (e : Expansion A) : Expansion A.adjoint where
  ι := e.ι
  x := e.y
  y := e.x
  summable := by simpa only [mul_comm] using e.summable
  hasSum := by
    have h := e.hasSum.mapL adjoint.toLinearIsometry.toContinuousLinearMap
    change HasSum (fun i => (rankOne ℂ (e.x i) (e.y i)).adjoint) A.adjoint at h
    simpa only [adjoint_rankOne] using h

-- Addition concatenates two expansions; left multiplication by a scalar operator gives
-- scalar multiplication without making a choice of normalizations for the vectors.
private def expansionSpace (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Submodule ℂ (H →L[ℂ] H) where
  carrier := {A : H →L[ℂ] H | Nonempty (Expansion A)}
  zero_mem' := ⟨⟨PEmpty, PEmpty.elim, PEmpty.elim, .of_finite, hasSum_empty⟩⟩
  add_mem' := by
    rintro A B ⟨e⟩ ⟨f⟩
    exact ⟨⟨e.ι ⊕ f.ι, Sum.elim e.x f.x, Sum.elim e.y f.y,
      .sum _ e.summable f.summable, .sum e.hasSum f.hasSum⟩⟩
  smul_mem' := by
    rintro c A ⟨e⟩
    exact ⟨by simpa only [smul_mul_assoc, one_mul] using e.left (c • 1)⟩

-- Cauchy–Schwarz in the coordinate space bounds the whole absolute diagonal of
-- a rank-one operator, not just its individual entries.
omit [CompleteSpace H] in
private theorem rankOne_diagonal_bound {ι : Type*} (b : HilbertBasis ι ℂ H) (x y : H) :
    ∑' j, ‖⟪b j, rankOne ℂ x y (b j)⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
  have h := lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
    (by simpa using Real.HolderConjugate.two_two) (b.repr x) (b.repr y)
  simpa only [inner_right_rankOne_apply, norm_mul, norm_inner_symm y (b _),
    b.repr_apply_apply, b.repr.norm_map] using h

-- Absolute convergence on the product of the two index sets justifies exchanging
-- the sum over the expansion with the sum over the test basis, even for uncountable sets.
omit [CompleteSpace H] in
private theorem Expansion.diagonal {A : H →L[ℂ] H} (e : Expansion A) {κ : Type*}
    (b : HilbertBasis κ ℂ H) :
    HasSum (fun j => ⟪b j, A (b j)⟫_ℂ) (∑' i, ⟪e.y i, e.x i⟫_ℂ) := by
  let f (i : e.ι) (j : κ) := ⟪b j, rankOne ℂ (e.x i) (e.y i) (b j)⟫_ℂ
  have h : Summable (Function.uncurry f) := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2 ⟨fun i =>
      b.summable_norm_diagonal_rankOne (e.x i) (e.y i), ?_⟩
    exact .of_nonneg_of_le (fun i => tsum_nonneg fun _ => norm_nonneg _)
      (fun i => rankOne_diagonal_bound b (e.x i) (e.y i)) e.summable
  have hr (i : e.ι) : ∑' j, f i j = ⟪e.y i, e.x i⟫_ℂ :=
    b.basisTrace_rankOne (e.x i) (e.y i)
  have hc (j : κ) : HasSum (fun i => f i j) ⟪b j, A (b j)⟫_ℂ :=
    (e.hasSum.mapL (apply ℂ H (b j))).mapL (innerSL ℂ (b j))
  have hd := h.prod_symm.prod.hasSum
  simp only [Function.uncurry_apply_pair, Prod.swap_prod_mk] at hd
  rw [h.tsum_comm] at hd
  simpa only [(hc _).tsum_eq, hr] using hd

private theorem Expansion.compact {A : H →L[ℂ] H} (e : Expansion A) : IsCompactOperator A := by
  apply isCompactOperator_of_tendsto e.hasSum
  apply Filter.Eventually.of_forall
  intro s
  apply (compactOperator (RingHom.id ℂ) H H).sum_mem
  intro i _
  exact (isCompactOperator_of_locallyCompactSpace_rng (toSpanSingleton ℂ (e.x i))).comp_clm
    (innerSL ℂ (e.y i))

-- Use Douglas' lemma on adjoints to factor on the left.
open MathlibExt.Analysis.InnerProductSpace.DouglasLemma in
private theorem left_factor_of_norm_le (S T : H →L[ℂ] H) (h : ∀ x, ‖S x‖ ≤ ‖T x‖) :
    ∃ U : H →L[ℂ] H, S = U * T := by
  obtain ⟨C, hC, -⟩ := exists_factorization_of_majorization S.adjoint T.adjoint zero_le_one
    (by simpa using h)
  refine ⟨C.adjoint, ?_⟩
  simpa only [adjoint_adjoint, adjoint_comp, mul_def] using
    congrArg (fun B : H →L[ℂ] H => B.adjoint) hC

private theorem norm_abs_apply (A : H →L[ℂ] H) (x : H) : ‖CFC.abs A x‖ = ‖A x‖ := by
  have h : (CFC.abs A).adjoint * CFC.abs A = A.adjoint * A := by
    rw [(CFC.abs_nonneg A).isSelfAdjoint.adjoint_eq, CFC.abs_mul_abs, star_eq_adjoint]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [mul_def, comp_apply, adjoint_inner_right, inner_self_eq_norm_sq] using
    congrArg (fun T : H →L[ℂ] H => RCLike.re ⟪x, T x⟫_ℂ) h

private theorem Expansion.traceMass_lt_top {A : H →L[ℂ] H} (e : Expansion A) {κ : Type*}
    (b : HilbertBasis κ ℂ H) : b.traceMass A < ∞ := by
  obtain ⟨U, hU⟩ := left_factor_of_norm_le (CFC.abs A) A (fun x => (norm_abs_apply A x).le)
  have ea : Expansion (CFC.abs A) := hU ▸ e.left U
  apply Summable.tsum_ofReal_lt_top
  apply ((ea.diagonal b).summable.norm).of_norm_bounded
  intro i
  rw [Real.norm_eq_abs, norm_inner_symm (b i)]
  exact Complex.abs_re_le_norm _

-- Expand a positive square by applying its self-adjoint square root to both
-- vectors in the resolution of the identity.
private theorem expansion_square {κ : Type u} (b : HilbertBasis κ ℂ H) (S : H →L[ℂ] H)
    (hS : S.adjoint = S) (hs : Summable fun i => ‖S (b i)‖ * ‖S (b i)‖) :
    Nonempty (Expansion (S * S)) := by
  let r (i : κ) := rankOne ℂ (S (b i)) (S (b i))
  have hr : Summable r := .of_norm (by simpa only [r, norm_rankOne] using hs)
  have heq : ∑' i, r i = S * S := by
    ext x
    apply ((hr.hasSum.mapL (apply ℂ H x)).unique ?_)
    change HasSum (fun i => rankOne ℂ (S (b i)) (S (b i)) x) (S (S x))
    simpa only [rankOne_apply, b.repr_apply_apply, map_smul, ← adjoint_inner_left S, hS] using
      (b.hasSum_repr (S x)).mapL S
  exact ⟨⟨κ, fun i => S (b i), fun i => S (b i), hs, heq ▸ hr.hasSum⟩⟩

private theorem expansion_of_traceClass {A : H →L[ℂ] H} (h : A.IsTraceClass) :
    Nonempty (Expansion A) := by
  obtain ⟨κ, b, hb⟩ := h
  let S := CFC.sqrt (CFC.abs A)
  have hS : S.adjoint = S := (CFC.sqrt_nonneg _).isSelfAdjoint.adjoint_eq
  have hSq : S * S = CFC.abs A := CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg A)
  have hd (i : κ) : (⟪CFC.abs A (b i), b i⟫_ℂ).re = ‖S (b i)‖ ^ 2 := by
    calc (⟪CFC.abs A (b i), b i⟫_ℂ).re = (⟪S.adjoint (S (b i)), b i⟫_ℂ).re := by
          rw [hS, ← hSq]; rfl
      _ = ‖S (b i)‖ ^ 2 := by
        rw [adjoint_inner_left]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) (S (b i))
  have hs := ENNReal.summable_toReal (show b.traceMass A ≠ ∞ from hb.ne)
  simp only [hd, ENNReal.toReal_ofReal (sq_nonneg _)] at hs
  obtain ⟨e⟩ := expansion_square b S hS (by simpa only [sq] using hs)
  obtain ⟨U, hU⟩ := left_factor_of_norm_le A (CFC.abs A) (fun x => (norm_abs_apply A x).ge)
  rw [hU, ← hSq]
  exact ⟨e.left U⟩

private def traceInBasis {κ : Type*} (b : HilbertBasis κ ℂ H) : expansionSpace H →ₗ[ℂ] ℂ where
  toFun A := ∑' j, ⟪b j, A.val (b j)⟫_ℂ
  map_add' A B := by
    obtain ⟨e⟩ : Nonempty (Expansion A.val) := A.property
    obtain ⟨f⟩ : Nonempty (Expansion B.val) := B.property
    simpa only [Submodule.coe_add, add_apply, inner_add_right] using
      (e.diagonal b).summable.tsum_add (f.diagonal b).summable
  map_smul' c A := by simp [inner_smul_right, tsum_mul_left]

public section

/-- **The trace-class ideal and its cyclic trace.** Let $H$ be a complex Hilbert space, not
necessarily separable. For a bounded operator $A$ and an orthonormal basis $(e_i)$ of $H$,
the nonnegative sum $\sum_i \langle |A|e_i,e_i\rangle$ is finite if and only if $A$ is trace
class, independently of the basis. Here $|A|$ is the positive square root of $A^*A$.
The trace-class operators form a complex vector space of compact operators closed under adjoints
and under multiplication on either side by any bounded operator. On this ideal there is a
complex-linear trace $\operatorname{tr}$: in every orthonormal basis, the sum
$\sum_i \langle e_i,Ae_i\rangle$ converges absolutely to $\operatorname{tr}(A)$, with the inner
product linear in its second argument. For trace-class $A$ and bounded $B$,
$\operatorname{tr}(AB)=\operatorname{tr}(BA)$.

Source: J. Peterson, [*Notes on von Neumann algebras*](https://math.vanderbilt.edu/peters10/teaching/spring2013/vonNeumannAlgebras.pdf),
Vanderbilt University course notes, version of April 5, 2013, §2.1: Lemma 2.1.1, Corollary
2.1.3, Lemma 2.1.4 and Theorem 2.1.5; the finite-rank approximation remark after Theorem
2.1.5 and Theorem 2.3.1 give compactness. -/
theorem exists_traceClass_ideal_trace
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    ∃ (J : Submodule ℂ (H →L[ℂ] H)) (tr : J →ₗ[ℂ] ℂ),
      (∀ A : H →L[ℂ] H, A ∈ J ↔ A.IsTraceClass) ∧
      (∀ (A : H →L[ℂ] H) (ι : Type v) (b : HilbertBasis ι ℂ H),
        b.traceMass A < ∞ ↔ A.IsTraceClass) ∧
      ∀ A : J, IsCompactOperator A.val ∧ A.val.adjoint ∈ J ∧
        (∀ (ι : Type v) (b : HilbertBasis ι ℂ H),
          ∃ h : Summable (fun i => ‖⟪b i, A.val (b i)⟫_ℂ‖), b.basisTrace A.val h = tr A) ∧
        ∀ B : H →L[ℂ] H, ∃ (hAB : A.val * B ∈ J) (hBA : B * A.val ∈ J),
          tr ⟨A.val * B, hAB⟩ = tr ⟨B * A.val, hBA⟩ := by
  obtain ⟨_, b₀, _⟩ := exists_hilbertBasis ℂ H
  refine ⟨expansionSpace H, traceInBasis b₀, ?_, ?_, ?_⟩
  · intro A
    exact ⟨fun ⟨e⟩ => b₀.isTraceClass_of_traceMass_lt_top (e.traceMass_lt_top b₀),
      expansion_of_traceClass⟩
  · intro A ι b
    exact ⟨b.isTraceClass_of_traceMass_lt_top, fun h =>
      (expansion_of_traceClass h).elim fun e => e.traceMass_lt_top b⟩
  · intro A
    obtain ⟨e⟩ : Nonempty (Expansion A.val) := A.property
    refine ⟨e.compact, ⟨e.starred⟩, ?_, ?_⟩
    · intro ι b
      exact ⟨(e.diagonal b).summable.norm,
        (e.diagonal b).tsum_eq.trans (e.diagonal b₀).tsum_eq.symm⟩
    · intro B
      refine ⟨⟨e.right B⟩, ⟨e.left B⟩, ((e.right B).diagonal b₀).tsum_eq.trans ?_⟩
      exact (tsum_congr fun i => adjoint_inner_left B (e.x i) (e.y i)).trans
        ((e.left B).diagonal b₀).tsum_eq.symm

end

end ContinuousLinearMap
