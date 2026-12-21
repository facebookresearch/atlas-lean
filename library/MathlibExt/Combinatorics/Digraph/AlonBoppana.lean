/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.Spectral

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# An Alon–Boppana bound for almost-normal digraphs

`Digraph.exists_card_le_of_isRNormal` bounds the number of vertices of weakly connected
`k`-regular digraphs of fixed positive period and fixed `r`-normality bound when the
nontrivial spectral radius is at most `√k - ε` for a fixed positive `ε`. Digraphs may have loops,
with at most one arc for each ordered pair. Weak connectivity is connectivity of
`Digraph.toSimpleGraphInclusive`.

Promoted from an earlier FormalizedPapers formalization of O. Parzanchevski,
*Ramanujan graphs and digraphs*, arXiv:1804.08028v4, Theorem 4.3, which is stated for `k ≥ 2`;
the degrees `k = 0` and `k = 1` are derived here.
-/

@[expose] public section

noncomputable section

namespace Digraph

open scoped Matrix ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator Topology NNReal ENNReal
open Finset Filter Module

private lemma matrix_det_lower {s : ℕ} (B : Matrix (Fin s) (Fin s) ℂ)
    {a : ℝ} (ha : ∀ z ∈ spectrum ℂ B, ‖z‖ ≤ a) (z : ℂ) (hz : a ≤ ‖z‖) :
    (‖z‖ - a) ^ s ≤ ‖(Matrix.scalar (Fin s) z - B).det‖ := by
  have hroot : ∀ w ∈ B.charpoly.roots, ‖w‖ ≤ a := by
    intro w hw
    exact ha w (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hw))
  have hprod : ∀ (l : Multiset ℂ), (∀ w ∈ l, ‖w‖ ≤ a) →
      (‖z‖ - a) ^ l.card ≤ ‖(l.map (z - ·)).prod‖ := by
    intro l
    induction l using Multiset.induction_on with
    | empty => simp
    | @cons w l ih =>
      intro h
      have hw : ‖z‖ - a ≤ ‖z - w‖ :=
        (sub_le_sub_left (h w (by simp)) _).trans (norm_sub_norm_le z w)
      have hl := ih (fun u hu => h u (by simp [hu]))
      simpa [pow_succ, mul_comm] using
        mul_le_mul hw hl (pow_nonneg (sub_nonneg.mpr hz) _) (norm_nonneg _)
  have hc : B.charpoly.roots.card = s := by
    rw [← (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [← Matrix.eval_charpoly, (IsAlgClosed.splits B.charpoly).eval_eq_prod_roots_of_monic
    B.charpoly_monic]
  simpa only [hc] using hprod _ hroot

private lemma compact_spectral_ball (s : ℕ) (K a : ℝ) :
    IsCompact {B : Matrix (Fin s) (Fin s) ℂ |
      ‖B‖ ≤ K ∧ ∀ z ∈ spectrum ℂ B, ‖z‖ ≤ a} := by
  let S : Set (Matrix (Fin s) (Fin s) ℂ) :=
    {B | ‖B‖ ≤ K ∧ ∀ z : ℂ, a ≤ ‖z‖ →
      (‖z‖ - a) ^ s ≤ ‖(Matrix.scalar (Fin s) z - B).det‖}
  have hS : IsClosed S := by
    rw [show S = {B | ‖B‖ ≤ K} ∩ {B | ∀ z : ℂ, a ≤ ‖z‖ →
      (‖z‖ - a) ^ s ≤ ‖(Matrix.scalar (Fin s) z - B).det‖} from Set.ofPred_and]
    apply IsClosed.inter (isClosed_le continuous_norm continuous_const)
    change IsClosed {B : Matrix (Fin s) (Fin s) ℂ | ∀ z : ℂ, ∀ _ : a ≤ ‖z‖,
      (‖z‖ - a) ^ s ≤ ‖(Matrix.scalar (Fin s) z - B).det‖}
    rw [← Set.iInter_ofPred]
    apply isClosed_iInter
    intro z
    rw [← Set.iInter_ofPred]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  have heq : S = {B : Matrix (Fin s) (Fin s) ℂ |
      ‖B‖ ≤ K ∧ ∀ z ∈ spectrum ℂ B, ‖z‖ ≤ a} := by
    ext B
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h z hz
      by_contra hn
      have hp : 0 < (‖z‖ - a) ^ s := pow_pos (sub_pos.mpr (lt_of_not_ge hn)) _
      have hd : (Matrix.scalar (Fin s) z - B).det = 0 := by
        rw [← Matrix.eval_charpoly]
        exact (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz).eq_zero
      have := h z (le_of_lt (lt_of_not_ge hn))
      rw [hd, norm_zero] at this
      exact (not_lt_of_ge this) hp
    · intro h z hz
      exact matrix_det_lower B h z hz
  rw [← heq]
  exact (isCompact_closedBall (0 : Matrix (Fin s) (Fin s) ℂ) K).of_isClosed_subset hS
    (fun B hB => by simpa only [Metric.mem_closedBall, dist_zero_right] using hB.1)

private lemma exists_contracting_power {s : ℕ} (B : Matrix (Fin s) (Fin s) ℂ)
    {a : ℝ} (ha1 : a < 1)
    (hB : ∀ z ∈ spectrum ℂ B, ‖z‖ ≤ a) :
    ∃ p : ℕ, 0 < p ∧ ‖B ^ p‖ < 1 := by
  have hs : spectralRadius ℂ B ≤ ENNReal.ofReal a := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz => ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hB z hz)
  have hs1 : spectralRadius ℂ B < 1 :=
    hs.trans_lt (by simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ha1)
  have he := (spectrum.gelfand_formula B).eventually (gt_mem_nhds hs1)
  obtain ⟨p, hp, hnorm⟩ := (he.and (eventually_gt_atTop 0)).exists
  refine ⟨p, hnorm, ?_⟩
  by_contra hn
  have hge : (1 : ℝ≥0∞) ≤ ‖B ^ p‖₊ := by
    exact_mod_cast (le_of_not_gt hn : 1 ≤ ‖B ^ p‖)
  exact (not_lt_of_ge (ENNReal.one_le_rpow hge (by positivity))) hp

private lemma small_power_factorial_mono {s : ℕ} (B : Matrix (Fin s) (Fin s) ℂ)
    {l L : ℕ} (hlL : l ≤ L) {c : ℝ} (hc1 : c ≤ 1)
    (hB : ‖B ^ l.factorial‖ < c) : ‖B ^ L.factorial‖ < c := by
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hlL
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    exact Nat.factorial_ne_zero _ hq
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
  rw [hq, pow_mul]
  calc
    ‖(B ^ l.factorial) ^ (q + 1)‖ ≤ ‖B ^ l.factorial‖ ^ (q + 1) := norm_pow_le' _ (Nat.succ_pos q)
    _ ≤ ‖B ^ l.factorial‖ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hB.le.trans hc1))
    _ < c := hB

private lemma exists_small_factorial {s : ℕ} (B : Matrix (Fin s) (Fin s) ℂ)
    {a : ℝ} (ha1 : a < 1)
    (hB : ∀ z ∈ spectrum ℂ B, ‖z‖ ≤ a) :
    ∃ l : ℕ, ‖B ^ l.factorial‖ < (1 / 2 : ℝ) := by
  obtain ⟨p, hp, hpow⟩ := exists_contracting_power B ha1 hB
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hpow
  have hq0 : 0 < q := by
    by_contra h
    have : q = 0 := Nat.eq_zero_of_not_pos h
    norm_num [this] at hq
  let n := p * q
  have hn : 0 < n := Nat.mul_pos hp hq0
  have hnB : ‖B ^ n‖ < (1 / 2 : ℝ) := by
    rw [show n = p * q from rfl, pow_mul]
    exact (norm_pow_le' _ hq0).trans_lt hq
  obtain ⟨d, hd⟩ := Nat.dvd_factorial hn (le_refl n)
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, mul_zero] at hd
    exact Nat.factorial_ne_zero _ hd
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
  refine ⟨n, ?_⟩
  rw [hd, pow_mul]
  apply (norm_pow_le' _ (Nat.succ_pos d)).trans_lt
  apply lt_of_le_of_lt _ hnB
  rw [pow_succ]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (hnB.le.trans (by norm_num)))

private lemma uniform_small_factorial_dim (s : ℕ) (K : ℝ) {a : ℝ} (ha1 : a < 1) :
    ∃ l : ℕ, ∀ B : Matrix (Fin s) (Fin s) ℂ,
      ‖B‖ ≤ K → (∀ z ∈ spectrum ℂ B, ‖z‖ ≤ a) → ‖B ^ l.factorial‖ < (1 / 2 : ℝ) := by
  let U : ℕ → Set (Matrix (Fin s) (Fin s) ℂ) := fun l => {B | ‖B ^ l.factorial‖ < 1 / 2}
  have ho : ∀ l, IsOpen (U l) := fun l => isOpen_lt (by fun_prop) continuous_const
  have hc : {B : Matrix (Fin s) (Fin s) ℂ | ‖B‖ ≤ K ∧
      ∀ z ∈ spectrum ℂ B, ‖z‖ ≤ a} ⊆ ⋃ l, U l := by
    intro B hB
    obtain ⟨l, hl⟩ := exists_small_factorial B ha1 hB.2
    exact Set.mem_iUnion.mpr ⟨l, hl⟩
  have hm : Monotone U := by
    intro l L h B hB
    exact small_power_factorial_mono B h (by norm_num) hB
  obtain ⟨l, hl⟩ := (compact_spectral_ball s K a).elim_directed_cover U ho hc hm.directed_le
  exact ⟨l, fun B hK hB => hl ⟨hK, hB⟩⟩

private lemma uniform_small_factorial (r : ℕ) (K : ℝ) {a : ℝ} (ha1 : a < 1) :
    ∃ l : ℕ, ∀ s ≤ r, ∀ B : Matrix (Fin s) (Fin s) ℂ,
      ‖B‖ ≤ K → (∀ z ∈ spectrum ℂ B, ‖z‖ ≤ a) → ‖B ^ l.factorial‖ < (1 / 2 : ℝ) := by
  induction r with
  | zero =>
    obtain ⟨l, hl⟩ := uniform_small_factorial_dim 0 K ha1
    refine ⟨l, fun s hs => ?_⟩
    have : s = 0 := Nat.eq_zero_of_le_zero hs
    subst s
    exact hl
  | succ r ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨L, hL⟩ := uniform_small_factorial_dim (r + 1) K ha1
    refine ⟨max l L, fun s hs B hK hB => ?_⟩
    rcases Nat.le_succ_iff.mp hs with hs | rfl
    · exact small_power_factorial_mono B (le_max_left _ _) (by norm_num)
        (hl s hs B hK hB)
    · exact small_power_factorial_mono B (le_max_right _ _) (by norm_num)
        (hL B hK hB)

private lemma restrictOperator_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (W : Submodule ℂ E)
    (h : ∀ x ∈ W, T x ∈ W) (p : ℕ) (x : W) :
    ((T.restrict (q := W) h ^ p) x : E) = (T ^ p) x := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [pow_succ', pow_succ']
    change T (↑((T.restrict (q := W) h ^ p) x)) = T ((T ^ p) x)
    rw [ih]

private lemma restrictOperator_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (W : Submodule ℂ E)
    (h : ∀ x ∈ W, T x ∈ W) : ‖T.restrict (q := W) h‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  exact T.le_opNorm x

private lemma spectrum_eigenvector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →L[ℂ] E) {z : ℂ} (hz : z ∈ spectrum ℂ T) :
    ∃ x : E, x ≠ 0 ∧ T x = z • x := by
  have hs : z ∈ spectrum ℂ T.toLinearMap := by
    rw [← AlgEquiv.spectrum_eq (Module.End.toContinuousLinearMap (𝕜 := ℂ) E)]
    exact hz
  obtain ⟨x, hx⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hs).exists_hasEigenvector
  exact ⟨x, hx.2, hx.apply_eq_smul⟩

private lemma conjugate_norm_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) : ‖e.conjStarAlgEquiv T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.norm_map,
    e.symm.norm_map] using T.le_opNorm (e.symm x)

private lemma conjugate_norm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace E] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) : ‖e.conjStarAlgEquiv T‖ = ‖T‖ := by
  apply le_antisymm (conjugate_norm_le e T)
  have h := conjugate_norm_le e.symm (e.conjStarAlgEquiv T)
  simpa only [← LinearIsometryEquiv.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply] using h

private lemma small_power_finite_dimension {r p : ℕ} {K a : ℝ}
    (h : ∀ s ≤ r, ∀ B : Matrix (Fin s) (Fin s) ℂ,
      ‖B‖ ≤ K → (∀ z ∈ spectrum ℂ B, ‖z‖ ≤ a) → ‖B ^ p‖ < (1 / 2 : ℝ))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →L[ℂ] E) (hd : finrank ℂ E ≤ r)
    (hK : ‖T‖ ≤ K) (ha : ∀ z ∈ spectrum ℂ T, ‖z‖ ≤ a) : ‖T ^ p‖ < (1 / 2 : ℝ) := by
  let e := (stdOrthonormalBasis ℂ E).repr
  let f := Matrix.toEuclideanCLM (n := Fin (finrank ℂ E)) (𝕜 := ℂ)
  let B := f.symm (e.conjStarAlgEquiv T)
  have hn : ∀ (U : E →L[ℂ] E), ‖f.symm (e.conjStarAlgEquiv U)‖ = ‖U‖ := by
    intro U
    rw [← Matrix.l2_opNorm_toEuclideanCLM, StarAlgEquiv.apply_symm_apply, conjugate_norm]
  have hbK : ‖B‖ ≤ K := (hn T).le.trans hK
  have hba : ∀ z ∈ spectrum ℂ B, ‖z‖ ≤ a := by
    intro z hz
    have hs : spectrum ℂ B = spectrum ℂ T := by
      rw [show B = f.symm (e.conjStarAlgEquiv T) from rfl,
        AlgEquiv.spectrum_eq, AlgEquiv.spectrum_eq]
    exact ha z (hs ▸ hz)
  have hp := h (finrank ℂ E) hd B hbK hba
  have heq : B ^ p = f.symm (e.conjStarAlgEquiv (T ^ p)) := by
    rw [map_pow, map_pow]
  rw [heq, hn] at hp
  exact hp

private lemma orthogonal_eigenvectors_same {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hG : G.IsRegularOfDegree k) (hconn : G.toSimpleGraphInclusive.Connected) {z : ℂ} (hz : ‖z‖ = (k : ℝ))
    {x y : EuclideanSpace ℂ V} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : G.adjOperator x = z • x) (hy : G.adjOperator y = z • y)
    (hxy : inner ℂ x y = 0) : False := by
  obtain ⟨c, hc⟩ := exists_smul_eq_of_peripheral_eigenvectors G hk hG hconn hz hx hy hx0
  have hc0 : c ≠ 0 := by
    intro h
    exact hy0 (by simpa [h] using hc)
  rw [hc, inner_smul_right] at hxy
  have hxx : inner ℂ x x = 0 := (mul_eq_zero.mp hxy).resolve_left hc0
  exact hx0 (inner_self_eq_zero.mp hxx)

private def BadBlock {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ) (W : Submodule ℂ (EuclideanSpace ℂ V)) : Prop :=
  ∃ (z : ℂ) (x : EuclideanSpace ℂ V), x ∈ W ∧ x ≠ 0 ∧ ‖z‖ = (k : ℝ) ∧ G.adjOperator x = z • x

open scoped Classical in
private lemma bad_blocks_card {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k m : ℕ} (hk : 0 < k) (hm0 : 0 < m)
    (hG : G.IsRegularOfDegree k) (hconn : G.toSimpleGraphInclusive.Connected) (hm : G.HasPeriod m)
    {b : ℕ} (W : Fin b → Submodule ℂ (EuclideanSpace ℂ V))
    (ho : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, inner ℂ x y = 0) :
    (Finset.univ.filter (fun i => BadBlock G k (W i))).card ≤ m := by
  classical
  let S := Finset.univ.filter (fun i => BadBlock G k (W i))
  have hs : ∀ i : S, ∃ (z : ℂ) (x : EuclideanSpace ℂ V),
      x ∈ W i ∧ x ≠ 0 ∧ ‖z‖ = (k : ℝ) ∧ G.adjOperator x = z • x := by
    intro i
    exact (Finset.mem_filter.mp i.property).2
  choose z x hxW hx0 hz hxe using hs
  let R := Polynomial.nthRootsFinset m ((k : ℂ) ^ m)
  have hmem (i : S) : z i ∈ R :=
    (Polynomial.mem_nthRootsFinset hm0 _).mpr
      (pow_eq_of_peripheral_eigenvector G hk hG hconn hm (hz i) (hxe i) (hx0 i))
  let f : S → R := fun i => ⟨z i, hmem i⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have hz' : z i = z j := congrArg Subtype.val hij
    exact orthogonal_eigenvectors_same G hk hG hconn (hz i) (hx0 i) (hx0 j)
      (hxe i) (by rw [hz']; exact hxe j)
      (ho i j hne (x i) (hxW i) (x j) (hxW j))
  have hc : S.card ≤ R.card := by simpa using Fintype.card_le_of_injective f hf
  apply hc.trans
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private lemma sum_norm_sq_basis_independent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (b : OrthonormalBasis ι ℂ E)
    (c : OrthonormalBasis κ ℂ E) (T : E →L[ℂ] E) :
    ∑ i, ‖T (b i)‖ ^ 2 = ∑ j, ‖T (c j)‖ ^ 2 := by
  have he (b : OrthonormalBasis ι ℂ E) : ∑ i, ‖T (b i)‖ ^ 2 =
      (LinearMap.trace ℂ E (T.adjoint * T).toLinearMap).re := by
    rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← T.adjoint_inner_right]
    rfl
  have hf : ∑ j, ‖T (c j)‖ ^ 2 =
      (LinearMap.trace ℂ E (T.adjoint * T).toLinearMap).re := by
    rw [LinearMap.trace_eq_sum_inner _ c, Complex.re_sum]
    apply sum_congr rfl
    intro j _
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← T.adjoint_inner_right]
    rfl
  exact (he b).trans hf.symm

private lemma walk_norm_lower {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] {k : ℕ}
    (hG : G.IsRegularOfDegree k) (p : ℕ) :
    (Fintype.card V : ℝ) * (k : ℝ) ^ p ≤
      ∑ w, ‖(G.adjOperator ^ p) (EuclideanSpace.basisFun V ℂ w)‖ ^ 2 := by
  classical
  simp only [EuclideanSpace.norm_sq_eq, adjOperator_pow_basisFun_apply, Complex.norm_natCast]
  rw [Finset.sum_comm]
  calc
    (Fintype.card V : ℝ) * (k : ℝ) ^ p = ∑ v : V, ∑ w, ((G.adjMatrix ℕ ^ p) v w : ℝ) := by
      simp only [← Nat.cast_sum, hG.sum_adjMatrix_pow_row, Nat.cast_pow, sum_const,
        Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun v _ => sum_le_sum fun w _ => by
      have h := Nat.le_mul_self ((G.adjMatrix ℕ ^ p) v w)
      rw [← pow_two] at h
      exact_mod_cast h

private lemma norm_scaled_operator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) {t : ℝ} (ht : 0 < t) :
    ‖((t : ℂ)⁻¹) • T‖ = t⁻¹ * ‖T‖ := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]

private lemma scaled_power_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) {t : ℝ} (ht : 0 < t) (p : ℕ)
    (h : ‖((((t : ℂ)⁻¹) • T) ^ p)‖ < (1 / 2 : ℝ)) : ‖T ^ p‖ ≤ t ^ p / 2 := by
  rw [smul_pow, norm_smul, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht, inv_pow] at h
  have hp : 0 < t ^ p := pow_pos ht p
  have hsmall' : ‖T ^ p‖ / t ^ p < (1 / 2 : ℝ) := by
    simpa [div_eq_mul_inv, mul_comm] using h
  have hh := (div_lt_iff₀ hp).mp hsmall'
  linarith

private lemma scaled_operator_norm_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) {t : ℝ} (ht : 0 < t)
    (hT : ‖T‖ ≤ t ^ 2) : ‖((t : ℂ)⁻¹) • T‖ ≤ t := by
  calc
    _ = t⁻¹ * ‖T‖ := norm_scaled_operator T ht
    _ ≤ t⁻¹ * t ^ 2 := mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr ht.le)
    _ = t := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

private lemma scaled_small_finite_dimension {r p : ℕ} {t a : ℝ} (ht : 0 < t)
    (hu : ∀ s ≤ r, ∀ B : Matrix (Fin s) (Fin s) ℂ,
      ‖B‖ ≤ t → (∀ z ∈ spectrum ℂ B, ‖z‖ ≤ a) → ‖B ^ p‖ < (1 / 2 : ℝ))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →L[ℂ] E) (hd : finrank ℂ E ≤ r) (hT : ‖T‖ ≤ t ^ 2)
    (hs : ∀ z ∈ spectrum ℂ (((t : ℂ)⁻¹) • T), ‖z‖ ≤ a) :
    ‖T ^ p‖ ≤ t ^ p / 2 := by
  apply scaled_power_bound T ht p
  exact small_power_finite_dimension hu _ hd (scaled_operator_norm_bound T ht hT) hs

private lemma normalized_block_spectrum {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hG : G.IsRegularOfDegree k) (W : Submodule ℂ (EuclideanSpace ℂ V))
    (hi : ∀ x ∈ W, G.adjOperator x ∈ W) (hgood : ¬ BadBlock G k W)
    {a : ℝ} (ha : G.nontrivialSpectralRadius k / Real.sqrt k ≤ a) :
    ∀ z ∈ spectrum ℂ (((Real.sqrt (k : ℝ) : ℂ)⁻¹) • G.adjOperator.restrict (q := W) hi),
      ‖z‖ ≤ a := by
  let t := Real.sqrt (k : ℝ)
  have ht : 0 < t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  let T := G.adjOperator.restrict (q := W) hi
  let U : W →L[ℂ] W := (t⁻¹ : ℂ) • T
  intro z hz
  obtain ⟨x, hx0, hx⟩ := spectrum_eigenvector U hz
  have he : G.adjOperator (x : EuclideanSpace ℂ V) = ((t : ℂ) * z) • (x : EuclideanSpace ℂ V) := by
    have hh := congrArg (fun y : W => (t : ℂ) • y) hx
    change (t : ℂ) • ((t⁻¹ : ℂ) • T x) = (t : ℂ) • (z • x) at hh
    rw [smul_smul, mul_inv_cancel₀ (show (t : ℂ) ≠ 0 by exact_mod_cast ht.ne'),
      one_smul, smul_smul] at hh
    exact congrArg Subtype.val hh
  have hx0' : (x : EuclideanSpace ℂ V) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hne : ‖(t : ℂ) * z‖ ≠ (k : ℝ) := fun h =>
    hgood ⟨_, x, x.property, hx0', h, he⟩
  have hb := norm_eigenvalue_le_nontrivialSpectralRadius G hk hG hne hx0' he
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hb
  exact (le_div_iff₀ ht).mpr (by simpa [mul_comm] using hb) |>.trans ha

private lemma normalized_block_small {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k r p : ℕ} (hk : 0 < k)
    (hG : G.IsRegularOfDegree k) {a : ℝ} (ha : G.nontrivialSpectralRadius k / Real.sqrt k ≤ a)
    (hu : ∀ s ≤ r, ∀ B : Matrix (Fin s) (Fin s) ℂ,
      ‖B‖ ≤ Real.sqrt k → (∀ z ∈ spectrum ℂ B, ‖z‖ ≤ a) → ‖B ^ p‖ < (1 / 2 : ℝ))
    (W : Submodule ℂ (EuclideanSpace ℂ V)) (hd : finrank ℂ W ≤ r)
    (hi : ∀ x ∈ W, G.adjOperator x ∈ W) (hgood : ¬ BadBlock G k W) :
    ‖G.adjOperator.restrict (q := W) hi ^ p‖ ≤ (Real.sqrt k) ^ p / 2 := by
  let t := Real.sqrt (k : ℝ)
  have ht : 0 < t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have ht2 : t ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  let T := G.adjOperator.restrict (q := W) hi
  have hT : ‖T‖ ≤ t ^ 2 := ht2 ▸
    ((restrictOperator_norm G.adjOperator W hi).trans (hG.norm_adjOperator_le))
  have hs : ∀ z ∈ spectrum ℂ (((t : ℂ)⁻¹) • T), ‖z‖ ≤ a :=
    normalized_block_spectrum G hk hG W hi hgood ha
  have hh : ‖T ^ p‖ ≤ t ^ p / 2 :=
    @scaled_small_finite_dimension r p t a ht hu W
      (inferInstance : NormedAddCommGroup W) (inferInstance : InnerProductSpace ℂ W)
      (inferInstance : FiniteDimensional ℂ W) T hd hT hs
  exact hh

private lemma block_trace_bound {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {k m r p : ℕ} (hk : 0 < k)
    (hm0 : 0 < m) (hp : 0 < p) (hG : G.IsRegularOfDegree k) (hconn : G.toSimpleGraphInclusive.Connected)
    (hm : G.HasPeriod m) (hn : G.IsRNormal r) {a : ℝ}
    (ha : G.nontrivialSpectralRadius k / Real.sqrt k ≤ a)
    (hu : ∀ s ≤ r, ∀ B : Matrix (Fin s) (Fin s) ℂ,
      ‖B‖ ≤ Real.sqrt k → (∀ z ∈ spectrum ℂ B, ‖z‖ ≤ a) → ‖B ^ p‖ < (1 / 2 : ℝ)) :
    (Fintype.card V : ℝ) * (k : ℝ) ^ p ≤ (m * r : ℕ) * (k : ℝ) ^ (2 * p) +
      (Fintype.card V : ℝ) * (k : ℝ) ^ p / 4 := by
  classical
  obtain ⟨b, W, hd, htop, ho, hi⟩ := hn
  have horth : OrthogonalFamily ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ) := by
    intro i j hij x y
    exact ho i j hij x x.property y y.property
  have hint : DirectSum.IsInternal W := horth.isInternal_iff.mpr (by rw [htop]; simp)
  let c := hint.collectedOrthonormalBasis horth (fun i => stdOrthonormalBasis ℂ (W i))
  let I := Sigma fun i => Fin (finrank ℂ (W i))
  have hcW (j : I) : c j ∈ W j.1 := hint.collectedOrthonormalBasis_mem horth _ j
  have hcard : Fintype.card I = Fintype.card V := by
    rw [← Module.finrank_eq_card_basis c.toBasis]
    exact finrank_euclideanSpace
  let bad : Finset (Fin b) := Finset.univ.filter (fun i => BadBlock G k (W i))
  have hbad : bad.card ≤ m := bad_blocks_card G hk hm0 hG hconn hm W ho
  have hn_bad (j : I) : ‖(G.adjOperator ^ p) (c j)‖ ^ 2 ≤ (k : ℝ) ^ (2 * p) := by
    have hn := (G.adjOperator ^ p).le_opNorm (c j)
    rw [c.orthonormal.norm_eq_one, mul_one] at hn
    have hh : ‖G.adjOperator ^ p‖ ≤ (k : ℝ) ^ p :=
      (norm_pow_le' _ hp).trans (pow_le_pow_left₀ (norm_nonneg _) (hG.norm_adjOperator_le) _)
    have he := (sq_le_sq₀ (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)).mpr (hn.trans hh)
    simpa [← pow_mul, mul_comm p 2] using he
  have hn_good (j : I) (hj : j.1 ∉ bad) :
      ‖(G.adjOperator ^ p) (c j)‖ ^ 2 ≤ (k : ℝ) ^ p / 4 := by
    have hgood : ¬ BadBlock G k (W j.1) := by simpa [bad] using hj
    have hs := normalized_block_small G hk hG ha hu (W j.1) (hd j.1) (hi j.1) hgood
    let x : W j.1 := ⟨c j, hcW j⟩
    have he := (G.adjOperator.restrict (q := W j.1) (hi j.1) ^ p).le_opNorm x
    have hxn : ‖x‖ = 1 := c.orthonormal.norm_eq_one j
    rw [hxn, mul_one] at he
    have hh : ‖(G.adjOperator ^ p) (c j)‖ ≤ (Real.sqrt k) ^ p / 2 := by
      have hv := restrictOperator_pow G.adjOperator (W j.1) (hi j.1) p x
      rw [← hv]
      exact he.trans hs
    have ht := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hh
    have heq : ((Real.sqrt k) ^ p / 2) ^ 2 = (k : ℝ) ^ p / 4 := by
      rw [div_pow, ← pow_mul, mul_comm p 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
      norm_num
    rwa [heq] at ht
  have hbweight : (∑ j : I, if j.1 ∈ bad then (1 : ℝ) else 0) ≤ (m * r : ℕ) := by
    rw [Fintype.sum_sigma]
    have he (i : Fin b) : (∑ j : Fin (finrank ℂ (W i)), if i ∈ bad then (1 : ℝ) else 0) =
        if i ∈ bad then (finrank ℂ (W i) : ℝ) else 0 := by
      split_ifs <;> simp
    simp only [he]
    rw [← Finset.sum_filter]
    have hh : ∑ i ∈ Finset.univ.filter (fun i => i ∈ bad), (finrank ℂ (W i) : ℝ) ≤
        ∑ i ∈ Finset.univ.filter (fun i => i ∈ bad), (r : ℝ) :=
      sum_le_sum (fun i _ => by exact_mod_cast hd i)
    apply hh.trans
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, sum_const, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right r hbad
  have hsum : (∑ j : I, ‖(G.adjOperator ^ p) (c j)‖ ^ 2) ≤
      (m * r : ℕ) * (k : ℝ) ^ (2 * p) + (Fintype.card V : ℝ) * (k : ℝ) ^ p / 4 := by
    calc
      _ ≤ ∑ j : I, ((if j.1 ∈ bad then (1 : ℝ) else 0) * (k : ℝ) ^ (2 * p) +
          (k : ℝ) ^ p / 4) := by
        apply sum_le_sum
        intro j _
        by_cases hj : j.1 ∈ bad
        · simp only [hj, ite_true, one_mul]
          exact (hn_bad j).trans (le_add_of_nonneg_right (by positivity))
        · simpa only [hj, ite_false, zero_mul, zero_add] using hn_good j hj
      _ = (∑ j : I, if j.1 ∈ bad then (1 : ℝ) else 0) * (k : ℝ) ^ (2 * p) +
          (Fintype.card V : ℝ) * (k : ℝ) ^ p / 4 := by
        rw [sum_add_distrib, ← sum_mul, sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hbweight
        (pow_nonneg (Nat.cast_nonneg k) (2 * p))) (le_refl _)
  exact (walk_norm_lower G hG p).trans
    ((sum_norm_sq_basis_independent (EuclideanSpace.basisFun V ℂ) c
      (G.adjOperator ^ p)).le.trans hsum)

private lemma order_bound_of_trace {n k m r p : ℕ} (hk : 0 < k)
    (h : (n : ℝ) * (k : ℝ) ^ p ≤ (m * r : ℕ) * (k : ℝ) ^ (2 * p) +
      (n : ℝ) * (k : ℝ) ^ p / 4) : n ≤ 2 * m * r * k ^ p := by
  have hp : 0 < (k : ℝ) ^ p := pow_pos (Nat.cast_pos.mpr hk) _
  have hmr : (0 : ℝ) ≤ (m * r : ℕ) := Nat.cast_nonneg _
  have hpow : (k : ℝ) ^ (2 * p) = ((k : ℝ) ^ p) ^ 2 := by
    rw [mul_comm 2 p, pow_mul]
  rw [hpow] at h
  have hn : (n : ℝ) ≤ 2 * (m * r : ℕ) * (k : ℝ) ^ p := by
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith [mul_nonneg hmr (sq_nonneg ((k : ℝ) ^ p))]
  have hn' : (n : ℝ) ≤ ((2 * m * r * k ^ p : ℕ) : ℝ) := by
    push_cast at hn ⊢
    nlinarith only [hn]
  exact_mod_cast hn'

universe u

/-- A uniform upper bound on the order of weakly connected, `k`-regular, `r`-normal
digraphs of period `m` and nontrivial spectral radius at most `√k - ε`, where `m > 0` and `ε`
is a fixed positive gap (`0 < ε`). For `k = 0` the bound `√k - ε` is negative while the radius is
not, so no such digraph exists; hence `k > 0` need not be assumed.
This is the bounded-order form of Parzanchevski's Alon–Boppana theorem. Parzanchevski states the
theorem for `k ≥ 2` (arXiv:1804.08028v4, Theorem 4.3); the cases `k = 0`, where no such digraph
exists, and `k = 1` are derived here. -/
theorem exists_card_le_of_isRNormal {k m : ℕ} (hm : 0 < m)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {U : Type u} [Fintype U] (G : Digraph U)
      [DecidableRel G.Adj], G.toSimpleGraphInclusive.Connected → G.IsRegularOfDegree k →
      G.HasPeriod m → G.IsRNormal r → G.nontrivialSpectralRadius k ≤ Real.sqrt k - ε →
      Fintype.card U ≤ N := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- Degree zero: the radius is nonnegative, so it cannot be at most `√0 - ε < 0`.
    refine ⟨0, ?_⟩
    intro U _ G _ _ _ _ _ hradius
    exfalso
    have h0 : 0 ≤ G.nontrivialSpectralRadius 0 := ENNReal.toReal_nonneg
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_sub] at hradius
    linarith
  have ht : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  let a : ℝ := max 0 ((Real.sqrt k - ε) / Real.sqrt k)
  have ha1 : a < 1 := by
    apply max_lt (by norm_num)
    rw [div_lt_one ht]
    linarith
  obtain ⟨l, hl⟩ := uniform_small_factorial r (Real.sqrt k) ha1
  refine ⟨2 * m * r * k ^ l.factorial, ?_⟩
  intro U _ G _ hconn hreg hperiod hnormal hradius
  have hra : G.nontrivialSpectralRadius k / Real.sqrt k ≤ a :=
    (div_le_div_of_nonneg_right hradius ht.le).trans (le_max_right _ _)
  have htrace := block_trace_bound G hk hm (Nat.factorial_pos l) hreg hconn hperiod
    hnormal hra hl
  exact order_bound_of_trace hk htrace

/-- A family of weakly connected, `k`-regular, uniformly `r`-normal digraphs of period
`m` with a uniform positive gap below `√k` in nontrivial spectral radius cannot have
unbounded order. -/
theorem no_unbounded_isRNormal_family {k m : ℕ} (hm : 0 < m)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) {ι : Type*} {U : ι → Type u}
    [∀ i, Fintype (U i)]
    (G : ∀ i, Digraph (U i)) [∀ i, DecidableRel (G i).Adj]
    (hconn : ∀ i, (G i).toSimpleGraphInclusive.Connected)
    (hreg : ∀ i, (G i).IsRegularOfDegree k) (hperiod : ∀ i, (G i).HasPeriod m)
    (hnormal : ∀ i, (G i).IsRNormal r)
    (hradius : ∀ i, (G i).nontrivialSpectralRadius k ≤ Real.sqrt k - ε) :
    ¬ ∀ N : ℕ, ∃ i, N < Fintype.card (U i) := by
  obtain ⟨N, hN⟩ := exists_card_le_of_isRNormal hm r hε
  intro hunbounded
  obtain ⟨i, hi⟩ := hunbounded N
  exact (not_lt_of_ge (hN (G i) (hconn i) (hreg i) (hperiod i) (hnormal i) (hradius i))) hi

end Digraph
