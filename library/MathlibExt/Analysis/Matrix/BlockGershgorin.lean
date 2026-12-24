/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Feingold–Varga block Gershgorin regions

An eigenvector has a block of maximum Euclidean norm. Its block row gives the covering
inequality. To count roots, turn on the off-diagonal blocks continuously. Ordered root
tuples stay in a fixed compact ball, so the parameter sets realizing each allocation
between two disjoint closed regions are closed. This avoids choosing continuous branches
of eigenvalues, even at multiple roots.
-/

public section

namespace Matrix

open Finset Polynomial Filter Set
open scoped Matrix.Norms.L2Operator Topology

variable {I : Type*} [Fintype I] [DecidableEq I] {J : I → Type*}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

private abbrev blk (A : Matrix (Sigma J) (Sigma J) ℂ) (i j : I) :=
  A.submatrix (Sigma.mk i) (Sigma.mk j)

/-- **Feingold–Varga block Gershgorin region.** The $i$th region is the union of
$\sigma(A_{ii})$ and the points $z$ with $\|(zI-A_{ii})^{-1}\|_2\sum_{j\ne i}\|A_{ij}\|_2\ge1$.
The rectangular block norms are induced by Euclidean vector norms.

Source: D. G. Feingold and R. S. Varga, *Block diagonally dominant matrices and
generalizations of the Gerschgorin circle theorem*, Pacific J. Math. 12 (1962), 1241–1250,
[DOI](https://doi.org/10.2140/pjm.1962.12.1241),
[publisher PDF](https://msp.org/pjm/1962/12-4/pjm-v12-n4-p08-s.pdf), (2.3)–(2.5) p. 1242
and (3.1) p. 1245, specialized to Euclidean norms. -/
@[expose] noncomputable def blockGershgorinRegion (A : Matrix (Sigma J) (Sigma J) ℂ) (i : I) :
    Set ℂ :=
  let B j k := A.submatrix (Sigma.mk j) (Sigma.mk k)
  {z | z ∈ spectrum ℂ (B i i) ∨ 1 ≤ ‖(z • 1 - B i i)⁻¹‖ * ∑ j ∈ univ.erase i, ‖B i j‖}

private lemma blockEquation (A : Matrix (Sigma J) (Sigma J) ℂ) (w : Sigma J → ℂ)
    (z : ℂ) (eq : A *ᵥ w = z • w) (i : I) :
    let v (j : I) : EuclideanSpace ℂ (J j) := WithLp.toLp 2 (fun x ↦ w ⟨j, x⟩)
    (z • 1 - blk A i i).toEuclideanLin (v i) =
      ∑ j ∈ univ.erase i, (blk A i j).toEuclideanLin (v j) := by
  intro v; apply WithLp.ofLp_injective 2; funext x
  have e := congrFun eq ⟨i, x⟩
  change (∑ k : Sigma J, A ⟨i, x⟩ k * w k) = z * w ⟨i, x⟩ at e
  rw [Fintype.sum_sigma] at e
  rw [sum_erase_eq_sub (mem_univ i)]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]
  change ((z • 1 - blk A i i) *ᵥ (fun x ↦ w ⟨i, x⟩)) x =
    (∑ j, ∑ y, A ⟨i, x⟩ ⟨j, y⟩ * w ⟨j, y⟩) - _
  rw [e, sub_mulVec, smul_mulVec, one_mulVec]; rfl

private lemma invCancel {N : Type*} [Fintype N] [DecidableEq N] (C : Matrix N N ℂ) (u : IsUnit C)
    (v : EuclideanSpace ℂ N) : (C⁻¹).toEuclideanLin (C.toEuclideanLin v) = v := by
  apply WithLp.ofLp_injective 2
  change C⁻¹ *ᵥ (C *ᵥ v.ofLp) = _
  rw [mulVec_mulVec, nonsing_inv_mul C (C.isUnit_iff_isUnit_det.mp u), one_mulVec]

/-- **Feingold–Varga block Gershgorin covering.** Every eigenvalue of $A$ lies in some
block Gershgorin region $G_i$, with no requirement that any diagonal block be normal.

Source: D. G. Feingold and R. S. Varga, *Block diagonally dominant matrices and
generalizations of the Gerschgorin circle theorem*, Pacific J. Math. 12 (1962), 1241–1250,
[DOI](https://doi.org/10.2140/pjm.1962.12.1241),
[publisher PDF](https://msp.org/pjm/1962/12-4/pjm-v12-n4-p08-s.pdf), Theorem 2, (2.10),
p. 1244 and (3.1), p. 1245, for Euclidean norms. Empty blocks are also allowed here. -/
theorem spectrum_subset_iUnion_blockGershgorinRegion (A : Matrix (Sigma J) (Sigma J) ℂ) :
    spectrum ℂ A ⊆ ⋃ i, A.blockGershgorinRegion i := by
  intro z hz; rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨w, he, nz⟩ := hz.exists_hasEigenvector
  have : Nonempty I := hz.nonempty.map Sigma.fst
  let v (i : I) : EuclideanSpace ℂ (J i) := WithLp.toLp 2 (fun x ↦ w ⟨i, x⟩)
  obtain ⟨i, _, mx⟩ := univ.exists_mem_eq_sup' univ_nonempty (fun i ↦ ‖v i‖)
  have maxv (j) : ‖v j‖ ≤ ‖v i‖ := mx ▸ Finset.le_sup' (fun i ↦ ‖v i‖) (mem_univ j)
  have vi : 0 < ‖v i‖ := by
    by_contra! zero; apply nz; funext ⟨j, x⟩
    have e := norm_le_zero_iff.mp ((maxv j).trans zero)
    exact congrArg (fun y : EuclideanSpace ℂ (J j) ↦ y x) e
  apply mem_iUnion.mpr; refine ⟨i, ?_⟩
  by_cases diag : z ∈ spectrum ℂ (blk A i i)
  · exact Or.inl diag
  apply Or.inr
  let C := z • (1 : Matrix (J i) (J i) ℂ) - blk A i i
  have u : IsUnit C := by simpa [C, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using diag
  let uvec (j : I) := (blk A i j).toEuclideanLin (v j)
  have equation := blockEquation A w z (Module.End.mem_eigenspace_iff.mp he) i
  have back := invCancel C u (v i)
  have est := C⁻¹.l2_opNorm_mulVec (C.toEuclideanLin (v i))
  change ‖(C⁻¹).toEuclideanLin (C.toEuclideanLin (v i))‖ ≤ ‖C⁻¹‖ * ‖C.toEuclideanLin (v i)‖ at est
  change C.toEuclideanLin (v i) = ∑ j ∈ univ.erase i, uvec j at equation
  rw [back, equation] at est
  have sumEst : ‖∑ j ∈ univ.erase i, uvec j‖ ≤ (∑ j ∈ univ.erase i, ‖blk A i j‖) * ‖v i‖ := by
    rw [Finset.sum_mul]; exact (norm_sum_le ..).trans <| sum_le_sum fun j _ ↦
      ((blk A i j).l2_opNorm_mulVec (v j)).trans
        (mul_le_mul_of_nonneg_left (maxv j) (norm_nonneg _))
  change 1 ≤ ‖C⁻¹‖ * (∑ j ∈ univ.erase i, ‖blk A i j‖)
  apply le_of_mul_le_mul_right _ vi
  rw [one_mul, mul_assoc]; exact est.trans (mul_le_mul_of_nonneg_left sumEst (norm_nonneg _))

namespace BlockGershgorin

private lemma closed_region (A : Matrix (Sigma J) (Sigma J) ℂ) (i : I) :
    IsClosed (A.blockGershgorinRegion i) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro z hz
  let D (y : ℂ) := y • (1 : Matrix (J i) (J i) ℂ) - blk A i i
  let R := ∑ j ∈ univ.erase i, ‖blk A i j‖
  change ¬ (_ ∨ _) at hz; obtain ⟨res, lt⟩ := not_or.mp hz
  have d : Continuous D := by dsimp [D]; fun_prop
  have du : IsUnit (D z) := by simpa [D, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using res
  have cm : ContinuousAt (fun y ↦ ‖(D y)⁻¹‖ * R) z := by
    apply ContinuousAt.mul_const; apply ContinuousAt.norm
    apply (continuousAt_matrix_inv (D z) _).comp d.continuousAt
    simpa only [Ring.inverse_eq_inv'] using
      continuousAt_inv₀ ((D z).isUnit_iff_isUnit_det.mp du).ne_zero
  filter_upwards [(spectrum.isClosed (𝕜 := ℂ) (blk A i i)).isOpen_compl.mem_nhds res,
    cm.eventually_lt continuousAt_const (lt_of_not_ge lt)] with y hy hr
  exact not_or.mpr ⟨hy, hr.not_ge⟩

private lemma enumerate (s : Multiset ℂ) (n : ℕ) (card : s.card = n) :
    ∃ w : Fin n → ℂ, univ.val.map w = s := by
  have listed (l : List ℂ) : ∃ w : Fin l.length → ℂ, univ.val.map w = (l : Multiset ℂ) :=
    ⟨l.get, by simp [Fin.univ_val_map]⟩
  obtain ⟨l, rfl⟩ := Quotient.exists_rep s
  subst n; exact listed l

-- A compact space of enumerations of all the roots, not a continuous labelling of them.
-- Equalities of evaluations encode the entire characteristic polynomial and preserve multiplicity.
open scoped Classical in
private lemma closed_count {N : Type*} [Fintype N] [DecidableEq N] {T : Type*} [TopologicalSpace T]
    (P : T → Matrix N N ℂ) (cont : Continuous P) (U V : Set ℂ) (cu : IsClosed U) (cv : IsClosed V)
    (dis : Disjoint U V) (cover : ∀ t, spectrum ℂ (P t) ⊆ U ∪ V)
    (R : ℝ) (bounded : ∀ t z, z ∈ spectrum ℂ (P t) → ‖z‖ ≤ R) (k : ℕ) :
    IsClosed {t | ((P t).charpoly.roots.filter (· ∈ U)).card = k} := by
  classical
  let n := Fintype.card N
  let K := Metric.closedBall (0 : ℂ) R
  let W := Fin n → K
  let C (E : Finset (Fin n)) : Set (T × W) :=
    {p | (∀ z : ℂ, (P p.1).charpoly.eval z = ∏ i, (z - (p.2 i : ℂ))) ∧
      ∀ i, (p.2 i : ℂ) ∈ (if i ∈ E then U else V)}
  have closed (E) : IsClosed (C E) := by
    change IsClosed ({p : T × W | ∀ z : ℂ, (P p.1).charpoly.eval z =
      ∏ i, (z - (p.2 i : ℂ))} ∩ {p | ∀ i, (p.2 i : ℂ) ∈ (if i ∈ E then U else V)})
    apply IsClosed.inter
    · simp only [Set.ofPred_forall]; apply isClosed_iInter; intro z; apply isClosed_eq
      · simp only [eval_charpoly]
        exact (continuous_const.sub (cont.comp continuous_fst)).matrix_det
      · fun_prop
    · simp only [Set.ofPred_forall]; apply isClosed_iInter; intro i
      apply IsClosed.preimage
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
      split_ifs <;> assumption
  let es := {E : Finset (Fin n) // E.card = k}
  have eq : {t | ((P t).charpoly.roots.filter (· ∈ U)).card = k} =
      ⋃ E : es, Prod.fst '' C E.val := by
    ext t
    have enum : ∃ w : Fin n → ℂ, univ.val.map w = (P t).charpoly.roots := by
      have card : (P t).charpoly.roots.card = n :=
        (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (P t).charpoly_natDegree_eq_dim
      exact enumerate _ _ card
    have count (w : Fin n → ℂ) (hw : univ.val.map w = (P t).charpoly.roots) :
        ((P t).charpoly.roots.filter (· ∈ U)).card = (univ.filter fun i ↦ w i ∈ U).card := by
      rw [← hw, Multiset.filter_map, Multiset.card_map]; rfl
    constructor
    · intro ht; obtain ⟨w, hw⟩ := enum
      have mem (i) : w i ∈ spectrum ℂ (P t) := by
        apply ((P t).mem_spectrum_iff_isRoot_charpoly).mpr
        apply (mem_roots (P t).charpoly_monic.ne_zero).mp; rw [← hw]; simp
      let x : W := fun i ↦ ⟨w i, by simpa [K, Metric.mem_closedBall] using bounded t _ (mem i)⟩
      let E := univ.filter fun i ↦ w i ∈ U
      refine mem_iUnion.mpr ⟨⟨E,(count w hw).symm.trans ht⟩, ⟨(t, x), ⟨?_, ?_⟩, rfl⟩⟩
      · intro z; rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (P t).charpoly_monic, ← hw]
        simp [x, Function.comp_def, List.prod_ofFn]
      · intro i; by_cases e : w i ∈ U
        · simp [E, x, e]
        · simpa [E, x, e] using (cover t (mem i)).resolve_left e
    · rintro ht; obtain ⟨⟨E, hk⟩, ⟨⟨t', x⟩, ⟨he, hx⟩, et⟩⟩ := mem_iUnion.mp ht
      change t' = t at et; subst t'
      let w (i : Fin n) : ℂ := x i
      have poly : (P t).charpoly = ∏ i, (X - Polynomial.C (w i)) := by
        apply Polynomial.funext; intro z; simpa [eval_prod, w] using he z
      have hw : univ.val.map w = (P t).charpoly.roots := by
        rw [poly, roots_prod _ _ (prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _)]
        simp only [roots_X_sub_C, Multiset.bind_singleton]
      change ((P t).charpoly.roots.filter (· ∈ U)).card = k
      rw [count w hw, ← hk]; congr 1; ext i; simp only [mem_filter, Finset.mem_univ, true_and]
      by_cases ei : i ∈ E
      · simp only [ei, iff_true]; simpa [ei, w] using hx i
      · have out : w i ∈ V := by simpa [ei, w] using hx i
        exact iff_of_false (fun h ↦ Set.disjoint_left.mp dis h out) ei
  rw [eq]; exact isClosed_iUnion_of_finite fun E ↦ isClosedMap_fst_of_compactSpace _ (closed E.val)

private def fiber (i : I) : J i ≃ {x : Sigma J // x.1 = i} where
  toFun x := ⟨⟨i, x⟩, rfl⟩
  invFun x := x.2 ▸ x.1.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨j, x⟩, rfl⟩; rfl

private lemma diag_poly (d : ∀ i, Matrix (J i) (J i) ℂ) [∀ i, Nonempty (J i)] :
    (blockDiagonal' d).charpoly = ∏ i, (d i).charpoly := by
  let : LinearOrder I := (Fintype.equivFin I).linearOrder
  have h := (blockTriangular_blockDiagonal' d).charpoly
  have all : (univ : Finset (Sigma J)).image Sigma.fst = Finset.univ := by
    apply Finset.eq_univ_of_forall; intro i
    exact Finset.mem_image.mpr ⟨⟨i, Classical.arbitrary (J i)⟩, Finset.mem_univ _, rfl⟩
  rw [all] at h; refine h.trans (prod_congr rfl fun i _ ↦ ?_)
  let B := (blockDiagonal' d).toSquareBlock Sigma.fst i
  calc
    B.charpoly = (reindex (fiber i).symm (fiber i).symm B).charpoly := (charpoly_reindex ..).symm
    _ = (d i).charpoly := congrArg charpoly <| ext fun x y ↦ blockDiagonal'_apply_eq d i x y

end BlockGershgorin

open scoped Classical in
open BlockGershgorin in
/-- **Eigenvalue count in isolated block Gershgorin regions.** For a complex matrix with
nonempty blocks of dimensions $n_i$, let $U$ be the union of the regions indexed by $K$. If
$U$ is disjoint from every remaining region, precisely $\sum_{i\in K}n_i$ eigenvalues of $A$
lie in $U$, counted with their algebraic multiplicities.

Source: D. G. Feingold and R. S. Varga, *Block diagonally dominant matrices and
generalizations of the Gerschgorin circle theorem*, Pacific J. Math. 12 (1962), 1241–1250,
[DOI](https://doi.org/10.2140/pjm.1962.12.1241),
[publisher PDF](https://msp.org/pjm/1962/12-4/pjm-v12-n4-p08-s.pdf), Theorem 4,
pp. 1245–1246, specialized to Euclidean block norms. With no block indices the count
is $0=0$; this case is derived here. -/
theorem card_roots_blockGershgorinRegion [∀ i, Nonempty (J i)]
    (A : Matrix (Sigma J) (Sigma J) ℂ) (s : Finset I)
    (sep : Disjoint (⋃ i ∈ s, A.blockGershgorinRegion i)
      (⋃ i ∈ sᶜ, A.blockGershgorinRegion i)) :
    (A.charpoly.roots.filter (· ∈ ⋃ i ∈ s, A.blockGershgorinRegion i)).card =
      ∑ i ∈ s, Fintype.card (J i) := by
  classical
  let U := ⋃ i ∈ s, A.blockGershgorinRegion i
  let V := ⋃ i ∈ sᶜ, A.blockGershgorinRegion i
  have cu : IsClosed U := isClosed_biUnion_finset fun i _ ↦ closed_region A i
  have cv : IsClosed V := isClosed_biUnion_finset fun i _ ↦ closed_region A i
  let D := blockDiagonal' fun i ↦ blk A i i
  let P (t : unitInterval) := D + ((t : ℝ) : ℂ) • (A - D)
  have dc (i) : blk D i i = blk A i i := by
    ext x y; exact blockDiagonal'_apply_eq (fun j ↦ blk A j j) i x y
  have off (i j) (h : i ≠ j) : blk D i j = 0 := by
    ext x y; exact blockDiagonal'_apply_ne (fun j ↦ blk A j j) x y h
  have along (t : unitInterval) (i j) : blk (P t) i j =
      blk D i j + ((t : ℝ) : ℂ) • (blk A i j - blk D i j) := rfl
  have cover (t) : spectrum ℂ (P t) ⊆ U ∪ V := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp ((P t).spectrum_subset_iUnion_blockGershgorinRegion hz)
    have inside : z ∈ A.blockGershgorinRegion i := by
      have d : blk (P t) i i = blk A i i := by simp [along, dc]
      change z ∈ spectrum ℂ (blk (P t) i i) ∨ 1 ≤ ‖(z • 1 - blk (P t) i i)⁻¹‖ * _ at hi
      rw [d] at hi; rcases hi with diag | big
      · exact Or.inl diag
      · apply Or.inr
        refine big.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j hj ↦ ?_) (norm_nonneg _))
        have ne := (mem_erase.mp hj).1.symm
        change ‖blk (P t) i j‖ ≤ ‖blk A i j‖
        rw [along, off i j ne, sub_zero, zero_add, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg t.2.1]
        exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
    by_cases h : i ∈ s
    · exact Or.inl (mem_iUnion₂.mpr ⟨i, h, inside⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, mem_compl.mpr h, inside⟩)
  have cont : Continuous P := by dsimp [P]; fun_prop
  let R := ‖D‖ + ‖A - D‖
  have bound (t) (z : ℂ) (hz : z ∈ spectrum ℂ (P t)) : ‖z‖ ≤ R := by
    have hz' := spectrum_subset_quasispectrum ℂ (P t) hz
    apply (quasispectrum.norm_le_norm_of_mem hz').trans
    change ‖D + ((t : ℝ) : ℂ) • (A - D)‖ ≤ ‖D‖ + ‖A - D‖
    apply (norm_add_le D _).trans; apply add_le_add_right
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
  let c (t : unitInterval) := ((P t).charpoly.roots.filter (· ∈ U)).card
  have cc (k) : IsClosed {t | c t = k} := closed_count P cont U V cu cv sep cover R bound k
  let N := Fintype.card (Sigma J)
  have leN (t) : c t ≤ N := (Multiset.card_le_card (Multiset.filter_le ..)).trans
    ((P t).charpoly.card_roots'.trans_eq (P t).charpoly_natDegree_eq_dim)
  have level : IsClopen {t | c t = c 0} := by
    refine ⟨cc _, isClosed_compl_iff.mp ?_⟩
    have side : {t | c t = c 0}ᶜ =
        ⋃ k : {k : Fin (N + 1) // k.val ≠ c 0}, {t | c t = k.val.val} := by
      ext t; constructor
      · intro h; exact mem_iUnion.mpr ⟨⟨⟨c t, Nat.lt_succ_of_le (leN t)⟩, h⟩, rfl⟩
      · intro h; obtain ⟨k, hk⟩ := mem_iUnion.mp h; exact fun eq ↦ k.2 (hk.symm.trans eq)
    rw [side]; exact isClosed_iUnion_of_finite fun k ↦ cc _
  have const : c 1 = c 0 := by
    have e := level.eq_univ ⟨0, rfl⟩; exact Set.eq_univ_iff_forall.mp e 1
  have poly : D.charpoly = ∏ i, (blk A i i).charpoly := diag_poly _
  have p0 : P 0 = D := by simp [P]
  have p1 : P 1 = A := by simp [P]
  change ((P 1).charpoly.roots.filter (· ∈ U)).card =
    ((P 0).charpoly.roots.filter (· ∈ U)).card at const
  rw [p1, p0, poly, roots_prod _ _
    (prod_ne_zero_iff.mpr fun i _ ↦ (blk A i i).charpoly_monic.ne_zero)] at const
  refine const.trans ?_
  rw [Multiset.filter_bind, Multiset.card_bind]; change (∑ i, _) = _
  have restrict : s = Finset.univ.filter (fun i ↦ i ∈ s) := by simp
  conv_rhs => rw [restrict, sum_filter]
  apply sum_congr rfl; intro i _
  dsimp only [Function.comp_apply]
  have mem {z} (hz : z ∈ (blk A i i).charpoly.roots) : z ∈ A.blockGershgorinRegion i :=
    Or.inl ((blk A i i).mem_spectrum_of_isRoot_charpoly
      ((mem_roots (blk A i i).charpoly_monic.ne_zero).mp hz))
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, Multiset.filter_eq_self.mpr fun z hz ↦ mem_iUnion₂.mpr ⟨i, hi, mem hz⟩]
    exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans
      (blk A i i).charpoly_natDegree_eq_dim
  · rw [ite_eq_right hi, Multiset.filter_eq_nil.mpr (fun z hz hu ↦ Set.disjoint_left.mp sep hu
      (mem_iUnion₂.mpr ⟨i, mem_compl.mpr hi, mem hz⟩))]; rfl

end Matrix
