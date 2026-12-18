/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.LinearRecurrence.CompanionDynamics
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Tactic

/-! # Removing common factors in companion matrices

Different bases in the source and the target split off a zero block, without
requiring either a Chinese remainder isomorphism or nonsingularity of the residual block.
For $g=Gz$, write an input representative as $u+Gv$. Its image under multiplication by
$Fz$ has the form $z(Fu\bmod G)$ modulo $g$. Monic division supplies both coordinate
isomorphisms, so this argument works over the base ring itself.
-/

public noncomputable section
namespace Matrix.CompanionCommonFactor
open Matrix Polynomial AdjoinRoot Module Finset
open scoped Polynomial BigOperators Matrix

variable {R : Type*} [CommRing R]

private abbrev rep {a : R[X]} (ha : a.Monic) := modByMonicHom ha

private lemma rep_mk {a : R[X]} (ha : a.Monic) (u : AdjoinRoot a) :
    mk a (rep ha u) = u := mk_leftInverse ha u

private lemma rep_diff {a : R[X]} (ha : a.Monic) (p : R[X]) : a ∣ p - rep ha (mk a p) :=
  mk_eq_mk.mp (rep_mk ha (mk a p)).symm

-- In quotient coordinates use the unique remainders modulo a and b to form u + av.
private def joinMap {a b : R[X]} (g : R[X]) (ha : a.Monic) (hb : b.Monic) :
    AdjoinRoot a × AdjoinRoot b →ₗ[R] AdjoinRoot g where
  toFun x := mk g (rep ha x.1 + a * rep hb x.2)
  map_add' x y := by
    change mk g (rep ha (x.1 + y.1) + a * rep hb (x.2 + y.2)) = _
    rw [(rep ha).map_add, (rep hb).map_add, mul_add, add_add_add_comm, (mk g).map_add]
  map_smul' c x := by
    change mkₐ g (rep ha (c • x.1) + a * rep hb (c • x.2)) = c • mkₐ g _
    rw [map_smul, map_smul, mul_smul_comm, ← smul_add, map_smul]

private lemma join_bij {a b g : R[X]} (ha : a.Monic) (hb : b.Monic) (hg : a * b = g) :
    Function.Bijective (joinMap g ha hb) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp; rw [LinearMap.ker_eq_bot']; intro x hx
    change mk g (rep ha x.1 + a * rep hb x.2) = 0 at hx
    obtain ⟨w, hw⟩ := mk_eq_zero.mp hx
    have div : a ∣ rep ha x.1 := ⟨b * w - rep hb x.2, by rw [mul_sub, ← mul_assoc, hg, ← hw]; ring⟩
    have first : x.1 = 0 := (rep_mk ha _).symm.trans (mk_eq_zero.mpr div)
    rw [first, map_zero, zero_add, ← hg, mul_assoc] at hw
    have second : x.2 = 0 := (rep_mk hb _).symm.trans (mk_eq_zero.mpr ⟨w, ha.isRegular.left hw⟩)
    exact Prod.ext first second
  · intro y; obtain ⟨p, rfl⟩ := mk_surjective y
    refine ⟨(mk a p, mk b (p /ₘ a)), ?_⟩
    change mk g (rep ha (mk a p) + a * rep hb (mk b (p /ₘ a))) = mk g p
    apply Eq.symm; apply mk_eq_mk.mpr
    obtain ⟨w, hw⟩ := rep_diff hb (p /ₘ a); refine ⟨w, ?_⟩
    calc
      _ = a * ((p /ₘ a) - rep hb (mk b (p /ₘ a))) := by
        rw [modByMonicHom_mk]; linear_combination - (modByMonic_add_div p a)
      _ = g * w := by rw [hw, ← mul_assoc, hg]

private def joinBasis {a b g : R[X]} (ha : a.Monic) (hb : b.Monic) (hg : a * b = g) :
    (AdjoinRoot a × AdjoinRoot b) ≃ₗ[R] AdjoinRoot g := LinearEquiv.ofBijective _
      (join_bij ha hb hg)

private abbrev mulOp (g F : R[X]) := Algebra.lmul R (AdjoinRoot g) (mk g F)

-- Intertwine the two presentations of multiplication: use G first on inputs, z first
-- on outputs. The second input component is killed by the factor Gz.
private lemma block_action {G z : R[X]} (hG : G.Monic) (hz : z.Monic) (F : R[X]) :
    (mulOp (G * z) (F * z)).comp (joinBasis hG hz rfl).toLinearMap =
      ((LinearEquiv.prodComm R (AdjoinRoot G) (AdjoinRoot z)).trans (joinBasis hz hG
        (mul_comm z G))).toLinearMap.comp
        ((mulOp G F).prodMap (0 : Module.End R (AdjoinRoot z))) := by
  apply LinearMap.ext; intro ⟨u, v⟩
  change mk (G * z) (F * z) * mk (G * z) (rep hG u + G * rep hz v) = mk (G * z)
    (rep hz 0 + z * rep hG (mk G F * u))
  rw [← map_mul, map_zero, zero_add]; apply mk_eq_mk.mpr
  have h : G ∣ F * rep hG u - rep hG (mk G F * u) := mk_eq_mk.mp (by rw [map_mul, rep_mk, rep_mk])
  obtain ⟨w, hw⟩ := h; refine ⟨w + F * rep hz v, ?_⟩; linear_combination z * hw

private abbrev asc {p : R[X]} (hp : p.Monic) : Basis (Fin p.natDegree) R (AdjoinRoot p) :=
  (powerBasis' hp).basis

private lemma asc_pow {p : R[X]} (hp : p.Monic) (i : Fin p.natDegree) : asc hp i = root p ^ i.val :=
  (powerBasis' hp).basis_eq_pow i

private lemma highest {p : R[X]} (hp : p.Monic) :
    root p ^ p.natDegree = ∑ j : Fin p.natDegree, (-p.coeff j.val) • asc hp j := by
  have e := congrArg (mk p) p.as_sum_range_C_mul_X_pow
  rw [mk_self, sum_range_succ, map_add, hp.coeff_natDegree, C_1, one_mul, map_pow, mk_X,
    map_sum] at e
  rw [eq_neg_of_add_eq_zero_left (show root p ^ p.natDegree + (∑ i ∈ range p.natDegree,
    mk p (C (p.coeff i) * X ^ i)) = 0 by linear_combination - e)]
  rw [← Fin.sum_univ_eq_sum_range, ← sum_neg_distrib]; apply sum_congr rfl; intro j _
  rw [map_mul, map_pow, mk_X, mk_C, asc_pow, neg_smul, Algebra.smul_def]; rfl

private abbrev recOf (p : R[X]) : LinearRecurrence R := ⟨p.natDegree, fun j ↦ -p.coeff j.val⟩

private abbrev cm (p : R[X]) : Matrix (Fin p.natDegree) (Fin p.natDegree) R :=
  (MetaMathlibExt.LinearRecurrence.companionMatrix (recOf p)).submatrix Fin.rev Fin.rev

-- The recurrence companion is the transpose of multiplication by t in ascending powers.
-- Reversing both indices below puts the coefficient row first, as in the source.
private lemma root_matrix {p : R[X]} (hp : p.Monic) :
    (Algebra.leftMulMatrix (asc hp) (root p))ᵀ = MetaMathlibExt.LinearRecurrence.companionMatrix
      (recOf p) := by
  apply Matrix.ext; intro i j
  rw [transpose_apply, Algebra.leftMulMatrix_eq_repr_mul,
    MetaMathlibExt.LinearRecurrence.companionMatrix_apply (recOf p) i j]
  change _ = if i.val + 1 < p.natDegree then
    (if j.val = i.val + 1 then 1 else 0) else -p.coeff j.val
  rw [asc_pow, ← pow_succ']; split_ifs with h h'
  · have e : root p ^ (i.val + 1) = asc hp j := by rw [asc_pow, h']
    rw [e, Basis.repr_self]; simp
  · let k : Fin p.natDegree := ⟨i.val + 1, h⟩
    have e : root p ^ (i.val + 1) = asc hp k := (asc_pow hp k).symm
    rw [e, Basis.repr_self]; simp [show k ≠ j from fun eq ↦ h' (congrArg Fin.val eq).symm]
  · rw [show i.val + 1 = p.natDegree by have := i.isLt; omega, highest hp, map_sum,
      Finsupp.finsetSum_apply]; simp [map_smul, Basis.repr_self, Finsupp.single_apply]

private abbrev desc {p : R[X]} (hp : p.Monic) : Basis (Fin p.natDegree) R (AdjoinRoot p) :=
  (asc hp).reindex Fin.revPerm

private lemma matrix_desc {p : R[X]} (hp : p.Monic) :
    (Algebra.leftMulMatrix (desc hp) (root p))ᵀ = cm p := by
  have e := root_matrix hp; apply Matrix.ext; intro i j
  calc
    _ = (Algebra.leftMulMatrix (asc hp) (root p))ᵀ i.rev j.rev := by
      simp only [transpose_apply, Algebra.leftMulMatrix_eq_repr_mul, desc, Basis.reindex_apply,
        Basis.repr_reindex_apply]; rfl
    _ = _ := congrArg (fun X ↦ X i.rev j.rev) e

private lemma trans_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (f : R[X]) :
    (aeval A f)ᵀ = aeval Aᵀ f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, transpose_add, hp, hq]
  | monomial n x => simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
    Matrix.one_mul, transpose_smul, transpose_pow]

private lemma eval_matrix {p : R[X]} (hp : p.Monic) (f : R[X]) :
    (LinearMap.toMatrix (desc hp) (desc hp) (mulOp p f))ᵀ = aeval (cm p) f := by
  change ((Algebra.leftMulMatrix (desc hp)) (mk p f))ᵀ = _
  rw [← aeval_eq, ← aeval_algHom_apply, trans_eval, matrix_desc]

private lemma basis_move {ι M N : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (b : Basis ι R M) (d : Basis ι R N) (e : M ≃ₗ[R] N) :
    IsUnit (LinearMap.toMatrix b d e.toLinearMap).det := by
  let A := LinearMap.toMatrix b d e.toLinearMap; let B := LinearMap.toMatrix d b e.symm.toLinearMap
  have eqm : A * B = 1 := by
    change LinearMap.toMatrix b d e.toLinearMap * LinearMap.toMatrix d b e.symm.toLinearMap = _
    rw [← LinearMap.toMatrix_comp]; simp
  have unit : IsUnit (A.det * B.det) := by rw [← det_mul, eqm, det_one]; exact isUnit_one
  exact isUnit_of_mul_isUnit_left unit

private lemma reindex_op {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [AddCommGroup S] [Module R S] (b : Basis ι R S) (e : κ ≃ ι) (T : Module.End R S) :
    LinearMap.toMatrix (b.reindex e.symm) (b.reindex e.symm) T =
      (T.toMatrix b b).submatrix e e := by
  apply Matrix.ext; intro i j; simp [LinearMap.toMatrix_apply]

/-- **Removing a common factor from a polynomial in a companion matrix.** Let $R$ be a
commutative ring, let $G,z\in R[t]$ be monic and $F\in R[t]$ arbitrary, and put $g=Gz$ and
$f=Fz$, so that $z$ is a common factor of $f$ and $g$ with cofactors $F$ and $G$. Let $C_p$
be the companion matrix with first row $(-p_{n-1},\ldots,-p_0)$ for $n=\deg p>0$ and ones
on the subdiagonal. Independent unimodular left and right multipliers over $R$ take
$f(C_g)$ to $F(C_G)\oplus 0_{\deg z}$. The common factor need not be maximal. This is
matrix equivalence, not similarity.

Source: V. Noferini and G. Williams, *Matrices in companion rings, Smith forms, and the
homology of 3-dimensional Brieskorn manifolds*, J. Algebra 587 (2021), 1–19,
DOI: 10.1016/j.jalgebra.2021.07.018, read in
[arXiv:1908.07331v2](https://arxiv.org/pdf/1908.07331v2), Theorem A, p. 2, companion
convention (3.1), p. 6, and proof pp. 11–12. The source assumes an elementary divisor
domain; the extension to commutative rings with monic factors is proved here, including
the empty block when a monic factor has degree zero. -/
theorem common_factor {G z : R[X]} (hG : G.Monic) (hz : z.Monic) (F : R[X]) :
    let Cmp (p : R[X]) := (MetaMathlibExt.LinearRecurrence.companionMatrix
      (⟨p.natDegree, fun j ↦ -p.coeff j.val⟩ : LinearRecurrence R)).submatrix Fin.rev Fin.rev
    let e : (Fin G.natDegree ⊕ Fin z.natDegree) ≃ Fin (G * z).natDegree := finSumFinEquiv.trans
      (finCongr (hG.natDegree_mul hz).symm)
    ∃ U V : Matrix (Fin G.natDegree ⊕ Fin z.natDegree) (Fin G.natDegree ⊕ Fin z.natDegree) R,
      IsUnit U.det ∧ IsUnit V.det ∧ U * (aeval (Cmp (G * z)) (F * z)).submatrix e e * V =
        fromBlocks (aeval (Cmp G) F) 0 0 (0 : Matrix (Fin z.natDegree) (Fin z.natDegree) R) := by
  let e : (Fin G.natDegree ⊕ Fin z.natDegree) ≃ Fin (G * z).natDegree := finSumFinEquiv.trans
    (finCongr (hG.natDegree_mul hz).symm)
  let b := (desc (hG.mul hz)).reindex e.symm
  let d := (desc hG).prod (desc hz)
  let S := joinBasis hG hz (rfl : G * z = G * z)
  let T := (LinearEquiv.prodComm R (AdjoinRoot G) (AdjoinRoot z)).trans (joinBasis hz hG
    (mul_comm z G))
  let V := LinearMap.toMatrix d b S.toLinearMap
  let U := LinearMap.toMatrix b d T.symm.toLinearMap
  let A := LinearMap.toMatrix b b (mulOp (G * z) (F * z))
  let D := LinearMap.toMatrix d d ((mulOp G F).prodMap (0 : Module.End R (AdjoinRoot z)))
  have sq : A * V = LinearMap.toMatrix d b T.toLinearMap * D := by
    change LinearMap.toMatrix b b _ * LinearMap.toMatrix d b _ =
      LinearMap.toMatrix d b _ * LinearMap.toMatrix d d _
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, block_action hG hz F]
  have inv : U * LinearMap.toMatrix d b T.toLinearMap = 1 := by
    change LinearMap.toMatrix b d _ * LinearMap.toMatrix d b _ = _; rw [← LinearMap.toMatrix_comp]
    simp
  have m : U * A * V = D := by rw [Matrix.mul_assoc, sq, ← Matrix.mul_assoc, inv, Matrix.one_mul]
  have at' : Aᵀ = (aeval (cm (G * z)) (F * z)).submatrix e e := by
    unfold A b; rw [reindex_op, transpose_submatrix, eval_matrix]
  have dt : Dᵀ = fromBlocks (aeval (cm G) F) 0 0 (0 : Matrix (Fin z.natDegree)
    (Fin z.natDegree) R) := by
    unfold D d; rw [LinearMap.toMatrix_prodMap, fromBlocks_transpose, eval_matrix]; simp
  refine ⟨Vᵀ, Uᵀ, ?_, ?_, ?_⟩
  · rw [det_transpose]; exact basis_move d b S
  · rw [det_transpose]; exact basis_move b d T.symm
  · change Vᵀ * (aeval (cm (G * z)) (F * z)).submatrix e e * Uᵀ = _
    rw [← at', ← dt, ← m, transpose_mul, transpose_mul, Matrix.mul_assoc]

end Matrix.CompanionCommonFactor
