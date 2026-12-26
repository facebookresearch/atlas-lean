/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.MatrixMultiplicationExponent
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.MvPowerSeries.Inverse
import MathlibExt.LinearAlgebra.Matrix.RankAddGeneral

/-!
# The Efremenko–Garg–Oliveira–Wigderson tensor rank-method barrier

For a linear map from order-`d` tensors of side `n` to rectangular matrices over an infinite field,
a bound `r` on the matrix rank of every pure tensor gives the bound `r * 2 ^ d * n ^ (d / 2)`
on every tensor. We also state the `8 * n` factor for `TrilinearTensor`.

We choose a largest minor that is nonzero at some pure input, translate to that input, and factor
through the minor over the formal power series ring by a Schur complement. A coefficient of a
product splits into the two complementary sets of blocks. For each such split the contraction
with a tensor factors through the assignments on the smaller side.

See [Efremenko, Garg, Oliveira, and Wigderson, *Barriers for rank methods in arithmetic
complexity*](https://arxiv.org/abs/1710.09502), Lemmas 3.2 and 3.5 and Theorem 4.4.
The Waring variant is not treated here.
-/

@[expose] public section

open scoped BigOperators

namespace Cslib.Complexity.Algebraic.RankMethodBarrier

open MatrixMultiplicationExponent

variable {F I J : Type*} [Field F]

section RankSums

variable [Fintype J]

private theorem rank_add_le (A B : Matrix I J F) : (A + B).rank ≤ A.rank + B.rank :=
  Matrix.rank_add_le A B

private theorem rank_sum_le {K : Type*} (s : Finset K) (A : K → Matrix I J F) :
    (∑ k ∈ s, A k).rank ≤ ∑ k ∈ s, (A k).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

end RankSums

/-- Factor a polynomial matrix in the formal neighborhood of a point where its rank is maximal.
The formal variables are assumed centered at zero in the input supplied to the factorization. -/
private theorem factor_at_pivot {σ : Type*} {k : ℕ}
    (P : Matrix I J (MvPolynomial σ F)) (u : Fin k → I) (v : Fin k → J)
    (hp : ((P.map (MvPolynomial.eval 0)).submatrix u v).det ≠ 0)
    (hborder : ∀ i j,
      (P.submatrix (Sum.elim u (fun _ : Unit ↦ i)) (Sum.elim v (fun _ : Unit ↦ j))).det = 0) :
    ∃ L : Matrix I (Fin k) (MvPowerSeries σ F),
      ∃ R : Matrix (Fin k) J (MvPowerSeries σ F),
        P.map MvPolynomial.coeToMvPowerSeries.ringHom = L * R := by
  classical
  let f : MvPolynomial σ F →+* MvPowerSeries σ F := MvPolynomial.coeToMvPowerSeries.ringHom
  let Q := P.map f
  let A := Q.submatrix u v
  have hcomp : (MvPowerSeries.constantCoeff (σ := σ)).comp f = MvPolynomial.eval 0 := by
    apply RingHom.ext
    intro p
    rw [RingHom.comp_apply, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    rfl
  have hA : IsUnit A.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    have hdet : MvPowerSeries.constantCoeff A.det =
        ((P.map (MvPolynomial.eval 0)).submatrix u v).det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      exact DFunLike.congr_fun hcomp (P (u i) (v j))
    exact hdet ▸ hp
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hA
  refine ⟨Q.submatrix id v * ⅟A, Q.submatrix u id, ?_⟩
  apply Matrix.ext
  intro i j
  let B : Matrix (Fin k) Unit (MvPowerSeries σ F) := Q.submatrix u (fun _ ↦ j)
  let C : Matrix Unit (Fin k) (MvPowerSeries σ F) := Q.submatrix (fun _ ↦ i) v
  let D : Matrix Unit Unit (MvPowerSeries σ F) := Q.submatrix (fun _ ↦ i) (fun _ ↦ j)
  have hb : (Matrix.fromBlocks A B C D).det = 0 := by
    have he : Matrix.fromBlocks A B C D =
        f.mapMatrix (P.submatrix (Sum.elim u (fun _ : Unit ↦ i))
          (Sum.elim v (fun _ : Unit ↦ j))) := by
      apply Matrix.ext
      intro a b
      cases a <;> cases b <;> rfl
    rw [he, ← RingHom.map_det, hborder, map_zero]
  rw [Matrix.det_fromBlocks₁₁, mul_eq_zero, or_iff_right hA.ne_zero, Matrix.det_unique] at hb
  simpa only [B, C, D, Matrix.sub_apply, sub_eq_zero, Matrix.mul_apply,
    Matrix.submatrix_apply, id_eq] using hb

variable {d n : ℕ}

private abbrev Assignment (d n : ℕ) := Fin d → Fin n
private abbrev Variable (d n : ℕ) := Fin d × Fin n

private noncomputable def blockDegree (s : Finset (Fin d)) (x : Assignment d n) :
    Variable d n →₀ ℕ :=
  ∑ b ∈ s, Finsupp.single (b, x b) 1

private theorem blockDegree_apply (s : Finset (Fin d)) (x : Assignment d n) (p : Variable d n) :
    blockDegree s x p = if p.1 ∈ s ∧ x p.1 = p.2 then 1 else 0 := by
  classical
  rcases p with ⟨b, a⟩
  simp only [blockDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]
  by_cases hb : b ∈ s
  · rw [Finset.sum_eq_single b]
    · simp [hb, eq_comm]
    · intro c _ hcb
      simp [Ne.symm hcb]
    · exact fun h ↦ (h hb).elim
  · rw [Finset.sum_eq_zero]
    · simp [hb]
    · intro c hc
      have hcb : c ≠ b := fun h ↦ hb (h ▸ hc)
      simp [Ne.symm hcb]

private theorem blockDegree_full_eq {s : Finset (Fin d)} {x y : Assignment d n} :
    blockDegree s y = blockDegree Finset.univ x ↔ s = Finset.univ ∧ y = x := by
  classical
  constructor
  · intro h
    have hx (b : Fin d) := DFunLike.congr_fun h (b, x b)
    simp only [blockDegree_apply, Finset.mem_univ, true_and, ite_true] at hx
    have hx' (b : Fin d) : b ∈ s ∧ y b = x b := by simpa using hx b
    exact ⟨Finset.eq_univ_of_forall fun b ↦ (hx' b).1, funext fun b ↦ (hx' b).2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem coeff_mul_split (x : Assignment d n) (p q : MvPowerSeries (Variable d n) F) :
    MvPowerSeries.coeff (blockDegree Finset.univ x) (p * q) =
      ∑ s : Finset (Fin d),
        MvPowerSeries.coeff (blockDegree s x) p * MvPowerSeries.coeff (blockDegree sᶜ x) q := by
  classical
  rw [MvPowerSeries.coeff_mul]
  symm
  refine Finset.sum_bij (fun s _ ↦ (blockDegree s x, blockDegree sᶜ x)) ?_ ?_ ?_ ?_
  · intro s _
    apply Finset.mem_antidiagonal.mpr
    ext b
    by_cases h : b.1 ∈ s <;> simp [blockDegree_apply, h]
  · intro s _ t _ h
    ext b
    have he := DFunLike.congr_fun (congrArg Prod.fst h) (b, x b)
    simp only [blockDegree_apply, and_true] at he
    by_cases hs : b ∈ s <;> by_cases ht : b ∈ t <;> simp [hs, ht] at he ⊢
  · rintro ⟨a, b⟩ hab
    have h := Finset.mem_antidiagonal.mp hab
    let s : Finset (Fin d) := Finset.univ.filter fun i ↦ a (i, x i) = 1
    refine ⟨s, Finset.mem_univ _, Prod.ext ?_ ?_⟩
    · ext v
      have hv := DFunLike.congr_fun h v
      simp only [Finsupp.add_apply, blockDegree_apply, Finset.mem_univ, true_and] at hv
      rw [blockDegree_apply]
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases he : x v.1 = v.2
      · have hpair : (v.1, x v.1) = v := Prod.ext rfl he
        rw [hpair, ite_eq_left he] at *
        split <;> omega
      · simp [he] at hv ⊢
        omega
    · ext v
      have hv := DFunLike.congr_fun h v
      simp only [Finsupp.add_apply, blockDegree_apply, Finset.mem_univ, true_and] at hv
      rw [blockDegree_apply]
      simp only [Finset.mem_compl, s, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases he : x v.1 = v.2
      · have hpair : (v.1, x v.1) = v := Prod.ext rfl he
        rw [hpair, ite_eq_left he] at *
        split <;> omega
      · simp [he] at hv ⊢
        omega
  · intros
    rfl

private theorem prod_X_eq (s : Finset (Fin d)) (x : Assignment d n) :
    (∏ b ∈ s, MvPolynomial.X (R := F) (b, x b)) = MvPolynomial.monomial (blockDegree s x) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blockDegree, MvPolynomial.monomial_zero']
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, ih]
    change MvPolynomial.monomial (Finsupp.single (b, x b) 1) (1 : F) *
      MvPolynomial.monomial (blockDegree s x) 1 = _
    rw [MvPolynomial.monomial_mul_monomial, mul_one]
    simp only [blockDegree, Finset.sum_insert hb]

private noncomputable def shiftedMatrix (A : Assignment d n → Matrix I J F) (a : Variable d n → F) :
    Matrix I J (MvPolynomial (Variable d n) F) := Matrix.of fun i j ↦
  ∑ x : Assignment d n, MvPolynomial.C (A x i j) *
    ∏ b, (MvPolynomial.X (b, x b) + MvPolynomial.C (a (b, x b)))

private theorem eval_shiftedMatrix (A : Assignment d n → Matrix I J F) (a z : Variable d n → F) :
    (shiftedMatrix A a).map (MvPolynomial.eval z) =
      ∑ x : Assignment d n, (∏ b, (z (b, x b) + a (b, x b))) • A x := by
  ext i j
  simp [shiftedMatrix, Matrix.sum_apply, mul_comm]

private theorem coeff_shiftedMatrix (A : Assignment d n → Matrix I J F) (a : Variable d n → F)
    (x : Assignment d n) (i : I) (j : J) :
    MvPowerSeries.coeff (blockDegree Finset.univ x)
      ((shiftedMatrix A a).map MvPolynomial.coeToMvPowerSeries.ringHom i j) = A x i j := by
  classical
  change (∑ y : Assignment d n, MvPolynomial.C (A y i j) *
    ∏ b, (MvPolynomial.X (b, y b) + MvPolynomial.C (a (b, y b)))).coeff
      (blockDegree Finset.univ x) = A x i j
  have hterm (y : Assignment d n) (s : Finset (Fin d)) :
      MvPolynomial.C (A y i j) * ((∏ b ∈ s, MvPolynomial.X (b, y b)) *
        ∏ b ∈ sᶜ, MvPolynomial.C (a (b, y b))) =
      MvPolynomial.monomial (blockDegree s y) (A y i j * ∏ b ∈ sᶜ, a (b, y b)) := by
    rw [prod_X_eq, ← map_prod MvPolynomial.C]
    change MvPolynomial.monomial 0 _ *
      (MvPolynomial.monomial (blockDegree s y) (1 : F) * MvPolynomial.monomial 0 _) = _
    rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
    simp
  have hdegree (y : Assignment d n) (s : Finset (Fin d)) :
      blockDegree Finset.univ x = blockDegree s y ↔ s = Finset.univ ∧ y = x :=
    eq_comm.trans blockDegree_full_eq
  simp [Fintype.prod_add, Finset.mul_sum, hterm, hdegree, ite_and]

private noncomputable def partialDegree (s : Finset (Fin d)) (x : s → Fin n) : Variable d n →₀ ℕ :=
  ∑ b : s, Finsupp.single (b.val, x b) 1

private theorem partialDegree_restrict (s : Finset (Fin d)) (x : Assignment d n) :
    partialDegree s (fun b ↦ x b) = blockDegree s x := by
  rw [partialDegree, Finset.univ_eq_attach]
  exact Finset.sum_attach s (fun b ↦ Finsupp.single (b, x b) 1)

variable [Fintype J]

/-- A contraction of separated left and right factors has rank at most the number of choices
on either side, not the number of pairs of choices. -/
private theorem rank_of_contraction {U V : Type*} [Fintype U] [Fintype V]
    (T : U × V → F) (L : U → I → F) (R : V → J → F) :
    (Matrix.of fun i j ↦ ∑ p : U × V, T p * (L p.1 i * R p.2 j)).rank ≤
      min (Fintype.card U) (Fintype.card V) := by
  classical
  let M : Matrix I J F := Matrix.of fun i j ↦ ∑ p : U × V, T p * (L p.1 i * R p.2 j)
  refine le_min ?_ ?_
  · let A : Matrix I U F := Matrix.of fun i u ↦ L u i
    let B : Matrix U J F := Matrix.of fun u j ↦ ∑ v, T (u, v) * R v j
    have h : M = A * B := by
      apply Matrix.ext
      intro i j
      simp only [M, A, B, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ac_rfl
    change M.rank ≤ _
    rw [h]
    exact (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  · let A : Matrix I V F := Matrix.of fun i v ↦ ∑ u, T (u, v) * L u i
    let B : Matrix V J F := Matrix.of fun v j ↦ R v j
    have h : M = A * B := by
      apply Matrix.ext
      intro i j
      simp only [M, A, B, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type_right,
        Finset.sum_mul, mul_assoc]
    change M.rank ≤ _
    rw [h]
    exact (Matrix.rank_mul_le_right A B).trans B.rank_le_card_height

private theorem rank_of_split (T : Assignment d n → F) (s : Finset (Fin d))
    (L : I → MvPowerSeries (Variable d n) F) (R : J → MvPowerSeries (Variable d n) F) :
    (Matrix.of fun i j ↦ ∑ x : Assignment d n, T x *
      (MvPowerSeries.coeff (blockDegree s x) (L i) *
        MvPowerSeries.coeff (blockDegree sᶜ x) (R j))).rank ≤ n ^ (d / 2) := by
  classical
  let e : Assignment d n ≃ (s → Fin n) × (↥(sᶜ) → Fin n) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ ↦ Fin n)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr
        (Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl.symm)) (Equiv.refl _)))
  let L' (x : s → Fin n) (i : I) := MvPowerSeries.coeff (partialDegree s x) (L i)
  let R' (x : ↥(sᶜ) → Fin n) (j : J) := MvPowerSeries.coeff (partialDegree sᶜ x) (R j)
  have he (x : Assignment d n) :
      e x = (fun b : s ↦ x b, fun b : ↥(sᶜ) ↦ x b) := rfl
  have hmat : (Matrix.of fun i j ↦ ∑ x : Assignment d n, T x *
      (MvPowerSeries.coeff (blockDegree s x) (L i) *
        MvPowerSeries.coeff (blockDegree sᶜ x) (R j))) =
      (Matrix.of fun i j ↦ ∑ p, T (e.symm p) * (L' p.1 i * R' p.2 j)) := by
    apply Matrix.ext
    intro i j
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    rw [e.symm_apply_apply, he]
    simp only [L', R', partialDegree_restrict]
  rw [hmat]
  refine (rank_of_contraction (T ∘ e.symm) L' R').trans ?_
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe]
  have hcard := Finset.card_add_card_compl s
  simp only [Fintype.card_fin] at hcard
  rcases eq_or_ne n 0 with rfl | hn
  · by_cases hs : s.card = 0
    · by_cases ht : sᶜ.card = 0
      · have hd : d = 0 := by omega
        simp [hs, ht, hd]
      · simp [zero_pow ht]
    · simp [zero_pow hs]
  · by_cases hs : s.card ≤ d / 2
    · exact (min_le_left _ _).trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) hs)
    · have hs' : sᶜ.card ≤ d / 2 := by omega
      exact (min_le_right _ _).trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) hs')

private theorem rank_sum_coefficients [Infinite F] (A : Assignment d n → Matrix I J F) (r : ℕ)
    (h : ∀ z : Variable d n → F, (∑ x : Assignment d n, (∏ b, z (b, x b)) • A x).rank ≤ r)
    (T : Assignment d n → F) : (∑ x : Assignment d n, T x • A x).rank ≤
      r * 2 ^ d * n ^ (d / 2) := by
  classical
  let E (z : Variable d n → F) := ∑ x : Assignment d n, (∏ b, z (b, x b)) • A x
  let HasMinor (k : ℕ) := ∃ (a : Variable d n → F) (u : Fin k → I) (v : Fin k → J),
    ((E a).submatrix u v).det ≠ 0
  -- Include the empty minor so the construction also works when the pure-image rank is zero.
  have hzero : HasMinor 0 := ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  let k := Nat.findGreatest HasMinor r
  have hk : k ≤ r := Nat.findGreatest_le _
  have hmax : HasMinor k := Nat.findGreatest_spec (Nat.zero_le r) hzero
  obtain ⟨a, u, v, hdet⟩ := hmax
  let P := shiftedMatrix A a
  have hev (z : Variable d n → F) : P.map (MvPolynomial.eval z) = E (z + a) :=
    eval_shiftedMatrix A a z
  have hborder (i : I) (j : J) :
      (P.submatrix (Sum.elim u (fun _ : Unit ↦ i)) (Sum.elim v (fun _ : Unit ↦ j))).det = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_zero, RingHom.map_det_submatrix, hev]
    let e : Fin (k + 1) ≃ Fin k ⊕ Unit :=
      (finCongr (by simp : Fintype.card (Fin k ⊕ Unit) = k + 1)).symm.trans
        (Fintype.equivFin _).symm
    let B := (E (z + a)).submatrix (Sum.elim u (fun _ : Unit ↦ i))
      (Sum.elim v (fun _ : Unit ↦ j))
    change B.det = 0
    by_contra hb
    have hB : (B.submatrix e e).det ≠ 0 := by simpa only [Matrix.det_submatrix_equiv_self] using hb
    have hs : k + 1 ≤ r := by
      have hh := Matrix.rank_submatrix_le (E (z + a))
        (Sum.elim u (fun _ : Unit ↦ i)) (Sum.elim v (fun _ : Unit ↦ j))
      change B.rank ≤ _ at hh
      rw [Matrix.rank_of_det_ne_zero hb] at hh
      simpa using hh.trans (h (z + a))
    have hnxt : HasMinor (k + 1) :=
      ⟨z + a, Sum.elim u (fun _ : Unit ↦ i) ∘ e, Sum.elim v (fun _ : Unit ↦ j) ∘ e, hB⟩
    exact Nat.not_succ_le_self k (Nat.le_findGreatest hs hnxt)
  have hp : ((P.map (MvPolynomial.eval 0)).submatrix u v).det ≠ 0 := by
    rw [hev, zero_add]
    exact hdet
  obtain ⟨L, R, hfact⟩ := factor_at_pivot P u v hp hborder
  let M (t : Fin k) (s : Finset (Fin d)) : Matrix I J F := Matrix.of fun i j ↦
    ∑ x : Assignment d n, T x * (MvPowerSeries.coeff (blockDegree s x) (L i t) *
      MvPowerSeries.coeff (blockDegree sᶜ x) (R t j))
  have hcoeff (x : Assignment d n) (i : I) (j : J) : A x i j =
      ∑ t : Fin k, ∑ s : Finset (Fin d), MvPowerSeries.coeff (blockDegree s x) (L i t) *
        MvPowerSeries.coeff (blockDegree sᶜ x) (R t j) := by
    rw [← coeff_shiftedMatrix A a x i j, show shiftedMatrix A a = P from rfl, hfact,
      Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ coeff_mul_split x _ _
  have hcontract : (∑ x : Assignment d n, T x • A x) = ∑ t : Fin k, ∑ s, M t s := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, M, Matrix.of_apply, hcoeff,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcontract]
  calc
    _ ≤ ∑ t : Fin k, ∑ s : Finset (Fin d), (M t s).rank :=
      (rank_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ rank_sum_le _ _)
    _ ≤ ∑ _t : Fin k, ∑ _s : Finset (Fin d), n ^ (d / 2) :=
      Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦
        rank_of_split T s (fun i ↦ L i t) (R t)
    _ = k * 2 ^ d * n ^ (d / 2) := by simp [Fintype.card_finset, mul_assoc]
    _ ≤ r * 2 ^ d * n ^ (d / 2) := by gcongr

/-- **Efremenko–Garg–Oliveira–Wigderson tensor rank-method barrier.** Over an infinite field,
let `L` be a linear map from order-`d`, side-`n` tensors, written as coefficient arrays, to
rectangular matrices. If `L` sends every pure tensor (a product of one vector from each block)
to a matrix of rank at most `r`, then its value on any tensor has rank at most
`r * 2 ^ d * n ^ (d / 2)`, where `d / 2` is natural-number division. -/
theorem rank_le_of_pure_rank_le [Infinite F]
    (L : ((Fin d → Fin n) → F) →ₗ[F] Matrix I J F) (r : ℕ)
    (h : ∀ u : Fin d → Fin n → F, (L fun x ↦ ∏ b, u b (x b)).rank ≤ r)
    (T : (Fin d → Fin n) → F) : (L T).rank ≤ r * 2 ^ d * n ^ (d / 2) := by
  classical
  let A (x : Assignment d n) := L (Pi.single x 1)
  have hL (t : Assignment d n → F) : L t = ∑ x, t x • A x := by
    have he : (∑ x : Assignment d n, t x • Pi.single x (1 : F)) = t := by
      funext y
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      L t = L (∑ x : Assignment d n, t x • Pi.single x 1) := congrArg L he.symm
      _ = ∑ x, t x • A x := by simp [A, map_sum, map_smul]
  rw [hL]
  exact rank_sum_coefficients A r (fun z ↦ (hL _ ▸ h (fun b a ↦ z (b, a)))) T

/-- **Trilinear rank-method barrier.** Over an infinite field, a linear map on `TrilinearTensor`
of side `n` whose values on rank-one terms have rank at most `r` takes every tensor to a
rectangular matrix of rank at most `r * (8 * n)`. -/
theorem trilinear_rank_le_of_pure_rank_le [Infinite F]
    (L : TrilinearTensor F (Fin n) (Fin n) (Fin n) →ₗ[F] Matrix I J F) (r : ℕ)
    (h : ∀ t : RankOneTrilinearTerm F (Fin n) (Fin n) (Fin n), (L t.tensor).rank ≤ r)
    (T : TrilinearTensor F (Fin n) (Fin n) (Fin n)) : (L T).rank ≤ r * (8 * n) := by
  let equiv := trilinearTensorCoefficients F (Fin n) (Fin n) (Fin n)
  let toArray : (Assignment 3 n → F) →ₗ[F] (Fin n → Fin n → Fin n → F) :=
    { toFun := fun t i j k ↦ t ![i, j, k]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L' := L.comp (equiv.symm.toLinearMap.comp toArray)
  have h' (u : Fin 3 → Fin n → F) : (L' fun x ↦ ∏ b, u b (x b)).rank ≤ r := by
    let t : RankOneTrilinearTerm F (Fin n) (Fin n) (Fin n) := ⟨u 0, u 1, u 2⟩
    have ht : toArray (fun x ↦ ∏ b, u b (x b)) = equiv t.tensor := by
      funext i j k
      simp [toArray, equiv, t, RankOneTrilinearTerm.tensor, Fin.prod_univ_three, mul_assoc]
    change (L (equiv.symm (toArray (fun x ↦ ∏ b, u b (x b))))).rank ≤ r
    rw [ht, equiv.symm_apply_apply]
    exact h t
  let T' (x : Assignment 3 n) := equiv T (x 0) (x 1) (x 2)
  have hT : toArray T' = equiv T := by
    funext i j k
    simp [toArray, T']
  have hbound := rank_le_of_pure_rank_le L' r h' T'
  change (L (equiv.symm (toArray T'))).rank ≤ _ at hbound
  rw [hT, equiv.symm_apply_apply] at hbound
  simpa [mul_assoc] using hbound

/-- **Lower bounds from a trilinear rank method.** If a linear map takes every rank-one term
to a matrix of rank at most `r`, its value on `T` has rank at most `r * tensorRank T`.
Unlike the barrier, this bound from a decomposition works over any field. -/
theorem rank_le_mul_tensorRank {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (L : TrilinearTensor F A B C →ₗ[F] Matrix I J F) (r : ℕ)
    (h : ∀ t : RankOneTrilinearTerm F A B C, (L t.tensor).rank ≤ r)
    (T : TrilinearTensor F A B C) : (L T).rank ≤ r * tensorRank T := by
  obtain ⟨terms, hlen, hT⟩ := tensorRank_spec T
  have hsum (ts : List (RankOneTrilinearTerm F A B C)) :
      (L (ts.map RankOneTrilinearTerm.tensor).sum).rank ≤ r * ts.length := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, map_add, List.length_cons, Nat.mul_succ]
      have ht := h t
      exact (rank_add_le _ _).trans (by omega)
  calc
    (L T).rank = (L (terms.map RankOneTrilinearTerm.tensor).sum).rank := by rw [← hT]
    _ ≤ r * terms.length := hsum terms
    _ ≤ r * tensorRank T := Nat.mul_le_mul_left r hlen

end Cslib.Complexity.Algebraic.RankMethodBarrier
