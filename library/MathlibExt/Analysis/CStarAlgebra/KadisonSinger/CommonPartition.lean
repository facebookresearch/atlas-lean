/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import MathlibExt.Algebra.Polynomial.RealRooted
public import MathlibExt.LinearAlgebra.Matrix.WeightedGramPartition

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import MathlibExt.Algebra.Polynomial.Interlacing
import MathlibExt.Analysis.CStarAlgebra.KadisonSinger.RealStable

/-!
# Common partitions of Hermitian matrices

Proved here: normalized complex weights give a monic partition polynomial of matrix degree.
For Hermitian matrices and independent probability laws on labels, its roots are real. A second
law on colours lets us select a common partition by comparing largest roots.
-/

namespace MathlibExt.Analysis.CStarAlgebra.KadisonSinger

open Matrix Polynomial
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- Subtracting the same scalar from every principal block translates the polynomial.

Proved here. -/
private lemma weightedPartitionCharpoly_sub_scalar {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (A : κ → Matrix (Fin m) (Fin m) ℂ) (w : Fin m → κ → ℂ) (t : ℂ) :
    weightedPartitionCharpoly w (fun a => A a - scalar _ t) =
      (weightedPartitionCharpoly w A).comp (X + C t) := by
  classical
  simp only [weightedPartitionCharpoly, sum_comp, smul_comp, prod_comp]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  rw [← charpoly_sub_scalar]
  let v : {j // c j = a} → Fin m := Subtype.val
  change ((A a).submatrix v v - (diagonal fun _ : Fin m => t).submatrix v v).charpoly = _
  rw [submatrix_diagonal _ v Subtype.val_injective, scalar_apply]
  rfl

/-- Remove the auxiliary zero roots without making any assertion about an extremal root.

Proved here. -/
private lemma realRooted_of_padded {P : ℂ[X]} {n : ℕ} (h : (X ^ n * P).IsRealRooted) :
    P.IsRealRooted := by
  intro z hz
  apply h z
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (ne_zero_of_mem_roots hz))]
  exact Multiset.mem_add.mpr (Or.inr hz)

private lemma realRooted_of_real_translate {P : ℂ[X]} (t : ℝ)
    (h : (P.comp (X + C (t : ℂ))).IsRealRooted) : P.IsRealRooted := by
  intro z hz
  have hroot : z - (t : ℂ) ∈ (P.comp (X + C (t : ℂ))).roots := by
    apply (mem_roots (comp_X_add_C_ne_zero_iff.mpr (ne_zero_of_mem_roots hz))).mpr
    simpa only [IsRoot.def, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel] using
      (mem_roots'.mp hz).2
  simpa using h _ hroot

private lemma gram_law_realRooted {m q : ℕ} (hq : 0 < q)
    (F : Fin q → Matrix (Fin m) (Fin m) ℂ) (p : Fin m → Fin q → ℝ)
    (hp : ∀ j a, 0 ≤ p j a) (hs : ∀ j, ∑ a, p j a = 1) :
    (weightedPartitionCharpoly (fun j a => (p j a : ℂ)) (fun a => (F a)ᴴ * F a)).IsRealRooted := by
  let u (j : Fin m) (a : Fin q) (b : Fin q × Fin m) := if b.1 = a then F a b.2 j else 0
  have hM := mixedCharacteristicPolynomial_isRealRooted_of_posSemidef
    (fun j => ∑ a, (p j a : ℂ) • vecMulVec (u j a) (star (u j a))) (by
      intro j
      apply Matrix.posSemidef_sum Finset.univ
      intro a _
      exact (posSemidef_vecMulVec_self_star (u j a)).smul (Complex.zero_le_real.mpr (hp j a)))
  have hd : m ≤ q * m := by simpa using Nat.mul_le_mul_right m hq
  rw [mixedCharacteristicPolynomial_weighted_gram_partition hd F p hs] at hM
  exact realRooted_of_padded hM

/-- Use the sum of operator norms as a single shift for the whole family.

Proved here. -/
private lemma hermitian_law_fin {m q : ℕ} (hq : 0 < q)
    (A : Fin q → Matrix (Fin m) (Fin m) ℂ) (hA : ∀ a, (A a).IsHermitian)
    (p : Fin m → Fin q → ℝ) (hp : ∀ j a, 0 ≤ p j a) (hs : ∀ j, ∑ a, p j a = 1) :
    (weightedPartitionCharpoly (fun j a => (p j a : ℂ)) A).IsRealRooted := by
  classical
  let s : ℝ := ∑ a, ‖A a‖
  have hshift (a : Fin q) : 0 ≤ A a - scalar _ ((-s : ℝ) : ℂ) := by
    apply sub_nonneg.mpr
    change algebraMap ℝ _ (-s) ≤ A a
    rw [map_neg]
    apply le_trans _ (IsSelfAdjoint.neg_algebraMap_norm_le_self (A a) (hA a))
    apply neg_le_neg
    apply algebraMap_mono
    exact Finset.single_le_sum (fun i _ => norm_nonneg (A i)) (Finset.mem_univ a)
  choose F hF using fun a => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hshift a)
  apply realRooted_of_real_translate (-s)
  rw [← weightedPartitionCharpoly_sub_scalar]
  simpa only [hF, Matrix.star_eq_conjTranspose] using gram_law_realRooted hq F p hp hs

/-- Pulling back the label family and its law along an equivalence does not change the sum.

Proved here. -/
private lemma weightedPartitionCharpoly_relabel {m : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (w : Fin m → κ → ℂ)
    (A : κ → Matrix (Fin m) (Fin m) ℂ) :
    weightedPartitionCharpoly (fun j a => w j (e a)) (fun a => A (e a)) =
      weightedPartitionCharpoly w A := by
  classical
  unfold weightedPartitionCharpoly
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e)
  intro c
  change (∏ j, w j (e (c j))) • _ = (∏ j, w j (e (c j))) • _
  congr 1
  apply Fintype.prod_equiv e
  intro a
  let f : {j // c j = a} ≃ {j // e (c j) = e a} :=
    { toFun := fun j => ⟨j.1, congrArg e j.2⟩
      invFun := fun j => ⟨j.1, e.injective j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (charpoly_reindex f ((A (e a)).submatrix Subtype.val Subtype.val)).symm

/-- **Real roots of a Hermitian partition polynomial.**

Let $(A_a)_{a\in S}$ be a nonempty finite family of complex Hermitian $m\times m$ matrices.
At each index $j$, take nonnegative real label weights $p_{ja}$ with $\sum_{a\in S}p_{ja}=1$.
The weighted partition characteristic polynomial has only real roots.

Proved here.

See also M. Ravichandran and N. Srivastava, *Asymptotically Optimal Multi-Paving*,
International Mathematics Research Notices 2021, no. 14, 10908–10940.
-/
public theorem hermitian_law_realRooted {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A : κ → Matrix (Fin m) (Fin m) ℂ) (hA : ∀ a, (A a).IsHermitian)
    (p : Fin m → κ → ℝ) (hp : ∀ j a, 0 ≤ p j a) (hs : ∀ j, ∑ a, p j a = 1) :
    (Matrix.weightedPartitionCharpoly (fun j a => (p j a : ℂ)) A).IsRealRooted := by
  let e := (Fintype.equivFin κ).symm
  rw [← weightedPartitionCharpoly_relabel e]
  exact hermitian_law_fin Fintype.card_pos (fun a => A (e a)) (fun a => hA (e a))
    (fun j a => p j (e a)) (fun j a => hp j (e a)) (fun j => (e.sum_comp (p j)).trans (hs j))

/-- **Degree and monicity under normalized label weights.**

Let $(A_a)_{a\in S}$ be a finite family of complex $m\times m$ matrices. If the complex
weights satisfy $\sum_{a\in S}p_{ja}=1$ at every index $j$, the weighted partition
characteristic polynomial is monic of degree $m$. The weights need not be nonnegative and
the matrices need not be Hermitian.

Proved here.

See also M. Ravichandran and N. Srivastava, *Asymptotically Optimal Multi-Paving*,
International Mathematics Research Notices 2021, no. 14, 10908–10940.
-/
public theorem partition_monic_degree {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (A : κ → Matrix (Fin m) (Fin m) ℂ) (p : Fin m → κ → ℂ)
    (hs : ∀ i, ∑ a, p i a = 1) :
    (Matrix.weightedPartitionCharpoly p A).IsMonicOfDegree m := by
  classical
  let B (c : Fin m → κ) (a : κ) :=
    ((A a).submatrix (Subtype.val : {i // c i = a} → Fin m) Subtype.val).charpoly
  have hB (c : Fin m → κ) : (∏ a, B c a).IsMonicOfDegree m := by
    have hm : ∀ a ∈ Finset.univ, (B c a).Monic := fun a _ ↦ Matrix.charpoly_monic _
    refine ⟨?_, monic_prod_of_monic _ _ hm⟩
    rw [natDegree_prod_of_monic _ _ hm]
    simpa only [B, Matrix.charpoly_natDegree_eq_dim, Fintype.card_sigma, Fintype.card_fin] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv c)
  change (∑ c : Fin m → κ, (∏ i, p i (c i)) • ∏ a, B c a).IsMonicOfDegree m
  apply (isMonicOfDegree_iff ..).2
  constructor
  · apply natDegree_sum_le_of_forall_le
    exact fun c _ ↦ (natDegree_smul_le _ _).trans (hB c).natDegree_eq.le
  · have hcoeff (c : Fin m → κ) : (∏ a, B c a).coeff m = 1 :=
      ((isMonicOfDegree_iff ..).1 (hB c)).2
    simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, hcoeff, smul_eq_mul, mul_one]
    rw [← Fintype.prod_sum p]
    simp [hs]

/-- Labelling by pairs is equivalent to choosing the outer labels and then labelling each
outer fibre independently. Neither family of weights needs to be positive or normalized.

Proved here. -/
private lemma partition_fubini {m k r : ℕ} (A : Fin k → Matrix (Fin m) (Fin m) ℂ)
    (w : Fin m → Fin k → ℂ) (h : Fin m → Fin r → ℂ) :
    Matrix.weightedPartitionCharpoly (fun j (t : Fin r × Fin k) => h j t.1 * w j t.2)
        (fun t => A t.2) =
      ∑ c : Fin m → Fin r, (∏ j, h j (c j)) • ∏ b : Fin r,
        Matrix.weightedPartitionCharpoly (fun (j : {j // c j = b}) a => w j.val a)
          (fun a => (A a).submatrix (Subtype.val : {j // c j = b} → _) Subtype.val) := by
  classical
  let block (x : Fin m → Fin r × Fin k) (t : Fin r × Fin k) :
      Matrix {j // x j = t} {j // x j = t} ℂ :=
    (A t.2).submatrix Subtype.val Subtype.val
  let joint (x : Fin m → Fin r × Fin k) :=
    (∏ j, h j (x j).1 * w j (x j).2) • ∏ t, (block x t).charpoly
  let split := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin r) (fun _ => Fin k)
  change ∑ x, joint x = _
  rw [← split.symm.sum_comp joint, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  let B (b : Fin r) (a : Fin k) : Matrix {j // c j = b} {j // c j = b} ℂ :=
    (A a).submatrix Subtype.val Subtype.val
  let inner (b : Fin r) (f : {j // c j = b} → Fin k) (a : Fin k) :
      Matrix {i // f i = a} {i // f i = a} ℂ :=
    (B b a).submatrix Subtype.val Subtype.val
  let term (b : Fin r) (f : {j // c j = b} → Fin k) :=
    (∏ i, w i.val (f i)) • ∏ a, (inner b f a).charpoly
  -- Restrict a global inner labelling to each outer fibre; conversely glue these restrictions.
  let restrict : (Fin m → Fin k) ≃ ((b : Fin r) → {j // c j = b} → Fin k) :=
    Equiv.piCongrFiberwise (f := c) (fun _ => Equiv.refl _)
  change _ = (∏ j, h j (c j)) • ∏ b, ∑ f, term b f
  rw [Fintype.prod_sum, Finset.smul_sum, ← restrict.sum_comp
    (fun fs => (∏ j, h j (c j)) • ∏ b, term b (fs b))]
  apply Finset.sum_congr rfl
  intro d _
  change (∏ j, h j (c j) * w j (d j)) • (∏ t, (block (fun j => (c j, d j)) t).charpoly) =
    (∏ j, h j (c j)) • ∏ b, (∏ i : {j // c j = b}, w i.val (d i.val)) •
      ∏ a, (inner b (fun i => d i.val) a).charpoly
  rw [Finset.prod_smul, Fintype.prod_fiberwise c (fun j => w j (d j)), smul_smul,
    Finset.prod_mul_distrib, Fintype.prod_prod_type]
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro a _
  -- The joint block and the twice-restricted block differ only in the type of their indices.
  let e : {j // (c j, d j) = (b, a)} ≃ {i : {j // c j = b} // d i.val = a} :=
    { toFun := fun j => ⟨⟨j.val, congrArg Prod.fst j.property⟩, congrArg Prod.snd j.property⟩
      invFun := fun i => ⟨i.val.val, Prod.ext i.val.property i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Matrix.charpoly_reindex e.symm (inner b (fun i => d i.val) a)

private noncomputable def lawAverage {m r : ℕ} (P : (Fin m → Fin r) → ℂ[X])
    (l : Fin m → Fin r → ℝ) : ℂ[X] :=
  ∑ c, (∏ j, (l j (c j) : ℂ)) • P c

private lemma average_update {m r : ℕ} {α : Type*} [Fintype α]
    (P : (Fin m → Fin r) → ℂ[X]) (l : Fin m → Fin r → ℝ) (i : Fin m)
    (v : α → ℝ) (h : α → Fin r → ℝ) :
    lawAverage P (Function.update l i (fun b => ∑ a, v a * h a b)) =
      ∑ a, (v a : ℂ) • lawAverage P (Function.update l i (h a)) := by
  classical
  have coeff (s : Fin r → ℝ) (c : Fin m → Fin r) :
      (∏ j, ((Function.update l i s j (c j) : ℝ) : ℂ)) =
        (s (c i) : ℂ) * ∏ j ∈ Finset.univ.erase i, (l j (c j) : ℂ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  simp only [lawAverage, Finset.smul_sum, smul_smul, coeff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_smul]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => mul_assoc ..

private def point {r : ℕ} (a b : Fin r) : ℝ := if b = a then 1 else 0

private lemma point_nonneg {r : ℕ} (a b : Fin r) : 0 ≤ point a b := by
  by_cases h : b = a <;> simp [point, h]

private lemma average_point {m r : ℕ} (P : (Fin m → Fin r) → ℂ[X]) (c : Fin m → Fin r) :
    lawAverage P (fun j => point (c j)) = P c := by
  classical
  unfold lawAverage
  rw [Finset.sum_eq_single c]
  · simp [point]
  · intro e _ hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hz : (∏ i, (point (c i) (e i) : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [point, hj])
    rw [hz, zero_smul]
  · simp

-- Freeze each outer vertex choice, retaining the other still-random labels in P.
private theorem select_law {m r : ℕ} (hr : 0 < r) (P : (Fin m → Fin r) → ℂ[X])
    (l : Fin m → Fin r → ℝ) (hl0 : ∀ j b, 0 ≤ l j b) (hl1 : ∀ j, ∑ b, l j b = 1)
    (hm : 0 < m)
    (hgood : ∀ s : Fin m → Fin r → ℝ, (∀ j b, 0 ≤ s j b) → (∀ j, ∑ b, s j b = 1) →
      (lawAverage P s).IsMonicOfDegree m ∧ (lawAverage P s).IsRealRooted) :
    ∃ c, (P c).maxRealRoot ≤ (lawAverage P l).maxRealRoot := by
  classical
  have choose (i : Fin m) (s : Fin m → Fin r → ℝ) (hs0 : ∀ j b, 0 ≤ s j b)
      (hs1 : ∀ j, ∑ b, s j b = 1) :
      ∃ a, (lawAverage P (Function.update s i (point a))).maxRealRoot ≤
        (lawAverage P s).maxRealRoot := by
    let L (q : Fin r → ℝ) := lawAverage P (Function.update s i q)
    have well (q : Fin r → ℝ) (hq0 : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) :
        (L q).IsMonicOfDegree m ∧ (L q).IsRealRooted := by
      apply hgood
      · intro j b; by_cases e : j = i <;> simp [Function.update, e, hq0, hs0]
      · intro j; by_cases e : j = i <;> simp [Function.update, e, hq1, hs1]
    have decomp : lawAverage P s = ∑ a, (s i a : ℂ) • L (point a) := by
      have h := average_update P s i (s i) point
      simpa [point, L] using h
    rw [decomp]
    apply Polynomial.exists_maxRealRoot_le_weightedSum_of_segment_realRooted
      (Fin.pos_iff_nonempty.mp hr) (s i) (fun a => L (point a)) hm (hs0 i)
    · exact fun a => (well _ (point_nonneg a) (by simp [point])).1
    · rw [← decomp]; exact (hgood s hs0 hs1).1
    · intro a t ht
      rw [← decomp]
      let q (b : Fin r) := (1 - t) * s i b + t * point a b
      have mix := average_update P s i (![1 - t, t] : Fin 2 → ℝ)
        (![s i, point a] : Fin 2 → Fin r → ℝ)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Function.update_eq_self, Complex.ofReal_sub, Complex.ofReal_one] at mix
      rw [← mix]
      apply (well q ?_ ?_).2
      · intro b
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hs0 i b))
          (mul_nonneg ht.1 (point_nonneg a b))
      · simp [q, Finset.sum_add_distrib, ← Finset.mul_sum, hs1, point]
  let mix (n : ℕ) (c : Fin m → Fin r) (j : Fin m) := if j.val < n then point (c j) else l j
  have obtainPrefix (n : ℕ) (hn : n ≤ m) : ∃ c, (lawAverage P (mix n c)).maxRealRoot ≤
      (lawAverage P l).maxRealRoot := by
    induction n with
    | zero => exact ⟨fun _ => ⟨0, hr⟩, by simp [mix]⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih (by omega)
      let i : Fin m := ⟨n, hn⟩
      obtain ⟨a, ha⟩ := choose i (mix n c) (by
        intro j b
        by_cases hj : j.val < n <;> simp [mix, hj, point_nonneg, hl0]) (by
        intro j; dsimp [mix]; split <;> simp [hl1, point])
      refine ⟨Function.update c i a, ?_⟩
      have e : mix (n + 1) (Function.update c i a) = Function.update (mix n c) i (point a) := by
        funext j b
        by_cases eq : j = i
        · subst j; simp [mix, i]
        · have ne : j.val ≠ n := fun h => eq (Fin.ext h)
          by_cases hj : j.val < n <;>
            simp [mix, eq, hj, show (j.val < n + 1) ↔ j.val < n by omega]
      rw [e]; exact ha.trans hc
  obtain ⟨c, hc⟩ := obtainPrefix m le_rfl
  exact ⟨c, by simpa only [mix, Fin.is_lt, ↓reduceIte, average_point] using hc⟩

/-- **A common partition for weighted Hermitian matrix and colour laws.**

Let $A_1,\ldots,A_k$ be Hermitian matrices of order $m$, with $k>0$ and $r>0$ colours.
At each index $j$, let $w_{ja}$ be a probability law on matrices and $p_{jb}$ a probability
law on colours. There is one colouring of the indices such that the product of the partition
polynomials of the colour classes, with matrix weights $w$, has largest real root at most that
of the partition polynomial on pairs $(b,a)$ with weights $p_{jb}w_{ja}$ when $m>0$.
An empty colour class contributes the factor $1$. When $m=0$, both polynomials are $1$ and
neither has a largest root; $\operatorname{maxRealRoot}$ returns $0$, so the comparison is
$0\le0$.

Proved here.

See also M. Ravichandran and N. Srivastava, *Asymptotically Optimal Multi-Paving*,
International Mathematics Research Notices 2021, no. 14, 10908–10940.
-/
public theorem exists_common_partition_weighted {m k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (A : Fin k → Matrix (Fin m) (Fin m) ℂ) (hA : ∀ a, (A a).IsHermitian)
    (w : Fin m → Fin k → ℝ) (hw₀ : ∀ j a, 0 ≤ w j a) (hw₁ : ∀ j, ∑ a, w j a = 1)
    (p : Fin m → Fin r → ℝ) (hp₀ : ∀ j b, 0 ≤ p j b) (hp₁ : ∀ j, ∑ b, p j b = 1) :
    ∃ c : Fin m → Fin r,
      (∏ b, weightedPartitionCharpoly (fun (j : {j // c j = b}) a => (w j.val a : ℂ))
        (fun a => (A a).submatrix (Subtype.val : {j // c j = b} → _) Subtype.val)).maxRealRoot ≤
      (weightedPartitionCharpoly (fun j (t : Fin r × Fin k) => (p j t.1 : ℂ) * w j t.2)
        (fun t => A t.2)).maxRealRoot := by
  classical
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have fubini (s : Fin m → Fin r → ℝ) := partition_fubini A
    (fun j a => (w j a : ℂ)) (fun j b => (s j b : ℂ))
  have law_good (h : Fin m → Fin r × Fin k → ℝ) (h₀ : ∀ j a, 0 ≤ h j a)
      (h₁ : ∀ j, ∑ a, h j a = 1) :
      let Q := weightedPartitionCharpoly (fun j a => (h j a : ℂ)) (fun a => A a.2)
      Q.IsMonicOfDegree m ∧ Q.IsRealRooted := by
    dsimp only
    constructor
    · apply partition_monic_degree (fun t : Fin r × Fin k => A t.2) (fun j a => (h j a : ℂ))
      intro j
      rw [← Complex.ofReal_sum, h₁, Complex.ofReal_one]
    · exact hermitian_law_realRooted (fun t : Fin r × Fin k => A t.2) (fun a => hA a.2) h h₀ h₁
  let P (c : Fin m → Fin r) := ∏ b, weightedPartitionCharpoly
    (fun (j : {j // c j = b}) a => (w j.val a : ℂ))
    (fun a => (A a).submatrix (Subtype.val : {j // c j = b} → _) Subtype.val)
  rw [fubini p]
  change ∃ c, (P c).maxRealRoot ≤ (lawAverage P p).maxRealRoot
  by_cases hm : 0 < m
  · apply select_law hr P p hp₀ hp₁ hm
    intro s hs₀ hs₁
    have htot (j : Fin m) : ∑ t : Fin r × Fin k, s j t.1 * w j t.2 = 1 := by
      simp [Fintype.sum_prod_type, ← Finset.mul_sum, hw₁, hs₁]
    have h := law_good (fun j t => s j t.1 * w j t.2) (fun j t => mul_nonneg (hs₀ ..) (hw₀ ..)) htot
    dsimp only at h
    simp_rw [Complex.ofReal_mul] at h
    rw [fubini s] at h
    exact h
  · obtain rfl : m = 0 := by omega
    let c : Fin 0 → Fin r := Fin.elim0
    have e : p = fun j => point (c j) := funext fun j => j.elim0
    exact ⟨c, by rw [e, average_point]⟩

/-- **A common partition for a uniformly repeated Hermitian tuple.**

For uniform matrix and colour laws, let $A_1,\ldots,A_k$ be Hermitian matrices of order $m$,
with $k>0$ and $r>0$ colours. There is one colouring of the indices such that the product of
the uniform partition polynomials of its colour classes has largest real root at most that of
the uniform partition polynomial of the tuple repeated $r$ times when $m>0$. An empty colour
class contributes the factor $1$. When $m=0$, both polynomials are $1$ and neither has a
largest root; $\operatorname{maxRealRoot}$ returns $0$, so the comparison is $0\le0$.

Proved here.

See also M. Ravichandran and N. Srivastava, *Asymptotically Optimal Multi-Paving*,
International Mathematics Research Notices 2021, no. 14, 10908–10940.
-/
public theorem exists_common_partition_le_repeated_tuple {m k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (A : Fin k → Matrix (Fin m) (Fin m) ℂ) (hA : ∀ a, (A a).IsHermitian) :
    ∃ c : Fin m → Fin r,
      (∏ b, weightedPartitionCharpoly (fun (_ : {j // c j = b}) (_ : Fin k) => (k : ℂ)⁻¹)
        (fun a => (A a).submatrix (Subtype.val : {j // c j = b} → _) Subtype.val)).maxRealRoot ≤
      (weightedPartitionCharpoly (fun _ (_ : Fin r × Fin k) => ((r : ℂ) * (k : ℂ))⁻¹)
        (fun t => A t.2)).maxRealRoot := by
  let w := fun (_ : Fin m) (_ : Fin k) => (k : ℝ)⁻¹
  let p := fun (_ : Fin m) (_ : Fin r) => (r : ℝ)⁻¹
  have h := exists_common_partition_weighted hk hr A hA w (by intros; dsimp [w]; positivity)
    (by intro j; simp [w, hk.ne']) p (by intros; dsimp [p]; positivity)
    (by intro j; simp [p, hr.ne'])
  simpa [p, w, mul_comm] using h

end MathlibExt.Analysis.CStarAlgebra.KadisonSinger
