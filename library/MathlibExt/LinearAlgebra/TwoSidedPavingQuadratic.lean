/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CStarAlgebra.KadisonSinger
import MathlibExt.Analysis.CStarAlgebra.KadisonSinger.RealStable
import MathlibExt.Algebra.Polynomial.Interlacing
import MathlibExt.Analysis.CStarAlgebra.KadisonSinger.Barrier
import MathlibExt.LinearAlgebra.Matrix.WeightedGramPartition
import MathlibExt.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order

/-!
# Two-sided paving of zero-diagonal Hermitian contractions

Source: A. Marcus, in Arbeitsgemeinschaft: The Kadison-Singer Conjecture, Oberwolfach Reports 12
(2015), no. 17, pp. 965-966, Problem 4(4), DOI 10.4171/OWR/2015/17. UnsolvedMath record UM-30002849
(`OWR-13674-020`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Condition on the color of a coordinate without resolving the choice of matrix within that color.
This is the mixed-characteristic-polynomial version of the interlacing step in Section 5 of
Ravichandran and Srivastava, *Asymptotically optimal multi-paving*.
-/

namespace MathlibExt.LinearAlgebra.TwoSidedPavingQuadraticOWR13674Problem020Wanted

open MathlibExt.Analysis.CStarAlgebra.KadisonSinger
open scoped ComplexOrder

section

variable {m : ℕ} {d κ : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype κ] [Nonempty κ]

private lemma chooseCoordinate (A : Fin m → Matrix d d ℂ) (i : Fin m)
    (V : κ → Matrix d d ℂ) (w : κ → ℝ) (hA : ∀ j, (A j).PosSemidef)
    (hV : ∀ a, (V a).PosSemidef) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (hi : A i = ∑ a, (w a : ℂ) • V a) :
    ∃ a, (mixedCharacteristicPolynomial (Function.update A i (V a))).maxRealRoot ≤
      (mixedCharacteristicPolynomial A).maxRealRoot := by
  classical
  let P := fun a ↦ mixedCharacteristicPolynomial (Function.update A i (V a))
  have hsum : mixedCharacteristicPolynomial A = ∑ a, (w a : ℂ) • P a := by
    have h := mixedCharacteristicPolynomial_update_sum A i w V hs
    rwa [← hi, Function.update_eq_self] at h
  rw [hsum]
  apply Polynomial.exists_maxRealRoot_le_weightedSum_of_segment_realRooted
    ‹Nonempty κ› w P (n := Fintype.card d) Fintype.card_pos hw
    (fun _ ↦ mixedCharacteristicPolynomial_isMonicOfDegree _)
  · rw [← hsum]
    exact mixedCharacteristicPolynomial_isMonicOfDegree _
  · intro a t ht
    rw [← hsum]
    have ha := mixedCharacteristicPolynomial_update_affine A i (A i) (V a) t
    rw [Function.update_eq_self] at ha
    rw [← ha]
    apply mixedCharacteristicPolynomial_isRealRooted_of_posSemidef
    intro j
    by_cases H : j = i
    · subst j
      rw [Function.update_self]
      have he : (1 - (t : ℂ)) • A i + (t : ℂ) • V a = (1 - t) • A i + t • V a := by
        ext x y
        simp [Complex.real_smul]
      rw [he]
      exact ((hA i).smul (sub_nonneg.mpr ht.2)).add ((hV a).smul ht.1)
    · rw [Function.update_of_ne H]
      exact hA j

private lemma chooseColors (V : Fin m → κ → Matrix d d ℂ) (w : Fin m → κ → ℝ)
    (hV : ∀ i a, (V i a).PosSemidef) (hw : ∀ i a, 0 ≤ w i a) (hs : ∀ i, ∑ a, w i a = 1)
    (A : Fin m → Matrix d d ℂ) (hA : ∀ i, (A i).PosSemidef)
    (hmean : ∀ i, A i = ∑ a, (w i a : ℂ) • V i a) :
    ∃ c : Fin m → κ, (mixedCharacteristicPolynomial (fun i ↦ V i (c i))).maxRealRoot ≤
      (mixedCharacteristicPolynomial A).maxRealRoot := by
  classical
  let c₀ := fun _ : Fin m ↦ Classical.choice ‹Nonempty κ›
  suffices h : ∀ (s : Finset (Fin m)) (B : Fin m → Matrix d d ℂ) (c : Fin m → κ),
      (∀ i, (B i).PosSemidef) → (∀ i ∈ s, B i = A i) → (∀ i ∉ s, B i = V i (c i)) →
      ∃ c' : Fin m → κ, (mixedCharacteristicPolynomial (fun i ↦ V i (c' i))).maxRealRoot ≤
        (mixedCharacteristicPolynomial B).maxRealRoot by
    exact h Finset.univ A c₀ hA (by simp) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro B c _ _ hdone
    exact ⟨c, (funext (fun i ↦ hdone i (by simp))) ▸ le_rfl⟩
  | @insert i s hi ih =>
    intro B c hB hleft hdone
    obtain ⟨a, ha⟩ := chooseCoordinate B i (V i) (w i) hB (hV i) (hw i) (hs i)
      ((hleft i (Finset.mem_insert_self ..)).trans (hmean i))
    obtain ⟨c', hc'⟩ := ih (Function.update B i (V i a)) (Function.update c i a)
      (fun j ↦ by by_cases H : j = i <;> simp [H, hB, hV])
      (fun j hj ↦ by
        have H : j ≠ i := fun e ↦ hi (e ▸ hj)
        simpa [H] using hleft j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ by
        by_cases H : j = i
        · simp [H]
        · simpa [H] using hdone j (by simp [H, hj]))
    exact ⟨c', hc'.trans ha⟩

private lemma chooseColorsBounded (V : Fin m → κ → Matrix d d ℂ) (w : Fin m → κ → ℝ)
    (hV : ∀ i a, (V i a).PosSemidef) (hw : ∀ i a, 0 ≤ w i a) (hs : ∀ i, ∑ a, w i a = 1)
    (A : Fin m → Matrix d d ℂ) (hA : ∀ i, (A i).PosSemidef)
    (hmean : ∀ i, A i = ∑ a, (w i a : ℂ) • V i a) (η : ℝ) (hη : 0 ≤ η)
    (hid : ∑ i, A i = 1) (htr : ∀ i, (Matrix.trace (A i)).re ≤ η) :
    ∃ c : Fin m → κ, (mixedCharacteristicPolynomial (fun i ↦ V i (c i))).maxRealRoot ≤
      (1 + Real.sqrt η) ^ 2 := by
  obtain ⟨c, hc⟩ := chooseColors V w hV hw hs A hA hmean
  exact ⟨c, hc.trans (mixedCharacteristicPolynomial_maxRealRoot_le A η hη hA hid htr)⟩

end

-- A pencil on a ray cannot have a strict interior minimum of the largest root.
-- In the row-and-column deformation the parameter runs from zero to infinity.
private lemma leftRoot_le_of_rightRoot_gt {P : ℝ → Polynomial ℂ} {n : ℕ} (hn : 0 < n)
    (hmonic : ∀ t, 0 ≤ t → (P t).IsMonicOfDegree n)
    (hreal : ∀ t, 0 ≤ t → (P t).IsRealRooted)
    (haff : ∀ u v s : ℝ, 0 ≤ u → 0 ≤ v → s ∈ Set.Icc (0 : ℝ) 1 →
      P ((1 - s) * u + s * v) = (1 - (s : ℂ)) • P u + (s : ℂ) • P v)
    {b : ℝ} (hb : 1 < b) (hbig : (P 1).maxRealRoot < (P b).maxRealRoot) :
    (P 0).maxRealRoot ≤ (P 1).maxRealRoot := by
  let w : Fin 2 → ℝ := ![1 - 1 / b, 1 / b]
  let Q : Fin 2 → Polynomial ℂ := ![P 0, P b]
  have hb0 : 0 < b := by linarith
  have hs : 1 / b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ hb0).2 (by linarith)⟩
  have haveSum : P 1 = ∑ j, (w j : ℂ) • Q j := by
    have H := haff 0 b (1 / b) le_rfl hb0.le hs
    rw [show (1 - 1 / b) * 0 + 1 / b * b = 1 by simp [hb0.ne']] at H
    rw [Fin.sum_univ_two]
    change P 1 = ((1 - 1 / b : ℝ) : ℂ) • P 0 + ((1 / b : ℝ) : ℂ) • P b
    rwa [Complex.ofReal_sub, Complex.ofReal_one]
  obtain ⟨j, hj⟩ := Polynomial.exists_maxRealRoot_le_weightedSum_of_segment_realRooted
    (ι := Fin 2) inferInstance w Q hn
    (fun j ↦ by
      fin_cases j
      · exact sub_nonneg.mpr hs.2
      · exact hs.1)
    (fun j ↦ by fin_cases j <;> simp [Q, hmonic 0 le_rfl, hmonic b hb0.le])
    (haveSum ▸ hmonic 1 zero_le_one) (by
      intro j s h
      rw [← haveSum]
      have seg (t : ℝ) (ht : 0 ≤ t) :
          ((1 - (s : ℂ)) • P 1 + (s : ℂ) • P t).IsRealRooted := by
        rw [← haff 1 t s zero_le_one ht h]
        exact hreal _ (add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) zero_le_one)
          (mul_nonneg h.1 ht))
      fin_cases j
      · exact seg 0 le_rfl
      · exact seg b hb0.le)
  rw [← haveSum] at hj
  fin_cases j
  · exact hj
  · exact (not_le.mpr hbig hj).elim

open scoped MatrixOrder Matrix.Norms.L2Operator
open Polynomial

private lemma partitionShift {n q : ℕ} (B : Fin q → Matrix (Fin n) (Fin n) ℂ)
    (p : Fin n → Fin q → ℂ) (L z : ℂ) :
    (Matrix.weightedPartitionCharpoly p (fun a ↦ B a + Matrix.scalar _ L)).eval (z + L) =
      (Matrix.weightedPartitionCharpoly p B).eval z := by
  classical
  change (evalRingHom (z + L)) _ = (evalRingHom z) _
  simp only [Matrix.weightedPartitionCharpoly, smul_eq_C_mul, map_sum, map_mul, map_prod]
  apply Finset.sum_congr rfl
  intro c _
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i _
    exact (eval_C ..).trans (eval_C ..).symm
  apply Finset.prod_congr rfl
  intro a _
  change eval _ (Matrix.charpoly _) = eval _ (Matrix.charpoly _)
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.scalar_apply]
  · have h' : i.val ≠ j.val := fun e ↦ h (Subtype.ext e)
    simp [Matrix.scalar_apply, h, h']

private lemma partitionRealRooted {n q : ℕ} (hq : 0 < q)
    (B : Fin q → Matrix (Fin n) (Fin n) ℂ) (hB : ∀ a, (B a).IsHermitian)
    (p : Fin n → Fin q → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1) :
    (Matrix.weightedPartitionCharpoly (fun i a ↦ (p i a : ℂ)) B).IsRealRooted := by
  classical
  let L : ℝ := ∑ a, ‖B a‖
  let C (a : Fin q) := B a + Matrix.scalar (Fin n) (L : ℂ)
  have hC (a : Fin q) : 0 ≤ C a := by
    have hL : ‖B a‖ ≤ L := Finset.single_le_sum (fun j _ ↦ norm_nonneg (B j))
      (Finset.mem_univ a)
    have h := (neg_le_neg (algebraMap_mono (Matrix (Fin n) (Fin n) ℂ) hL)).trans
      (IsSelfAdjoint.neg_algebraMap_norm_le_self _ (hB a).isSelfAdjoint)
    change 0 ≤ B a + Matrix.scalar _ (L : ℂ)
    rw [← neg_le_iff_add_nonneg]
    exact h
  let F (a : Fin q) := CFC.sqrt (C a)
  have hGram (a : Fin q) : Matrix.conjTranspose (F a) * F a = C a := by
    have hf : Matrix.conjTranspose (F a) = F a :=
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (C a))).isHermitian.eq
    rw [hf]
    exact CFC.sqrt_mul_sqrt_self _ (hC a)
  let u (i : Fin n) (a : Fin q) (b : Fin q × Fin n) := if b.1 = a then F a b.2 i else 0
  let M (i : Fin n) := ∑ a, (p i a : ℂ) • Matrix.vecMulVec (u i a) (star (u i a))
  have hM (i : Fin n) : (M i).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro a _
    have h := (Matrix.posSemidef_vecMulVec_self_star (u i a)).smul (hp i a)
    exact h
  have eqn := Matrix.mixedCharacteristicPolynomial_weighted_gram_partition
    (m := n) (q := q) (d := n) (by simpa using Nat.mul_le_mul_right n hq) F p hs
  change mixedCharacteristicPolynomial M = X ^ (q * n - n) *
    Matrix.weightedPartitionCharpoly _ (fun a ↦ Matrix.conjTranspose (F a) * F a) at eqn
  simp only [hGram] at eqn
  intro z hz
  have H : (mixedCharacteristicPolynomial M).eval (z + (L : ℂ)) = 0 := by
    rw [eqn, eval_mul]
    have he := partitionShift B (fun i a ↦ (p i a : ℂ)) L z
    change (Matrix.weightedPartitionCharpoly _ C).eval _ = _ at he
    rw [he, (mem_roots'.mp hz).2, mul_zero]
  have hr := mixedCharacteristicPolynomial_isRealRooted_of_posSemidef M hM _
    ((mem_roots (mixedCharacteristicPolynomial_monic M).ne_zero).mpr H)
  simpa using hr

private lemma prod_le_pow_size (s : Multiset ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ x ∈ s, 0 ≤ x ∧ x ≤ K) : s.prod ≤ K ^ s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self ..)
    have hs := fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
    simpa [pow_succ, mul_comm] using mul_le_mul ha.2 (ih hs)
      (Multiset.prod_nonneg (fun x hx ↦ (hs x hx).1)) hK

private lemma eval_bound_of_fixed_trace {p : Polynomial ℂ} {n : ℕ} (hm : p.IsMonicOfDegree n)
    (hr : p.IsRealRooted) {x : ℝ} (hx : p.maxRealRoot ≤ x) (T : ℝ)
    (hT : (p.roots.map Complex.re).sum = T) :
    (p.eval (x : ℂ)).re ≤ (n * x - T) ^ n := by
  classical
  let s := p.roots.map fun z ↦ x - z.re
  have hcard : s.card = n := by
    simpa [s, ← (IsAlgClosed.splits p).natDegree_eq_card_roots] using hm.natDegree_eq
  have sumGap (v : Multiset ℂ) : (v.map (fun z ↦ x - z.re)).sum =
      (v.card : ℝ) * x - (v.map Complex.re).sum := by
    induction v using Multiset.induction with
    | empty => simp
    | cons a v ih => simp [ih, add_mul]; ring
  have hs : s.sum = n * x - T := by
    rw [sumGap, hT, ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hm.natDegree_eq]
  have hnonneg (r : ℝ) (hr' : r ∈ s) : 0 ≤ r := by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr'
    exact sub_nonneg.mpr ((Polynomial.root_re_le_maxRealRoot hz).trans hx)
  have he : p.eval (x : ℂ) = (s.prod : ℝ) := by
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hm.monic,
      ← Complex.ofRealHom_eq_coe s.prod, map_multiset_prod, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun z hz ↦ ?_)
    apply Complex.ext <;> simp [hr z hz]
  rw [he, Complex.ofReal_re, ← hs, ← hcard]
  apply prod_le_pow_size _ _ (Multiset.sum_nonneg hnonneg)
  intro r hr'
  refine ⟨hnonneg r hr', ?_⟩
  conv_rhs => rw [← Multiset.cons_erase hr', Multiset.sum_cons]
  apply le_add_of_nonneg_right
  exact Multiset.sum_nonneg fun z hz ↦ hnonneg z (Multiset.mem_of_le (Multiset.erase_le ..) hz)

-- Fixed trace forces the other endpoint of every nonconstant affine ray to have large roots.
private lemma root_le_of_trace_preserving_pencil {P : ℝ → Polynomial ℂ} {n : ℕ} (hn : 0 < n)
    (hm : ∀ t, 0 ≤ t → (P t).IsMonicOfDegree n) (hr : ∀ t, 0 ≤ t → (P t).IsRealRooted)
    (ha : ∀ u v s : ℝ, 0 ≤ u → 0 ≤ v → s ∈ Set.Icc (0 : ℝ) 1 →
      P ((1 - s) * u + s * v) = (1 - (s : ℂ)) • P u + (s : ℂ) • P v)
    (T : ℝ) (hT : ∀ t, 0 ≤ t → ((P t).roots.map Complex.re).sum = T) :
    (P 0).maxRealRoot ≤ (P 1).maxRealRoot := by
  by_contra! h
  let x := (P 0).maxRealRoot
  have hz := Polynomial.coe_maxRealRoot_mem_roots (hr 0 le_rfl)
    ((hm 0 le_rfl).natDegree_eq ▸ hn)
  have he0 : (P 0).eval (x : ℂ) = 0 := (Polynomial.mem_roots (hm 0 le_rfl).monic.ne_zero).mp hz
  have he1 : 0 < ((P 1).eval (x : ℂ)).re :=
    Polynomial.eval_re_pos_of_maxRealRoot_lt (hm 1 zero_le_one).monic (hr 1 zero_le_one) h
  let K := (n * x - T) ^ n
  obtain ⟨b, hb⟩ := exists_gt (max 1 (K / ((P 1).eval (x : ℂ)).re))
  have hb1 := (le_max_left _ _).trans_lt hb
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hbK := (div_lt_iff₀ he1).mp ((le_max_right _ _).trans_lt hb)
  have hbLt : (P b).maxRealRoot ≤ (P 1).maxRealRoot := by
    by_contra! hh
    exact (not_le.mpr h) (leftRoot_le_of_rightRoot_gt hn hm hr ha hb1 hh)
  have hbBound := eval_bound_of_fixed_trace (hm b hb0.le) (hr b hb0.le) (hbLt.trans h.le) T
    (hT b hb0.le)
  have he := ha 0 b (1 / b) le_rfl hb0.le
    ⟨by positivity, (div_le_iff₀ hb0).2 (by linarith)⟩
  rw [show (1 - 1 / b) * 0 + 1 / b * b = 1 by simp [hb0.ne']] at he
  have ev := congrArg (fun p : Polynomial ℂ ↦ (p.eval (x : ℂ)).re) he
  simp only [eval_add, eval_smul, he0, smul_eq_mul, mul_zero, zero_add, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ev
  change ((P b).eval (x : ℂ)).re ≤ K at hbBound
  rw [one_div, ← div_eq_inv_mul] at ev
  have heq := (eq_div_iff hb0.ne').mp ev
  linarith [mul_comm b ((P 1).eval (x : ℂ)).re]

private def masked {n q : ℕ} (B : Fin q → Matrix (Fin n) (Fin n) ℂ) (c : Fin n → Fin q) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if c i = c j then B (c j) i j else 0

private lemma partition_as_masks {n q : ℕ} (p : Fin n → Fin q → ℂ)
    (B : Fin q → Matrix (Fin n) (Fin n) ℂ) :
    Matrix.weightedPartitionCharpoly p B =
      ∑ c : Fin n → Fin q, (∏ i, p i (c i)) • (masked B c).charpoly := by
  classical
  apply Finset.sum_congr rfl
  intro c _
  have htri : (masked B c).BlockTriangular c := fun i j h ↦ ite_eq_right h.ne'
  have hblock (a : Fin q) : (masked B c).toSquareBlock c a =
      (B a).submatrix (Subtype.val : {i // c i = a} → _) Subtype.val := by
    ext i j
    change (if c i.val = c j.val then B (c j.val) i.val j.val else 0) = B a i.val j.val
    simp [i.property, j.property]
  rw [htri.charpoly]
  simp only [hblock]
  congr 1
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro a _ ha
  have : IsEmpty {j // c j = a} :=
    ⟨fun j ↦ ha (Finset.mem_image.mpr ⟨j.val, Finset.mem_univ _, j.property⟩)⟩
  exact Matrix.charpoly_isEmpty

private lemma det_mean_columns {n q : ℕ} (w : Fin n → Fin q → ℂ)
    (M : Fin q → Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.of fun i j ↦ ∑ a, w j a * M a i j).det =
      ∑ c : Fin n → Fin q, (∏ j, w j (c j)) * (Matrix.of fun i j ↦ M (c j) i j).det := by
  classical
  simp only [Matrix.det_apply', Matrix.of_apply, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro σ _
  ring

-- If only one label carries a nonzero matrix, independent thinning of columns is exact.
private lemma partition_one_active {n q : ℕ} (p : Fin n → Fin q → ℂ)
    (hs : ∀ i, ∑ a, p i a = 1) (k : Fin q) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.weightedPartitionCharpoly p (fun a ↦ if a = k then B else 0) =
      (B * Matrix.diagonal (fun j ↦ p j k)).charpoly := by
  classical
  let D (c : Fin n → Fin q) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun j ↦ if c j = k then 1 else 0)
  have masked_eq (c : Fin n → Fin q) : masked (fun a ↦ if a = k then B else 0) c =
      D c * B * D c := by
    ext i j
    by_cases hi : c i = k <;> by_cases hj : c j = k <;>
      simp [D, masked, hi, hj]
  have hc (c : Fin n → Fin q) : (D c * B * D c).charpoly = (B * D c).charpoly := by
    have hDD : D c * D c = D c := by
      rw [show D c = Matrix.diagonal (fun j ↦ if c j = k then (1 : ℂ) else 0) from rfl,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      by_cases h : c j = k <;> simp [h]
    rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hDD]
  rw [partition_as_masks]
  simp_rw [masked_eq, hc]
  apply Polynomial.funext
  intro z
  rw [eval_finsetSum, Matrix.eval_charpoly]
  let M (a : Fin q) : Matrix (Fin n) (Fin n) ℂ := Matrix.scalar _ z - if a = k then B else 0
  have hmean : (Matrix.of fun i j ↦ ∑ a, p j a * M a i j) =
      Matrix.scalar _ z - B * Matrix.diagonal (fun j ↦ p j k) := by
    ext i j
    simp only [M, Matrix.of_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hs, one_mul, Matrix.mul_diagonal]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro a _ ha
      simp [ha]
    · simp
  rw [← hmean, det_mean_columns]
  apply Finset.sum_congr rfl
  intro c _
  rw [eval_smul, Matrix.eval_charpoly, smul_eq_mul]
  apply congrArg (fun y : ℂ ↦ (∏ j, p j (c j)) * y)
  apply congrArg Matrix.det
  ext i j
  by_cases h : c j = k <;> simp [M, D, h]

private def stretch {n : ℕ} (i : Fin n) (t : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun j ↦ if j = i then t else 1)

private lemma charpoly_stretch {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (i : Fin n)
    (t : ℝ) (ht : 0 ≤ t) :
    (stretch i (Real.sqrt t) * H * stretch i (Real.sqrt t)).charpoly =
      (1 - (t : ℂ)) • (H * stretch i 0).charpoly + (t : ℂ) • H.charpoly := by
  have hs : stretch i (Real.sqrt t) * stretch i (Real.sqrt t) = stretch i t := by
    simp only [stretch, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases h : j = i
    · simp only [h, ite_true]
      norm_cast
      exact Real.mul_self_sqrt ht
    · simp [h]
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hs]
  apply Polynomial.funext
  intro z
  let R := Matrix.scalar (Fin n) z - H * stretch i 0
  let u : Fin n → ℂ := fun j ↦ -H j i
  let v : Fin n → ℂ := fun j ↦ if j = i then 1 else 0
  have update (s : ℂ) : Matrix.scalar (Fin n) z - H * stretch i s =
      R + s • Matrix.vecMulVec u v := by
    ext j k
    by_cases h : k = i
    · simp [R, u, v, stretch, h, Matrix.vecMulVec_apply, mul_comm, sub_eq_add_neg]
    · simp [R, u, v, stretch, h, Matrix.vecMulVec_apply]
  have h1 : stretch i 1 = 1 := by simp [stretch]
  have hOne := update 1
  rw [h1, Matrix.mul_one, one_smul] at hOne
  simp only [eval_add, eval_smul, smul_eq_mul, Matrix.eval_charpoly]
  rw [update, Matrix.det_add_smul_vecMulVec, ← hOne]
  change _ = (1 - (t : ℂ)) * R.det + _
  ring

private noncomputable def deform {n q : ℕ} (B : Fin q → Matrix (Fin n) (Fin n) ℂ)
    (k : Fin q) (i : Fin n) (t : ℝ) (a : Fin q) : Matrix (Fin n) (Fin n) ℂ :=
  if a = k then stretch i (Real.sqrt t) * B a * stretch i (Real.sqrt t) else B a

private lemma masked_deform {n q : ℕ} (B : Fin q → Matrix (Fin n) (Fin n) ℂ)
    (k : Fin q) (i : Fin n) (t : ℝ) (c : Fin n → Fin q) :
    masked (deform B k i t) c = if c i = k then
      stretch i (Real.sqrt t) * masked B c * stretch i (Real.sqrt t) else masked B c := by
  ext j l
  split_ifs with h
  · by_cases hj : j = i <;> by_cases hl : l = i <;> by_cases he : c j = c l <;>
      by_cases hk : c l = k <;> simp_all [masked, deform, stretch]
  · by_cases hj : j = i <;> by_cases hl : l = i <;> by_cases he : c j = c l <;>
      by_cases hk : c l = k <;> simp_all [masked, deform, stretch]

private lemma affine_deformation {n q : ℕ} (B : Fin q → Matrix (Fin n) (Fin n) ℂ)
    (k : Fin q) (i : Fin n) (p : Fin n → Fin q → ℂ) (t : ℝ) (ht : 0 ≤ t) :
    Matrix.weightedPartitionCharpoly p (deform B k i t) =
      (1 - (t : ℂ)) • Matrix.weightedPartitionCharpoly p (deform B k i 0) +
        (t : ℂ) • Matrix.weightedPartitionCharpoly p B := by
  simp only [partition_as_masks, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [masked_deform, masked_deform]
  have expand (P Q : Polynomial ℂ) (w s : ℂ) :
      w • ((1 - s) • P + s • Q) = (1 - s) • (w • P) + s • (w • Q) := by
    simp only [smul_add, smul_smul, mul_comm w]
  by_cases e : c i = k
  · simp only [e, ite_true]
    rw [charpoly_stretch _ _ _ ht, charpoly_stretch _ _ _ le_rfl]
    simpa using expand _ _ _ (t : ℂ)
  · simp only [e, ite_false, ← add_smul, sub_add_cancel, one_smul]

private lemma partMonicTrace {n q : ℕ} (hn : 0 < n) (p : Fin n → Fin q → ℂ)
    (hp : ∀ i, ∑ a, p i a = 1) (B : Fin q → Matrix (Fin n) (Fin n) ℂ)
    (hdiag : ∀ a j, B a j j = 0) :
    let P := Matrix.weightedPartitionCharpoly p B
    P.IsMonicOfDegree n ∧ (P.roots.map Complex.re).sum = 0 := by
  classical
  let P := Matrix.weightedPartitionCharpoly p B
  change P.IsMonicOfDegree n ∧ _
  have hweights : ∑ c : Fin n → Fin q, (∏ i, p i (c i)) = 1 := by
    calc
      _ = ∏ i, ∑ a, p i a := by rw [Finset.prod_univ_sum]; simp
      _ = 1 := by simp [hp]
  have hdeg (c : Fin n → Fin q) : (masked B c).charpoly.natDegree = n := by simp
  have hcoeff (c : Fin n → Fin q) : (masked B c).charpoly.coeff n = 1 := by
    simpa only [hdeg c] using (Matrix.charpoly_monic (masked B c)).coeff_natDegree
  have hsum := partition_as_masks p B
  change P = _ at hsum
  have hm : P.IsMonicOfDegree n := by
    rw [isMonicOfDegree_iff, hsum]
    constructor
    · apply natDegree_sum_le_of_forall_le
      intro c _
      exact (natDegree_smul_le ..).trans (hdeg c).le
    · simpa [finsetSum_coeff, hcoeff] using hweights
  refine ⟨hm, ?_⟩
  have ht (c : Fin n → Fin q) : (masked B c).trace = 0 := by
    simp [Matrix.trace, masked, Matrix.diag, hdiag]
  have hc (c : Fin n → Fin q) : (masked B c).charpoly.coeff (n - 1) = 0 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have eqn := Matrix.trace_eq_neg_charpoly_coeff (masked B c)
    simpa [ht] using (congrArg Neg.neg eqn).symm
  have hpc : P.coeff (n - 1) = 0 := by simp [hsum, hc]
  have hnext : P.nextCoeff = 0 := by simpa [nextCoeff, hm.natDegree_eq, hn.ne'] using hpc
  have hz : P.roots.sum = 0 := by
    have eqn := (IsAlgClosed.splits P).nextCoeff_eq_neg_sum_roots_of_monic hm.monic
    simpa [hnext] using (congrArg Neg.neg eqn).symm
  change (P.roots.map Complex.re).sum = 0
  change (P.roots.map Complex.reAddGroupHom).sum = 0
  rw [← map_multiset_sum, hz, map_zero]

private lemma erase_index_le {n q : ℕ} (hn : 0 < n) (B : Fin q → Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ a, (B a).IsHermitian) (hd : ∀ a j, B a j j = 0)
    (p : Fin n → Fin q → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    (k : Fin q) (i : Fin n) :
    (Matrix.weightedPartitionCharpoly (fun j a ↦ (p j a : ℂ)) (deform B k i 0)).maxRealRoot ≤
      (Matrix.weightedPartitionCharpoly (fun j a ↦ (p j a : ℂ)) B).maxRealRoot := by
  let μ (F : Fin q → Matrix (Fin n) (Fin n) ℂ) :=
    Matrix.weightedPartitionCharpoly (fun j a ↦ (p j a : ℂ)) F
  let P (t : ℝ) := μ (deform B k i t)
  have ht (t : ℝ) (ht : 0 ≤ t) : P t = (1 - (t : ℂ)) • P 0 + (t : ℂ) • μ B :=
    affine_deformation B k i _ t ht
  have h1 : P 1 = μ B := by simpa using ht 1 zero_le_one
  have hdiag (t : ℝ) (a j) : deform B k i t a j j = 0 := by
    by_cases e : a = k <;> simp [deform, e, stretch, hd]
  have norms (t : ℝ) := partMonicTrace hn (fun j a ↦ (p j a : ℂ))
    (fun j ↦ by exact_mod_cast hs j) (deform B k i t) (hdiag t)
  change (P 0).maxRealRoot ≤ (μ B).maxRealRoot
  rw [← h1]
  apply root_le_of_trace_preserving_pencil hn (fun t _ ↦ (norms t).1) _ _ 0
    (fun t _ ↦ (norms t).2)
  · intro t _
    apply partitionRealRooted (Nat.zero_lt_of_lt k.isLt) _ _ p hp hs
    intro a
    by_cases e : a = k
    · rw [deform, ite_eq_left e]
      let D := stretch i ((Real.sqrt t : ℝ) : ℂ)
      have hD : Matrix.conjTranspose D = D := by
        ext j l
        by_cases h : j = l
        · subst l
          by_cases h' : j = i <;> simp [D, stretch, Matrix.conjTranspose_apply, h']
        · simp [D, stretch, Matrix.conjTranspose_apply, h, Ne.symm h]
      simpa only [hD] using Matrix.isHermitian_conjTranspose_mul_mul D (hB a)
    · simpa [deform, e] using hB a
  · intro u v s hu hv hs'
    change P ((1 - s) * u + s * v) = (1 - (s : ℂ)) • P u + (s : ℂ) • P v
    rw [ht _ (add_nonneg (mul_nonneg (sub_nonneg.mpr hs'.2) hu) (mul_nonneg hs'.1 hv)),
      ht u hu, ht v hv]
    push_cast
    module

private def suppress {n q : ℕ} (B : Fin q → Matrix (Fin n) (Fin n) ℂ)
    (s : Finset (Fin q × Fin n)) (a : Fin q) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j l ↦ if (a, j) ∈ s ∨ (a, l) ∈ s then 0 else B a j l

-- Weighted joint root comparison, including weights that vanish off one chosen color.
private lemma jointRoot {n q : ℕ} (hn : 0 < n) (B : Fin q → Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ a, (B a).IsHermitian) (hd : ∀ a j, B a j j = 0)
    (p : Fin n → Fin q → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    (k : Fin q) : (B k * Matrix.diagonal (fun i ↦ (p i k : ℂ))).charpoly.maxRealRoot ≤
      (Matrix.weightedPartitionCharpoly (fun i a ↦ (p i a : ℂ)) B).maxRealRoot := by
  classical
  let μ (F : Fin q → Matrix (Fin n) (Fin n) ℂ) :=
    Matrix.weightedPartitionCharpoly (fun j a ↦ (p j a : ℂ)) F
  have h (s : Finset (Fin q × Fin n)) : (μ (suppress B s)).maxRealRoot ≤ (μ B).maxRealRoot := by
    induction s using Finset.induction with
    | empty =>
      have he : suppress B ∅ = B := by
        funext a j l
        simp [suppress]
      rw [he]
    | @insert e s _ ih =>
      obtain ⟨a, i⟩ := e
      have step := erase_index_le hn (suppress B s) (fun b ↦ by
        ext j l
        by_cases h : (b, j) ∈ s <;> by_cases h' : (b, l) ∈ s
        · simp [suppress, Matrix.conjTranspose_apply, h, h']
        · simp [suppress, Matrix.conjTranspose_apply, h, h']
        · simp [suppress, Matrix.conjTranspose_apply, h, h']
        · simpa only [suppress, Matrix.of_apply, Matrix.conjTranspose_apply, h, h',
            or_self, ite_false] using congrFun (congrFun (hB b).eq j) l)
        (fun b j ↦ by simp [suppress, hd]) p hp hs a i
      have e : suppress B (insert (a, i) s) = deform (suppress B s) a i 0 := by
        funext b j l
        by_cases hb : b = a <;> by_cases hj : j = i <;> by_cases hl : l = i <;>
          simp [suppress, deform, stretch, hb, hj, hl]
      rw [e]
      exact step.trans ih
  let S := Finset.univ.filter fun x : Fin q × Fin n ↦ x.1 ≠ k
  have e : suppress B S = fun a ↦ if a = k then B k else 0 := by
    funext a j l
    by_cases ha : a = k <;> simp [S, suppress, ha]
  have hall := h S
  dsimp only [μ] at hall
  rw [e, partition_one_active _ (fun i ↦ by exact_mod_cast hs i) k (B k)] at hall
  exact hall

-- Select a coarse label but leave the finer Gram label random. The shift puts the
-- two estimates on the zero-diagonal scale before the joint root comparison.
private lemma roundedJointGram {m q d r : ℕ} (hm : 0 < m) (hq : 0 < q) (hd : 0 < d)
    (hsize : m ≤ q * d) (hr : 0 < r) (F : Fin q → Matrix (Fin d) (Fin m) ℂ)
    (B : Fin q → Matrix (Fin m) (Fin m) ℂ) (L : ℝ)
    (hGram : ∀ a, Matrix.conjTranspose (F a) * F a = B a + Matrix.scalar _ (L : ℂ))
    (hB : ∀ a, (B a).IsHermitian) (hdg : ∀ a j, B a j j = 0)
    (w : Fin r → ℝ) (hw : ∀ b, 0 ≤ w b) (hw1 : ∑ b, w b = 1)
    (p : Fin r → Fin q → ℝ) (hp : ∀ b a, 0 ≤ p b a) (hp1 : ∀ b, ∑ a, p b a = 1)
    (η : ℝ) (hη : 0 ≤ η) :
    let u (i : Fin m) (a : Fin q) (x : Fin q × Fin d) := if x.1 = a then F a x.2 i else 0
    let V (i : Fin m) (b : Fin r) := ∑ a, (p b a : ℂ) • Matrix.vecMulVec (u i a) (star (u i a))
    let A (i : Fin m) := ∑ b, (w b : ℂ) • V i b
    (∑ i, A i) = 1 → (∀ i, (A i).trace.re ≤ η) → ∃ c : Fin m → Fin r, ∀ a,
      (B a * Matrix.diagonal (fun i ↦ (p (c i) a : ℂ))).charpoly.maxRealRoot ≤
        (1 + Real.sqrt η) ^ 2 - L := by
  classical
  intro u V A hsum htr
  let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hV (i b) : (V i b).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro a _
    have h := (Matrix.posSemidef_vecMulVec_self_star (u i a)).smul (hp b a)
    exact h
  have hA (i) : (A i).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro b _
    have h := (hV i b).smul (hw b)
    exact h
  obtain ⟨c, hc⟩ := chooseColorsBounded V (fun _ ↦ w) hV (fun _ ↦ hw) (fun _ ↦ hw1)
    A hA (fun _ ↦ rfl) η hη hsum htr
  let p' (i : Fin m) (a : Fin q) : ℂ := (p (c i) a : ℝ)
  let P := Matrix.weightedPartitionCharpoly p' B
  let M := fun i ↦ V i (c i)
  have hmon : P.IsMonicOfDegree m :=
    (partMonicTrace hm p' (fun i ↦ by dsimp [p']; exact_mod_cast hp1 (c i)) B hdg).1
  have hreal : P.IsRealRooted :=
    partitionRealRooted hq B hB _ (fun i ↦ hp (c i)) (fun i ↦ hp1 (c i))
  have hzero : P.eval (P.maxRealRoot : ℂ) = 0 := (mem_roots hmon.monic.ne_zero).mp
    (coe_maxRealRoot_mem_roots hreal (hmon.natDegree_eq ▸ hm))
  have heq := Matrix.mixedCharacteristicPolynomial_weighted_gram_partition hsize F
    (fun i ↦ p (c i)) (fun i ↦ hp1 (c i))
  change mixedCharacteristicPolynomial M = X ^ (q * d - m) *
    Matrix.weightedPartitionCharpoly p' (fun a ↦ Matrix.conjTranspose (F a) * F a) at heq
  simp only [hGram] at heq
  have H : (mixedCharacteristicPolynomial M).eval ((P.maxRealRoot + L : ℝ) : ℂ) = 0 := by
    rw [heq, Complex.ofReal_add, eval_mul, partitionShift B p', hzero, mul_zero]
  have hb := Polynomial.root_re_le_maxRealRoot
    ((mem_roots (mixedCharacteristicPolynomial_monic M).ne_zero).mpr H)
  rw [Complex.ofReal_re] at hb
  refine ⟨c, fun a ↦ ?_⟩
  have hj := jointRoot hm B hB hdg (fun i ↦ p (c i)) (fun i ↦ hp (c i)) (fun i ↦ hp1 (c i)) a
  exact hj.trans (le_sub_iff_add_le.mpr (hb.trans hc))

private lemma equalPairPartition {m d r : ℕ} (hm : 0 < m) (hd : 0 < d) (hr : 0 < r)
    (hsize : m ≤ (r * 2) * d) (F : Fin (r * 2) → Matrix (Fin d) (Fin m) ℂ)
    (B : Fin (r * 2) → Matrix (Fin m) (Fin m) ℂ)
    (hGram : ∀ a, Matrix.conjTranspose (F a) * F a = B a + Matrix.scalar _ (r : ℂ))
    (hframe : ∀ a, F a * Matrix.conjTranspose (F a) = Matrix.scalar _ ((r : ℂ) * 2))
    (hB : ∀ a, (B a).IsHermitian) (hdg : ∀ a j, B a j j = 0) :
    ∃ c : Fin m → Fin r, ∀ (b : Fin r) (σ : Fin 2),
      (B (finProdFinEquiv (b, σ)) * Matrix.diagonal (fun i ↦
        if c i = b then (1 / 2 : ℂ) else 0)).charpoly.maxRealRoot ≤ 1 + 2 * Real.sqrt r := by
  classical
  let e : Fin r × Fin 2 ≃ Fin (r * 2) := finProdFinEquiv
  let w (_ : Fin r) := (r : ℝ)⁻¹
  let p (b : Fin r) (a : Fin (r * 2)) : ℝ := if (e.symm a).1 = b then 1 / 2 else 0
  have hw : ∑ b, w b = 1 := by simp [w, hr.ne']
  have hp (b : Fin r) : ∑ a, p b a = 1 := by
    rw [← e.sum_comp (p b), Fintype.sum_prod_type]
    simp [p]
  let u (i : Fin m) (a : Fin (r * 2)) (x : Fin (r * 2) × Fin d) :=
    if x.1 = a then F a x.2 i else 0
  let V (i : Fin m) (b : Fin r) := ∑ a, (p b a : ℂ) • Matrix.vecMulVec (u i a) (star (u i a))
  let A (i : Fin m) := ∑ b, (w b : ℂ) • V i b
  let α : ℂ := (r : ℂ)⁻¹ / 2
  have entry (i : Fin m) (x y : Fin (r * 2) × Fin d) : A i x y = if x.1 = y.1 then
      α * (F x.1 x.2 i * star (F x.1 y.2 i)) else 0 := by
    simp only [A, V, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Pi.star_apply]
    have inner (b : Fin r) : ∑ a, (p b a : ℂ) * (u i a x * star (u i a y)) =
        (p b x.1 : ℂ) * (u i x.1 x * star (u i x.1 y)) := by
      apply Finset.sum_eq_single x.1
      · intro a _ ha
        simp [u, Ne.symm ha]
      · simp
    simp_rw [inner]
    rw [Finset.sum_eq_single (e.symm x.1).1]
    · by_cases H : x.1 = y.1 <;> simp [u, p, w, H, Ne.symm, α]
      ring
    · intro b _ hb
      simp [p, Ne.symm hb]
    · simp
  have hid : ∑ i, A i = 1 := by
    ext x y
    rw [Matrix.sum_apply]
    simp_rw [entry]
    by_cases h : x.1 = y.1
    · simp only [h, ite_true, ← Finset.mul_sum]
      have hf := congrArg (fun H : Matrix (Fin d) (Fin d) ℂ ↦ H x.2 y.2) (hframe y.1)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hf
      rw [hf]
      by_cases h' : x.2 = y.2 <;> simp [Matrix.scalar_apply, Matrix.one_apply, Prod.ext_iff,
        h, h', α]
      field_simp
    · simp [h, Prod.ext_iff]
  have htr (i : Fin m) : (A i).trace.re ≤ r := by
    have hi (a : Fin (r * 2)) : ∑ l, F a l i * star (F a l i) = r := by
      have hh := congrArg (fun H : Matrix (Fin m) (Fin m) ℂ ↦ H i i) (hGram a)
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, hdg,
        Matrix.scalar_apply, Matrix.diagonal_apply_eq, zero_add, mul_comm] using hh
    have h : (A i).trace = (r : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, entry, ite_true, Fintype.sum_prod_type,
        ← Finset.mul_sum, hi]
      simp [α]
      field_simp
    simp [h]
  obtain ⟨c, hc⟩ := roundedJointGram hm (Nat.mul_pos hr (by decide)) hd hsize hr F B r
    (fun a ↦ by simpa using hGram a) hB hdg w (fun _ ↦ by dsimp [w]; positivity) hw p
    (fun b a ↦ by dsimp [p]; split <;> norm_num) hp r (Nat.cast_nonneg r) hid htr
  refine ⟨c, fun b σ ↦ ?_⟩
  have h := hc (e (b, σ))
  have hp' (i : Fin m) : (p (c i) (e (b, σ)) : ℂ) =
      (if c i = b then (1 / 2 : ℂ) else 0) := by by_cases hh : c i = b <;> simp [p, hh, Ne.symm]
  simp_rw [hp'] at h
  apply h.trans
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg r)]

open MathlibExt.Analysis.CStarAlgebra.KadisonSingerWanted (pavingProj)

private lemma pairedFrames {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (ha : ∀ i, A i i = 0) (hn : ‖A‖ ≤ 1) :
    ∃ (F : Fin (r * 2) → Matrix (Fin n) (Fin (n + n)) ℂ)
      (B : Fin (r * 2) → Matrix (Fin (n + n)) (Fin (n + n)) ℂ),
      (∀ a, Matrix.conjTranspose (F a) * F a = B a + Matrix.scalar _ (r : ℂ)) ∧
      (∀ a, F a * Matrix.conjTranspose (F a) = Matrix.scalar _ ((r : ℂ) * 2)) ∧
      (∀ a, (B a).IsHermitian) ∧ (∀ a j, B a j j = 0) ∧
      ∀ b (s : Fin 2) i j, B (finProdFinEquiv (b, s)) (Fin.castAdd n i) (Fin.castAdd n j) =
        (r : ℂ) * (if s = 0 then A i j else -A i j) := by
  classical
  let K (s : Bool) : Matrix (Fin n) (Fin n) ℂ :=
    (r : ℝ) • (1 + if s then -A else A)
  have hk (s : Bool) : 0 ≤ K s := by
    let H := if s then -A else A
    have hh : H.IsHermitian := by cases s <;> simp [H, hA, hA.neg]
    have hb : ‖H‖ ≤ 1 := by cases s <;> simpa [H] using hn
    have le := (neg_le_neg (algebraMap_mono (Matrix (Fin n) (Fin n) ℂ) hb)).trans
      (IsSelfAdjoint.neg_algebraMap_norm_le_self H hh.isSelfAdjoint)
    apply smul_nonneg (Nat.cast_nonneg r)
    change 0 ≤ 1 + H
    have hl : -(1 : Matrix (Fin n) (Fin n) ℂ) ≤ H := by simpa using le
    exact neg_le_iff_add_nonneg'.mp hl
  let S (s : Bool) := CFC.sqrt (K s)
  have self (s) : Matrix.conjTranspose (S s) = S s :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (K s))).isHermitian.eq
  have sqr (s) : S s * S s = K s := CFC.sqrt_mul_sqrt_self _ (hk s)
  let sign (a : Fin (r * 2)) : Bool := decide ((finProdFinEquiv.symm a : Fin r × Fin 2).2 ≠ 0)
  let F (a : Fin (r * 2)) : Matrix (Fin n) (Fin (n + n)) ℂ :=
    Matrix.of fun i ↦ Fin.addCases (S (sign a) i) (S (!(sign a)) i)
  let B (a : Fin (r * 2)) := Matrix.conjTranspose (F a) * F a - Matrix.scalar _ (r : ℂ)
  have first (a) (i j : Fin n) : (Matrix.conjTranspose (F a) * F a) (Fin.castAdd n i)
      (Fin.castAdd n j) = K (sign a) i j := by
    have h : Matrix.conjTranspose (S (sign a)) * S (sign a) = K (sign a) := by rw [self, sqr]
    simpa [F, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun h i) j
  have last (a) (i j : Fin n) : (Matrix.conjTranspose (F a) * F a) (Fin.natAdd n i)
      (Fin.natAdd n j) = K (!(sign a)) i j := by
    have h : Matrix.conjTranspose (S (!(sign a))) * S (!(sign a)) = K (!(sign a)) := by
      rw [self, sqr]
    simpa only [F, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.addCases_right] using congrFun (congrFun h i) j
  refine ⟨F, B, fun a ↦ by simp [B], ?_, ?_, ?_, ?_⟩
  · intro a
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_add, Matrix.conjTranspose_apply]
    have h (s) : ∑ l, S s i l * star (S s j l) = K s i j := by
      have he : S s * Matrix.conjTranspose (S s) = K s := by rw [self, sqr]
      exact congrFun (congrFun he i) j
    simp only [F, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, h]
    cases hsign : sign a <;> by_cases hij : i = j <;>
      simp [K, hij, Matrix.scalar_apply, Complex.real_smul] <;> ring
  · intro a
    refine (Matrix.isHermitian_conjTranspose_mul_self (F a)).sub ?_
    ext i j
    change star ((Matrix.scalar (Fin (n + n)) (r : ℂ)) j i) = Matrix.scalar _ (r : ℂ) i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, star_natCast]
    · simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h), star_zero]
  · have dg (s) (i : Fin n) : K s i i = (r : ℂ) := by cases s <;> simp [K, ha]
    intro a j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simp only [B, Matrix.sub_apply, first, dg, Matrix.scalar_apply,
        Matrix.diagonal_apply_eq, sub_self]
    · simp only [B, Matrix.sub_apply, last, dg, Matrix.scalar_apply,
        Matrix.diagonal_apply_eq, sub_self]
  · intro b s i j
    have hs : sign (finProdFinEquiv (b, s)) = decide (s ≠ 0) :=
      congrArg (fun x : Fin r × Fin 2 ↦ decide (x.2 ≠ 0)) (finProdFinEquiv.symm_apply_apply (b, s))
    simp only [B, Matrix.sub_apply, first, hs, Matrix.scalar_apply]
    have entry (M : Matrix (Fin n) (Fin n) ℂ) :
        ((r : ℝ) • (1 + M)) i j - Matrix.diagonal (fun _ : Fin (n + n) ↦ (r : ℂ))
          (Fin.castAdd n i) (Fin.castAdd n j) = (r : ℂ) * M i j := by
      by_cases hij : i = j
      · subst j
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
          Matrix.diagonal_apply_eq, Complex.real_smul, Complex.ofReal_natCast]
        ring
      · have hne : Fin.castAdd n i ≠ Fin.castAdd n j := by
          intro h
          apply hij
          exact Fin.ext (congrArg (fun k : Fin (n + n) ↦ k.val) h)
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hij,
          Matrix.diagonal_apply_ne _ hne, zero_add, sub_zero, Complex.real_smul,
          Complex.ofReal_natCast]
    by_cases h : s = 0
    · have ht : decide (s ≠ 0) = false := by simp [h]
      rw [ht, ite_eq_left h]
      exact entry A
    · have ht : decide (s ≠ 0) = true := decide_eq_true h
      rw [ht, ite_eq_right h]
      exact entry (-A)

private lemma le_scalar_of_root {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    {t : ℝ} (h : H.charpoly.maxRealRoot ≤ t) : H ≤ Matrix.scalar _ (t : ℂ) := by
  let f := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hH.eigenvectorUnitary
  have he (i) : hH.eigenvalues i ≤ t := by
    have hm : (hH.eigenvalues i : ℂ) ∈ H.charpoly.roots := by
      rw [hH.roots_charpoly_eq_eigenvalues]
      exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    exact (Polynomial.root_re_le_maxRealRoot hm).trans h
  let D := Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))
  have hD : D ≤ Matrix.scalar _ (t : ℂ) := by
    apply sub_nonneg.mp
    have hid : Matrix.scalar _ (t : ℂ) - D =
        Matrix.diagonal (fun i ↦ ((t - hH.eigenvalues i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, D, hij]
    rw [hid]
    apply Matrix.PosSemidef.nonneg
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ ((t - hH.eigenvalues i : ℝ) : ℂ)
    exact_mod_cast sub_nonneg.mpr (he i)
  calc
    H = f D := hH.spectral_theorem
    _ ≤ f (Matrix.scalar _ (t : ℂ)) := OrderHomClass.mono f hD
    _ = Matrix.scalar _ (t : ℂ) := by
      change f (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (t : ℂ)) =
        algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one]

private lemma original_block_order {n r : ℕ} (B : Matrix (Fin (n + n)) (Fin (n + n)) ℂ)
    (H : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) (c : Fin (n + n) → Fin r) (b : Fin r)
    (hb : ∀ i j, B (Fin.castAdd n i) (Fin.castAdd n j) = (r : ℂ) * H i j)
    (hroot : (B * Matrix.diagonal (fun i ↦ if c i = b then (1 / 2 : ℂ) else 0)).charpoly.maxRealRoot
      ≤ 1 + 2 * Real.sqrt r) :
    (r / 2 : ℝ) • (pavingProj n r (c ∘ Fin.castAdd n) b * H *
      pavingProj n r (c ∘ Fin.castAdd n) b) ≤ Matrix.scalar _ ((1 + 2 * Real.sqrt r : ℝ) : ℂ) := by
  let E := pavingProj (n + n) r c b
  have hE : Matrix.conjTranspose E = E := by
    ext j l
    by_cases h : j = l <;> simp [E, pavingProj, Matrix.conjTranspose_apply, h, Ne.symm]
  have hEE : E * E = E := by
    dsimp only [E, pavingProj]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    split <;> simp_all
  let Y := (1 / 2 : ℝ) • (E * B * E)
  have hY : Y.IsHermitian := by
    simpa only [Y, hE] using (Matrix.isHermitian_conjTranspose_mul_mul E hB).smul
      (show IsSelfAdjoint (1 / 2 : ℝ) from rfl)
  have hpoly : Y.charpoly =
      (B * Matrix.diagonal (fun i ↦ if c i = b then (1 / 2 : ℂ) else 0)).charpoly := by
    have hhalf : (1 / 2 : ℝ) • E =
        Matrix.diagonal (fun i ↦ if c i = b then (1 / 2 : ℂ) else 0) := by
      ext i j
      by_cases hij : i = j <;> by_cases h : c i = b <;> simp_all [E, pavingProj]
    dsimp only [Y]
    rw [Matrix.mul_assoc, ← mul_smul_comm, Matrix.charpoly_mul_comm, smul_mul_assoc,
      Matrix.mul_assoc, hEE, ← mul_smul_comm, hhalf]
  have ho := le_scalar_of_root Y hY (hpoly ▸ hroot)
  have hp := Matrix.PosSemidef.submatrix (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr ho))
    (Fin.castAdd n)
  apply sub_nonneg.mp
  convert hp.nonneg using 1
  ext i j
  by_cases hij : i = j <;> by_cases hi : c (Fin.castAdd n i) = b <;>
    by_cases hj : c (Fin.castAdd n j) = b <;>
      simp_all [Y, E, pavingProj, Matrix.scalar_apply, Complex.real_smul] <;> ring

private lemma paving_rate {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hdiag : ∀ i, A i i = 0) (hnorm : ‖A‖ ≤ 1) :
    ∃ c : Fin n → Fin r, ∀ b, ‖pavingProj n r c b * A * pavingProj n r c b‖ ≤ 6 / Real.sqrt r := by
  obtain ⟨F, B, hGram, hframe, hB, hdg, hbase⟩ := pairedFrames (r := r) A hA hdiag hnorm
  have hsize : n + n ≤ r * 2 * n := by nlinarith [Nat.mul_le_mul_right n (show 2 ≤ r * 2 by omega)]
  obtain ⟨c, hc⟩ := equalPairPartition (add_pos hn hn) hn hr hsize F B hGram hframe hB hdg
  refine ⟨c ∘ Fin.castAdd n, fun b ↦ ?_⟩
  let E := pavingProj n r (c ∘ Fin.castAdd n) b
  let X := E * A * E
  let Y := (r / 2 : ℝ) • X
  let T := (1 + 2 * Real.sqrt r : ℝ)
  have hup : Y ≤ Matrix.scalar _ (T : ℂ) := original_block_order _ A (hB _) c b
    (by simpa using hbase b 0) (hc b 0)
  have hlo : -Y ≤ Matrix.scalar _ (T : ℂ) := by
    have h := original_block_order _ (-A) (hB _) c b (by simpa using hbase b 1) (hc b 1)
    simpa [Y, X, E, T] using h
  have hE : Matrix.conjTranspose E = E := by
    ext i j
    by_cases hij : i = j <;> simp [E, pavingProj, Matrix.conjTranspose_apply, hij, Ne.symm]
  have hY : Y.IsHermitian := by
    simpa only [Y, X, hE] using (Matrix.isHermitian_conjTranspose_mul_mul E hA).smul
      (show IsSelfAdjoint (r / 2 : ℝ) from rfl)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hnormT : ‖Matrix.scalar (Fin n) (T : ℂ)‖ = T := by
    change ‖algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (T : ℂ)‖ = T
    simp [Algebra.algebraMap_eq_smul_one, abs_of_nonneg hT]
  have hnormY := IsSelfAdjoint.norm_le_max_of_le_of_le (neg_le.mp hlo) hup hY.isSelfAdjoint
  simp only [norm_neg, max_self, hnormT, Y, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (r / 2 : ℝ))] at hnormY
  have hroot : 1 ≤ Real.sqrt (r : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
  change ‖X‖ ≤ 6 / Real.sqrt r
  rw [le_div_iff₀ (by positivity)]
  dsimp only [T] at hnormY
  have hmul : (‖X‖ * Real.sqrt (r : ℝ)) * Real.sqrt r ≤ 6 * Real.sqrt r := by
    rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg r)]
    linarith
  exact (le_of_mul_le_mul_right hmul (by positivity))

/-- Two-sided paving with `O(ε⁻²)` blocks (Oberwolfach Report 17/2015, Problem 4(4)): there is a
constant `C` such that for every `ε ∈ (0, 1)`, every Hermitian `n × n` matrix `A` with zero
diagonal and operator norm at most `1` has a partition of its index set into at most `C ε⁻²`
blocks `S` with `‖P_S A P_S‖ ≤ ε` (operator norm; `P_S` is MathlibExt's `pavingProj`). -/
@[expose] public def twoSidedPavingQuadratic : Prop :=
  ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A.IsHermitian → (∀ i, A i i = 0) → ‖A‖ ≤ 1 →
      ∃ (r : ℕ) (c : Fin n → Fin r), (r : ℝ) ≤ C / ε ^ 2 ∧
        ∀ j, ‖pavingProj n r c j * A * pavingProj n r c j‖ ≤ ε

/--
Resolved true: Ravichandran and Srivastava pave `k` zero-diagonal Hermitian contractions
simultaneously with at most `18 k ε⁻²` blocks so that every block has top eigenvalue below `ε`; they
conclude that zero-diagonal contractions can be `(O(ε⁻²), ε)` paved (applied to `A` and `-A`, both
sides are bounded by one partition). Source: A. Marcus, in Arbeitsgemeinschaft: The Kadison-Singer
Conjecture, Oberwolfach Reports 12 (2015), no. 17, pp. 965-966, Problem 4(4), DOI
10.4171/OWR/2015/17; resolution: M. Ravichandran and N. Srivastava, Asymptotically optimal
multi-paving, Int. Math. Res. Not. IMRN 2021, arXiv:1706.03737, abstract and Theorem 1:
zero-diagonal Hermitian contractions A^(1), ..., A^(k) have a common paving into r ≤ 18 k ε⁻² blocks
with λ_max(P_X A^(j) P_X) < ε; consequently zero-diagonal contractions can be (O(ε⁻²), ε) paved,
https://arxiv.org/abs/1706.03737.
-/
public theorem twoSidedPavingQuadratic_holds : twoSidedPavingQuadratic := by
  refine ⟨37, fun ε hε he n A hA hd hnorm ↦ ?_⟩
  let r := ⌈36 / ε ^ 2⌉₊
  have hε₂ : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have hrL : 36 / ε ^ 2 ≤ (r : ℝ) := Nat.le_ceil _
  have hrU : (r : ℝ) < 36 / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrB : (r : ℝ) ≤ 37 / ε ^ 2 := by
    apply hrU.le.trans
    rw [le_div_iff₀ hε₂, add_mul, div_mul_cancel₀ _ hε₂.ne']
    nlinarith [mul_pos hε (sub_pos.mpr he)]
  cases n with
  | zero =>
    refine ⟨r, Fin.elim0, hrB, fun j ↦ ?_⟩
    rw [Subsingleton.elim A 0, mul_zero, zero_mul, norm_zero]
    exact hε.le
  | succ n =>
    obtain ⟨c, hc⟩ := paving_rate (Nat.succ_pos n) hr A hA hd hnorm
    refine ⟨r, c, hrB, fun j ↦ (hc j).trans ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hab := (div_le_iff₀ hε₂).mp hrL
    have hbig : (6 : ℝ) ^ 2 ≤ (ε * Real.sqrt (r : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
      linarith
    exact (sq_le_sq₀ (by norm_num) (by positivity)).mp hbig

end MathlibExt.LinearAlgebra.TwoSidedPavingQuadraticOWR13674Problem020Wanted
