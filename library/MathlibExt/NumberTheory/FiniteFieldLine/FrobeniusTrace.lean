/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FiniteFieldLine.LogDerivative

/-!
# Computing prime power moments in finite extensions

Group the elements of an extension by minimal polynomial. Their Frobenius products
can be collected in blocks of the degree of the intermediate field.
-/

open Finset Polynomial

namespace MetaMathlibExt.FiniteFieldLine

variable {K L F : Type} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
  [Field F] [Fintype F] [Algebra K F]

omit [Fintype F] in
private lemma period_iff [Finite F] (x : F) (m : ℕ) :
    (minpoly K x).natDegree ∣ m ↔ x ^ (Fintype.card K ^ m) = x := by
  have hi := minpoly.irreducible (IsIntegral.of_finite K x)
  rw [hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_eq_fintype_card]
  have he : aeval x (X ^ (Fintype.card K ^ m) - X : K[X]) = x ^ (Fintype.card K ^ m) - x :=
    by simp
  constructor
  · rintro ⟨g, hg⟩
    rw [hg, map_mul, minpoly.aeval, zero_mul] at he
    exact sub_eq_zero.mp he.symm
  · intro h
    exact minpoly.dvd K x (he.trans (sub_eq_zero.mpr h))

omit [Fintype F] in
private lemma orbit_product [Finite F] (x y : F) :
    ∏ i ∈ range (Module.finrank K F), (y - x ^ (Fintype.card K ^ i)) =
      (aeval y (minpoly K x)) ^ (Module.finrank K F / (minpoly K x).natDegree) := by
  let P := minpoly K x
  let d := P.natDegree
  let q := Fintype.card K
  let a (i : ℕ) := x ^ (q ^ i)
  have hi := minpoly.irreducible (IsIntegral.of_finite K x)
  have hm := minpoly.monic (IsIntegral.of_finite K x)
  have hd : d ∣ Module.finrank K F := hi.natDegree_dvd_finrank (Normal.splits inferInstance x)
  have hper : a d = x := (period_iff (K := K) x d).mp dvd_rfl
  have hfr (i : ℕ) : ⇑(FiniteField.frobeniusAlgHom K F ^ i) = (· ^ (q ^ i)) := by
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  have hlt {i j : ℕ} (hij : i < j) (hj : j < d) (h : a i = a j) : False := by
    have ht : d ∣ j - i := by
      refine (period_iff (K := K) x _).mpr ?_
      apply (FiniteField.frobeniusAlgHom K F ^ i).injective
      change (FiniteField.frobeniusAlgHom K F ^ i) (x ^ (q ^ (j - i))) =
        (FiniteField.frobeniusAlgHom K F ^ i) x
      simp only [hfr, ← pow_mul, ← pow_add, Nat.sub_add_cancel hij.le]
      exact h.symm
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hij) ht).not_gt
      ((Nat.sub_le _ _).trans_lt hj)
  have hprod : P.map (algebraMap K F) = ∏ i ∈ range d, (X - C (a i)) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C a (range d))
      (hm.map _) (Finset.prod_dvd_of_coprime ?_ ?_) ?_
    · intro i hmem j hmem' hij
      apply isCoprime_X_sub_C_of_isUnit_sub
      apply isUnit_iff_ne_zero.mpr
      apply sub_ne_zero.mpr
      intro he
      rcases lt_or_gt_of_ne hij with h | h
      · exact hlt h (mem_range.mp hmem') he
      · exact hlt h (mem_range.mp hmem) he.symm
    · intro i _
      rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap,
        show a i = (FiniteField.frobeniusAlgHom K F ^ i) x by rw [hfr],
        aeval_algHom_apply, minpoly.aeval, map_zero]
    · rw [hm.natDegree_map, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp [d, P]
  have he : (∏ i ∈ range d, (y - a i)) = aeval y P := by
    rw [← eval_map_algebraMap, hprod, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
  have hrep (k : ℕ) : ∏ i ∈ range (d * k), (y - a i) = aeval y P ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm, prod_range_add, he, pow_succ', ← ih]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      change y - x ^ (q ^ (d + i)) = _
      rw [pow_add, pow_mul, show x ^ (q ^ d) = x from hper]
  simpa only [Nat.mul_div_cancel' hd] using hrep (Module.finrank K F / d)

private lemma moment_sum [DecidableEq K] (w : K[X] →* ℂ) :
    moment w (Module.finrank K F) =
      ∑ x : F, w (minpoly K x) ^ (Module.finrank K F / (minpoly K x).natDegree) := by
  let m := Module.finrank K F
  have hmin (x : F) (_ : x ∈ univ) : minpoly K x ∈ primeSlice K m := by
    have hi := IsIntegral.of_finite K x
    exact (mem_primeSlice Module.finrank_pos).mpr ⟨minpoly.monic hi, minpoly.irreducible hi,
      (minpoly.irreducible hi).natDegree_dvd_finrank (Normal.splits inferInstance x)⟩
  rw [← sum_fiberwise_of_maps_to hmin, moment]
  refine sum_congr rfl fun P hp => ?_
  obtain ⟨hm, hi, hd⟩ := (mem_primeSlice Module.finrank_pos).mp hp
  have hs : (P.map (algebraMap K F)).Splits := by
    have h := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
    rw [← Module.natCard_eq_pow_finrank (K := K) (V := F), Nat.card_eq_fintype_card] at h
    exact (FiniteField.isSplittingField_sub F K).splits.of_dvd
      (map_ne_zero (X_pow_sub_X_ne_zero Fintype.one_lt_card)) (map_dvd _ h)
  have hc : #{x : F | minpoly K x = P} = P.natDegree := by
    have he : {x : F | minpoly K x = P} = P.rootSet F := by
      ext x
      rw [mem_rootSet_of_ne hi.ne_zero, ← minpoly.eq_iff_aeval_eq_zero hi hm]
      exact eq_comm
    have hset : univ.filter (fun x : F => minpoly K x = P) = (P.rootSet F).toFinset := by
      ext x
      simpa only [mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq] using
        Set.ext_iff.mp he x
    rw [hset, Set.toFinset_card]
    exact card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hi) hs
  rw [← hc, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2, hc]

omit [Fintype F] [Algebra K F] [Fintype L] in
private lemma frobenius_block [Finite L] {θ : L}
    (hθ : IntermediateField.adjoin K {θ} = ⊤)
    [Algebra L F] :
    ∃ f : F[X], f.natDegree ≤ ∑ i ∈ range (Module.finrank K L), Fintype.card K ^ i ∧
      f.natTrailingDegree = 1 ∧ ∀ x : F, f.eval x =
      ∏ i ∈ range (Module.finrank K L),
        (algebraMap L F θ - (x + algebraMap L F θ) ^ (Fintype.card K ^ i)) := by
  let n := Module.finrank K L
  let q := Fintype.card K
  let y := algebraMap L F θ
  let P (i : ℕ) := C y - (X + C y) ^ (q ^ i)
  have hn : 0 < n := Module.finrank_pos
  have hD : (minpoly K θ).natDegree = n := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite K θ), hθ,
      IntermediateField.finrank_top']
  refine ⟨∏ i ∈ range n, P i, ?_, ?_, ?_⟩
  · refine (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => ?_)
    exact (natDegree_sub_le ..).trans (by simp [q])
  · let g := ∏ i ∈ (range n).erase 0, P i
    have hg : g.eval 0 ≠ 0 := by
      rw [show g = _ from rfl, eval_prod]
      refine prod_ne_zero_iff.mpr fun i hi => ?_
      obtain ⟨hne, hlt⟩ := mem_erase.mp hi
      have ht : θ ^ (q ^ i) ≠ θ := fun he =>
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) ((period_iff (K := K) θ i).mpr he)).not_gt
          (hD ▸ mem_range.mp hlt)
      simp only [P, eval_sub, eval_C, eval_pow, eval_add, eval_X, zero_add, y, ← map_pow]
      exact sub_ne_zero.mpr ((algebraMap L F).injective.ne ht.symm)
    have hg0 : g ≠ 0 := by intro e; exact hg (by rw [e, eval_zero])
    rw [← prod_erase_mul _ P (mem_range.mpr hn), show P 0 = -X by simp [P],
      natTrailingDegree_mul hg0 (neg_ne_zero.mpr X_ne_zero), natTrailingDegree_neg,
      natTrailingDegree_X, (natTrailingDegree_eq_zero.mpr (Or.inr
        (show g.coeff 0 ≠ 0 by rwa [coeff_zero_eq_eval_zero]))), zero_add]
  · intro x
    simp only [P, eval_prod, eval_sub, eval_C, eval_pow, eval_add, eval_X, n, q, y]

omit [Fintype F] in
private lemma repeat_block (n k : ℕ) (x y : F) (hy : y ^ (Fintype.card K ^ n) = y) :
    (∏ i ∈ range (n * k), (y - x ^ (Fintype.card K ^ i))) =
      (∏ i ∈ range n, (y - x ^ (Fintype.card K ^ i))) ^
        (∑ j ∈ range k, (Fintype.card K ^ n) ^ j) := by
  let q := Fintype.card K
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, prod_range_add, ih, sum_range_succ, pow_add]
    congr 1
    let φ := FiniteField.frobeniusAlgHom K F ^ (n * k)
    have he : ⇑φ = (· ^ (q ^ (n * k))) := by
      rw [show φ = _ from rfl, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
    have hfix : φ y = y := by
      rw [he, pow_mul, ← pow_iterate (q ^ n) k]
      exact Function.iterate_fixed hy k
    rw [← pow_mul, show (∏ i ∈ range n, (y - x ^ (q ^ i))) ^ (q ^ (n * k)) =
        φ (∏ i ∈ range n, (y - x ^ (q ^ i))) from by rw [he]]
    rw [map_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [map_sub, hfix, he, pow_add, mul_comm (Fintype.card K ^ (n * k)), pow_mul]

/-- For `K ⊆ L ⊆ F` finite fields and `θ` generating `L` over `K`, the moment in degree
`[F : K]` is a sum over `F` of the multiplicative character on values in `L` whose images
are `E`th powers of the values of a polynomial with a simple zero at the origin. Here
`E = (|F| - 1) / (|L| - 1)` and the degree is at most `∑ i < [L : K], |K| ^ i`. -/
public theorem trace_representation [DecidableEq K] [Algebra L F] [IsScalarTower K L F]
    {θ : L} (hθ : IntermediateField.adjoin K {θ} = ⊤) (χ : MulChar L ℂ) :
    ∃ (E : ℕ) (f : F[X]) (t : F → L), E * (Fintype.card L - 1) + 1 = Fintype.card F ∧
      f.natDegree ≤ ∑ i ∈ range (Module.finrank K L), Fintype.card K ^ i ∧
      f.natTrailingDegree = 1 ∧ (∀ x, algebraMap L F (t x) = f.eval x ^ E) ∧
      moment (weight K θ χ) (Module.finrank K F) = ∑ x, χ (t x) := by
  let n := Module.finrank K L
  let k := Module.finrank L F
  let y := algebraMap L F θ
  let e := ∑ j ∈ range k, (Fintype.card L) ^ j
  let t (x : F) := (aeval θ (minpoly K (x + y))) ^
    (Module.finrank K F / (minpoly K (x + y)).natDegree)
  obtain ⟨f, hd, hf, he⟩ := frobenius_block (F := F) hθ
  refine ⟨e, f, t, ?_, hd, hf, ?_, ?_⟩
  · have h := geom_sum_mul_add (Fintype.card L - 1) k
    rw [Nat.sub_add_cancel (show 1 ≤ Fintype.card L from Fintype.card_pos)] at h
    rw [Module.card_eq_pow_finrank (K := L) (V := F)]
    exact h
  · intro x
    have hy : y ^ (Fintype.card K ^ n) = y := by
      rw [← Module.card_eq_pow_finrank (K := K) (V := L), show y = _ from rfl, ← map_pow,
        FiniteField.pow_card]
    have hp := orbit_product (K := K) (x + y) y
    rw [← Module.finrank_mul_finrank K L F, repeat_block _ _ _ _ hy] at hp
    unfold e
    rw [he, Module.card_eq_pow_finrank (K := K) (V := L), hp]
    dsimp only [t]
    rw [map_pow, ← IsScalarTower.toAlgHom_apply K L F, ← aeval_algHom_apply,
      IsScalarTower.toAlgHom_apply, Module.finrank_mul_finrank]
  · rw [moment_sum (F := F)]
    symm
    refine Fintype.sum_equiv (Equiv.addRight y) _ _ fun x => ?_
    simp only [t, map_pow, Equiv.coe_addRight]
    rfl

end MetaMathlibExt.FiniteFieldLine
