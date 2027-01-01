/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProductsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange

/-!
# OPTIMAL LEFT-DEEP JOIN TREE WITH CROSS PRODUCTS belongs to NP

The certificate lists the relation indices in join order. The verifier checks that the instance is
well formed, that the list is a permutation of the relation indices, and that the cost is at most
the bound. It compares natural numbers: both sides of the cost bound are multiplied by the product
of the selectivity denominators of all pairs of relations. A yes-instance whose encoding has length
`n` has an accepted certificate whose encoding has length at most `n (2 n + 1)`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProducts

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Entry := ℕ × ℕ × ℕ × ℕ
private abbrev Instance := OptimalLeftDeepJoinTreeCrossProductsInstance

/-! ### The cost over a common denominator -/

/-- The product of `f 0, …, f (n - 1)`, where `n` is the length of `cs`. -/
private def prodOver (cs : List ℕ) (f : ℕ → ℕ) : ℕ := ((List.range cs.length).map f).prod

/-- The numerator and the denominator of the selectivity of the relations `a` and `b`: those of the
first entry of `es` for the pair, and `(1, 1)` when there is none. -/
private def fraction (es : List Entry) (a b : ℕ) : ℕ × ℕ :=
  ((es.filter fun e => decide (e.1 = min a b ∧ e.2.1 = max a b)).headD (0, 0, 1, 1)).2.2

/-- The product of the cardinalities at the positions up to `k` of the order `cs`, where an index
that is not a relation of `i` counts as cardinality `0`. -/
private def cards (i : Instance) (cs : List ℕ) (k : ℕ) : ℕ :=
  prodOver cs fun a => if a ≤ k then i.1.getD (cs.getD a 0) 0 else 1

/-- The product over the positions `a < b` of the order `cs` of the numerator of the selectivity
when `b ≤ k`, and of its denominator otherwise. At `k = 0` this is the product of all
denominators. -/
private def pairs (i : Instance) (cs : List ℕ) (k : ℕ) : ℕ :=
  prodOver cs fun a => prodOver cs fun b => if a < b then
    if b ≤ k then (fraction i.2.1 (cs.getD a 0) (cs.getD b 0)).1
    else (fraction i.2.1 (cs.getD a 0) (cs.getD b 0)).2 else 1

/-- The test of the cost bound, with both sides multiplied by the common denominator
`pairs i cs 0`. By `withinBound_spec` it decides `C_out ≤ K` when `i` is well formed and `cs` lists
the values of a permutation of the relations of `i`. -/
private def withinBound (i : Instance) (cs : List ℕ) : Bool :=
  decide (((List.range cs.length).map fun k =>
    if 0 < k then cards i cs k * pairs i cs k else 0).sum ≤ i.2.2 * pairs i cs 0)

private theorem prodOver_ofFn {n : ℕ} (g : Fin n → ℕ) (f : ℕ → ℕ) :
    prodOver (List.ofFn g) f = ∏ a : Fin n, f a := by
  rw [prodOver, List.length_ofFn]
  exact Finset.prod_range f

private theorem fraction_spec {i : Instance} (hi : WellFormed i) (a b : Relation i) :
    0 < (fraction i.2.1 a b).2 ∧
      ((fraction i.2.1 a b).1 : ℚ) = selectivity i a b * (fraction i.2.1 a b).2 := by
  rw [fraction, selectivity, List.headD_eq_head?_getD, List.head?_filter]
  cases h : i.2.1.find? _ with
  | none => simp
  | some e =>
    have he := hi.2.2.1 e (List.mem_of_find?_eq_some h)
    have hd : 0 < e.2.2.2 := he.2.2.1.trans_le he.2.2.2
    exact ⟨hd, (div_mul_cancel₀ _ (by exact_mod_cast hd.ne')).symm⟩

private theorem withinBound_spec {i : Instance} (π : Equiv.Perm (Relation i))
    (hi : WellFormed i) :
    withinBound i (List.ofFn (Fin.val ∘ π)) = true ↔ cOut i π ≤ i.2.2 := by
  let cs := List.ofFn (Fin.val ∘ π)
  have hcs (a : Relation i) : cs.getD a 0 = π a := by simp [cs]
  have hpos : 0 < pairs i cs 0 := by
    simp only [pairs, cs, prodOver_ofFn]
    refine Finset.prod_pos fun a _ => Finset.prod_pos fun b _ => ?_
    split_ifs with h h'
    · omega
    · rw [hcs, hcs]
      exact (fraction_spec hi _ _).1
    · exact one_pos
  have hterm (k : Relation i) :
      ((cards i cs k * pairs i cs k : ℕ) : ℚ) = prefixCardinality i π k * pairs i cs 0 := by
    rw [Nat.cast_mul, prefixCardinality, mul_assoc]
    congr 1
    · simp only [cards, cs, prodOver_ofFn, Nat.cast_prod, Finset.prod_filter]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [hcs]
      simp [cardinality]
    · simp only [pairs, cs, prodOver_ofFn, Nat.cast_prod, Finset.prod_filter,
        Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
      rw [hcs, hcs]
      have hf := (fraction_spec hi (π a) (π b)).2
      by_cases hab : a < b
      · have h0 : ¬ (b : ℕ) ≤ 0 := by omega
        by_cases hk : b ≤ k <;> simp_all
      · simp [hab]
  have hsum : ((((List.range cs.length).map fun k =>
      if 0 < k then cards i cs k * pairs i cs k else 0).sum : ℕ) : ℚ) =
        cOut i π * pairs i cs 0 := by
    rw [show cs.length = i.1.length from List.length_ofFn, cOut, Finset.sum_mul,
      Finset.sum_filter]
    refine (congrArg _ (Finset.sum_range (n := i.1.length) _)).trans ?_
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · exact hterm k
    · exact Nat.cast_zero
  have hq : (0 : ℚ) < pairs i cs 0 := by exact_mod_cast hpos
  rw [withinBound, decide_eq_true_eq, ← mul_le_mul_iff_left₀ hq, ← hsum]
  exact_mod_cast Iff.rfl

/-! ### Validating the order -/

private def ValidOrder (i : Instance) (cs : List ℕ) : Prop :=
  cs.length = i.1.length ∧ cs.Nodup ∧ ∀ j ∈ cs, j < i.1.length

private theorem validOrder_perm {i : Instance} {cs : List ℕ} (h : ValidOrder i cs) :
    ∃ π : Equiv.Perm (Relation i), cs = List.ofFn (Fin.val ∘ π) := by
  let atIndex (j : Relation i) : Relation i :=
    ⟨cs[j.val]'(h.1.symm ▸ j.isLt), h.2.2 _ (List.getElem_mem _)⟩
  have hinj : Function.Injective atIndex := by
    intro a b e
    apply Fin.ext
    exact h.2.1.getElem_inj_iff.mp (congrArg Fin.val e)
  refine ⟨Equiv.ofBijective atIndex hinj.bijective_of_finite, ?_⟩
  apply List.ext_getElem (by simpa using h.1)
  intro j hj hj'
  simp [atIndex, Function.comp_def]

private theorem perm_validOrder (i : Instance) (π : Equiv.Perm (Relation i)) :
    ValidOrder i (List.ofFn (Fin.val ∘ π)) := by
  refine ⟨List.length_ofFn, List.nodup_ofFn_ofInjective (Fin.val_injective.comp π.injective), ?_⟩
  intro j hj
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hj
  exact (π a).isLt

/-! ### The verifier -/

/-- The check of an order against an instance. -/
private def verify (x : Instance × List ℕ) : Bool :=
  !x.1.1.isEmpty && x.1.1.all (fun c => decide (0 < c)) &&
    x.1.2.1.all (fun e => decide (e.1 < e.2.1 ∧ e.2.1 < x.1.1.length ∧
      0 < e.2.2.1 ∧ e.2.2.1 ≤ e.2.2.2)) &&
    decide ((x.1.2.1.map fun e => (e.1, e.2.1)).dedup = x.1.2.1.map fun e => (e.1, e.2.1)) &&
    decide (x.2.length = x.1.1.length) && decide (x.2.dedup = x.2) &&
    x.2.all (fun j => decide (j < x.1.1.length)) && withinBound x.1 x.2

private theorem verify_iff (i : Instance) (cs : List ℕ) :
    verify (i, cs) = true ↔ WellFormed i ∧ ValidOrder i cs ∧ withinBound i cs = true := by
  simp [verify, WellFormed, ValidOrder, and_assoc, List.dedup_eq_self]

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.listProd in
private theorem polyVerify : PolyRaw verify := by
  unfold verify withinBound cards pairs prodOver fraction
  simp only [min_def, max_def]
  fun_prop

/-- **OPTIMAL LEFT-DEEP JOIN TREE WITH CROSS PRODUCTS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem optimalLeftDeepJoinTreeCrossProducts_mem_NP :
    optimalLeftDeepJoinTreeCrossProductsDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  have hi : PolyCanonical Instance := polyCanonical_prod (polyCanonical_list hn)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn (polyCanonical_prod hn
      (polyCanonical_prod hn hn)))) hn)
  have di : PolyDecodable Instance := polyDecodable_prod (polyDecodable_list dn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn
      (polyDecodable_prod dn dn)))) dn)
  refine mem_NP_of_polyRaw hi di (polyCanonical_list hn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ OptimalLeftDeepJoinTreeCrossProductsFeasible i) (fun x => ?_)
    polyVerify (fun i cs h => ?_) (Polynomial.X * (2 * Polynomial.X + 1)) fun i ⟨hi, π, hπ⟩ => ?_
  · cases h : bitDecode (α := Instance) x <;> simp [optimalLeftDeepJoinTreeCrossProductsDec, h]
  · obtain ⟨hi, ho, hb⟩ := (verify_iff i cs).mp h
    obtain ⟨π, rfl⟩ := validOrder_perm ho
    exact ⟨hi, π, (withinBound_spec π hi).mp hb⟩
  · have ho := perm_validOrder i π
    refine ⟨_, (verify_iff i _).mpr ⟨hi, ho, (withinBound_spec π hi).mpr hπ⟩, ?_⟩
    have hl := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    simpa using bounded_nat_list_encode_length_le _ _ (ho.1.le.trans hl)
      fun j hj => (ho.2.2 j hj).trans_le hl

end MetaMathlibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProducts
