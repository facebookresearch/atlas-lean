/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sparse unions of comparability graphs

The main result is `SimpleGraph.exists_sparse_union_of_comparability_graphs`, which
constructs sparse unions with an edge between any two sufficiently large sets of vertices.
The proof is promoted from an earlier FormalizedPapers formalization in
`FormalizedPapers.Combinatorics.KorandiTomon2018.ComparabilityGraphs.SparseUnion`.
The disjoint, equal-size case is Theorem 8 of Korándi and Tomon,
*Improved Ramsey-type results in comparability graphs* (arXiv:1810.00588v1, Section 3).
-/

open scoped BigOperators
open Finset

namespace SimpleGraph

/-- The graph `G` is the union of the comparability graphs of `r` partial orders on its
vertex type. The orders and their edge sets may repeat or overlap. -/
@[expose]
public def IsUnionOfComparabilityGraphs {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ P : Fin r → PartialOrder V, G = ⨆ i, SimpleGraph.fromRel (P i).le

private theorem iSup_fromRel_adj_iff {V : Type*} {r : ℕ}
    (P : Fin r → PartialOrder V) (x y : V) :
    (⨆ i, SimpleGraph.fromRel (P i).le).Adj x y ↔
      x ≠ y ∧ ∃ i, (P i).le x y ∨ (P i).le y x := by
  simp only [SimpleGraph.iSup_adj, SimpleGraph.fromRel_adj, exists_and_left]

/-- In a union of comparability graphs, two distinct vertices are adjacent exactly when
they are comparable in at least one of the constituent partial orders. -/
public theorem isUnionOfComparabilityGraphs_iff_exists_partialOrders {V : Type*}
    {G : SimpleGraph V} {r : ℕ} :
    G.IsUnionOfComparabilityGraphs r ↔ ∃ P : Fin r → PartialOrder V,
      ∀ x y, G.Adj x y ↔ x ≠ y ∧ ∃ i, (P i).le x y ∨ (P i).le y x := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨P, iSup_fromRel_adj_iff P⟩
  · rintro ⟨P, hP⟩
    refine ⟨P, ?_⟩
    ext x y
    exact (hP x y).trans (iSup_fromRel_adj_iff P x y).symm

/-- A union of zero comparability graphs is exactly the edgeless graph. -/
@[simp]
public theorem isUnionOfComparabilityGraphs_zero {V : Type*} {G : SimpleGraph V} :
    G.IsUnionOfComparabilityGraphs 0 ↔ G = ⊥ := by
  constructor
  · rintro ⟨P, rfl⟩
    simp
  · rintro rfl
    exact ⟨fun i => Fin.elim0 i, by simp⟩

/-- A union of one comparability graph is the comparability graph of a single partial order. -/
public theorem isUnionOfComparabilityGraphs_one {V : Type*} {G : SimpleGraph V} :
    G.IsUnionOfComparabilityGraphs 1 ↔ ∃ P : PartialOrder V, G = SimpleGraph.fromRel P.le := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨P 0, iSup_unique _⟩
  · rintro ⟨P, rfl⟩
    exact ⟨fun _ => P, (iSup_unique (fun _ : Fin 1 => SimpleGraph.fromRel P.le)).symm⟩

/-- The edgeless graph is a union of any number of comparability graphs. -/
public theorem isUnionOfComparabilityGraphs_bot {V : Type*} (r : ℕ) :
    (⊥ : SimpleGraph V).IsUnionOfComparabilityGraphs r := by
  let P : PartialOrder V :=
    { le := Eq
      le_refl := Eq.refl
      le_trans := fun _ _ _ => Eq.trans
      le_antisymm := fun _ _ h _ => h }
  apply isUnionOfComparabilityGraphs_iff_exists_partialOrders.mpr
  refine ⟨fun _ => P, fun x y => ?_⟩
  rw [bot_adj]
  refine ⟨False.elim, ?_⟩
  rintro ⟨hne, i, h | h⟩
  · exact hne h
  · exact hne h.symm

/-- The union of two unions of comparability graphs adds their numbers of factors. -/
public theorem IsUnionOfComparabilityGraphs.sup {V : Type*} {G H : SimpleGraph V} {r s : ℕ}
    (hG : G.IsUnionOfComparabilityGraphs r) (hH : H.IsUnionOfComparabilityGraphs s) :
    (G ⊔ H).IsUnionOfComparabilityGraphs (r + s) := by
  obtain ⟨P, rfl⟩ := hG
  obtain ⟨Q, rfl⟩ := hH
  let graph (i : Fin r ⊕ Fin s) := SimpleGraph.fromRel (Sum.elim P Q i).le
  refine ⟨fun i => Sum.elim P Q (finSumFinEquiv.symm i), ?_⟩
  calc
    _ = ⨆ i, graph i := (iSup_sum (f := graph)).symm
    _ = ⨆ i, graph (finSumFinEquiv.symm i) := (finSumFinEquiv.symm.iSup_comp (g := graph)).symm

/-- A union can be padded with edgeless comparability graphs. -/
public theorem IsUnionOfComparabilityGraphs.mono {V : Type*} {G : SimpleGraph V} {r s : ℕ}
    (hG : G.IsUnionOfComparabilityGraphs r) (hrs : r ≤ s) :
    G.IsUnionOfComparabilityGraphs s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  simpa only [sup_bot_eq] using hG.sup (isUnionOfComparabilityGraphs_bot d)

noncomputable section

private def fraction {A : Type*} [Fintype A] (p : A → Prop) : ℝ :=
  (Nat.card {x // p x} : ℝ) / Fintype.card A

private lemma fraction_mono {A : Type*} [Fintype A] {p q : A → Prop}
    (h : ∀ x, p x → q x) : fraction p ≤ fraction q := by
  classical
  simp only [fraction, Nat.card_eq_fintype_card]
  gcongr
  exact Fintype.card_subtype_mono _ _ h

private lemma fraction_true {A : Type*} [Fintype A] [Nonempty A] :
    fraction (fun _ : A => True) = 1 := by
  classical
  simp [fraction, Nat.card_eq_fintype_card, Fintype.card_ne_zero]

private lemma fraction_false {A : Type*} [Fintype A] :
    fraction (fun _ : A => False) = 0 := by
  classical
  simp [fraction, Nat.card_eq_fintype_card]

private lemma fraction_congr {A : Type*} [Fintype A] {p q : A → Prop}
    (h : ∀ x, p x ↔ q x) : fraction p = fraction q := by
  congr 1
  funext x
  exact propext (h x)

private lemma fraction_exists_le {A I : Type*} [Fintype A] (s : Finset I)
    (p : I → A → Prop) :
    fraction (fun x => ∃ i ∈ s, p i x) ≤ ∑ i ∈ s, fraction (p i) := by
  classical
  have hsub : ({x : A | ∃ i ∈ s, p i x} : Finset A) =
      s.biUnion (fun i => {x : A | p i x}) := by
    ext x
    simp
  simp only [fraction, Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← Finset.sum_div, ← Nat.cast_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [hsub]
  exact_mod_cast Finset.card_biUnion_le (s := s) (t := fun i => {x : A | p i x})

private lemma fraction_pi {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I] (p : I → A → Prop) :
    fraction (fun f : I → A => ∀ i, p i (f i)) = ∏ i, fraction (p i) := by
  classical
  let e : {f : I → A // ∀ i, p i (f i)} ≃ (∀ i, {a : A // p i a}) :=
    { toFun := fun f i => ⟨f.1 i, f.2 i⟩
      invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [fraction, Nat.card_eq_fintype_card]
  rw [Fintype.card_congr e, Fintype.card_pi, Fintype.card_fun]
  simp [Nat.cast_prod, Finset.prod_div_distrib]

private lemma exists_of_fraction_lt_one {A : Type*} [Fintype A] [Nonempty A]
    (p : A → Prop) (h : fraction p < 1) : ∃ x, ¬p x := by
  by_contra! hn
  have he : fraction p = 1 := (fraction_congr fun x => iff_true_intro (hn x)).trans
    fraction_true
  linarith

private lemma uniform_fiber_fraction {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] [DecidableEq B] (f : A → B)
    (hf : ∀ b c, Fintype.card {x // f x = b} = Fintype.card {x // f x = c})
    (p : B → Prop) : fraction (fun x => p (f x)) = fraction p := by
  classical
  let b : B := Classical.choice inferInstance
  let K := Fintype.card {x // f x = b}
  have hA : Fintype.card A = Fintype.card B * K := by
    have he := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset B))
      (f := f) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ] at he
    rw [he]
    have hK : ∀ c : B, #{x : A | f x = c} = K := by
      intro c
      simpa [K, Fintype.card_subtype] using hf c b
    simp only [hK, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  have hP : Fintype.card {x // p (f x)} = Fintype.card {y // p y} * K := by
    have he := Finset.card_eq_sum_card_fiberwise
      (s := {x : A | p (f x)}) (t := {y : B | p y}) (f := f)
      (fun _ hx => by simpa using hx)
    rw [Fintype.card_subtype, he, Fintype.card_subtype]
    have hK : ∀ c ∈ ({y : B | p y} : Finset B),
        #({x ∈ ({x : A | p (f x)} : Finset A) | f x = c}) = K := by
      intro c hc
      have hc' : p c := by simpa using hc
      have heq : ({x ∈ ({x : A | p (f x)} : Finset A) | f x = c} : Finset A) =
          ({x : A | f x = c} : Finset A) := by
        ext x
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hc', h⟩⟩
      rw [heq]
      simpa [K, Fintype.card_subtype] using hf c b
    rw [Finset.sum_congr rfl hK]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hKpos : 0 < K := by
    have ha := Fintype.card_pos (α := A)
    rw [hA] at ha
    exact (Nat.mul_pos_iff_of_pos_left Fintype.card_pos).mp ha
  simp only [fraction, Nat.card_eq_fintype_card]
  rw [hA, hP, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (by exact_mod_cast hKpos.ne')

private lemma permutation_subset_fraction {A : Type*} [Fintype A] [DecidableEq A]
    (S T : Finset A) :
    fraction (fun p : Equiv.Perm A => S.image p ⊆ T) =
      (T.card.choose S.card : ℝ) / (Fintype.card A).choose S.card := by
  classical
  let B := {J : Finset A // J ∈ (Finset.univ : Finset A).powersetCard S.card}
  let f : Equiv.Perm A → B := fun p =>
    ⟨S.image p, by simp [Finset.mem_powersetCard, Finset.card_image_of_injective, p.injective]⟩
  let this : Nonempty B := ⟨f (Equiv.refl A)⟩
  have htrans : ∀ J K : B, ∃ p : Equiv.Perm A, J.1.image p = K.1 := by
    intro J K
    have hc : J.1.card = K.1.card := by
      have hJ := Finset.mem_powersetCard.mp J.2
      have hK := Finset.mem_powersetCard.mp K.2
      omega
    let e : J.1 ≃ K.1 := Fintype.equivOfCardEq (by simpa using hc)
    refine ⟨e.extendSubtype, ?_⟩
    ext x
    constructor
    · rintro hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      exact e.extendSubtype_mem y hy
    · intro hx
      refine Finset.mem_image.mpr ⟨(e.symm ⟨x, hx⟩).1, (e.symm ⟨x, hx⟩).2, ?_⟩
      rw [e.extendSubtype_apply_of_mem]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  have hf : ∀ J K : B,
      Fintype.card {p // f p = J} = Fintype.card {p // f p = K} := by
    intro J K
    obtain ⟨q, hq⟩ := htrans J K
    have hmap : ∀ p : Equiv.Perm A, f p = J → f (p.trans q) = K := by
      intro p hp
      apply Subtype.ext
      change S.image (q ∘ p) = K.1
      rw [← Finset.image_image, show S.image p = J.1 from congrArg Subtype.val hp, hq]
    have hback : ∀ p : Equiv.Perm A, f p = K → f (p.trans q.symm) = J := by
      intro p hp
      apply Subtype.ext
      change S.image (q.symm ∘ p) = J.1
      rw [← Finset.image_image, show S.image p = K.1 from congrArg Subtype.val hp,
        ← hq, Finset.image_image]
      simp
    exact Fintype.card_congr
      { toFun := fun p => ⟨p.1.trans q, hmap p.1 p.2⟩
        invFun := fun p => ⟨p.1.trans q.symm, hback p.1 p.2⟩
        left_inv := fun p => by apply Subtype.ext; ext x; simp
        right_inv := fun p => by apply Subtype.ext; ext x; simp }
  have hu := uniform_fiber_fraction f hf (fun J : B => J.1 ⊆ T)
  have hcB : Fintype.card B = (Fintype.card A).choose S.card := by
    simp [B, Fintype.card_subtype]
  have hcP : Fintype.card {J : B // J.1 ⊆ T} = T.card.choose S.card := by
    let e : {J : B // J.1 ⊆ T} ≃ {J : Finset A // J ∈ T.powersetCard S.card} :=
      { toFun := fun J => ⟨J.1.1, Finset.mem_powersetCard.mpr
          ⟨J.2, (Finset.mem_powersetCard.mp J.1.2).2⟩⟩
        invFun := fun J => ⟨⟨J.1, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp J.2).2⟩⟩,
          (Finset.mem_powersetCard.mp J.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e]
    exact (Fintype.card_coe _).trans (Finset.card_powersetCard _ _)
  change fraction (fun p : Equiv.Perm A => (f p).1 ⊆ T) = _
  rw [hu]
  simp only [fraction, Nat.card_eq_fintype_card]
  rw [hcB, hcP]

private lemma choose_ratio_bound (n t s : ℕ) (ht : t ≤ n) (hn : 0 < n) :
    (t.choose s : ℝ) / n.choose s ≤ ((t : ℝ) / n) ^ s := by
  by_cases hsn : s ≤ n
  · have hmain : ∀ k : ℕ, (n : ℝ) ^ k * t.choose k ≤ (t : ℝ) ^ k * n.choose k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        by_cases hkt : k + 1 ≤ t
        · have hk : k ≤ t := by omega
          have hkn : k ≤ n := hk.trans ht
          have et := Nat.choose_succ_right_eq t k
          have en := Nat.choose_succ_right_eq n k
          have et' : (t.choose (k + 1) : ℝ) * (k + 1) = t.choose k * ((t : ℝ) - k) := by
            exact_mod_cast et
          have en' : (n.choose (k + 1) : ℝ) * (k + 1) = n.choose k * ((n : ℝ) - k) := by
            exact_mod_cast en
          have hstep : (n : ℝ) * ((t : ℝ) - k) ≤ (t : ℝ) * ((n : ℝ) - k) := by
            have htn : (t : ℝ) ≤ n := by exact_mod_cast ht
            have hk0 : (0 : ℝ) ≤ k := by positivity
            nlinarith
          have hkpos : (0 : ℝ) < k + 1 := by positivity
          apply (mul_le_mul_iff_right₀ hkpos).mp
          calc
            (k + 1 : ℝ) * ((n : ℝ) ^ (k + 1) * t.choose (k + 1)) =
                ((n : ℝ) ^ k * t.choose k) * ((n : ℝ) * ((t : ℝ) - k)) := by
                  calc
                    _ = ((n : ℝ) ^ k * n) * (t.choose (k + 1) * (k + 1 : ℝ)) := by ring
                    _ = _ := by rw [et']; ring
            _ ≤ ((t : ℝ) ^ k * n.choose k) * ((n : ℝ) * ((t : ℝ) - k)) :=
              mul_le_mul_of_nonneg_right ih (mul_nonneg (by positivity)
                (sub_nonneg.mpr (by exact_mod_cast hk)))
            _ ≤ ((t : ℝ) ^ k * n.choose k) * ((t : ℝ) * ((n : ℝ) - k)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
            _ = (k + 1 : ℝ) * ((t : ℝ) ^ (k + 1) * n.choose (k + 1)) := by
              calc
                _ = ((t : ℝ) ^ k * t) * (n.choose k * ((n : ℝ) - k)) := by ring
                _ = _ := by rw [← en']; ring
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp only [Nat.cast_zero, mul_zero]
          positivity
    have hc : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hsn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_pow, div_le_div_iff₀ hc (pow_pos hn' s)]
    nlinarith only [hmain s]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, div_zero]
    positivity

private lemma choose_upper_bound (n k : ℕ) (hk : 0 < k) :
    (n.choose k : ℝ) ≤ (4 * (n : ℝ) / k) ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have he : (k : ℝ) ^ k / k.factorial ≤ (4 : ℝ) ^ k := by
    calc
      _ ≤ Real.exp k := Real.pow_div_factorial_le_exp k (by positivity) k
      _ = (Real.exp 1) ^ k := by simp
      _ ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_three]) _
  have he' : (k : ℝ) ^ k ≤ (4 : ℝ) ^ k * k.factorial := (div_le_iff₀ hf).mp he
  have hch := Nat.choose_le_pow_div (α := ℝ) k n
  have hch' : (n.choose k : ℝ) * k.factorial ≤ (n : ℝ) ^ k :=
    (le_div_iff₀ hf).mp hch
  rw [div_pow, le_div_iff₀ (pow_pos hk' k), mul_pow]
  apply (mul_le_mul_iff_left₀ hf).mp
  calc
    (n.choose k : ℝ) * (k : ℝ) ^ k * k.factorial ≤
        (n.choose k : ℝ) * ((4 : ℝ) ^ k * k.factorial) * k.factorial := by gcongr
    _ = ((n.choose k : ℝ) * k.factorial) * ((4 : ℝ) ^ k * k.factorial) := by ring
    _ ≤ (n : ℝ) ^ k * ((4 : ℝ) ^ k * k.factorial) := by gcongr
    _ = (4 : ℝ) ^ k * (n : ℝ) ^ k * k.factorial := by ring

private lemma expander_count_bound (n s : ℕ) (hs : 0 < s) (hsn : 2 * s ≤ n) :
    (n.choose s : ℝ) * n.choose (3 * s / 2) *
      (((3 * s / 2 : ℕ) : ℝ) / n) ^ (32 * s) ≤ (1 / 4 : ℝ) ^ s := by
  let t := 3 * s / 2
  have hn : 0 < n := by omega
  have hst : s ≤ t := by dsimp [t]; omega
  have ht2 : t ≤ 2 * s := by dsimp [t]; omega
  have ht3 : 2 * t ≤ 3 * s := by dsimp [t]; omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have ht' : (0 : ℝ) < t := by exact_mod_cast (lt_of_lt_of_le hs hst)
  let x : ℝ := (s : ℝ) / n
  have hx : 0 < x := div_pos hs' hn'
  have hx2 : x ≤ 1 / 2 := by
    dsimp [x]
    rw [div_le_div_iff₀ hn' (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show s * 2 ≤ 1 * n by omega)
  have hb : 1 ≤ 4 / x := by
    rw [le_div_iff₀ hx]
    linarith
  have hcs : (n.choose s : ℝ) ≤ (4 / x) ^ s := by
    convert choose_upper_bound n s hs using 1
    dsimp [x]
    field_simp
  have hct : (n.choose t : ℝ) ≤ (4 / x) ^ (2 * s) := by
    calc
      _ ≤ (4 * (n : ℝ) / t) ^ t := choose_upper_bound n t (lt_of_lt_of_le hs hst)
      _ ≤ (4 / x) ^ t := by
        apply pow_le_pow_left₀ (by positivity)
        have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
        dsimp [x]
        rw [div_div_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) hs' hst'
      _ ≤ (4 / x) ^ (2 * s) := pow_le_pow_right₀ hb ht2
  have hratio : (t : ℝ) / n ≤ (3 / 2) * x := by
    dsimp [x]
    have ht3' : 2 * (t : ℝ) ≤ 3 * s := by exact_mod_cast ht3
    apply (div_le_iff₀ hn').mpr
    field_simp
    nlinarith
  have hbase : (4 / x) ^ 3 * ((3 / 2) * x) ^ 32 ≤ 1 / 4 := by
    have heq : (4 / x) ^ 3 * ((3 / 2) * x) ^ 32 =
        (64 * (3 / 2 : ℝ) ^ 32) * x ^ 29 := by
      field_simp
      ring
    rw [heq]
    calc
      _ ≤ (64 * (3 / 2 : ℝ) ^ 32) * (1 / 2 : ℝ) ^ 29 := by gcongr
      _ ≤ 1 / 4 := by norm_num
  change (n.choose s : ℝ) * n.choose t * ((t : ℝ) / n) ^ (32 * s) ≤ _
  calc
    _ ≤ (4 / x) ^ s * (4 / x) ^ (2 * s) * ((3 / 2) * x) ^ (32 * s) := by
      gcongr
    _ = ((4 / x) ^ 3 * ((3 / 2) * x) ^ 32) ^ s := by
      calc
        _ = (4 / x) ^ (3 * s) * ((3 / 2) * x) ^ (32 * s) := by
          rw [← pow_add]
          congr 2
          omega
        _ = _ := by simp only [mul_pow, pow_mul]
    _ ≤ (1 / 4 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hbase s

private lemma exists_expanding_permutations (n : ℕ) (hn : 0 < n) :
    ∃ p : Fin 32 → Equiv.Perm (Fin n),
      ∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
        3 * S.card < 2 * (S ∪ Finset.univ.biUnion (fun i => S.image (p i))).card := by
  classical
  let A := Fin 32 → Equiv.Perm (Fin n)
  let bad (s : ℕ) (p : A) : Prop :=
    2 * s ≤ n ∧ ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      ∃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (3 * s / 2),
        ∀ i, S.image (p i) ⊆ T
  have hb (s : ℕ) (hs : 0 < s) : fraction (bad s) ≤ (1 / 4 : ℝ) ^ s := by
    by_cases hsn : 2 * s ≤ n
    · have he : fraction (bad s) ≤
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (3 * s / 2),
              fraction (fun p : A => ∀ i, S.image (p i) ⊆ T) := by
        calc
          _ ≤ fraction (fun p : A => ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              ∃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (3 * s / 2),
                ∀ i, S.image (p i) ⊆ T) := fraction_mono (fun _ h => h.2)
          _ ≤ _ := (fraction_exists_le _ _).trans (Finset.sum_le_sum fun S _ =>
            fraction_exists_le _ _)
      have hp (S T : Finset (Fin n)) (hS : S.card = s) (hT : T.card = 3 * s / 2) :
          fraction (fun p : A => ∀ i, S.image (p i) ⊆ T) ≤
            (((3 * s / 2 : ℕ) : ℝ) / n) ^ (32 * s) := by
        rw [fraction_pi (fun (_ : Fin 32) (q : Equiv.Perm (Fin n)) => S.image q ⊆ T)]
        simp only [permutation_subset_fraction, hS, hT, Fintype.card_fin,
          Finset.prod_const, Finset.card_univ]
        calc
          _ ≤ ((((3 * s / 2 : ℕ) : ℝ) / n) ^ s) ^ 32 := by
            apply pow_le_pow_left₀ (by positivity)
            exact choose_ratio_bound n (3 * s / 2) s (by omega) hn
          _ = _ := by rw [← pow_mul]; congr 1; omega
      calc
        _ ≤ _ := he
        _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (3 * s / 2),
              (((3 * s / 2 : ℕ) : ℝ) / n) ^ (32 * s) := by
          apply Finset.sum_le_sum
          intro S hS
          apply Finset.sum_le_sum
          intro T hT
          exact hp S T (Finset.mem_powersetCard.mp hS).2 (Finset.mem_powersetCard.mp hT).2
        _ = (n.choose s : ℝ) * n.choose (3 * s / 2) *
            (((3 * s / 2 : ℕ) : ℝ) / n) ^ (32 * s) := by
          simp [Finset.card_powersetCard, nsmul_eq_mul, mul_assoc]
        _ ≤ _ := expander_count_bound n s hs hsn
    · have heq : fraction (bad s) = 0 := (fraction_congr (fun p => by
        simp [bad, hsn])).trans fraction_false
      rw [heq]
      positivity
  have hsum : ∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ (i + 1) ≤ 1 / 3 := by
    have hh := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_right (1 / 4)
    have hh' : HasSum (fun i : ℕ => (1 / 4 : ℝ) ^ (i + 1)) (1 / 3) := by
      convert hh using 1
      · funext i
        exact pow_succ _ _
      · norm_num
    exact hh'.summable.sum_le_tsum _ (fun _ _ => by positivity) |>.trans_eq hh'.tsum_eq
  have hbad : fraction (fun p : A => ∃ i ∈ Finset.range n, bad (i + 1) p) < 1 := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, fraction (bad (i + 1)) := fraction_exists_le _ _
      _ ≤ ∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ (i + 1) :=
        Finset.sum_le_sum (fun i _ => hb (i + 1) (Nat.succ_pos _))
      _ ≤ 1 / 3 := hsum
      _ < 1 := by norm_num
  obtain ⟨p, hp⟩ := exists_of_fraction_lt_one _ hbad
  refine ⟨p, ?_⟩
  intro S hS hSn
  by_contra! hsmall
  let U := S ∪ Finset.univ.biUnion (fun i => S.image (p i))
  have hU : U.card ≤ 3 * S.card / 2 := by dsimp [U]; omega
  obtain ⟨T, hUT, hT, hTc⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ U) hU (show 3 * S.card / 2 ≤
      (Finset.univ : Finset (Fin n)).card by simp; omega)
  apply hp
  refine ⟨S.card - 1, Finset.mem_range.mpr (by omega), ?_⟩
  have he : S.card - 1 + 1 = S.card := by omega
  rw [he]
  refine ⟨hSn, S, ?_, T, ?_, ?_⟩
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
  · exact Finset.mem_powersetCard.mpr ⟨hT, hTc⟩
  · intro i x hx
    apply hUT
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)

private def Next {A : Type*} (p : Fin 32 → Equiv.Perm A) (x y : A) : Prop :=
  x = y ∨ ∃ i, p i x = y ∨ p i y = x

private def Reach {A : Type*} (p : Fin 32 → Equiv.Perm A) (k : ℕ) : A → A → Prop :=
  Nat.rec (motive := fun _ => A → A → Prop) (fun x y => x = y)
    (fun _ reachable x y => ∃ z, reachable x z ∧ Next p z y) k

private lemma next_symm {A : Type*} (p : Fin 32 → Equiv.Perm A) {x y : A}
    (h : Next p x y) : Next p y x := by
  rcases h with h | ⟨i, h | h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨i, Or.inr h⟩
  · exact Or.inr ⟨i, Or.inl h⟩

private lemma reach_refl {A : Type*} (p : Fin 32 → Equiv.Perm A) (k : ℕ) (x : A) :
    Reach p k x x := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨x, ih, Or.inl rfl⟩

private lemma reach_add_iff {A : Type*} (p : Fin 32 → Equiv.Perm A) (k l : ℕ) (x y : A) :
    Reach p (k + l) x y ↔ ∃ z, Reach p k x z ∧ Reach p l z y := by
  induction l generalizing y with
  | zero => simp [Reach]
  | succ l ih =>
    change (∃ w, Reach p (k + l) x w ∧ Next p w y) ↔
      ∃ z, Reach p k x z ∧ ∃ w, Reach p l z w ∧ Next p w y
    simp only [ih]
    constructor
    · rintro ⟨w, ⟨z, hz, hw⟩, hy⟩
      exact ⟨z, hz, w, hw, hy⟩
    · rintro ⟨z, hz, w, hw, hy⟩
      exact ⟨w, ⟨z, hz, hw⟩, hy⟩

private lemma reach_trans {A : Type*} (p : Fin 32 → Equiv.Perm A) {k l : ℕ} {x y z : A}
    (h : Reach p k x y) (h' : Reach p l y z) : Reach p (k + l) x z :=
  (reach_add_iff p k l x z).mpr ⟨y, h, h'⟩

private lemma reach_symm {A : Type*} (p : Fin 32 → Equiv.Perm A) {k : ℕ} {x y : A}
    (h : Reach p k x y) : Reach p k y x := by
  induction k generalizing x y with
  | zero => exact h.symm
  | succ k ih =>
    rcases h with ⟨z, hz, hy⟩
    have hh : Reach p 1 y z := ⟨y, rfl, next_symm p hy⟩
    simpa [Nat.add_comm] using reach_trans p hh (ih hz)

private lemma reach_mono {A : Type*} (p : Fin 32 → Equiv.Perm A) {k l : ℕ} (hkl : k ≤ l)
    {x y : A} (h : Reach p k x y) : Reach p l x y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  exact reach_trans p h (reach_refl p d y)

private def ball {A : Type*} [Fintype A] (p : Fin 32 → Equiv.Perm A) (k : ℕ)
    (S : Finset A) : Finset A := by
  classical
  exact Finset.univ.filter (fun y => ∃ x ∈ S, Reach p k x y)

private lemma mem_ball {A : Type*} [Fintype A] (p : Fin 32 → Equiv.Perm A) (k : ℕ)
    (S : Finset A) (y : A) : y ∈ ball p k S ↔ ∃ x ∈ S, Reach p k x y := by
  classical
  simp [ball]

private lemma ball_zero {A : Type*} [Fintype A] (p : Fin 32 → Equiv.Perm A) (S : Finset A) :
    ball p 0 S = S := by
  classical
  ext x
  simp [mem_ball, Reach]

private lemma ball_mono {A : Type*} [Fintype A] (p : Fin 32 → Equiv.Perm A) (S : Finset A)
    {k l : ℕ} (h : k ≤ l) : ball p k S ⊆ ball p l S := by
  intro x hx
  rcases (mem_ball p k S x).mp hx with ⟨y, hy, hxy⟩
  exact (mem_ball p l S x).mpr ⟨y, hy, reach_mono p h hxy⟩

private lemma ball_succ {A : Type*} [Fintype A] [DecidableEq A]
    (p : Fin 32 → Equiv.Perm A) (k : ℕ) (S : Finset A) :
    ball p (k + 1) S = ball p k S ∪ Finset.univ.biUnion
      (fun i => (ball p k S).image (p i) ∪ (ball p k S).image (p i).symm) := by
  classical
  ext y
  simp only [mem_ball, Reach, Next, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, z, hz, h | ⟨i, h | h⟩⟩
    · subst y
      exact Or.inl ⟨x, hx, hz⟩
    · exact Or.inr ⟨i, Or.inl ⟨z, ⟨x, hx, hz⟩, h⟩⟩
    · exact Or.inr ⟨i, Or.inr ⟨z, ⟨x, hx, hz⟩,
        (p i).symm_apply_eq.mpr h.symm⟩⟩
  · rintro (⟨x, hx, hxy⟩ | ⟨i, ⟨z, hz, h⟩ | ⟨z, hz, h⟩⟩)
    · exact ⟨x, hx, y, hxy, Or.inl rfl⟩
    · rcases hz with ⟨x, hx, hxz⟩
      exact ⟨x, hx, z, hxz, Or.inr ⟨i, Or.inl h⟩⟩
    · rcases hz with ⟨x, hx, hxz⟩
      exact ⟨x, hx, z, hxz, Or.inr ⟨i, Or.inr ((p i).symm_apply_eq.mp h).symm⟩⟩

private lemma ball_card_le {A : Type*} [Fintype A]
    (p : Fin 32 → Equiv.Perm A) (k : ℕ) (S : Finset A) :
    (ball p k S).card ≤ 65 ^ k * S.card := by
  classical
  induction k with
  | zero => simp [ball_zero]
  | succ k ih =>
    rw [ball_succ]
    calc
      _ ≤ (ball p k S).card + ∑ i : Fin 32,
          ((ball p k S).image (p i) ∪ (ball p k S).image (p i).symm).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
      _ ≤ (ball p k S).card + ∑ _i : Fin 32, (2 * (ball p k S).card) := by
        gcongr with i
        exact (Finset.card_union_le _ _).trans (by
          simp [Finset.card_image_of_injective, Equiv.injective, two_mul])
      _ = 65 * (ball p k S).card := by simp; omega
      _ ≤ 65 * (65 ^ k * S.card) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

private lemma ball_expands {n : ℕ} (p : Fin 32 → Equiv.Perm (Fin n))
    (hp : ∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
      3 * S.card < 2 * (S ∪ Finset.univ.biUnion (fun i => S.image (p i))).card)
    (S : Finset (Fin n)) (k : ℕ) (hk : 2 * (ball p k S).card ≤ n) :
    (S.card : ℝ) * (3 / 2 : ℝ) ^ k ≤ (ball p k S).card := by
  classical
  induction k with
  | zero => simp [ball_zero]
  | succ k ih =>
    have hmono : (ball p k S).card ≤ (ball p (k + 1) S).card :=
      Finset.card_le_card (ball_mono p S (Nat.le_succ k))
    have hk' : 2 * (ball p k S).card ≤ n := by omega
    have hg : (3 : ℝ) * (ball p k S).card ≤ 2 * (ball p (k + 1) S).card := by
      by_cases hz : (ball p k S).card = 0
      · rw [hz, Nat.cast_zero, mul_zero]
        positivity
      · have he := hp (ball p k S) (Nat.pos_of_ne_zero hz) hk'
        have hsub : ball p k S ∪ Finset.univ.biUnion (fun i => (ball p k S).image (p i)) ⊆
            ball p (k + 1) S := by
          rw [ball_succ]
          exact Finset.union_subset_union (Finset.Subset.refl _) (Finset.biUnion_mono
            (fun _ _ => Finset.subset_union_left))
        have hcard := Finset.card_le_card hsub
        exact_mod_cast (show 3 * (ball p k S).card ≤ 2 * (ball p (k + 1) S).card by omega)
    calc
      _ = ((S.card : ℝ) * (3 / 2 : ℝ) ^ k) * (3 / 2) := by rw [pow_succ]; ring
      _ ≤ ((ball p k S).card : ℝ) * (3 / 2) := by gcongr; exact ih hk'
      _ ≤ _ := by linarith

private lemma separated_balls {A : Type*} [Fintype A]
    (p : Fin 32 → Equiv.Perm A) (X Y : Finset A) (k l : ℕ)
    (h : ∀ x ∈ X, ∀ y ∈ Y, ¬Reach p (k + l) x y) :
    Disjoint (ball p k X) (ball p l Y) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  rcases (mem_ball p k X z).mp hz with ⟨x, hx, hxz⟩
  rcases (mem_ball p l Y z).mp hz' with ⟨y, hy, hyz⟩
  exact h x hx y hy (reach_trans p hxz (reach_symm p hyz))

private lemma expander_pair_bound {n : ℕ} (p : Fin 32 → Equiv.Perm (Fin n))
    (hp : ∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
      3 * S.card < 2 * (S ∪ Finset.univ.biUnion (fun i => S.image (p i))).card)
    (X Y : Finset (Fin n)) (k : ℕ)
    (h : ∀ x ∈ X, ∀ y ∈ Y, ¬Reach p k x y) :
    (X.card : ℝ) * Y.card ≤ 2 * (n : ℝ) ^ 2 * (9 / 10 : ℝ) ^ k := by
  classical
  let m := k / 2
  have hm : m + m ≤ k := by dsimp [m]; omega
  have hd := separated_balls p X Y m m (fun x hx y hy hh =>
    h x hx y hy (reach_mono p hm hh))
  have hsum : (ball p m X).card + (ball p m Y).card ≤ n := by
    rw [← Finset.card_union_of_disjoint hd]
    simpa using Finset.card_le_univ (ball p m X ∪ ball p m Y)
  have hside (S T : Finset (Fin n)) (hs : 2 * (ball p m S).card ≤ n) :
      (S.card : ℝ) * T.card ≤ (n : ℝ) ^ 2 * (2 / 3 : ℝ) ^ m := by
    have hg := ball_expands p hp S m hs
    have hc : ((ball p m S).card : ℝ) ≤ n := by
      exact_mod_cast (show (ball p m S).card ≤ n from (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    have ht : (T.card : ℝ) ≤ n := by
      exact_mod_cast (show T.card ≤ n from (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    have hs' : (S.card : ℝ) ≤ (n : ℝ) * (2 / 3 : ℝ) ^ m := by
      have hmul := mul_le_mul_of_nonneg_right (hg.trans hc) (show (0 : ℝ) ≤ (2 / 3) ^ m by positivity)
      have he : (3 / 2 : ℝ) ^ m * (2 / 3 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      simpa [mul_assoc, he] using hmul
    calc
      _ ≤ ((n : ℝ) * (2 / 3 : ℝ) ^ m) * n := by gcongr
      _ = _ := by ring
  have hh : (X.card : ℝ) * Y.card ≤ (n : ℝ) ^ 2 * (2 / 3 : ℝ) ^ m := by
    by_cases hX : 2 * (ball p m X).card ≤ n
    · exact hside X Y hX
    · simpa [mul_comm] using hside Y X (by omega)
  have hpow : (2 / 3 : ℝ) ^ m ≤ 2 * (9 / 10 : ℝ) ^ k := by
    have h2 : (2 / 3 : ℝ) ^ m ≤ (9 / 10 : ℝ) ^ (2 * m) := by
      rw [pow_mul]
      apply pow_le_pow_left₀ (by norm_num)
      norm_num
    have hmod : k = 2 * m ∨ k = 2 * m + 1 := by dsimp [m]; omega
    rcases hmod with hk | hk
    · rw [hk]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) (2 * m)]
    · rw [hk, pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) (2 * m)]
  calc
    _ ≤ _ := hh
    _ ≤ (n : ℝ) ^ 2 * (2 * (9 / 10 : ℝ) ^ k) := by gcongr
    _ = _ := by ring

private def rankDistance {r b : ℕ} (α β : Fin r → Fin b) : ℕ :=
  Finset.univ.sup (fun i => Nat.dist (α i).val (β i).val)

private def RankLe {r b : ℕ} (s : Fin r) (α β : Fin r → Fin b) : Prop :=
  (α s).val ≤ (β s).val ∧ ∀ i, Nat.dist (α i).val (β i).val ≤ (β s).val - (α s).val

private lemma rankDistance_comm {r b : ℕ} (α β : Fin r → Fin b) :
    rankDistance α β = rankDistance β α := by
  simp [rankDistance, Nat.dist_comm]

private lemma rankDistance_self {r b : ℕ} (α : Fin r → Fin b) : rankDistance α α = 0 := by
  simp [rankDistance]

private lemma coordinate_dist_le {r b : ℕ} (α β : Fin r → Fin b) (i : Fin r) :
    Nat.dist (α i).val (β i).val ≤ rankDistance α β :=
  Finset.le_sup (f := fun j => Nat.dist (α j).val (β j).val) (Finset.mem_univ i)

private lemma rankLe_refl {r b : ℕ} (s : Fin r) (α : Fin r → Fin b) : RankLe s α α := by
  simp [RankLe]

private lemma rankLe_trans {r b : ℕ} (s : Fin r) {α β γ : Fin r → Fin b}
    (h : RankLe s α β) (h' : RankLe s β γ) : RankLe s α γ := by
  have h1 := h.1
  have h2 := h'.1
  refine ⟨h.1.trans h'.1, fun i => ?_⟩
  have hi := Nat.dist.triangle_inequality (α i).val (β i).val (γ i).val
  have hi' := h.2 i
  have hi'' := h'.2 i
  have he : (β s).val - (α s).val + ((γ s).val - (β s).val) = (γ s).val - (α s).val := by
    omega
  omega

private lemma rankLe_antisymm {r b : ℕ} (s : Fin r) {α β : Fin r → Fin b}
    (h : RankLe s α β) (h' : RankLe s β α) : α = β := by
  funext i
  apply Fin.ext
  have hh := h.2 i
  have hs : (α s).val = (β s).val := Nat.le_antisymm h.1 h'.1
  apply Nat.eq_of_dist_eq_zero
  omega

private lemma rankLe_distance {r b : ℕ} (s : Fin r) {α β : Fin r → Fin b}
    (h : RankLe s α β) : rankDistance α β = (β s).val - (α s).val := by
  apply Nat.le_antisymm
  · exact Finset.sup_le fun i _ => h.2 i
  · simpa [Nat.dist_eq_sub_of_le h.1] using coordinate_dist_le α β s

private lemma rankLe_or_reverse {r b : ℕ} (hr : 0 < r) (α β : Fin r → Fin b) :
    ∃ s, RankLe s α β ∨ RankLe s β α := by
  have hu : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin r)) hu
    (fun i => Nat.dist (α i).val (β i).val)
  have hd : rankDistance α β = Nat.dist (α s).val (β s).val := hs
  refine ⟨s, ?_⟩
  rcases le_total (α s).val (β s).val with h | h
  · left
    refine ⟨h, fun i => ?_⟩
    simpa [hd, Nat.dist_eq_sub_of_le h] using coordinate_dist_le α β i
  · right
    refine ⟨h, fun i => ?_⟩
    have hi := coordinate_dist_le α β i
    simpa [hd, Nat.dist_eq_sub_of_le_right h, Nat.dist_comm (β i).val (α i).val] using hi

private lemma rankDistance_lt {r b : ℕ} (hb : 0 < b) (α β : Fin r → Fin b) :
    rankDistance α β < b := by
  have : rankDistance α β ≤ b - 1 := Finset.sup_le fun i _ => by
    have ha := (α i).isLt
    have hb' := (β i).isLt
    unfold Nat.dist
    omega
  omega

@[instance_reducible] private def gridOrder {V : Type*} {r b a : ℕ} (p : Fin 32 → Equiv.Perm (Fin a))
    (f : V → (Fin r → Fin b) × Fin a) (hf : Function.Injective f) (s : Fin r) :
    PartialOrder V where
  le u v := RankLe s (f u).1 (f v).1 ∧
    Reach p (((f v).1 s).val - ((f u).1 s).val) (f u).2 (f v).2
  le_refl u := ⟨rankLe_refl _ _, by simp only [Nat.sub_self]; rfl⟩
  le_trans u v w h h' := by
    refine ⟨rankLe_trans s h.1 h'.1, ?_⟩
    have he : ((f v).1 s).val - ((f u).1 s).val +
        (((f w).1 s).val - ((f v).1 s).val) =
        ((f w).1 s).val - ((f u).1 s).val := by
      have h1 := h.1.1
      have h2 := h'.1.1
      omega
    simpa only [he] using reach_trans p h.2 h'.2
  le_antisymm u v h h' := by
    apply hf
    have he := rankLe_antisymm s h.1 h'.1
    have he' : (f u).2 = (f v).2 := by
      have hh := h.2
      rw [he, Nat.sub_self] at hh
      exact hh
    exact Prod.ext he he'

private def graphOfOrders {V : Type*} {r : ℕ} (P : Fin r → PartialOrder V) : SimpleGraph V :=
  ⨆ i, SimpleGraph.fromRel (P i).le

private lemma grid_adj_reach {V : Type*} {r b a : ℕ} (p : Fin 32 → Equiv.Perm (Fin a))
    (f : V → (Fin r → Fin b) × Fin a) (hf : Function.Injective f) {x y : V}
    (h : (graphOfOrders (gridOrder p f hf)).Adj x y) :
    Reach p (rankDistance (f x).1 (f y).1) (f x).2 (f y).2 := by
  have hadj := (iSup_fromRel_adj_iff (gridOrder p f hf) x y).mp h
  rcases hadj.2 with ⟨s, hs | hs⟩
  · rw [rankLe_distance s hs.1]
    exact hs.2
  · rw [rankDistance_comm, rankLe_distance s hs.1]
    exact reach_symm p hs.2

private lemma grid_reach_adj {V : Type*} {r b a : ℕ} (hr : 0 < r)
    (p : Fin 32 → Equiv.Perm (Fin a))
    (f : V → (Fin r → Fin b) × Fin a) (hf : Function.Injective f) {x y : V}
    (hne : (f x).1 ≠ (f y).1)
    (h : Reach p (rankDistance (f x).1 (f y).1) (f x).2 (f y).2) :
    (graphOfOrders (gridOrder p f hf)).Adj x y := by
  apply (iSup_fromRel_adj_iff (gridOrder p f hf) x y).mpr
  refine ⟨fun hh => hne (congrArg (fun x => (f x).1) hh), ?_⟩
  obtain ⟨s, hs | hs⟩ := rankLe_or_reverse hr (f x).1 (f y).1
  · refine ⟨s, Or.inl ⟨hs, ?_⟩⟩
    simpa only [rankLe_distance s hs] using h
  · refine ⟨s, Or.inr ⟨hs, ?_⟩⟩
    have hh := reach_symm p h
    rwa [rankDistance_comm, rankLe_distance s hs] at hh

private lemma scalar_separation {V : Type*} (f : V → ℤ)
    (X Y : Finset V) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y,
      (X.card : ℝ) ≤ 2 * X'.card ∧ (Y.card : ℝ) ≤ 2 * Y'.card ∧
      ((∀ x ∈ X', ∀ y ∈ Y', f x ≤ f y) ∨
       (∀ x ∈ X', ∀ y ∈ Y', f y ≤ f x)) := by
  classical
  by_cases hX : X.Nonempty
  · let k := X.card / 2 + 1
    have hk : k ≤ X.card := by
      have hx := hX.card_pos
      dsimp [k]
      omega
    obtain ⟨T, hTX, hTc⟩ := Finset.exists_subset_card_eq hk
    have hT : T.Nonempty := by rw [← Finset.card_pos, hTc]; dsimp [k]; omega
    obtain ⟨v, hv, hvm⟩ := Finset.exists_max_image T f hT
    let H := (X.image f).filter (fun t => k ≤ (X.filter (fun x => f x ≤ t)).card)
    have hH : H.Nonempty := by
      refine ⟨f v, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, hTX hv, rfl⟩, ?_⟩⟩
      rw [← hTc]
      exact Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨hTX hx, hvm x hx⟩)
    let t := H.min' hH
    have ht : t ∈ H := Finset.min'_mem H hH
    have hlow : k ≤ (X.filter (fun x => f x ≤ t)).card := (Finset.mem_filter.mp ht).2
    have hstrict : (X.filter (fun x => f x < t)).card < k := by
      by_contra! hh
      have hne : (X.filter (fun x => f x < t)).Nonempty := by
        rw [← Finset.card_pos]
        dsimp [k] at hh
        omega
      obtain ⟨w, hw, hwm⟩ := Finset.exists_max_image (X.filter (fun x => f x < t)) f hne
      have hwH : f w ∈ H := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨w, (Finset.mem_filter.mp hw).1, rfl⟩, hh.trans ?_⟩
        exact Finset.card_le_card fun x hx => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, hwm x hx⟩
      have hmin : t ≤ f w := Finset.min'_le H _ hwH
      exact (not_lt_of_ge hmin) (Finset.mem_filter.mp hw).2
    have hhigh : (X.card : ℝ) ≤ 2 * (X.filter (fun x => t ≤ f x)).card := by
      have he := Finset.card_filter_add_card_filter_not (s := X) (p := fun x => f x < t)
      simp only [not_lt] at he
      have hc : X.card ≤ 2 * (X.filter (fun x => t ≤ f x)).card := by dsimp [k] at hstrict; omega
      exact_mod_cast hc
    have hlow' : (X.card : ℝ) ≤ 2 * (X.filter (fun x => f x ≤ t)).card := by
      exact_mod_cast (show X.card ≤ 2 * (X.filter (fun x => f x ≤ t)).card by dsimp [k] at hlow; omega)
    by_cases hy : Y.card ≤ 2 * (Y.filter (fun y => t ≤ f y)).card
    · refine ⟨X.filter (fun x => f x ≤ t), Finset.filter_subset _ _,
        Y.filter (fun y => t ≤ f y), Finset.filter_subset _ _, hlow', by exact_mod_cast hy,
        Or.inl ?_⟩
      intro x hx y hy
      exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2
    · have he := Finset.card_filter_add_card_filter_not (s := Y) (p := fun y => t ≤ f y)
      simp only [not_le] at he
      have hy' : Y.card ≤ 2 * (Y.filter (fun y => f y < t)).card := by omega
      refine ⟨X.filter (fun x => t ≤ f x), Finset.filter_subset _ _,
        Y.filter (fun y => f y < t), Finset.filter_subset _ _, hhigh, by exact_mod_cast hy',
        Or.inr ?_⟩
      intro x hx y hy
      exact ((Finset.mem_filter.mp hy).2.le).trans (Finset.mem_filter.mp hx).2
  · have he : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX
    refine ⟨X, Finset.Subset.refl _, Y, Finset.Subset.refl _, ?_, ?_, Or.inl ?_⟩
    · simp [he]
    · have : (0 : ℝ) ≤ Y.card := by positivity
      linarith
    · simp [he]

private lemma simultaneous_separation {V I : Type*} (F : I → V → ℤ)
    (L : Finset I) (X Y : Finset V) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y,
      (X.card : ℝ) ≤ (2 : ℝ) ^ L.card * X'.card ∧
      (Y.card : ℝ) ≤ (2 : ℝ) ^ L.card * Y'.card ∧
      ∀ i ∈ L, ((∀ x ∈ X', ∀ y ∈ Y', F i x ≤ F i y) ∨
        (∀ x ∈ X', ∀ y ∈ Y', F i y ≤ F i x)) := by
  classical
  induction L using Finset.induction_on generalizing X Y with
  | empty => exact ⟨X, Finset.Subset.refl _, Y, Finset.Subset.refl _, by simp, by simp, by simp⟩
  | @insert i L hi ih =>
    obtain ⟨X₁, hX₁, Y₁, hY₁, hcX₁, hcY₁, hsep₁⟩ := scalar_separation (F i) X Y
    obtain ⟨X₂, hX₂, Y₂, hY₂, hcX₂, hcY₂, hsep₂⟩ := ih X₁ Y₁
    refine ⟨X₂, hX₂.trans hX₁, Y₂, hY₂.trans hY₁, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hi, pow_succ]
      nlinarith
    · rw [Finset.card_insert_of_notMem hi, pow_succ]
      nlinarith
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rcases hsep₁ with h | h
        · exact Or.inl (fun x hx y hy => h x (hX₂ hx) y (hY₂ hy))
        · exact Or.inr (fun x hx y hy => h x (hX₂ hx) y (hY₂ hy))
      · exact hsep₂ j hj

private def rankForm {r b : ℕ} (i : Fin r × Fin r × Bool) (α : Fin r → Fin b) : ℤ :=
  if i.2.2 then (α i.1).val + (α i.2.1).val else (α i.1).val - (α i.2.1).val

private lemma rankLe_forms {r b : ℕ} (s : Fin r) (α β : Fin r → Fin b) :
    RankLe s α β ↔ ∀ i, rankForm (s, i, true) α ≤ rankForm (s, i, true) β ∧
      rankForm (s, i, false) α ≤ rankForm (s, i, false) β := by
  simp only [RankLe, rankForm, ↓reduceIte, Bool.false_eq_true]
  constructor
  · rintro ⟨hs, h⟩ i
    have hi := h i
    unfold Nat.dist at hi
    omega
  · intro h
    have hs := (h s).1
    refine ⟨by omega, fun i => ?_⟩
    have hi := h i
    unfold Nat.dist
    omega

private lemma oriented_cone_of_separation {r b : ℕ} (hr : 0 < r)
    (X Y : Finset (Fin r → Fin b)) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hsep : ∀ j : Fin r × Fin r × Bool,
      (∀ α ∈ X, ∀ β ∈ Y, rankForm j α ≤ rankForm j β) ∨
      (∀ α ∈ X, ∀ β ∈ Y, rankForm j β ≤ rankForm j α)) :
    ∃ s, (∀ α ∈ X, ∀ β ∈ Y, RankLe s α β) ∨
      (∀ α ∈ X, ∀ β ∈ Y, RankLe s β α) := by
  classical
  let I := Fin r × Fin r × Bool
  let varying : Finset I := Finset.univ.filter (fun j =>
    ∃ α ∈ X, ∃ β ∈ Y, rankForm j α ≠ rankForm j β)
  let α₀ := hX.choose
  let β₀ := hY.choose
  have hα₀ : α₀ ∈ X := hX.choose_spec
  have hβ₀ : β₀ ∈ Y := hY.choose_spec
  let pickX : I → (Fin r → Fin b) := fun j =>
    if hj : j ∈ varying then (Finset.mem_filter.mp hj).2.choose else α₀
  let pickY : I → (Fin r → Fin b) := fun j =>
    if hj : j ∈ varying then (Finset.mem_filter.mp hj).2.choose_spec.2.choose else β₀
  have hpickX : ∀ j, pickX j ∈ X := by
    intro j
    dsimp [pickX]
    split_ifs with hj
    · exact (Finset.mem_filter.mp hj).2.choose_spec.1
    · exact hα₀
  have hpickY : ∀ j, pickY j ∈ Y := by
    intro j
    dsimp [pickY]
    split_ifs with hj
    · exact (Finset.mem_filter.mp hj).2.choose_spec.2.choose_spec.1
    · exact hβ₀
  have hnepick : ∀ j ∈ varying, rankForm j (pickX j) ≠ rankForm j (pickY j) := by
    intro j hj
    simpa [pickX, pickY, hj] using
      (Finset.mem_filter.mp hj).2.choose_spec.2.choose_spec.2
  let A : Fin r → ℤ := fun i => ∑ j : I, ((pickX j i).val : ℤ)
  let B : Fin r → ℤ := fun i => ∑ j : I, ((pickY j i).val : ℤ)
  let d : Fin r → ℤ := fun i => B i - A i
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
    (fun i => |d i|) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hsign (j : I) (hh : ∑ i : I, rankForm j (pickX i) ≤
      ∑ i : I, rankForm j (pickY i)) :
      ∀ α ∈ X, ∀ β ∈ Y, rankForm j α ≤ rankForm j β := by
    rcases hsep j with h | h
    · exact h
    · by_cases hv : j ∈ varying
      · have hstrict : (∑ i : I, rankForm j (pickY i)) <
            ∑ i : I, rankForm j (pickX i) := by
          apply Finset.sum_lt_sum
          · intro i _
            exact h _ (hpickX i) _ (hpickY i)
          · exact ⟨j, Finset.mem_univ _, lt_of_le_of_ne
              (h _ (hpickX j) _ (hpickY j)) (hnepick j hv).symm⟩
        omega
      · intro α hα β hβ
        have hh : rankForm j α = rankForm j β := by
          by_contra hne
          apply hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, α, hα, β, hβ, hne⟩
        exact hh.le
  have hsign' (j : I) (hh : ∑ i : I, rankForm j (pickY i) ≤
      ∑ i : I, rankForm j (pickX i)) :
      ∀ α ∈ X, ∀ β ∈ Y, rankForm j β ≤ rankForm j α := by
    rcases hsep j with h | h
    · by_cases hv : j ∈ varying
      · have hstrict : (∑ i : I, rankForm j (pickX i)) <
            ∑ i : I, rankForm j (pickY i) := by
          apply Finset.sum_lt_sum
          · intro i _
            exact h _ (hpickX i) _ (hpickY i)
          · exact ⟨j, Finset.mem_univ _, lt_of_le_of_ne
              (h _ (hpickX j) _ (hpickY j)) (hnepick j hv)⟩
        omega
      · intro α hα β hβ
        have hh : rankForm j α = rankForm j β := by
          by_contra hne
          apply hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, α, hα, β, hβ, hne⟩
        exact hh.ge
    · exact h
  have hforms (i : Fin r) :
      (∑ j : I, rankForm (s, i, true) (pickY j)) -
        (∑ j : I, rankForm (s, i, true) (pickX j)) = d s + d i ∧
      (∑ j : I, rankForm (s, i, false) (pickY j)) -
        (∑ j : I, rankForm (s, i, false) (pickX j)) = d s - d i := by
    simp only [rankForm, ↓reduceIte, Bool.false_eq_true, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, d, A, B]
    constructor <;> ring
  refine ⟨s, ?_⟩
  by_cases hds : 0 ≤ d s
  · left
    intro α hα β hβ
    rw [rankLe_forms]
    intro i
    have hi : |d i| ≤ d s := by simpa [abs_of_nonneg hds] using hs i (Finset.mem_univ _)
    have hi' := abs_le.mp hi
    refine ⟨hsign (s, i, true) ?_ α hα β hβ, hsign (s, i, false) ?_ α hα β hβ⟩ <;>
      have hh := hforms i <;> omega
  · right
    intro α hα β hβ
    rw [rankLe_forms]
    intro i
    have hi : |d i| ≤ -d s := by simpa [abs_of_neg (lt_of_not_ge hds)] using hs i (Finset.mem_univ _)
    have hi' := abs_le.mp hi
    refine ⟨hsign' (s, i, true) ?_ α hα β hβ, hsign' (s, i, false) ?_ α hα β hβ⟩ <;>
      have hh := hforms i <;> omega

private lemma rank_pair_count {r b : ℕ} (s : Fin r) (X Y : Finset (Fin r → Fin b))
    (h : ∀ α ∈ X, ∀ β ∈ Y, RankLe s α β) (k : ℕ) :
    ((X ×ˢ Y).filter (fun q => rankDistance q.1 q.2 = k)).card ≤ (4 * k + 1) ^ (2 * r) := by
  classical
  let L := (X ×ˢ Y).filter (fun q => rankDistance q.1 q.2 = k)
  by_cases hL : L.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hL
    have hq₀' := Finset.mem_filter.mp hq₀
    have h₀ := h q₀.1 (Finset.mem_product.mp hq₀'.1).1 q₀.2 (Finset.mem_product.mp hq₀'.1).2
    have hd₀ : (q₀.2 s).val - (q₀.1 s).val = k := by
      rw [← rankLe_distance s h₀]
      exact hq₀'.2
    have hloc : ∀ q ∈ L, ∀ i,
        Nat.dist (q.1 i).val (q₀.2 i).val ≤ 2 * k ∧
        Nat.dist (q.2 i).val (q₀.1 i).val ≤ 2 * k := by
      intro q hq i
      have hq' := Finset.mem_filter.mp hq
      have hqxy := Finset.mem_product.mp hq'.1
      have hq₀xy := Finset.mem_product.mp hq₀'.1
      have hqord := h q.1 hqxy.1 q.2 hqxy.2
      have ha := h q.1 hqxy.1 q₀.2 hq₀xy.2
      have hb := h q₀.1 hq₀xy.1 q.2 hqxy.2
      have hdk : (q.2 s).val - (q.1 s).val = k := by
        rw [← rankLe_distance s hqord]
        exact hq'.2
      have h1 := ha.1
      have h2 := hb.1
      have h3 := hqord.1
      have h4 := h₀.1
      have hai := ha.2 i
      have hbi := hb.2 i
      rw [Nat.dist_comm (q.2 i).val (q₀.1 i).val]
      constructor <;> omega
    let enc : L → (Fin r → Fin (4 * k + 1)) × (Fin r → Fin (4 * k + 1)) := fun q =>
      (fun i => ⟨(q.1.1 i).val + 2 * k - (q₀.2 i).val, by
        have hh := (hloc q.1 q.2 i).1
        unfold Nat.dist at hh
        omega⟩,
       fun i => ⟨(q.1.2 i).val + 2 * k - (q₀.1 i).val, by
        have hh := (hloc q.1 q.2 i).2
        unfold Nat.dist at hh
        omega⟩)
    have hinj : Function.Injective enc := by
      intro q q' he
      apply Subtype.ext
      apply Prod.ext
      · funext i
        apply Fin.ext
        have hh := congrArg (fun z => ((z.1 : Fin r → Fin (4 * k + 1)) i).val) he
        have h1 := (hloc q.1 q.2 i).1
        have h2 := (hloc q'.1 q'.2 i).1
        dsimp [enc] at hh
        unfold Nat.dist at h1 h2
        omega
      · funext i
        apply Fin.ext
        have hh := congrArg (fun z => ((z.2 : Fin r → Fin (4 * k + 1)) i).val) he
        have h1 := (hloc q.1 q.2 i).2
        have h2 := (hloc q'.1 q'.2 i).2
        dsimp [enc] at hh
        unfold Nat.dist at h1 h2
        omega
    have hc := Fintype.card_le_of_injective enc hinj
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      pow_mul, pow_two, mul_pow] using hc
  · have he : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
    change L.card ≤ _
    simp [he]

private def seriesBound (r : ℕ) : ℝ :=
  ∑' k : ℕ, (9 / 10 : ℝ) ^ k * (4 * (k : ℝ) + 1) ^ (2 * r)

private lemma series_summable (r : ℕ) :
    Summable (fun k : ℕ => (9 / 10 : ℝ) ^ k * (4 * (k : ℝ) + 1) ^ (2 * r)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (2 * r)
    (by norm_num : ‖(9 / 10 : ℝ)‖ < 1)
  have hshift := (summable_nat_add_iff 1).mpr h
  have hmajor : Summable (fun k : ℕ =>
      (4 : ℝ) ^ (2 * r) * (((k : ℝ) + 1) ^ (2 * r) * (9 / 10 : ℝ) ^ k)) := by
    convert (hshift.mul_right (10 / 9 : ℝ)).mul_left ((4 : ℝ) ^ (2 * r)) using 1
    funext k
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  apply hmajor.of_nonneg_of_le (fun _ => by positivity)
  intro k
  calc
    _ ≤ (9 / 10 : ℝ) ^ k * (4 * ((k : ℝ) + 1)) ^ (2 * r) := by gcongr; linarith
    _ = _ := by rw [mul_pow]; ring

private lemma seriesBound_ge_one (r : ℕ) : 1 ≤ seriesBound r := by
  have h := (series_summable r).le_tsum 0 (fun _ _ => by positivity)
  simpa [seriesBound] using h

private def cell {V : Type*} {r b a : ℕ} (f : V → (Fin r → Fin b) × Fin a)
    (X : Finset V) (α : Fin r → Fin b) : Finset V := by
  classical
  exact X.filter (fun x => (f x).1 = α)

private lemma cell_mem {V : Type*} {r b a : ℕ} (f : V → (Fin r → Fin b) × Fin a)
    (X : Finset V) (α : Fin r → Fin b) (x : V) :
    x ∈ cell f X α ↔ x ∈ X ∧ (f x).1 = α := by
  classical
  simp [cell]

private lemma cell_label_card {V : Type*} {r b a : ℕ} (f : V → (Fin r → Fin b) × Fin a)
    (hf : Function.Injective f) (X : Finset V) (α : Fin r → Fin b) :
    ((cell f X α).image (fun x => (f x).2)).card = (cell f X α).card := by
  classical
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  apply hf
  exact Prod.ext (((cell_mem f X α x).mp hx).2.trans
    (((cell_mem f X α y).mp hy).2.symm)) he

private lemma cell_card_le {V : Type*} {r b a : ℕ} (f : V → (Fin r → Fin b) × Fin a)
    (hf : Function.Injective f) (X : Finset V) (α : Fin r → Fin b) :
    (cell f X α).card ≤ a := by
  rw [← cell_label_card f hf X α]
  simpa using Finset.card_le_univ ((cell f X α).image (fun x => (f x).2))

private lemma cell_pair_bound {V : Type*} {r b a : ℕ} (hr : 0 < r)
    (p : Fin 32 → Equiv.Perm (Fin a))
    (hp : ∀ S : Finset (Fin a), 0 < S.card → 2 * S.card ≤ a →
      3 * S.card < 2 * (S ∪ Finset.univ.biUnion (fun i => S.image (p i))).card)
    (f : V → (Fin r → Fin b) × Fin a) (hf : Function.Injective f)
    (X Y : Finset V) (hno : ∀ x ∈ X, ∀ y ∈ Y,
      ¬(graphOfOrders (gridOrder p f hf)).Adj x y) (α β : Fin r → Fin b) :
    ((cell f X α).card : ℝ) * (cell f Y β).card ≤
      2 * (a : ℝ) ^ 2 * (9 / 10 : ℝ) ^ rankDistance α β := by
  classical
  by_cases he : α = β
  · subst β
    rw [rankDistance_self, pow_zero, mul_one]
    have hx : ((cell f X α).card : ℝ) ≤ a := by exact_mod_cast cell_card_le f hf X α
    have hy : ((cell f Y α).card : ℝ) ≤ a := by exact_mod_cast cell_card_le f hf Y α
    have hh := mul_le_mul hx hy (by positivity : (0 : ℝ) ≤ (cell f Y α).card)
      (by positivity : (0 : ℝ) ≤ a)
    nlinarith [sq_nonneg (a : ℝ)]
  · have hreach : ∀ x ∈ (cell f X α).image (fun x => (f x).2),
        ∀ y ∈ (cell f Y β).image (fun x => (f x).2), ¬Reach p (rankDistance α β) x y := by
      intro u hu v hv hh
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
      have hx' := (cell_mem f X α x).mp hx
      have hy' := (cell_mem f Y β y).mp hy
      apply hno x hx'.1 y hy'.1
      apply grid_reach_adj hr p f hf
      · simpa [hx'.2, hy'.2] using he
      · simpa [hx'.2, hy'.2] using hh
    have hh := expander_pair_bound p hp ((cell f X α).image (fun x => (f x).2))
      ((cell f Y β).image (fun x => (f x).2)) (rankDistance α β) hreach
    simpa only [cell_label_card f hf] using hh

private lemma separated_pair_bound {V : Type*} {r b a : ℕ} (hr : 0 < r) (hb : 0 < b)
    (p : Fin 32 → Equiv.Perm (Fin a))
    (hp : ∀ S : Finset (Fin a), 0 < S.card → 2 * S.card ≤ a →
      3 * S.card < 2 * (S ∪ Finset.univ.biUnion (fun i => S.image (p i))).card)
    (f : V → (Fin r → Fin b) × Fin a) (hf : Function.Injective f)
    (X Y : Finset V) (s : Fin r)
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, RankLe s (f x).1 (f y).1)
    (hno : ∀ x ∈ X, ∀ y ∈ Y, ¬(graphOfOrders (gridOrder p f hf)).Adj x y) :
    (X.card : ℝ) * Y.card ≤ 2 * seriesBound r * (a : ℝ) ^ 2 := by
  classical
  let A := X.image (fun x => (f x).1)
  let B := Y.image (fun x => (f x).1)
  let w : (Fin r → Fin b) × (Fin r → Fin b) → ℝ :=
    fun q => ((cell f X q.1).card : ℝ) * (cell f Y q.2).card
  have hsA : X.card = ∑ α ∈ A, (cell f X α).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have hsB : Y.card = ∑ β ∈ B, (cell f Y β).card :=
    Finset.card_eq_sum_card_fiberwise (fun y hy => Finset.mem_image.mpr ⟨y, hy, rfl⟩)
  have hs : (X.card : ℝ) * Y.card = ∑ q ∈ A ×ˢ B, w q := by
    rw [hsA, hsB, Nat.cast_sum, Nat.cast_sum, Finset.sum_mul_sum, Finset.sum_product]
  have hAB : ∀ α ∈ A, ∀ β ∈ B, RankLe s α β := by
    intro α hα β hβ
    rcases Finset.mem_image.mp hα with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hβ with ⟨y, hy, rfl⟩
    exact hsep x hx y hy
  have hpart : ∑ q ∈ A ×ˢ B, w q =
      ∑ k ∈ Finset.range b, ∑ q ∈ (A ×ˢ B).filter (fun q => rankDistance q.1 q.2 = k), w q := by
    exact (Finset.sum_fiberwise_of_maps_to
      (fun q _ => Finset.mem_range.mpr (rankDistance_lt hb q.1 q.2)) w).symm
  have hlevel (k : ℕ) :
      (∑ q ∈ (A ×ˢ B).filter (fun q => rankDistance q.1 q.2 = k), w q) ≤
        2 * (a : ℝ) ^ 2 * ((9 / 10 : ℝ) ^ k * (4 * (k : ℝ) + 1) ^ (2 * r)) := by
    let L := (A ×ˢ B).filter (fun q => rankDistance q.1 q.2 = k)
    have hw : ∀ q ∈ L, w q ≤ 2 * (a : ℝ) ^ 2 * (9 / 10 : ℝ) ^ k := by
      intro q hq
      have hh := cell_pair_bound hr p hp f hf X Y hno q.1 q.2
      simpa only [(Finset.mem_filter.mp hq).2] using hh
    have hc : (L.card : ℝ) ≤ (4 * (k : ℝ) + 1) ^ (2 * r) := by
      exact_mod_cast rank_pair_count s A B hAB k
    calc
      _ ≤ ∑ _q ∈ L, 2 * (a : ℝ) ^ 2 * (9 / 10 : ℝ) ^ k := Finset.sum_le_sum hw
      _ = (L.card : ℝ) * (2 * (a : ℝ) ^ 2 * (9 / 10 : ℝ) ^ k) := by simp
      _ ≤ (4 * (k : ℝ) + 1) ^ (2 * r) * (2 * (a : ℝ) ^ 2 * (9 / 10 : ℝ) ^ k) := by gcongr
      _ = _ := by ring
  rw [hs, hpart]
  calc
    _ ≤ ∑ k ∈ Finset.range b,
        2 * (a : ℝ) ^ 2 * ((9 / 10 : ℝ) ^ k * (4 * (k : ℝ) + 1) ^ (2 * r)) :=
      Finset.sum_le_sum fun k _ => hlevel k
    _ = 2 * (a : ℝ) ^ 2 *
        (∑ k ∈ Finset.range b, (9 / 10 : ℝ) ^ k * (4 * (k : ℝ) + 1) ^ (2 * r)) := by rw [Finset.mul_sum]
    _ ≤ 2 * (a : ℝ) ^ 2 * seriesBound r := by
      gcongr
      exact (series_summable r).sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := by ring

private def gridCoefficient (r : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * (r * r * 2)) * (2 * seriesBound r) + 1

private lemma gridCoefficient_pos (r : ℕ) : 0 < gridCoefficient r := by
  have h := seriesBound_ge_one r
  unfold gridCoefficient
  positivity

private lemma grid_empty_pair_bound {V : Type*} {r b a : ℕ}
    (hr : 0 < r) (hb : 0 < b)
    (p : Fin 32 → Equiv.Perm (Fin a))
    (hp : ∀ S : Finset (Fin a), 0 < S.card → 2 * S.card ≤ a →
      3 * S.card < 2 * (S ∪ Finset.univ.biUnion (fun i => S.image (p i))).card)
    (f : V → (Fin r → Fin b) × Fin a) (hf : Function.Injective f)
    (X Y : Finset V)
    (hno : ∀ x ∈ X, ∀ y ∈ Y, ¬(graphOfOrders (gridOrder p f hf)).Adj x y) :
    (X.card : ℝ) * Y.card ≤ (gridCoefficient r * a) ^ 2 := by
  classical
  let I := Fin r × Fin r × Bool
  obtain ⟨X', hX', Y', hY', hcX, hcY, hsep⟩ := simultaneous_separation
    (fun i : I => fun x : V => rankForm i (f x).1) Finset.univ X Y
  have hI : (Finset.univ : Finset I).card = r * r * 2 := by
    simp [I, mul_assoc]
  rw [hI] at hcX hcY
  have hprod : (X'.card : ℝ) * Y'.card ≤ 2 * seriesBound r * (a : ℝ) ^ 2 := by
    by_cases hx : X'.Nonempty
    · by_cases hy : Y'.Nonempty
      · let A := X'.image (fun x => (f x).1)
        let B := Y'.image (fun x => (f x).1)
        have hs : ∀ j : I, (∀ α ∈ A, ∀ β ∈ B, rankForm j α ≤ rankForm j β) ∨
            (∀ α ∈ A, ∀ β ∈ B, rankForm j β ≤ rankForm j α) := by
          intro j
          rcases hsep j (Finset.mem_univ _) with hj | hj
          · left
            intro α hα β hβ
            rcases Finset.mem_image.mp hα with ⟨x, hx, rfl⟩
            rcases Finset.mem_image.mp hβ with ⟨y, hy, rfl⟩
            exact hj x hx y hy
          · right
            intro α hα β hβ
            rcases Finset.mem_image.mp hα with ⟨x, hx, rfl⟩
            rcases Finset.mem_image.mp hβ with ⟨y, hy, rfl⟩
            exact hj x hx y hy
        obtain ⟨s, hs | hs⟩ := oriented_cone_of_separation hr A B
          (hx.image _) (hy.image _) hs
        · exact separated_pair_bound hr hb p hp f hf X' Y' s
            (fun x hx y hy => hs _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
              _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
            (fun x hx y hy => hno x (hX' hx) y (hY' hy))
        · have hh := separated_pair_bound hr hb p hp f hf Y' X' s
            (fun y hy x hx => hs _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
              _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
            (fun y hy x hx hxy => hno x (hX' hx) y (hY' hy) hxy.symm)
          simpa only [mul_comm] using hh
      · rw [Finset.not_nonempty_iff_eq_empty.mp hy, Finset.card_empty, Nat.cast_zero, mul_zero]
        have hd := seriesBound_ge_one r
        positivity
    · rw [Finset.not_nonempty_iff_eq_empty.mp hx, Finset.card_empty, Nat.cast_zero, zero_mul]
      have hd := seriesBound_ge_one r
      positivity
  let M : ℝ := (2 : ℝ) ^ (r * r * 2)
  let K : ℝ := M ^ 2 * (2 * seriesBound r)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hK : 0 ≤ K := by
    have hd := seriesBound_ge_one r
    dsimp [K]
    positivity
  have hbound : (X.card : ℝ) * Y.card ≤ K * (a : ℝ) ^ 2 := by
    have hh := mul_le_mul hcX hcY (show (0 : ℝ) ≤ Y.card by positivity)
      (show (0 : ℝ) ≤ (2 : ℝ) ^ (r * r * 2) * X'.card by positivity)
    calc
      _ ≤ M ^ 2 * ((X'.card : ℝ) * Y'.card) := by dsimp [M]; nlinarith only [hh]
      _ ≤ M ^ 2 * (2 * seriesBound r * (a : ℝ) ^ 2) := by gcongr
      _ = _ := by dsimp [K]; ring
  have heq : gridCoefficient r = K + 1 := by
    simp only [gridCoefficient, K, M, ← pow_mul]
    rw [Nat.mul_comm (r * r * 2) 2]
  rw [heq]
  have hcoeff : K ≤ (K + 1) ^ 2 := by nlinarith [sq_nonneg K]
  rw [mul_pow]
  exact hbound.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (a : ℝ)))

private lemma grid_degree_bound {V : Type*} [Finite V] {r b a : ℕ}
    (hb : 0 < b) (p : Fin 32 → Equiv.Perm (Fin a))
    (f : V → (Fin r → Fin b) × Fin a) (hf : Function.Injective f) (x : V) :
    let G := graphOfOrders (gridOrder p f hf)
    Nat.card (G.neighborSet x) ≤ b ^ r * 65 ^ b := by
  classical
  let := Fintype.ofFinite V
  dsimp only
  let G := graphOfOrders (gridOrder p f hf)
  let S := G.neighborFinset x
  have hsub : S.image f ⊆ (Finset.univ : Finset (Fin r → Fin b)) ×ˢ
      ball p b {(f x).2} := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
    have hr := grid_adj_reach p f hf ((G.mem_neighborFinset x z).mp hz)
    exact (mem_ball p b {(f x).2} (f z).2).mpr
      ⟨(f x).2, Finset.mem_singleton_self _, reach_mono p (rankDistance_lt hb _ _).le hr⟩
  have hc : S.card ≤ b ^ r * 65 ^ b := by
    calc
      _ = (S.image f).card := (Finset.card_image_of_injective S hf).symm
      _ ≤ (((Finset.univ : Finset (Fin r → Fin b)) ×ˢ ball p b {(f x).2})).card :=
        Finset.card_le_card hsub
      _ = b ^ r * (ball p b {(f x).2}).card := by simp
      _ ≤ b ^ r * 65 ^ b := by
        gcongr
        simpa using ball_card_le p b {(f x).2}
  change Nat.card (G.neighborSet x) ≤ _
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  exact hc

private lemma grid_edges_bound {n r b a : ℕ} (hb : 0 < b)
    (p : Fin 32 → Equiv.Perm (Fin a))
    (f : Fin n → (Fin r → Fin b) × Fin a) (hf : Function.Injective f) :
    (Nat.card (graphOfOrders (gridOrder p f hf)).edgeSet : ℝ) ≤
      (n : ℝ) * (b : ℝ) ^ r * (65 : ℝ) ^ b := by
  classical
  let G := graphOfOrders (gridOrder p f hf)
  have hd (x : Fin n) : G.degree x ≤ b ^ r * 65 ^ b := by
    have hh := grid_degree_bound hb p f hf x
    change Nat.card (G.neighborSet x) ≤ _ at hh
    rwa [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree] at hh
  have hs : 2 * G.edgeFinset.card ≤ n * (b ^ r * 65 ^ b) := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      _ ≤ ∑ _x : Fin n, b ^ r * 65 ^ b := Finset.sum_le_sum fun x _ => hd x
      _ = _ := by simp
  have hc : G.edgeFinset.card ≤ n * (b ^ r * 65 ^ b) := by omega
  have he : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card]
    exact (Set.toFinset_card _).symm
  rw [show (graphOfOrders (gridOrder p f hf)).edgeSet = G.edgeSet from rfl, he]
  exact_mod_cast (show G.edgeFinset.card ≤ n * b ^ r * 65 ^ b by simpa [mul_assoc] using hc)

private lemma log_power_eventually (r : ℕ) (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, (t * Real.log n) ^ r ≤ (n : ℝ) ^ δ := by
  have h := ((isLittleO_log_rpow_rpow_atTop (r : ℝ) hδ).const_mul_left (t ^ r)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventuallyLE, Filter.eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  change ‖t ^ r * Real.log (n : ℝ) ^ (r : ℝ)‖ ≤ ‖(n : ℝ) ^ δ‖ at hn
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hn
  simpa only [mul_pow] using hn

private lemma parameters_eventually (ε : ℝ) (hε : 0 < ε) (r : ℕ) :
    let t := ε / (2 * Real.log 65)
    ∀ᶠ n : ℕ in Filter.atTop,
      2 ≤ n ∧ 2 ≤ t * Real.log n ∧
      (t * Real.log n) ^ r ≤ (n : ℝ) ^ (ε / 2) ∧
      (t * Real.log n) ^ r ≤ (n : ℝ) := by
  dsimp only
  let t := ε / (2 * Real.log 65)
  have ht : 0 < t := div_pos hε (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  have htend : Filter.Tendsto (fun n : ℕ => t * Real.log n) Filter.atTop Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos ht).mpr
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hp := log_power_eventually r t 1 ht.le (by norm_num)
  simp only [Real.rpow_one] at hp
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), htend.eventually_ge_atTop 2,
    log_power_eventually r t (ε / 2) ht.le (by linarith), hp]
    with n hn ht' hpow hn'
  exact ⟨hn, ht', hpow, hn'⟩

private lemma degree_scale_bound {ε : ℝ} (hε : 0 < ε) {n r b : ℕ}
    (hn : 2 ≤ n) (hb : (b : ℝ) ≤ ε / (2 * Real.log 65) * Real.log n)
    (hpoly : (ε / (2 * Real.log 65) * Real.log n) ^ r ≤ (n : ℝ) ^ (ε / 2)) :
    (n : ℝ) * (b : ℝ) ^ r * (65 : ℝ) ^ b ≤ (n : ℝ) ^ (1 + ε) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < Real.log 65 := Real.log_pos (by norm_num)
  have hbpow : (b : ℝ) ^ r ≤ (n : ℝ) ^ (ε / 2) :=
    (pow_le_pow_left₀ (by positivity) hb r).trans hpoly
  have hexp : (65 : ℝ) ^ b ≤ (n : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 65),
      Real.rpow_def_of_pos hn0]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hb hl.le
    have he : Real.log 65 * (ε / (2 * Real.log 65) * Real.log n) =
        Real.log n * (ε / 2) := by field_simp
    rwa [he] at hh
  calc
    _ ≤ (n : ℝ) * ((n : ℝ) ^ (ε / 2)) * ((n : ℝ) ^ (ε / 2)) := by gcongr
    _ = (n : ℝ) ^ (1 + ε) := by
      rw [Real.rpow_add hn0, Real.rpow_one]
      have he : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
        rw [← Real.rpow_add hn0]
        congr 1
        ring
      rw [mul_assoc, he]

private lemma grid_rounding {n r : ℕ} {t : ℝ} (ht : 0 < t)
    (hn : 2 ≤ n) (hsize : 2 ≤ t * Real.log n)
    (hpoly : (t * Real.log n) ^ r ≤ (n : ℝ)) :
    let b := ⌊t * Real.log n⌋₊
    let a := n / b ^ r + 1
    0 < b ∧ 0 < a ∧ n ≤ b ^ r * a ∧
      (a : ℝ) ≤ (2 * (2 / t) ^ r) * (n : ℝ) / (Real.log n) ^ r := by
  dsimp only
  let b := ⌊t * Real.log n⌋₊
  let a := n / b ^ r + 1
  have hb : 0 < b := Nat.floor_pos.mpr (by linarith)
  have ha : 0 < a := Nat.succ_pos _
  have hbpow : 0 < b ^ r := pow_pos hb r
  have hfloor : (b : ℝ) ≤ t * Real.log n := Nat.floor_le (by linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hbp : b ^ r ≤ n := by
    have hh := (pow_le_pow_left₀ (by positivity) hfloor r).trans hpoly
    exact_mod_cast hh
  have hcover : n ≤ b ^ r * a := by
    have he := Nat.mod_add_div n (b ^ r)
    have hh := Nat.mod_lt n hbpow
    dsimp [a]
    nlinarith
  have hratio : (a : ℝ) ≤ 2 * (n : ℝ) / (b : ℝ) ^ r := by
    have hdiv : (n / b ^ r : ℕ) * b ^ r ≤ n := Nat.div_mul_le_self _ _
    have hdiv' : ((n / b ^ r : ℕ) : ℝ) * (b : ℝ) ^ r ≤ n := by exact_mod_cast hdiv
    have hbp' : (b : ℝ) ^ r ≤ n := by exact_mod_cast hbp
    apply (le_div_iff₀ (by exact_mod_cast hbpow : (0 : ℝ) < (b : ℝ) ^ r)).mpr
    dsimp [a]
    push_cast
    nlinarith
  have hlower : (t / 2) * Real.log n ≤ (b : ℝ) := by
    have hh := Nat.lt_floor_add_one (t * Real.log n)
    change t * Real.log n < (b : ℝ) + 1 at hh
    nlinarith
  have hlowerpow : ((t / 2) * Real.log n) ^ r ≤ (b : ℝ) ^ r :=
    pow_le_pow_left₀ (by positivity) hlower r
  refine ⟨hb, ha, hcover, hratio.trans ?_⟩
  calc
    2 * (n : ℝ) / (b : ℝ) ^ r ≤ 2 * (n : ℝ) / (((t / 2) * Real.log n) ^ r) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlowerpow
    _ = (2 * (2 / t) ^ r) * (n : ℝ) / (Real.log n) ^ r := by
      rw [mul_pow, div_pow, div_pow]
      field_simp

/-- For each `ε > 0` and `r > 0`, there is a constant `c > 0` such that every sufficiently
large `n` admits a union of `r` comparability graphs on `Fin n` with at most `n^(1+ε)` edges.
Any two vertex sets each of cardinality at least `c * n / (log n)^r` have an edge between
them, even when they overlap or have different sizes. The disjoint, equal-size case is
Korándi and Tomon's Theorem 8. -/
public theorem exists_sparse_union_of_comparability_graphs
    (ε : ℝ) (hε : 0 < ε) (r : ℕ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ G : SimpleGraph (Fin n), G.IsUnionOfComparabilityGraphs r ∧
        (Nat.card G.edgeSet : ℝ) ≤ (n : ℝ) ^ (1 + ε) ∧
        ∀ X Y : Finset (Fin n),
          c * (n : ℝ) / (Real.log n) ^ r ≤ (X.card : ℝ) →
          c * (n : ℝ) / (Real.log n) ^ r ≤ (Y.card : ℝ) →
          ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y := by
  classical
  let t := ε / (2 * Real.log 65)
  have ht : 0 < t := div_pos hε (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  let c := (gridCoefficient r + 1) * (2 * (2 / t) ^ r)
  have hc : 0 < c := by
    have h := gridCoefficient_pos r
    dsimp [c]
    positivity
  refine ⟨c, hc, ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (parameters_eventually ε hε r)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn2, hsize, hpoly, hlinear⟩ := hN n hn
  let b := ⌊t * Real.log n⌋₊
  let a := n / b ^ r + 1
  obtain ⟨hb, ha, hcover, habound⟩ := grid_rounding (r := r) ht hn2 hsize hlinear
  change 0 < b at hb
  change 0 < a at ha
  change n ≤ b ^ r * a at hcover
  change (a : ℝ) ≤ (2 * (2 / t) ^ r) * (n : ℝ) / (Real.log n) ^ r at habound
  obtain ⟨p, hp⟩ := exists_expanding_permutations a ha
  have hfcard : Fintype.card (Fin n) ≤ Fintype.card ((Fin r → Fin b) × Fin a) := by
    simpa using hcover
  let f := Classical.choice (Function.Embedding.nonempty_of_card_le hfcard)
  let G := graphOfOrders (gridOrder p f f.injective)
  refine ⟨G, ⟨gridOrder p f f.injective, rfl⟩, ?_, ?_⟩
  · exact (grid_edges_bound hb p f f.injective).trans
      (degree_scale_bound hε hn2 (Nat.floor_le (by linarith)) hpoly)
  · intro X Y hlargeX hlargeY
    by_contra! hno
    have hsmall := grid_empty_pair_bound hr hb p hp f f.injective X Y hno
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hscale : 0 < (2 * (2 / t) ^ r) * (n : ℝ) / (Real.log n) ^ r := by positivity
    have hmul := mul_le_mul_of_nonneg_left habound (gridCoefficient_pos r).le
    have he : c * (n : ℝ) / (Real.log n) ^ r =
        (gridCoefficient r + 1) * ((2 * (2 / t) ^ r) * (n : ℝ) / (Real.log n) ^ r) := by
      dsimp [c]
      ring
    have hlt : gridCoefficient r * (a : ℝ) < c * (n : ℝ) / (Real.log n) ^ r := by
      rw [he]
      linarith only [hmul, hscale]
    apply (not_lt_of_ge hsmall)
    calc
      (gridCoefficient r * (a : ℝ)) ^ 2 =
          (gridCoefficient r * (a : ℝ)) * (gridCoefficient r * (a : ℝ)) := pow_two _
      _ < (X.card : ℝ) * (gridCoefficient r * (a : ℝ)) :=
        mul_lt_mul_of_pos_right (hlt.trans_le hlargeX)
          (mul_pos (gridCoefficient_pos r) (by exact_mod_cast ha))
      _ ≤ (X.card : ℝ) * Y.card :=
        mul_le_mul_of_nonneg_left (hlt.trans_le hlargeY).le (Nat.cast_nonneg _)

end

end SimpleGraph
