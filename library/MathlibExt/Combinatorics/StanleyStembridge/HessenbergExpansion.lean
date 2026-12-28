/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.ColumnProfile
public import MathlibExt.Combinatorics.StanleyStembridge.RectangleRank
public import MathlibExt.Combinatorics.StanleyStembridge.RunHistories

/-!
# Elementary positivity for conjugate Hessenberg graphs

The growth weight of a partition is the total over column histories of that row shape. Both
the history expression and the coloring polynomial satisfy the two modular laws. They agree
on parabolic cuts, where there is a single canonical history and the graph is a disjoint union
of cliques. Uniqueness identifies them in every degree.

## References

* [T. Hikita, *A proof of the Stanley–Stembridge conjecture*
  (Corollary 1.8 and §§3–4)][hikita2026stanleyStembridge].
-/

namespace StanleyStembridge.Hessenberg

open MvPolynomial

variable {n : ℕ}

open Classical in
private noncomputable def indicator (p : Nat.Partition n) (w : Fin n → Fin n) : ℚ :=
  if HasRowShape w p then 1 else 0

open GrowthTableau (shapeWeight shapeWeight_nonneg)

private theorem coefficient_eq (e : Hessenberg n) (p : Nat.Partition n) :
    shapeWeight e p = History.observe e (indicator p) := by
  rw [shapeWeight, GrowthTableau.observe_run]
  congr 1
  funext w
  have hc (c : ℕ) : (List.ofFn (History.columns w)).count (c + 1) =
      (Finset.univ.filter fun i => (w i).val = c).card := by
    rw [List.count_ofFn (History.columns w) (c + 1)]
    simp [History.columns]
  have he : (∀ c, (List.ofFn (History.columns w)).count (c + 1) =
      (p.parts.filter (c < ·)).card) ↔ HasRowShape w p :=
    ⟨fun h c => (hc c).symm.trans (h c), fun h c => (hc c).trans (h c)⟩
  unfold GrowthTableau.rowShapeIndicator indicator
  split_ifs <;> tauto

/-- Projecting the iterated tableau growth operators onto any fixed row shape satisfies both
modular laws in every degree. -/
public theorem shapeWeight_modular (p : Nat.Partition n) :
    SatisfiesModularLaw (fun e : Hessenberg n => shapeWeight e p) := by
  simp_rw [coefficient_eq]
  apply History.observe_modular
  intro w s
  classical
  have hs := @hasRowShape_comp n w s p
  by_cases h : HasRowShape w p
  · simp [indicator, h, hs.mpr h]
  · simp [indicator, h, mt hs.mp h]

private noncomputable def term (K : Type*) [Fintype K] (p : Nat.Partition n) : MvPolynomial K ℚ :=
  (p.parts.map fun k => (k.factorial : MvPolynomial K ℚ) * esymm K ℚ k).prod

private theorem clean_parts {M : Type*} [CommMonoid M] (f : ℕ → M) (hf : f 0 = 1) (L : Multiset ℕ) :
    ((L.filter (· ≠ 0)).map f).prod = (L.map f).prod := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih => by_cases ha : a = 0 <;> simp [ha, ih, hf]

private theorem parabolic_term (e : Hessenberg n) (K : Type*) [Fintype K] :
    term K e.blockPartition =
    ∏ k : Fin n, (e.size k).factorial * esymm K ℚ (e.size k) := by
  unfold term blockPartition Nat.Partition.ofSums
  rw [clean_parts _ (by simp), Multiset.map_map]
  rfl

private theorem expansion (e : Hessenberg n) (K : Type*) [Fintype K] :
    poly K ℚ e.graph = ∑ p, C (shapeWeight e p) * term K p := by
  classical
  apply congrFun (Hessenberg.modular_unique (F := fun q => poly K ℚ q.graph)
    (H := fun q => ∑ p, C (shapeWeight q p) * term K p) ?_ ?_ ?_) e
  · intro lo mid hi ht
    exact poly_modular ht K ℚ
  · intro lo mid hi ht
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by
      rw [← add_mul, ← add_mul, ← map_add, ← map_add, shapeWeight_modular p lo mid hi ht]
  · intro q hq
    have hp (p : Nat.Partition n) : shapeWeight q p =
        if p = q.blockPartition then 1 else 0 := by
      rw [coefficient_eq, parabolic_observe hq]
      by_cases he : p = q.blockPartition
      · subst p; simp [indicator, canonical_shape hq]
      · have hn : ¬ HasRowShape q.canonicalWord p := fun h => he (h.unique (canonical_shape hq))
        simp [indicator, he, hn]
    simp [hp, parabolic_poly hq, parabolic_term, ite_mul]

/-- In any finite palette, the rational coloring polynomial of a conjugate Hessenberg graph
is a nonnegative rational combination of the elementary products for partitions of `n`. -/
public theorem exists_nonneg_expansion (e : Hessenberg n) (K : Type*) [Fintype K] :
    ∃ a : Nat.Partition n → ℚ, (∀ p, 0 ≤ a p) ∧
      poly K ℚ e.graph = ∑ p, C (a p) * (p.parts.map (esymm K ℚ)).prod := by
  let fac (p : Nat.Partition n) := (p.parts.map fun k => (k.factorial : ℚ)).prod
  refine ⟨fun p => shapeWeight e p * fac p,
    fun p => mul_nonneg (shapeWeight_nonneg ..) ?_, ?_⟩
  · change 0 ≤ (p.parts.map fun k => (k.factorial : ℚ)).prod
    induction p.parts using Multiset.induction_on with
    | empty => simp
    | cons a L ih => simpa using mul_nonneg (Nat.cast_nonneg (α := ℚ) a.factorial) ih
  · rw [expansion]
    apply Finset.sum_congr rfl
    intro p _
    simp only [term, Multiset.prod_map_mul, fac, map_mul, map_multiset_prod, Multiset.map_map,
      Function.comp_def, map_natCast, mul_assoc]

end StanleyStembridge.Hessenberg
