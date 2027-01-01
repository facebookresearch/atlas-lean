/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryNilpotentProduct.WordFiltration
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Relations for pairs with dependent linear terms

Enumerate pairs whose first entry has positive degree and whose second has degree at least two.
For pair `i` impose all products of length `100 * (i + 1)`. Their total weight decays because
`3/5 + (3/5)² < 1`.
-/

noncomputable section

namespace MathlibExt.GroupTheory.BinaryNilpotentProduct

local notation "k" => ZMod 2
local notation "P" => MonoidAlgebra k (FreeMonoid Bool)

private def len (i : ℕ) := 100 * (i + 1)
private abbrev Index := Σ i : ℕ, Fin (len i) → Bool
private def cost (s : Bool) : ℕ := if s then 2 else 1
private def degree (j : Index) := ∑ a, cost (j.2 a)

private lemma degree_ge (j : Index) : len j.1 ≤ degree j := by
  calc
    _ = ∑ _ : Fin (len j.1), 1 := by simp
    _ ≤ degree j := Finset.sum_le_sum fun a _ => by unfold cost; split <;> decide

private lemma batch (i : ℕ) :
    (∑ w : Fin (len i) → Bool, (3 / 5 : ℚ) ^ degree ⟨i, w⟩) ≤ (1 / 32 : ℚ) ^ (i + 1) := by
  have he : ∀ w : Fin (len i) → Bool,
      (3 / 5 : ℚ) ^ degree ⟨i, w⟩ = ∏ a, (3 / 5 : ℚ) ^ cost (w a) := fun w =>
    (Finset.prod_pow_eq_pow_sum Finset.univ (fun a => cost (w a)) _).symm
  simp_rw [he]
  rw [← Fintype.prod_sum (fun (_ : Fin (len i)) (s : Bool) => (3 / 5 : ℚ) ^ cost s),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.sum_bool, len, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num [cost]) _

private lemma budget (n : ℕ) : ∃ s : Finset Index, (∀ j, j ∉ s → n + 1 ≤ degree j) ∧
    (∑ j ∈ s, (3 / 5 : ℚ) ^ degree j) ≤ 1 / 10 := by
  refine ⟨(Finset.range n).sigma (fun i => (Finset.univ : Finset (Fin (len i) → Bool))), ?_, ?_⟩
  · intro j hj
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, and_true, not_lt] at hj
    exact le_trans (by unfold len; omega) (degree_ge j)
  rw [Finset.sum_sigma]
  refine le_trans (Finset.sum_le_sum fun i _ => batch i) ?_
  simp_rw [pow_succ]
  rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (1 / 32 : ℚ) ≠ 1)]
  rw [div_eq_mul_inv, show ((1 / 32 : ℚ) - 1)⁻¹ = -(32 / 31) by norm_num]
  linarith [show 0 ≤ (1 / 32 : ℚ) ^ n by positivity]

private lemma product_mem (f : Bool → P) (hf : ∀ s, f s ∈ level (cost s)) (w : List Bool) :
    (w.map f).prod ∈ level (w.map cost).sum := by
  induction w with
  | nil => simp [level]
  | cons s w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons]
    exact mul_mem_level (hf s) ih

private abbrev Pair := ↥(level 1) × ↥(level 2)

private def entry (p : Pair) (s : Bool) : P := if s then p.2 else p.1

private def relation (p : ℕ → Pair) (j : Index) : P :=
  ((List.ofFn j.2).map (entry (p j.1))).prod

private lemma relation_mem (p : ℕ → Pair) (j : Index) : relation p j ∈ level (degree j) := by
  have h : ∀ s, entry (p j.1) s ∈ level (cost s) := by
    rintro (_ | _)
    · exact (p j.1).1.property
    · exact (p j.1).2.property
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, degree, relation] using
    product_mem _ h (List.ofFn j.2)

/-- The free algebra on two generators over `𝔽₂` has a left ideal of infinite codimension
such that sufficiently long products in each pair act as zero on the quotient, provided the
entries have lower degree bounds one and two, respectively. The bound may depend on the pair. -/
public theorem exists_sparse_relations :
    ∃ I : Submodule k P, (∀ a x, x ∈ I → a * x ∈ I) ∧ ¬ Module.Finite k (P ⧸ I) ∧
      ∀ f : Bool → P, f false ∈ level 1 → f true ∈ level 2 →
        ∃ L : ℕ, ∀ w : List Bool, L ≤ w.length → ∀ x : P, (w.map f).prod * x ∈ I := by
  have : Countable (FreeMonoid Bool) := Countable.of_equiv _ FreeMonoid.toListEquiv.symm
  obtain ⟨p, hp⟩ := exists_surjective_nat Pair
  have hd (j : Index) : 2 ≤ degree j := le_trans (by unfold len; omega) (degree_ge j)
  obtain ⟨I, hl, hr, hi⟩ := exists_infinite_quotient (relation p) degree hd (relation_mem p) budget
  refine ⟨I, hl, hi, ?_⟩
  intro f hf hg
  obtain ⟨i, hi⟩ := hp (⟨f false, hf⟩, ⟨f true, hg⟩)
  have he : entry (p i) = f := by rw [hi]; funext s; cases s <;> rfl
  have hk (w : List Bool) (hw : w.length = len i) (x : P) : (w.map f).prod * x ∈ I := by
    obtain ⟨v, rfl⟩ : ∃ v : Fin (len i) → Bool, List.ofFn v = w := by
      rw [← hw]
      exact ⟨w.get, List.ofFn_get _⟩
    simpa only [relation, he] using hr ⟨i, v⟩ x
  refine ⟨len i, ?_⟩
  intro w hw x
  rw [← List.take_append_drop (len i) w, List.map_append, List.prod_append, mul_assoc]
  exact hk _ (List.length_take_of_le hw) _

end MathlibExt.GroupTheory.BinaryNilpotentProduct
