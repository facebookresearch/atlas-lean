/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RascalWords
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import MathlibExt.Combinatorics.Enumerative.RascalBinomialSum

/-!
# Restricted subsets counted by generalized Rascal numbers

For natural numbers `j`, `n` and `k`, the generalized Rascal number `rascalGen j k n`
counts the `k`-element subsets of `Fin n` containing at most `j` elements below `n - k`.
When `k ≤ n`, we obtain the binomial sum by choosing independently from the elements
below the cutoff and those at or above it. When `n < k`, neither the words nor the
subsets exist.

## References

* Amelia Gibbs and Brian K. Miceli, *Two Combinatorial Interpretations of Rascal Numbers*,
  Journal of Integer Sequences 27 (2024), Article 24.8.2, pp. 1–21, Theorems 19 and 24.
* Jena Gregory, Brandt Kronholm, and Jacob White, *Iterated rascal triangles*,
  Aequationes Mathematicae 98 (2024), pp. 1115–1132, the restricted-subset interpretation.
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted

open Finset

-- Split each subset in this fiber into its small and large elements; union is the inverse.
private theorem card_subset_fiber (n k i : ℕ) (hkn : k ≤ n) :
    (((univ : Finset (Fin n)).powersetCard k).filter
      (fun s => (s.filter (fun x => x.val < n - k)).card = i)).card =
        k.choose i * (n - k).choose i := by
  let p (x : Fin n) := x.val < n - k
  let _ : DecidablePred p := fun x => inferInstanceAs (Decidable (x.val < n - k))
  let low : Finset (Fin n) := univ.filter p
  let high : Finset (Fin n) := univ.filter (fun x => ¬p x)
  change (((univ : Finset (Fin n)).powersetCard k).filter
    (fun s => (s.filter p).card = i)).card = _
  by_cases hik : i ≤ k
  · have hlow : low.card = n - k := by
      exact Fin.card_filter_val_lt.trans (min_eq_right (Nat.sub_le n k))
    have hhigh : high.card = k := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) p
      change low.card + high.card = _ at h
      rw [hlow, card_fin] at h
      omega
    have split_union {a b : Finset (Fin n)} (ha : a ⊆ low) (hb : b ⊆ high) :
        ((a ∪ b).filter p, (a ∪ b).filter (fun x => ¬p x)) = (a, b) := by
      have hap : ∀ x ∈ a, p x := fun x hx => (mem_filter.mp (ha hx)).2
      have hbp : ∀ x ∈ b, ¬p x := fun x hx => (mem_filter.mp (hb hx)).2
      have ha' : a.filter (fun x => ¬p x) = ∅ := by
        rw [filter_eq_empty_iff]
        intro x hx h
        exact h (hap x hx)
      have hb' : b.filter p = ∅ := by
        rw [filter_eq_empty_iff]
        exact hbp
      simp only [filter_union, filter_eq_self.mpr hap, filter_eq_self.mpr hbp, ha', hb',
        union_empty, empty_union]
    calc
      _ = ((low.powersetCard i) ×ˢ (high.powersetCard (k - i))).card := by
        apply card_nbij' (fun s => (s.filter p, s.filter fun x => ¬p x))
          (fun ab => ab.1 ∪ ab.2)
        · intro s hs
          obtain ⟨hs, hi⟩ := mem_filter.mp hs
          have hk := (mem_powersetCard.mp hs).2
          have hc := card_filter_add_card_filter_not (s := s) p
          have h := show (s.filter (fun x => ¬p x)).card = k - i by omega
          exact mem_product.mpr
            ⟨mem_powersetCard.mpr ⟨filter_subset_filter p (subset_univ _), hi⟩,
             mem_powersetCard.mpr ⟨filter_subset_filter _ (subset_univ _), h⟩⟩
        · intro ab hab
          obtain ⟨ha, hb⟩ := mem_product.mp hab
          obtain ⟨ha, hca⟩ := mem_powersetCard.mp ha
          obtain ⟨hb, hcb⟩ := mem_powersetCard.mp hb
          have hd := (disjoint_filter_filter_not (univ : Finset (Fin n)) univ p).mono ha hb
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
          · change (ab.1 ∪ ab.2).card = k
            rw [card_union_of_disjoint hd, hca, hcb]
            omega
          · exact (congrArg (fun ab : Finset (Fin n) × Finset (Fin n) => ab.1.card)
              (split_union ha hb)).trans hca
        · intro s _
          exact filter_union_filter_not_eq p s
        · intro ab hab
          obtain ⟨ha, hb⟩ := mem_product.mp hab
          exact split_union (mem_powersetCard.mp ha).1 (mem_powersetCard.mp hb).1
      _ = _ := by
        rw [card_product, card_powersetCard, card_powersetCard, hlow, hhigh, Nat.choose_symm hik,
          mul_comm]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hik), zero_mul, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hs, hi⟩ := mem_filter.mp hs
    have hk := (mem_powersetCard.mp hs).2
    have hle := card_filter_le s p
    omega

/-- **Generalized Rascal numbers count subsets with few small elements.** For all natural numbers
$j$, $n$ and $k$, the generalized Rascal number $R^{(j)}_{n,k}$ equals the number of $k$-element
subsets of $\{0, 1, \dots, n-1\}$ that have at most $j$ elements smaller than $n - k$.

Shifting by one, these are the $k$-element subsets of $\{1, \dots, n\}$ meeting
$\{1, \dots, n-k\}$ in at most $j$ elements, which is Gregory et al.'s interpretation of
$\binom{n}{k}_j$.

Source: Amelia Gibbs and Brian K. Miceli, "Two Combinatorial
Interpretations of Rascal Numbers", Theorem 24. -/
public theorem rascalGen_eq_card_subset (j n k : ℕ) :
    rascalGen j k n =
      Nat.card { S : Finset (Fin n) // S.card = k ∧
        (S.filter (fun i => i.val < n - k)).card ≤ j } := by
  by_cases hkn : k ≤ n
  · let small (s : Finset (Fin n)) := (s.filter (fun x => x.val < n - k)).card
    rw [Nat.subtype_card (((univ : Finset (Fin n)).powersetCard k).filter
      (fun s => small s ∈ range (j + 1))) (by simp [small])]
    rw [← sum_card_fiberwise_eq_card_filter _ _ small]
    simp_rw [small, card_subset_fiber n k _ hkn]
    exact_mod_cast rascalGen_eq_sum j n k hkn
  · have hwords : IsEmpty (RascalWord j k n) := ⟨fun w => by
      obtain ⟨w, hw⟩ := w
      have h := List.count_le_length (a := 1) (l := w)
      rw [hw.2.2.1, hw.1] at h
      exact hkn h⟩
    have hsubsets : IsEmpty { S : Finset (Fin n) // S.card = k ∧
        (S.filter (fun i => i.val < n - k)).card ≤ j } :=
      ⟨fun s => hkn (s.property.1 ▸ card_finset_fin_le s.val)⟩
    exact (Nat.card_eq_zero.mpr (.inl hwords)).trans (Nat.card_eq_zero.mpr (.inl hsubsets)).symm

end MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted
