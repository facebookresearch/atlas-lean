/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Fintype.Powerset
public import MathlibExt.Combinatorics.HockeyStickTableauCardinality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Sym.Card
import Mathlib.Order.Fin.Basic

/-! # Cardinality of labeled lattice sequences -/

namespace MetaMathlibExt

@[expose] public section

/-- The set `𝒞(k, r)` of compositions of some `j ≤ k` with every part in `[2, r + 1]`, as lists
of parts.

Source: Molly Lynch and Michael Weselcouch, *A Generalized Hockey Stick Theorem*, Journal of
Integer Sequences 28 (2025), Article 25.7.7, Section 2.2 (definition of `c(k, r)` and `𝒞(k, r)`). -/
def hockeyCompositions (k r : ℕ) : Finset (List ℕ) :=
  (Finset.range (k + 1)).biUnion fun j =>
    (Finset.range (j + 1)).biUnion fun l =>
      ((Finset.Nat.antidiagonalTuple l j).filter fun x => ∀ i, 2 ≤ x i ∧ x i ≤ r + 1).image
        List.ofFn

/-- The lattice sequences `𝓛(m, h)` of width `m` and height `h`:
`0 = L_0 ≤ L_1 ≤ ⋯ ≤ L_{m+1} = h`, as maps `Fin (m + 2) → Fin (h + 1)`.

Source: Molly Lynch and Michael Weselcouch, *A Generalized Hockey Stick Theorem*, Journal of
Integer Sequences 28 (2025), Article 25.7.7, Section 2.4 (lattice sequences). -/
def latticeSequences (m h : ℕ) : Finset (Fin (m + 2) → Fin (h + 1)) :=
  Finset.univ.filter fun L =>
    L 0 = 0 ∧ (∀ i : Fin (m + 1), L i.castSucc ≤ L i.succ) ∧ L (Fin.last (m + 1)) = Fin.last h

end

private theorem mem_latticeSequences {m h : ℕ} {L : Fin (m + 2) → Fin (h + 1)} :
    L ∈ latticeSequences m h ↔ L 0 = 0 ∧ Monotone L ∧ L (Fin.last (m + 1)) = Fin.last h := by
  simp [latticeSequences, Fin.monotone_iff_le_succ]

private def withEndpoints {m h : ℕ} (a : Fin m → Fin (h + 1)) : Fin (m + 2) → Fin (h + 1) :=
  Fin.lastCases (Fin.last h) (Fin.cases 0 a)

private theorem withEndpoints_mem {m h : ℕ} {a : Fin m → Fin (h + 1)} (ha : Monotone a) :
    withEndpoints a ∈ latticeSequences m h := by
  have hzero : withEndpoints a 0 = 0 := by
    change withEndpoints a (Fin.castSucc 0) = 0
    simp only [withEndpoints, Fin.lastCases_castSucc, Fin.cases_zero]
  refine mem_latticeSequences.mpr ⟨hzero, ?_, by simp [withEndpoints]⟩
  intro i j
  refine Fin.lastCases (fun _ => ?_) (fun j hij => ?_) j
  · simpa [withEndpoints] using Fin.le_last (withEndpoints a i)
  revert hij
  refine Fin.lastCases (fun hij => ?_) (fun i hij => ?_) i
  · exact (not_le_of_gt (Fin.castSucc_lt_last j) hij).elim
  simp only [withEndpoints, Fin.lastCases_castSucc]
  revert hij
  refine Fin.cases (fun hij => ?_) (fun j hij => ?_) j
  · have hi : i = 0 := le_antisymm (Fin.castSucc_le_castSucc_iff.mp hij) (Fin.zero_le _)
    subst i
    rfl
  revert hij
  refine Fin.cases (fun _ => ?_) (fun i hij => ?_) i
  · simpa only [Fin.cases_zero] using Fin.zero_le (Fin.cases 0 a j.succ)
  simpa only [Fin.cases_succ] using
    ha (Fin.succ_le_succ_iff.mp (Fin.castSucc_le_castSucc_iff.mp hij))

private theorem card_latticeSequences (m h : ℕ) :
    (latticeSequences m h).card = (m + h).choose h := by
  -- The endpoints are fixed, and the interior entries are determined by their multiset.
  suffices (latticeSequences m h).card = Fintype.card (Sym (Fin (h + 1)) m) by
    rw [this, Sym.card_sym_eq_choose, Fintype.card_fin, Nat.add_comm (h + 1),
      ← Nat.add_assoc, Nat.add_sub_cancel, Nat.choose_symm_add]
  let interior (L : Fin (m + 2) → Fin (h + 1)) (i : Fin m) := L i.succ.castSucc
  have sorted {L} (hL : L ∈ latticeSequences m h) :
      (List.ofFn (interior L)).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr fun _ _ hij => (mem_latticeSequences.mp hL).2.1
      (Fin.strictMono_castSucc.monotone (Fin.strictMono_succ.monotone hij.le))
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun L _ => ⟨↑(List.ofFn (interior L)), by simp⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro L hL L' hL' heq
    have hi : interior L = interior L' := List.ofFn_injective <|
      List.Perm.eq_of_pairwise' (sorted hL) (sorted hL')
        (Multiset.coe_eq_coe.mp (congrArg Sym.toMultiset heq))
    obtain ⟨h0, -, hlast⟩ := mem_latticeSequences.mp hL
    obtain ⟨h0', -, hlast'⟩ := mem_latticeSequences.mp hL'
    funext i
    refine Fin.lastCases (hlast.trans hlast'.symm) (fun i => ?_) i
    exact Fin.cases (h0.trans h0'.symm) (congrFun hi) i
  · intro s _
    -- Sort the multiset, then restore the two endpoints.
    obtain ⟨a, ha⟩ : ∃ a : Fin m → Fin (h + 1), List.ofFn a = s.val.sort (· ≤ ·) := by
      have hlen : (s.val.sort (· ≤ ·)).length = m := by simp
      exact ⟨_, (List.ofFn_congr hlen _).symm.trans (List.ofFn_get _)⟩
    have hmono : Monotone a := by
      rw [← List.sortedLE_ofFn_iff, ha]
      exact (Multiset.pairwise_sort _ _).sortedLE
    refine ⟨withEndpoints a, withEndpoints_mem hmono, Sym.ext ?_⟩
    have hi : interior (withEndpoints a) = a := by
      funext i
      simp only [interior, withEndpoints, Fin.lastCases_castSucc, Fin.cases_succ]
    change ↑(List.ofFn (interior (withEndpoints a))) = s.val
    rw [hi, ha, Multiset.sort_eq]

private theorem sum_le_of_mem_hockeyCompositions {k r : ℕ} {α : List ℕ}
    (hα : α ∈ hockeyCompositions k r) : α.sum ≤ k := by
  unfold hockeyCompositions at hα
  obtain ⟨j, hj, hα⟩ := Finset.mem_biUnion.mp hα
  obtain ⟨l, _, hα⟩ := Finset.mem_biUnion.mp hα
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hα
  rw [List.sum_ofFn, Finset.Nat.mem_antidiagonalTuple.mp (Finset.mem_filter.mp hx).1]
  have hj' := Finset.mem_range.mp hj
  omega

public section

/-- For `α ∈ 𝒞(k, r)`, the number of labeled lattice sequences `(λ, L)` of type `(k, n, r)` with
`sh(λ) = α` (`λ ∈ Λ(α, r)`, `L ∈ 𝓛(rk + n + 1 + ℓ(α), k - |α|)`) is
`(∏_j C(r, α_j - 1)) · C((r + 1)k + n + 1 - |α| + ℓ(α), k - |α|)`.

Source: Molly Lynch and Michael Weselcouch, *A Generalized Hockey Stick Theorem*, Journal of
Integer Sequences 28 (2025), Article 25.7.7, Proposition 11 (`jis-2025-25.7.7-prop-11`). -/
theorem card_labeledLatticeSequences (k n r : ℕ) (α : List ℕ)
    (hα : α ∈ hockeyCompositions k r) :
    (labeledTableaux α r ×ˢ latticeSequences (r * k + n + 1 + α.length) (k - α.sum)).card =
      (α.map fun a => r.choose (a - 1)).prod *
        ((r + 1) * k + n + 1 - α.sum + α.length).choose (k - α.sum) := by
  have hsum := sum_le_of_mem_hockeyCompositions hα
  have htop : r * k + n + 1 + α.length + (k - α.sum) =
      (r + 1) * k + n + 1 - α.sum + α.length := by
    rw [Nat.succ_mul]
    omega
  rw [Finset.card_product, card_labeledTableaux, card_latticeSequences, htop]

end

end MetaMathlibExt
