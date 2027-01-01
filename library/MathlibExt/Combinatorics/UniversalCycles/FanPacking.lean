/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Capacity
public import Mathlib.Data.Fintype.Prod

/-!
# Simultaneous choices of centers for rows of opposite faces
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private def filledRow {I : Type*} [DecidableEq I] {n r : ℕ}
    (F : I × Fin (r + 1) → Finset (Fin n)) (S : Finset I) (y : I → Fin n) (p : I × Fin (r + 1)) :=
  if p.1 ∈ S then insert (y p.1) (F p) else F p

private theorem updateRow {I : Type*} [DecidableEq I] {n r : ℕ}
    (F : I × Fin (r + 1) → Finset (Fin n)) (S : Finset I) (y : I → Fin n) {i : I} (hi : i ∉ S)
    (z : Fin n) (p : I × Fin (r + 1)) :
    filledRow F (insert i S) (Function.update y i z) p =
      if p.1 = i then insert z (filledRow F S y p) else filledRow F S y p := by
  by_cases h : p.1 = i
  · simp [filledRow, h, hi]
  · simp [filledRow, h]

private theorem separate_update {I : Type*} [DecidableEq I] {n r : ℕ}
    (F : I × Fin (r + 1) → Finset (Fin n)) (df : ∀ i, Function.Injective fun j ↦ F (i, j))
    (S : Finset I) (y : I → Fin n) (i : I) (z : Fin n) (hi : i ∉ S)
    (fresh : ∀ j, z ∉ F (i, j)) (old : ∀ p q, p.1 ∈ S → q.1 ∈ S →
      filledRow F S y p = filledRow F S y q → p = q)
    (clear : ∀ j p, ¬insert z (F (i, j)) ⊆ filledRow F S y p) :
    ∀ p q, p.1 ∈ insert i S → q.1 ∈ insert i S →
      filledRow F (insert i S) (Function.update y i z) p =
        filledRow F (insert i S) (Function.update y i z) q → p = q := by
  rintro ⟨u, a⟩ ⟨v, b⟩ hu hv he
  rw [updateRow F S y hi, updateRow F S y hi] at he
  change u ∈ insert i S at hu
  change v ∈ insert i S at hv
  rcases Finset.mem_insert.mp hu with hu₁ | hu₁ <;> rcases Finset.mem_insert.mp hv with hv₁ | hv₁
  · subst u; subst v
    simp only [filledRow, hi, ↓reduceIte] at he
    have hh := congrArg (fun e : Finset (Fin n) ↦ e.erase z) he
    rw [Finset.erase_insert (fresh _), Finset.erase_insert (fresh _)] at hh
    exact Prod.ext rfl (df _ hh)
  · subst u
    have hv' : v ≠ i := fun h ↦ hi (h ▸ hv₁)
    exact False.elim (clear a (v, b) (by simpa [filledRow, hi, hv', hv₁] using he.le))
  · subst v
    have hu' : u ≠ i := fun h ↦ hi (h ▸ hu₁)
    exact False.elim (clear b (u, a) (by simpa [filledRow, hi, hu', hu₁] using he.symm.le))
  · have hu' : u ≠ i := fun h ↦ hi (h ▸ hu₁)
    have hv' : v ≠ i := fun h ↦ hi (h ▸ hv₁)
    exact old _ _ hu₁ hv₁ (by simpa only [hu', hv', ↓reduceIte] using he)

/-- **Simultaneous list choices for opposite fans.** On $n>0$ vertices, each of finitely
many rows consists of $r+1$ distinct $r$-sets. Faces in different rows may coincide. Suppose
for every set $S$ of at most $r$ vertices the number of indexed faces containing $S$ is at
most $2Bq^{r-|S|}$, with $B\ge r+1$ and $q>0$. Each row has a list of permissible vertices
outside all its faces, of size greater than $(r+1)2^r(2(r+1)q+2B(r+1))$. Then a center can
be chosen from each list so that adjoining the center to every face in its row produces
globally distinct edges with the same incidence bounds. The lists need not be disjoint
from faces in other rows, and there is no bound on the number of rows other than the
stated incidence conditions.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: controlled embedding; opposite-fan list formulation)][glockKuhnLoOsthus2023]. -/
public theorem place_opposite_fans {I : Type*} [Fintype I] {n r B q : ℕ} (hn : 0 < n)
    (hB : r + 1 ≤ B) (hq : 0 < q) (F : I × Fin (r + 1) → Finset (Fin n))
    (hsize : ∀ p, (F p).card = r) (df : ∀ i, Function.Injective fun j ↦ F (i, j))
    (L : I → Finset (Fin n)) (hf : ∀ i z, z ∈ L i → ∀ j, z ∉ F (i, j))
    (room : ∀ i, (r + 1) * 2 ^ r * (2 * (r + 1) * q + 2 * B * (r + 1)) < (L i).card)
    (initial : ∀ s : Finset (Fin n), s.card ≤ r →
      (Finset.univ.filter fun p ↦ s ⊆ F p).card ≤ 2 * B * q ^ (r - s.card)) :
    ∃ y : I → Fin n, (∀ i, y i ∈ L i) ∧ (Function.Injective fun p ↦ insert (y p.1) (F p)) ∧
      ∀ s : Finset (Fin n), s.card ≤ r →
        (Finset.univ.filter fun p ↦ s ⊆ insert (y p.1) (F p)).card ≤ 2 * B * q ^ (r - s.card) := by
  classical
  have go (S : Finset I) : ∃ y : I → Fin n, (∀ i ∈ S, y i ∈ L i) ∧
      (∀ p t, p.1 ∈ S → t.1 ∈ S → filledRow F S y p = filledRow F S y t → p = t) ∧
      ∀ s : Finset (Fin n), s.card ≤ r →
        (Finset.univ.filter fun p ↦ s ⊆ filledRow F S y p).card ≤ 2 * B * q ^ (r - s.card) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ ⟨0, hn⟩, by simp, by simp, by simpa [filledRow] using initial⟩
    | insert i S hi ih =>
      obtain ⟨y, eligible, old, budget⟩ := ih
      let R := ({i} : Finset I) ×ˢ (Finset.univ : Finset (Fin (r + 1)))
      have mem (p : I × Fin (r + 1)) : p ∈ R ↔ p.1 = i := by
        simp only [R, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]
      have atRow (p : I × Fin (r + 1)) (hp : p ∈ R) : filledRow F S y p = F p := by
        simp only [filledRow, (mem p).mp hp, hi, ↓reduceIte]
      have bound (p : I × Fin (r + 1)) : (filledRow F S y p).card ≤ r + 1 := by
        dsimp only [filledRow]; split_ifs
        · exact (Finset.card_insert_le ..).trans (by rw [hsize])
        · rw [hsize]; omega
      let bad := Finset.univ \ L i
      have bcard : bad.card = n - (L i).card := by
        simp only [bad, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
      have leN : (L i).card ≤ n := by simpa using Finset.card_le_univ (L i)
      obtain ⟨z, free, safe, improved⟩ := exists_budgeted_letter hB hq (filledRow F S y) R bad bound
        (by simp [R]) (fun p hp ↦ by rw [atRow p hp, hsize]) budget
        (by rw [bcard]; have h := room i; omega)
      have hz : z ∈ L i := by simpa [bad] using free
      refine ⟨Function.update y i z, ?_, separate_update F df S y i z hi (hf i z hz) old ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simpa using hz
        · rw [Function.update_of_ne (fun eq : u = i ↦ hi (eq ▸ hu))]
          exact eligible u hu
      · intro j p
        have hmem := (mem (i, j)).mpr rfl
        simpa only [atRow _ hmem] using safe _ hmem (by rw [atRow _ hmem, hsize]) p
      · simpa only [updateRow F S y hi, mem] using improved
  obtain ⟨y, lists, sep, bound⟩ := go Finset.univ
  refine ⟨y, fun i ↦ lists i (Finset.mem_univ _), fun p t h ↦
    sep p t (Finset.mem_univ _) (Finset.mem_univ _) (by simpa [filledRow] using h), ?_⟩
  simpa [filledRow] using bound

end MathlibExt.Combinatorics.UniversalCycles
