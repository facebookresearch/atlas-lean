/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Assemble
public import MathlibExt.Combinatorics.UniversalCycles.DoubleCycle

/-!
# From an exact partition of the residual edges to a universal cycle

The family handed to the splicing theorem is read from actual embeddings of the cycle
hypergraph. Its total length follows from disjointness; it need not be an additional hypothesis.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Universal cycle from a partition of the unused edges.** Let $k\ge2$. Suppose a cyclic
word $w$ of length $p>k$ on $n$ letters contains every ordered tuple of $k-1$ distinct letters,
has no repeated letter within a $k$-window, and has no repeated window set. If the unused
$k$-sets are partitioned by injective copies of the tight $k$-cycle on $2k$ vertices, there
is a universal cycle for the $k$-subsets on the same alphabet.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: assembly from a spanning
walk and a cycle decomposition)][glockJoosKuhnOsthus2020]. -/
public theorem exists_cycle_of_residual_partition {n k p : ℕ} (hk : 2 ≤ k) (hp : k < p)
    (w : Fin p → Fin n) (C : Finset (Fin (2 * k) ↪ Fin n)) :
    let u := fun t : ℕ ↦ w ⟨t % p, Nat.mod_lt _ (by omega)⟩
    let E := fun i : Fin p ↦ Finset.univ.image fun j : Fin k ↦ u (i.val + j.val)
    let copy := fun e : Fin (2 * k) ↪ Fin n ↦ (tightDoubleCycle k).image (Finset.image e)
    (∀ t : Fin (k - 1) ↪ Fin n, ∃ i : Fin p, ∀ j, u (i.val + j.val) = t j) →
    (∀ i : Fin p, Function.Injective fun j : Fin k ↦ u (i.val + j.val)) → Function.Injective E →
    (↑C : Set (Fin (2 * k) ↪ Fin n)).PairwiseDisjoint copy →
    C.biUnion copy = (Finset.univ : Finset (Fin n)).powersetCard k \ Finset.univ.image E →
    ∃ c : Fin (n.choose k) → Fin n, ∀ hpos : 0 < n.choose k,
      let W := fun i : Fin (n.choose k) ↦ Finset.univ.image fun j : Fin k ↦
        c ⟨(i.val + j.val) % n.choose k, Nat.mod_lt _ hpos⟩
      (∀ i, (W i).card = k) ∧ ∀ S : Finset (Fin n), S.card = k → ∃! i, W i = S := by
  classical
  let u (t : ℕ) := w ⟨t % p, Nat.mod_lt _ (by omega)⟩
  let E (i : Fin p) := Finset.univ.image fun j : Fin k ↦ u (i.val + j.val)
  let copy (e : Fin (2 * k) ↪ Fin n) := (tightDoubleCycle k).image (Finset.image e)
  let K := (Finset.univ : Finset (Fin n)).powersetCard k
  dsimp only
  intro span distinct unique disj cover
  change (↑C : Set (Fin (2 * k) ↪ Fin n)).PairwiseDisjoint copy at disj
  change Function.Injective E at unique
  change C.biUnion copy = K \ Finset.univ.image E at cover
  let v (e : Fin (2 * k) ↪ Fin n) (t : ℕ) := e ⟨t % (2 * k), Nat.mod_lt _ (by omega)⟩
  let block (e : Fin (2 * k) ↪ Fin n) : ℕ × (ℕ → Fin n) := (2 * k, v e)
  let cs := C.toList.map block
  have csize (e : Fin (2 * k) ↪ Fin n) : (copy e).card = 2 * k := by
    dsimp only [copy]
    rw [Finset.card_image_of_injective _ (Finset.image_injective e.injective)]
    exact (tight_double_cycle_parameters k hk).1
  have hK : (Finset.univ.image E) ⊆ K := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [show (E i).card = Finset.univ.card from Finset.card_image_of_injective _ (distinct i)]
    simp
  have hlen : p + C.card * (2 * k) = n.choose k := by
    have hh := Finset.card_sdiff_add_card_eq_card hK
    rw [← cover, Finset.card_biUnion disj, Finset.card_image_of_injective _ unique] at hh
    simpa [K, csize, Nat.add_comm] using hh
  apply exists_cycle_of_spanning_cover n k p u cs (by omega)
  · intro t
    obtain ⟨i, hi⟩ := span t
    exact ⟨i, i.isLt, fun j ↦ by simpa only [u, Nat.mod_mod] using hi j⟩
  · intro b hb
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb
    refine ⟨by dsimp [block]; omega, fun a b he ↦ ?_⟩
    apply Fin.ext
    have hval := congrArg Fin.val (e.injective he)
    simpa only [Nat.mod_eq_of_lt (by have ha := a.isLt; omega : a.val < 2 * k),
      Nat.mod_eq_of_lt (by have hb := b.isLt; omega : b.val < 2 * k)] using hval
  · have hsum : (cs.map Prod.fst).sum = C.card * (2 * k) := by
      rw [List.sum_eq_length_nsmul _ (2 * k) (by simp [cs, block])]
      simp [cs]
    rwa [hsum]
  · intro s hs
    by_cases hsE : s ∈ Finset.univ.image E
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hsE
      exact ⟨(p, u), List.mem_cons_self, i, i.isLt, by simpa [E, u] using hi⟩
    · have hsC : s ∈ C.biUnion copy := cover ▸ Finset.mem_sdiff.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩, hsE⟩
      obtain ⟨e, he, hes⟩ := Finset.mem_biUnion.mp hsC
      obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp hes
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      refine ⟨block e, List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨e, Finset.mem_toList.mpr he, rfl⟩), i.val, i.isLt, ?_⟩
      simpa [block, v, Finset.image_image, Function.comp_def] using hEq

end MathlibExt.Combinatorics.UniversalCycles
