/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Incidences in the prescribed tuple blocks

Group ordered tuples by their underlying set. The number of orders of a fixed set need not
be counted exactly for the incidence budget; allowing all maps to that set suffices.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Ordered tuples containing a prescribed set.** For natural numbers $r,n$ and a subset
$S$ of at most $r$ letters in an $n$-letter alphabet, the number of ordered tuples of $r$
distinct letters whose range contains $S$ is at most $r^r n^{r-|S|}$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: spanning ordered tuples;
initialization bound)][glockJoosKuhnOsthus2020]. -/
public theorem card_tuples_containing_le {n r : ℕ} (s : Finset (Fin n)) (hs : s.card ≤ r) :
    (Finset.univ.filter fun e : Fin r ↪ Fin n ↦ s ⊆ Finset.univ.image e).card ≤
      r ^ r * n ^ (r - s.card) := by
  classical
  let val (e : Fin r ↪ Fin n) := Finset.univ.image e
  let A := Finset.univ.filter fun e : Fin r ↪ Fin n ↦ s ⊆ val e
  have cardVal (e : Fin r ↪ Fin n) : (val e).card = r := by
    dsimp only [val]
    rw [Finset.card_image_of_injective _ e.injective]
    simp
  have hfib (b : Finset (Fin n)) (hb : b ∈ A.image val) :
      (A.filter fun e ↦ val e = b).card ≤ r ^ r := by
    obtain ⟨e, _, h⟩ := Finset.mem_image.mp hb
    have hbcard : b.card = r := h ▸ cardVal e
    let fiber := A.filter fun e ↦ val e = b
    let f (a : ↥fiber) (j : Fin r) : ↥b := ⟨a.val j, by
      rw [← (Finset.mem_filter.mp a.property).2]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    have hinj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply Function.Embedding.ext
      intro j
      exact congrArg Subtype.val (congrFun hab j)
    change fiber.card ≤ r ^ r
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, hbcard] using
      Fintype.card_le_of_injective f hinj
  let K := ((Finset.univ : Finset (Fin n)).powersetCard r).filter (s ⊆ ·)
  have hsub : A.image val ⊆ K := by
    intro b hb
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, cardVal e⟩,
      (Finset.mem_filter.mp he).2⟩
  have hcard : K.card = (n - s.card).choose (r - s.card) := by
    simpa [K] using Finset.card_filter_powersetCard_subset s Finset.univ r (Finset.subset_univ _) hs
  apply (A.card_le_mul_card_image (r ^ r) hfib).trans
  apply Nat.mul_le_mul_left
  apply (Finset.card_le_card hsub).trans
  rw [hcard]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

end MathlibExt.Combinatorics.UniversalCycles
