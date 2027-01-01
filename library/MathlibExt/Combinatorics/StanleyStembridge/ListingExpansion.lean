/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.HessenbergExpansion
public import MathlibExt.Combinatorics.StanleyStembridge.RefinePart

/-!
# Elementary expansions for part listings

Replacing a mixed-level part strictly reduces the number of mixed pairs in all the resulting
listings. The nonnegative expansions for the resulting graphs combine with their matching
probabilities. At the base of the induction, all parts lie on a single level and sorting the
vertices realizes a Hessenberg graph.

## References

* [M. Guay-Paquet, *A modular relation for the chromatic symmetric functions of (3+1)-free
  posets* (Theorem 5.1)][guayPaquet2013modular].
-/

namespace StanleyStembridge.Listing

open Bicolored MvPolynomial

/-- The rational coloring polynomial of any finite part listing, in any finite palette, is a
nonnegative rational combination of elementary products indexed by partitions of the
vertex count. -/
public theorem exists_nonneg_expansion {V : Type*} [Fintype V] (K : Type*) [Fintype K]
    (L : Listing V) :
    ∃ a : Nat.Partition (Fintype.card V) → ℚ, (∀ p, 0 ≤ a p) ∧
    poly K ℚ L.graph = ∑ p, C (a p) * (p.parts.map (esymm K ℚ)).prod := by
  classical
  induction L using (measure (fun L : Listing V => L.mixedPairs.card)).wf.induction with
  | h L ih =>
    rcases one_level_or_block L with hone | ⟨m,n,hmn,hm,⟨b⟩⟩
    · obtain ⟨v,e,hv⟩ := L.exists_hessenberg hone
      have hg (i j) : e.graph.Adj i j ↔ L.graph.Adj (v i) (v j) := by
        simp only [Hessenberg.graph, graph, hv, ne_eq, v.injective.eq_iff, Fin.lt_def, Fin.ext_iff]
        have h₁ := e.bound i; have h₂ := e.bound j
        omega
      rw [← poly_eq_of_relabel K ℚ v hg]
      exact e.exists_nonneg_expansion K
    · let child (k : Fin (m + 1)) := b.refinePart (firstRows k)
      have hc (k : Fin (m + 1)) := ih (child k) (b.mixedPairs_refine_lt _ hm (hm.trans_le hmn))
      choose f hpos hpoly using hc
      refine ⟨fun p => ∑ k : Fin (m + 1), matchingProbability b.seed k * f k p,
        fun p => Finset.sum_nonneg (fun k _ => mul_nonneg (matchingProbability_nonneg ..)
          (hpos k p)), ?_⟩
      rw [b.replace_polynomial K hmn]
      calc
        _ = ∑ k : Fin (m + 1), C (matchingProbability b.seed k) *
            (∑ p, C (f k p) * (p.parts.map (esymm K ℚ)).prod) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [← b.refine_graph, ← hpoly, smul_eq_C_mul]
        _ = _ := by
          simp only [Finset.mul_sum, ← mul_assoc, ← map_mul, map_sum, Finset.sum_mul]
          exact Finset.sum_comm

end StanleyStembridge.Listing
