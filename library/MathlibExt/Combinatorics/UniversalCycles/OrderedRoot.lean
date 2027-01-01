/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.ReserveCover

/-!
# Ordered roots at the first window of simultaneous sparse extensions
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private abbrev slot {k : ℕ} (i : Fin k) : Fin (2 * k) := ⟨i.val, by have h := i.isLt; omega⟩

private noncomputable def imageEquiv {I V : Type*} [Fintype I] [DecidableEq V]
    (w : I ↪ V) (e : Finset V)
    (hw : Finset.univ.image w = e) : I ≃ ↥e := Equiv.ofBijective
  (fun i ↦ (⟨w i, hw ▸ Finset.mem_image_of_mem w (Finset.mem_univ i)⟩ : ↥e))
  ⟨fun _ _ h ↦ w.injective (congrArg Subtype.val h), fun v ↦ by
    have hv : v.val ∈ Finset.univ.image w := by rw [hw]; exact v.property
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    exact ⟨j, Subtype.ext hj⟩⟩

/-- **Sparse double-cycle completions of ordered roots.** Fix $k\ge2$ and positive $a,t$.
There are $d>0$ and $N$ such that on $n\ge N$ vertices the following holds. Order each
root $k$-set of a family $L$ having maximum $(k-1)$-degree at most $\lfloor n/d\rfloor$.
Suppose every family of at most $k$ sets of size $k-1$ has at least $\lfloor n/a\rfloor$
common extending vertices in a pool $U$ for a reserve $G$. All the ordered roots occur as
the respective first blocks of edge-disjoint tight double cycles. The second blocks are in
$U$, all nonroot edges are in $G$, and the union has maximum $(k-1)$-degree at most
$\lfloor n/t\rfloor$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted cover-down; ordered sparse specialization)][glockKuhnLoOsthus2023]. -/
public theorem sparse_ordered_cycle_extensions (k a t : ℕ) (hk : 2 ≤ k) (ha : 0 < a) (ht : 0 < t) :
    ∃ d N : ℕ, 0 < d ∧ ∀ n ≥ N, ∀ (L G : Finset (Finset (Fin n))) (U : Finset (Fin n))
      (w : ↥L → (Fin k ↪ Fin n)), (∀ i, Finset.univ.image (w i) = i.val) →
      (∀ s : Finset (Fin n), s.card = k - 1 → (L.filter (s ⊆ ·)).card ≤ n / d) →
      (∀ T : Finset (Finset (Fin n)), T.card ≤ k → (∀ s ∈ T, s.card = k - 1) →
        n / a ≤ (U.filter fun z ↦ ∀ s ∈ T, insert z s ∈ G).card) →
      ∃ f : ↥L → (Fin (2 * k) ↪ Fin n),
        (∀ i (j : Fin k), f i ⟨j.val, by have h := j.isLt; omega⟩ = w i j) ∧
        (∀ i j, k ≤ j.val → f i j ∈ U) ∧ (∀ i, ∀ e ∈ cycleCopy (f i), e ≠ i.val → e ∈ G) ∧
        (∀ i j, i ≠ j → Disjoint (cycleCopy (f i)) (cycleCopy (f j))) ∧
        ∀ s : Finset (Fin n), s.card = k - 1 →
          ((Finset.univ.biUnion fun i ↦ cycleCopy (f i)).filter (s ⊆ ·)).card ≤ n / t := by
  classical
  obtain ⟨d, N, hd, budgets⟩ := sparse_extension_budgets k a t hk ha ht
  refine ⟨d, N, hd, ?_⟩
  intro n hn L G U w hw hdeg supply
  let base := Finset.univ.image (slot (k := k))
  let emb : Fin k ↪ Fin (2 * k) :=
    ⟨slot, fun _ _ h ↦ Fin.ext (congrArg (fun t : Fin (2 * k) ↦ t.val) h)⟩
  let pos := imageEquiv emb base rfl
  let labels (i : ↥L) := imageEquiv (w i) i.val (hw i)
  let bij (i : ↥L) := pos.symm.trans (labels i)
  obtain ⟨B, q, hn', hB, hq, bound, cost, init⟩ := budgets n hn
  have cards (e : Finset (Fin n)) (he : e ∈ L) : e.card = k := by
    change (⟨e, he⟩ : ↥L).val.card = k
    rw [← hw, Finset.card_image_of_injective _ (w _).injective]; simp
  obtain ⟨f, order, pool, host, dis, load⟩ := prescribed_cycle_extensions hk hn' hB hq L G U base
    (first_block_endpoints hk).1 bij (fun s hs ↦ (Nat.mul_le_mul_left _
      (degree_bound_from_codegree (by omega) L cards hdeg s hs)).trans (init s.card hs))
    (fun T hT hs ↦ cost.trans_le (supply T hT hs))
  refine ⟨f, fun i j ↦ ?_, fun i j h ↦ pool i j ?_, host, dis, fun s hs ↦ ?_⟩
  · exact (order i (pos j)).trans (congrArg (fun z ↦ (labels i z).val) (pos.symm_apply_apply j))
  · intro hj
    obtain ⟨z, _, eq⟩ := Finset.mem_image.mp hj
    have hz : z.val = j.val := congrArg Fin.val eq
    have hh := z.isLt; omega
  · apply le_trans _ bound
    simpa only [hs, Nat.sub_self, pow_zero, mul_one] using load s hs.le

end MathlibExt.Combinatorics.UniversalCycles
