/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.OwnedLift
public import MathlibExt.Combinatorics.UniversalCycles.UnmatchedWords

/-!
# A protected physical cycle cover for an unmatched exterior vertex
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Physical cover of one unmatched vertex.** Assume $r\ge2$, $a>0$. The required
input density is chosen before the expenditure denominator $t>0$. In a sufficiently
large alphabet, the exterior tag $x$ has a divisible link $K$ on $U$, with few missing
extensions per $(r-1)$-set. The available inner graph $G$ has few missing extensions
per $r$-set. For any prescribed pool $Y\subseteq U$ of size at least $n/a$, there is a
partition of all cones of $K$ and a subfamily of $G$ into physical tight double cycles.
Every spent inner edge meets $Y$, with maximum $r$-degree at most $n/t$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: links of tight cycles;
unmatched exterior realization)][glockJoosKuhnOsthus2020]. -/
public theorem unmatched_vertex_cover (r a : ℕ) (hr : 2 ≤ r) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (U Y : Finset (Fin n)) (x : Fin n)
      (K G : Finset (Finset (Fin n))), Y ⊆ U → n ≤ a * Y.card → x ∉ U → K ⊆ U.powersetCard r →
      r + 1 ∣ K.card → (∀ s : Finset (Fin n), s.card = r - 1 →
        ((U.powersetCard r \ K).filter (s ⊆ ·)).card ≤ n/d) → G ⊆ U.powersetCard (r + 1) →
      (∀ s : Finset (Fin n), s.card = r → ((U.powersetCard (r+1) \ G).filter (s ⊆ ·)).card ≤
        n/d) → ∃ E ⊆ G, (∀ e ∈ E, (e ∩ Y).Nonempty) ∧ HasCyclePartition (r+1)
          (K.image (insert x) ∪ E) ∧ ∀ s : Finset (Fin n), s.card = r → (E.filter (s ⊆ ·)).card ≤
            n/t := by
  classical
  obtain ⟨d,dp,choose⟩ := fixed_density_unmatched_words r a hr ha
  refine ⟨max d (4*a*(r+1)),dp.trans_le (le_max_left ..),fun t ht ↦ ?_⟩
  obtain ⟨g,N,gp,lift⟩ := realize_owned_words r a t (by omega) ha ht
  obtain ⟨M,make⟩ := choose g gp
  refine ⟨max M N,?_⟩
  intro n big U Y x K G yu size out sub div miss inside holes
  obtain ⟨R,sep,cover,cap⟩ := make n ((le_max_left ..).trans big) U x K
    (size.trans (Nat.mul_le_mul_left a (Finset.card_le_card yu))) out sub div (fun s hs ↦
      (miss s hs).trans (Nat.div_le_div_left (le_max_left ..) dp))
  let tag : Unit ↪ Fin n := ⟨fun _ ↦ x,fun _ _ _ ↦ Subsingleton.elim ..⟩
  obtain ⟨E,legal,safe,part,cost⟩ := lift n ((le_max_right ..).trans big) Unit U Y tag
    (fun _ ↦ K) (fun _ ↦ R) G yu size (fun _ ↦ out) (fun _ ↦ ⟨sub,sep,cover⟩) inside
    (fun s hs ↦ (holes s hs).trans (Nat.div_le_div_left (le_max_right ..) (by positivity)))
    (fun s hs ↦ by rw [markedWords,Finset.card_sigma]; simpa using cap s hs)
  have cone : ownedCones tag Finset.univ (fun _ ↦ K) = K.image (insert x) := by
    change (Finset.univ : Finset Unit).biUnion (fun _ ↦ K.image (insert x)) = _; simp
  exact ⟨E,legal,safe,cone ▸ part,cost⟩

end MathlibExt.Combinatorics.UniversalCycles
