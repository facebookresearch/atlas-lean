/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.DenseSlice

/-!
# Restricting a tagged correction host to its assigned child
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Crossing supply from actual tagged defects at the block scale.** Let $r,a>0$,
$Y\subseteq S\subseteq U$ in an alphabet of $n$ vertices with $a|Y|\ge n$,
$4a(r+1)r\le n$, and $4a(r+1)\le d$. Among the $(r+1)$-sets with exactly one tag outside
$U$ and at most $j$ vertices outside $S$ counting the tag, suppose the unavailable ones
have maximum $r$-degree at most $\lfloor n/d\rfloor$. Any at most $r+1$ tagged $r$-face
constraints with these same exterior restrictions then have at least $\lfloor n/(4a)\rfloor$
common legal extensions in $Y$. Inner edges and edges with several tags need not be dense.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; active tagged-slice supply)][glockKuhnLoOsthus2023]. -/
public theorem child_supply_from_tagged_defect {n r j a d : ℕ} (hr : 0 < r) (ha : 0 < a)
    (S Y U : Finset (Fin n)) (ys : Y ⊆ S) (su : S ⊆ U) (large : n ≤ a * Y.card)
    (fixed : 4 * a * (r + 1) * r ≤ n) (denom : 4 * a * (r + 1) ≤ d) (G : Finset (Finset (Fin n))) :
    let low := lowerLayers Finset.univ S (r + 1) j
    let legal := low.filter fun e ↦ (e \ U).card = 1
    (∀ s : Finset (Fin n), s.card = r → ((legal \ G).filter (s ⊆ ·)).card ≤ n / d) →
    ∀ T : Finset (Finset (Fin n)), T.card ≤ r + 1 → (∀ s ∈ T, s.card = r ∧
      (s \ U).card = 1 ∧ (s \ S).card ≤ j) →
      n / (4 * a) ≤ (Y.filter fun z ↦ ∀ s ∈ T, insert z s ∈ G).card := by
  classical
  intro low legal missing T small shapes
  let aug := G ∪ (low.filter fun e ↦ (e \ U).card ≠ 1)
  have eq : low \ aug = legal \ G := by ext e; simp only [legal, aug, Finset.mem_filter,
    Finset.mem_sdiff, Finset.mem_union]; tauto
  have room := lower_layer_common_supply (r := r + 1) (j := j) (d := d) (by omega) ha S Y ys large
    (by simpa only [Nat.add_sub_cancel] using fixed) denom aug (fun s hs ↦ by
      change ((low \ aug).filter (s ⊆ ·)).card ≤ n / d; rw [eq]; exact missing s hs) T small
    (fun s hs ↦ ⟨(shapes s hs).1, Nat.lt_succ_of_le (shapes s hs).2.2⟩)
  apply room.trans (Finset.card_le_card ?_)
  intro v hv
  obtain ⟨vy, all⟩ := Finset.mem_filter.mp hv
  refine Finset.mem_filter.mpr ⟨vy, fun s hs ↦ ?_⟩
  have same : insert v s \ U = s \ U := by ext; simp [Finset.mem_sdiff]; grind
  exact (Finset.mem_union.mp (Finset.mem_inter.mp (all s hs)).1).resolve_right (fun h ↦
    (Finset.mem_filter.mp h).2 ((congrArg Finset.card same).trans (shapes s hs).2.1))

end MathlibExt.Combinatorics.UniversalCycles
