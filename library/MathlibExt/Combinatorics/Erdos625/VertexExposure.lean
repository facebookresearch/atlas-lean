/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Coloring.Vertex

namespace SimpleGraph

variable {V : Type*} {G H : SimpleGraph V}

-- Transfer a cocoloring after resampling one vertex's incident edges. Color
-- that vertex zero and shift all other colors up by one.
private theorem Cocolorable.change_vertex {k : ℕ} (hc : G.Cocolorable k) (v : V)
    (agree : ∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ H.Adj a b)) : H.Cocolorable (k + 1) := by
  classical
  obtain ⟨c, hc⟩ := hc
  let d (a : V) : Fin (k + 1) := if a = v then 0 else (c a).succ
  have zero {a : V} : d a = 0 ↔ a = v := by by_cases h : a = v <;> simp [d, h]
  have succ {a : V} {i : Fin k} : d a = i.succ ↔ a ≠ v ∧ c a = i := by
    by_cases h : a = v <;> simp [d, h, Ne.symm (Fin.succ_ne_zero i)]
  refine ⟨d, Fin.cases (Or.inl (eq_bot_iff_forall_not_adj.mpr ?_)) (fun i => ?_)⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩
    have he : a = b := (zero.mp ha).trans (zero.mp hb).symm
    exact fun hab => hab.ne (Subtype.ext he)
  · rcases hc i with hi | hi
    · left
      apply eq_bot_iff_forall_not_adj.mpr
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      obtain ⟨hva, hca⟩ := succ.mp ha
      obtain ⟨hvb, hcb⟩ := succ.mp hb
      exact eq_bot_iff_forall_not_adj.mp hi ⟨a, hca⟩ ⟨b, hcb⟩ ((agree a b hva hvb).mpr hab)
    · right
      apply eq_top_iff_forall_ne_adj.mpr
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      obtain ⟨hva, hca⟩ := succ.mp ha
      obtain ⟨hvb, hcb⟩ := succ.mp hb
      apply (agree a b hva hvb).mp
      exact eq_top_iff_forall_ne_adj.mp hi ⟨a, hca⟩ ⟨b, hcb⟩
        (fun he => hab (Subtype.ext (Subtype.mk.inj he)))

/-- **Effect of changing the edges at a vertex.** Let $G,H$ be simple graphs on the same finite
vertex set, and let $v$ be a vertex. Suppose $G$ and $H$ have the same adjacencies between all
vertices different from $v$. Then $\zeta(H)\le\zeta(G)+1$, where $\zeta$ is the minimum number
of classes in a vertex partition into independent sets or cliques.

Source: [ATLAS contributors, *ATLAS mathematics library*
(Cocolorable graphs and Cochromatic number)][atlasFiniteGraphProbability], for the definitions.
Giving $v$ a fresh color proves the bound. -/
public theorem cochromaticNumber_change_vertex_le [Finite V] (v : V)
    (agree : ∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ H.Adj a b)) :
    H.cochromaticNumber.toNat ≤ G.cochromaticNumber.toNat + 1 := by
  let instV := Fintype.ofFinite V
  rw [cochromaticNumber_toNat_eq_sInf H]
  apply Nat.sInf_le
  refine Cocolorable.change_vertex (G := G) ?_ v agree
  rw [cochromaticNumber_toNat_eq_sInf G]
  exact Nat.sInf_mem (s := {n | G.Cocolorable n}) ⟨_, G.cocolorable_of_fintype⟩

end SimpleGraph
