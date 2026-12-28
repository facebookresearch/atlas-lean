/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.LocalCoverDown
public import MathlibExt.Combinatorics.UniversalCycles.ProtectedLevel
import Mathlib.Tactic.Ring

/-!
# The protected cover-down inequality on the prescribed nested sets
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Protected cover-down with ratio two.** For each $k\ge3$ one density denominator
$t>0$ works for every inherited bound $C$. A sufficiently large minimum level size $m$
with $Ct\le m$ then gives the protected cover-down condition, with no freedom to change
the prescribed levels. Even in the short last step $|U|\le4|V|$, so a physical budget
$|U|/(8t)$ leaves enough room for the inherited $C$ in $\lfloor |V|/t\rfloor$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; protected nested-set budget)][glockKuhnLoOsthus2023]. -/
public theorem protected_cover_down_exists (k : ℕ) (hk : 3 ≤ k) :
    ∃ t : ℕ, 0 < t ∧ ∀ C : ℕ, ∃ m : ℕ, 0 < m ∧ C * t ≤ m ∧ ProtectedCoverDown k 2 t m C := by
  classical
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨t,tp,step⟩ := local_physical_cover_down r 8 (by omega) (by decide)
  obtain ⟨N,go⟩ := step (8*t) (by omega)
  refine ⟨t,tp,fun C ↦ ?_⟩
  let m := max (N+1) (2*(C*t))
  have nm : N+1 ≤ m := le_max_left ..
  have cm : 2*(C*t) ≤ m := le_max_right ..
  refine ⟨m,by omega,by omega,?_⟩
  intro n U V W wv vu ratio scale upper shape G sub size deg miss _
  have grow : U.card ≤ 4*V.card := by rcases shape with eq | ⟨eq,h⟩ <;> omega
  let Y := V \ W
  have yc : Y.card = V.card - W.card := Finset.card_sdiff_of_subset wv
  obtain ⟨Q,qg,pc,left,safe,cost⟩ := go n U V Y (by omega) vu Finset.sdiff_subset (by omega)
    (by rw [Finset.card_sdiff_of_subset vu]; omega) G sub size deg (fun s hs ↦ miss s (by omega))
  refine ⟨Q,qg,pc,left,Finset.disjoint_left.mpr (fun e eq ew ↦ ?_),fun s hs ↦ ?_⟩
  · obtain ⟨loc,rank⟩ := Finset.mem_powersetCard.mp ew
    obtain ⟨y,hit⟩ := safe e (Finset.mem_inter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨loc.trans wv,rank⟩,eq⟩)
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hit).2).2 (loc (Finset.mem_inter.mp hit).1)
  · apply (cost s (by omega)).trans
    have bud : U.card/(8*t)+C ≤ V.card/t := by
      apply (Nat.le_div_iff_mul_le tp).mpr
      have use := Nat.mul_div_le U.card (8*t)
      have hh : 8*((U.card/(8*t))*t) = (8*t)*(U.card/(8*t)) := by ring
      rw [Nat.add_mul]; omega
    omega

end MathlibExt.Combinatorics.UniversalCycles
