/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.EdgesList
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.DrawingChart
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.LatticeChart

/-!
# The edge-list instance for a weighted mesh

Renumbering preserves each incidence and every distinction between
unordered edges. Use the inverse on the used addresses only. Extra
addresses are isolated and do not affect feasibility.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

namespace Mesh

/-- Number all endpoints in the concatenated list of link pieces. -/
def emit (m : Mesh) (k : Link → ℕ) : RectilinearPlanarityInstance :=
  (m.capacity, (m.edgeList k).map (Prod.map addr addr))

variable {m : Mesh} {k : Link → ℕ}

/-- The emitted pairs are in range and loopless, with no repetitions
in either orientation. -/
theorem emit_wellFormed (m : Mesh) (k : Link → ℕ) : WellFormed (m.emit k) := by
  have hn := m.edgeList_nodup k
  constructor
  · exact (List.Nodup.of_map _ hn).map (fun _ _ h => Prod.ext
      (addr_injective (congrArg Prod.fst h)) (addr_injective (congrArg Prod.snd h)))
  · intro u hu
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hu
    obtain ⟨e,he,hp⟩ := mem_edgeList.mp hd
    obtain ⟨hs,ht⟩ := onLink_pieces _ _ _ hp
    have hne := piece_ne _ _ _ hp
    refine ⟨address_bound he hs, address_bound he ht, addr_injective.ne hne, ?_⟩
    intro hr
    obtain ⟨d',hd',eq⟩ := List.mem_map.mp hr
    have h₁ : d'.1 = d.2 := addr_injective (congrArg Prod.fst eq)
    have h₂ : d'.2 = d.1 := addr_injective (congrArg Prod.snd eq)
    have h : unordered d' = unordered d := Sym2.eq_iff.mpr (.inr ⟨h₁,h₂⟩)
    exact hne ((congrArg Prod.fst (List.inj_on_of_nodup_map hn hd' hd h)).symm.trans h₁)

private theorem restrictChart {p : ℕ → ℕ × ℕ} (hp : Chart (Listed (m.emit k).2) p) :
    Chart (Listed (m.edgeList k)) (p ∘ addr) := by
  refine hp.pull (fun a b h => .inl ?_) (fun _ _ _ _ _ _ _ _ _ _ e => addr_injective e)
  exact List.mem_map.mpr ⟨(a,b),h,rfl⟩

private theorem extendChart {p : Label → ℤ × ℤ} (hp : Chart (Listed (m.edgeList k)) p) :
    Chart (Listed (m.emit k).2) (p ∘ Function.invFun addr) := by
  have inv := Function.leftInverse_invFun addr_injective
  have right {a b} (he : Listed (m.emit k).2 a b) (x) (hx : x = a ∨ x = b) :
      addr (Function.invFun addr x) = x := by
    obtain ⟨⟨u,v⟩,_,h⟩ := List.mem_map.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rcases hx with rfl | rfl <;> rw [inv _]
  apply hp.pull
  · intro a b he
    obtain ⟨⟨u,v⟩,h,h'⟩ := List.mem_map.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
    left
    rwa [inv _, inv _]
  · intro a b c d he hf x y hx hy e
    exact (right he x hx).symm.trans ((congrArg addr e).trans (right hf y hy))

/-- The graph of an emitted instance has a real rectilinear drawing
exactly when all its mesh pieces admit a single marked lattice drawing. -/
theorem emit_iff (m : Mesh) (k : Link → ℕ) :
    RectilinearPlanarityFeasible (m.emit k) ↔ ∃ p, m.Draws k p := by
  rw [(m.emit_wellFormed k).feasible_iff]
  constructor
  · rintro ⟨p,hp⟩
    have hi := (restrictChart hp).map ((Nat.strictMono_cast (α := ℤ)).strictMonoOn Set.univ)
      (by simp)
    obtain ⟨q,_,hq⟩ := hi.plot
    exact ⟨q, fun e he d hd => hq (a := d.1) (b := d.2) (mem_edgeList.mpr ⟨e,he,hd⟩)⟩
  · rintro ⟨q,hq⟩
    have hp : Chart (Listed (m.edgeList k)) q.atSite := by
      apply Plot.chart
      intro a b he
      obtain ⟨e,hm,h⟩ := mem_edgeList.mp he
      exact hq _ hm _ h
    obtain ⟨p,hp,_⟩ := (extendChart hp).rank
    exact ⟨p,hp⟩

end Mesh

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
