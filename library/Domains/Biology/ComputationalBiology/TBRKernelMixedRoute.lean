/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelRallyTest
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# The route at a mixed junction

The distinguished pair at a singleton break lies away from a second arm carrying
two common leaves. A common tip of the third arm is therefore on its route.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D E U M V N K L R : Finset X} {x d a b v y z : X}

theorem PairArm.path (h : PairArm T T' U M) :
    ∃ y z L, U = {y,z} ∧ M = insert y (insert z L) ∧ y ∉ insert z L ∧ z ∉ L ∧
      ChainCond T' L ∧ Run T T' U M 2 := by
  obtain ⟨y,z,a,b,h,rfl⟩ := h
  obtain ⟨L,_,_,_,_,_,hg,he⟩ := PairArm.reverse h
  have hy := hg.hb
  have hz := hg.ha
  rw [Finset.pair_comm z y,← he]
  refine ⟨y,z,insert a (insert b L),rfl,rfl,hy,hz,fun _ _ => hg.edge,?_⟩
  have h₀ : Run T T' ∅ (insert a (insert b L)) 0 := .nil (by simp [ChainCond]) (fun _ _ => hg.edge)
  have h₁ := Run.step z h₀ (by simp) hz (fun _ _ => singleton_mem_edgeSplits T z)
    (fun _ _ => hg.one)
  exact Run.step y h₁ (by simpa using (show y ≠ z from fun e => hy (by simp [e]))) hy
    (fun _ _ => by rw [Finset.pair_comm]; exact hg.pair) hg.two

theorem tip_avoids_large (hV : V ∈ edgeSplits T) (hv : v ∈ V) (ht : ChainCond T (V.erase v))
    (hk : K ∈ edgeSplits T) (hc : 1 < K.card) (hlt : K.card < V.card) (hd : d ∉ V) (hd' : d ∉ K) :
    v ∉ K := by
  intro he
  obtain ⟨w,hw,hw'⟩ := Finset.not_subset.mp (show ¬ V ⊆ K from fun h =>
    hlt.not_ge (Finset.card_le_card h))
  have hsub := split_include (T := T) (fun _ _ => hV) (fun _ _ => hk) hv he hw hw' hd hd'
  have hh := end_of_split ht (fun _ _ => hk) (by rwa [Finset.insert_erase hv])
    (Finset.notMem_erase v V) he (by rwa [Finset.insert_erase hv] : d ∉ insert v (V.erase v)) hc
  rw [Finset.insert_erase hv] at hh
  exact hlt.ne (congrArg Finset.card hh.symm)

theorem Junction.mixed_route (h : Junction T T' {d} {d,x} U M V N) (hn : Tight T T')
    (hX : 9 < Fintype.card X) (hf : SingleFront T T' x d a b) (hr : Run T T' U M 2)
    (hc : U.card = 2 ∨ M.card = 2) (ht : Tip T T' V N v) :
    a ∈ N.erase v ∧ b ∈ N.erase v ∧ OnRoute T' x a b v := by
  have hna : a ∉ M := fun ha => hf.no_two hn h.left h.right ha
    (hf.coherent (by omega) h.right h.first.right h.second.right ha)
    (fun _ _ => h.second.left) (fun _ _ => h.second.right) ⟨v,ht.1⟩ hr
  obtain ⟨ha,hb⟩ := hf.on_other (by omega) h hna
  have hx : x ∉ N := Finset.disjoint_left.mp h.right.dv (by simp)
  have hd : d ∉ V := Finset.disjoint_left.mp h.left.dv (by simp)
  have hv : v ∉ ({a,b} : Finset X) := by
    rcases hc with h₁ | h₂
    · have hh := h.left.card
      rw [Finset.card_singleton,h₁] at hh
      have hs := hf.triple_size
      have hv' := tip_avoids_large h.second.left ht.1 ht.2.2.1 hf.pair.triple (by omega)
        (by omega) hd hf.other
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv' ⊢
      tauto
    · have hh := h.right.card
      have hdx : d ≠ x := fun he => hf.other (by simp [he])
      rw [Finset.card_pair hdx,h₂] at hh
      exact tip_avoids_large h.second.right ht.2.1 ht.2.2.2 hf.pair.pair
        (by rw [Finset.card_pair hf.pair.ab]; decide) (by rw [Finset.card_pair hf.pair.ab]; omega)
        hx (by simp [hf.pair.xa,hf.pair.xb])
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
  have h₁ := Finset.mem_erase.mpr ⟨Ne.symm hv.1,ha⟩
  have h₂ := Finset.mem_erase.mpr ⟨Ne.symm hv.2,hb⟩
  have hl : ChainCond T' (insert v (N.erase v)) := by
    rw [Finset.insert_erase ht.2.1]
    exact fun _ _ => h.second.right
  exact ⟨h₁,h₂,OnRoute.of_tail ht.2.2.2 hl (Finset.notMem_erase v N)
      (by rwa [Finset.insert_erase ht.2.1] : x ∉ insert v (N.erase v)) h₁ h₂⟩

theorem Arms.terminal (h : Arms D U V) (hv : v ∈ V) (ht : ChainCond T (V.erase v))
    (hn : 1 < V.card) (hd : D.Nonempty) : insert v (D ∪ U) ∈ edgeSplits T := by
  have he : insert v (D ∪ U) = (V.erase v)ᶜ := by
    ext z
    rw [Finset.mem_insert, Finset.mem_union,← h.mem]
    simp
  obtain ⟨d,hd⟩ := hd
  have hc := Finset.card_erase_of_mem hv
  rw [he]
  exact compl_mem_edgeSplits (ht (Finset.card_pos.mp (by omega)) ⟨d, Finset.mem_compl.mpr
    fun hm => Finset.disjoint_left.mp h.dv hd (Finset.mem_of_mem_erase hm)⟩)

theorem Arms.vcherry (h : Arms D U V) (hd : d ∈ D) (hy : y ∈ U) (hz : z ∈ U)
    (hv : v ∈ V) (hu : U ∈ edgeSplits T) : VirtualCherry T y z {z,d,v} U := by
  refine ⟨hu,hy,hz,?_⟩
  intro w hw hm
  rcases Finset.mem_insert.mp hw with rfl | hh
  · rfl
  · rcases Finset.mem_insert.mp hh with rfl | hh
    · exact (Finset.disjoint_left.mp h.du hd hm).elim
    · exact (Finset.disjoint_right.mp h.uv hv (Finset.mem_singleton.mp hh ▸ hm)).elim

theorem Junction.quartet (h : Junction T T' D E U M V N) (hd : d ∈ D) (hd' : d ∈ E)
    (hy : y ∈ U) (hy' : y ∈ M) (hz : z ∈ U) (hz' : z ∈ M) (hne : y ≠ z)
    (ht : Tip T T' V N v) : PairsAgree T T' {y,z,d,v} := by
  have h₁ := h.left.vcherry hd hy hz ht.1 h.first.left
  have h₂ := h.right.vcherry hd' hy' hz' ht.2.1 h.first.right
  have hyd : y ≠ d := fun e => Finset.disjoint_right.mp h.left.du hy (e.symm ▸ hd)
  have hyv : y ≠ v := fun e => Finset.disjoint_left.mp h.left.uv hy (e.symm ▸ ht.1)
  exact h₁.agree h₂ (by simp) (by simp [hne,hyd,hyv])
    (pairsAgree_of_card_le_three Finset.card_le_three)

end WantedExt.Biology.TBRKernelWanted.Kernel
