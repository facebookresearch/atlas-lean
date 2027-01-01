/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelLoop
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# The short end of a side with a singleton in the middle

If one tree has a pendant triple and the other has a cherry on two of its leaves, the
third leaf can be a singleton of a minimum forest. The opposite end of the side cannot
be another pair. When it has one leaf, the way back to the pair is short.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {x d a b u v y z : X} {U V M N P Q D E : Finset X}

structure SingleFront (T T' : UnrootedBinaryTree X) (x d a b : X) : Prop where
  pair : EndPair T T' x a b
  other : d ∉ ({b, a, x} : Finset X)
  cherry : {d, x} ∈ edgeSplits T'

structure Tight (T T' : UnrootedBinaryTree X) : Prop extends DeepReduced T T' where
  loop : ∀ x d a b, ¬ LoopEnd T T' x d a b
  loop' : ∀ x d a b, ¬ LoopEnd T' T x d a b

theorem Tight.flip (h : Tight T T') : Tight T' T :=
  ⟨h.toDeepReduced.flip, h.loop', h.loop⟩

theorem split_include (hp : ChainCond T P) (hq : ChainCond T Q)
    (hz : z ∈ P) (hz' : z ∈ Q) (hy : y ∈ P) (hy' : y ∉ Q) (hd : d ∉ P) (hd' : d ∉ Q) : Q ⊆ P := by
  intro w hw
  exact by_contra fun hn => not_four (hp.mem hz hd) (hq.mem hz' hd') hz hz' hy hy' hn hw hd hd'

theorem end_of_split (hp : ChainCond T P) (hq : ChainCond T Q) (hs : Q ⊆ insert z P)
    (hz : z ∉ P) (hz' : z ∈ Q) (hd : d ∉ insert z P) (hn : 1 < Q.card) : insert z P = Q := by
  have he : ¬ Q ⊆ {z} := fun h => hn.not_ge ((Finset.card_le_card h).trans (by simp))
  obtain ⟨p, hq', hne⟩ := Finset.not_subset.mp he
  have h₀ := (Finset.mem_insert.mp (hs hq')).resolve_left (fun e => hne (by simp [e]))
  have hd' : d ∉ P := fun he => hd (Finset.mem_insert_of_mem he)
  exact Finset.Subset.antisymm (Finset.insert_subset hz'
    (split_include hq hp hq' h₀ hz' hz (fun he => hd (hs he)) hd')) hs

theorem OnRoute.of_tail (h : ChainCond T P) (h' : ChainCond T (insert z P))
    (hz : z ∉ P) (hx : x ∉ insert z P) (ha : a ∈ P) (hb : b ∈ P) : OnRoute T x a b z := by
  refine ⟨(insert z P)ᶜ, h'.flip.mem (Finset.mem_compl.mpr hx) (by simp : z ∉ (insert z P)ᶜ),
    ?_, by simp, Finset.mem_compl.mpr hx, ?_, ?_⟩
  · rw [← flip_step hz]
    exact h.flip.mem (Finset.mem_compl.mpr hz) (by simp [ha] : a ∉ Pᶜ)
  · rw [← flip_step hz]; simp [ha]
  · rw [← flip_step hz]; simp [hb]

theorem SingleFront.route (h : SingleFront T T' x d a b) : OnRoute T' x a b d := by
  have he := h.other
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
  exact ⟨{x}, singleton_mem_edgeSplits _ _, h.cherry, by simp [he.2.2], by simp,
    by simp [Ne.symm he.2.1, h.pair.xa.symm], by simp [Ne.symm he.1, h.pair.xb.symm]⟩

theorem SingleFront.no_two (h : SingleFront T T' x d a b) (hn : Tight T T')
    (hu : Arms {d} U V) (hu' : Arms {d, x} M N) (ha : a ∈ M) (hb : b ∈ M)
    (hv : ChainCond T V) (hn' : ChainCond T' N) (hout : V.Nonempty) {n : ℕ}
    (hr : Run T T' U M (n + 2)) : False := by
  cases hr with | @step D E _ v hr hv₀ hv₁ hv₂ hv₃ =>
  cases hr with | @step A B _ u h₀ hu₀ hu₁ hu₂ hu₃ =>
  let C : Finset X := {a, b}
  let K : Finset X := {b, a, x}
  have hc : ChainCond T' C := fun _ _ => h.pair.pair
  have hk : ChainCond T K := fun _ _ => h.pair.triple
  have hnC : 1 < C.card := by rw [show C = {a, b} from rfl, Finset.card_pair h.pair.ab]; decide
  have hnK : 1 < K.card := by
    simp [K, h.pair.ab.symm, h.pair.xb.symm, h.pair.xa.symm]
  have hKC : C ⊆ K := by simp [K, C, Finset.insert_subset_iff]
  have hd : d ∉ K := h.other
  have hdU : d ∉ insert v (insert u A) := Finset.disjoint_left.mp hu.du (by simp)
  have hdM : d ∉ insert v (insert u B) := Finset.disjoint_left.mp hu'.du (by simp)
  have hxM : x ∉ insert v (insert u B) := Finset.disjoint_left.mp hu'.du (by simp)
  have huA : u ∈ insert v (insert u A) := by simp
  have hvA := Finset.mem_insert_self v (insert u A)
  have huv : u ≠ v := fun e => hv₀ (by simp [e])
  have hdu : d ≠ u := fun e => hdU (e.symm ▸ huA)
  have hdv : d ≠ v := fun e => hdU (e.symm ▸ hvA)
  have hsub : C ⊆ insert v (insert u B) :=
    Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  by_cases hvc : v ∈ C
  · have he := end_of_split hu₃ hc hsub hv₁ hvc hdM hnC
    have huc : u ∈ C := he ▸ (show u ∈ insert v (insert u B) by simp)
    have heq : ({v, u} : Finset X) = C := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hvc (Finset.singleton_subset_iff.mpr huc)) (by
        rw [Finset.card_pair huv.symm, show C = {a, b} from rfl, Finset.card_pair h.pair.ab])
    have hcA : C ⊆ insert v (insert u A) := heq ▸ Finset.insert_subset hvA
      (Finset.singleton_subset_iff.mpr huA)
    have haA := hcA (show a ∈ C by simp [C])
    have hbA := hcA (show b ∈ C by simp [C])
    have hdx := h.other
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdx
    have ha' : ({a, x} : Finset X) ⊆ insert v (insert u A) := split_include hv₂
      (fun _ _ => h.pair.edge) haA (by simp) hbA (by simp [h.pair.ab.symm, h.pair.xb.symm])
      hdU (by simp [hdx.2.1, hdx.2.2])
    have hxA := ha' (show x ∈ ({a, x} : Finset X) by simp)
    have hm : K ⊆ insert v (insert u A) := by simp [K, Finset.insert_subset_iff, haA, hbA, hxA]
    have eA := end_of_split hu₂ hk hm hv₀ (hKC hvc) hdU hnK
    have hQ : Vᶜ = ({x, d, a, b} : Finset X) := by
      ext z
      rw [hu.mem, eA]
      simp only [K, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hQ' : Nᶜ = ({x, d, a, b} : Finset X) := by
      ext z
      rw [hu'.mem, he]
      simp only [C, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hnN : N.Nonempty := by
      have heVN : V = N := by rw [← compl_compl V, hQ, ← hQ', compl_compl]
      exact heVN ▸ hout
    have ht := hv hout ⟨d, by rw [hQ]; simp⟩
    have ht' := hn' hnN ⟨d, by rw [hQ']; simp⟩
    exact hn.loop x d a b ⟨h.pair, h.other, hQ ▸ compl_mem_edgeSplits ht,
      hQ' ▸ compl_mem_edgeSplits ht', h.cherry⟩
  have hsub' : C ⊆ insert u B := fun z hz => (Finset.mem_insert.mp (hsub hz)).resolve_left
    (fun e => hvc (e ▸ hz))
  by_cases huc : u ∈ C
  · have he := end_of_split h₀.conds.2 hc hsub' hu₁ huc
      (fun hh => hdM (Finset.mem_insert_of_mem hh)) hnC
    have hvk : v ∉ K := by
      have hvx : v ≠ x := fun e => hxM (by simp [e])
      simp only [K, C, Finset.mem_insert, Finset.mem_singleton] at hvc ⊢
      tauto
    have hsubK := split_include hv₂ hk huA (hKC huc) hvA hvk hdU hd
    have hm : K ⊆ insert u A := fun z hz => (Finset.mem_insert.mp (hsubK hz)).resolve_left
      (fun e => hvk (e ▸ hz))
    have eA := end_of_split h₀.conds.1 hk hm hu₀ (hKC huc)
      (fun hh => hdU (Finset.mem_insert_of_mem hh)) hnK
    have hv₃' := hv₃.mem (Finset.mem_insert_self _ _) hdM
    rw [he] at hv₃'
    rw [eA] at hv₂
    have hnd : [x, a, b, v].Nodup := by
      simp only [K, Finset.mem_insert, Finset.mem_singleton, not_or] at hvk
      simp [h.pair.xa, h.pair.xb, h.pair.ab, Ne.symm hvk.1, Ne.symm hvk.2.1, Ne.symm hvk.2.2]
    exact hn.pendant' a b v x ⟨hnd, by rw [Finset.pair_comm]; exact h.pair.pair,
      by rw [Finset.pair_comm b a]; exact hv₃', h.pair.edge, h.pair.triple, hv₂⟩
  have hAB : C ⊆ B := fun z hz => (Finset.mem_insert.mp (hsub' hz)).resolve_left
    (fun e => huc (e ▸ hz))
  have haB := hAB (show a ∈ C by simp [C])
  have hbB := hAB (show b ∈ C by simp [C])
  have hrv := OnRoute.of_tail hu₃ hv₃ hv₁ hxM (Finset.mem_insert_of_mem haB)
    (Finset.mem_insert_of_mem hbB)
  have hru := OnRoute.of_tail h₀.conds.2 hu₃ hu₁
    (fun he => hxM (Finset.mem_insert_of_mem he)) haB hbB
  refine hn.route x a b {d, v, u} A V ⟨h.pair, Or.inl (by simp [hdv, hdu, huv.symm]), ?_,
    h₀.conds.1, hv, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [h.route, hrv, hru]
  · have hdA : d ∉ A := fun e => hdU (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem e))
    have hvA : v ∉ A := fun e => hv₀ (Finset.mem_insert_of_mem e)
    simp [hdA, hvA, hu₀]
  · have hdV := Finset.disjoint_left.mp hu.dv (Finset.mem_singleton_self d)
    simp [hdV, Finset.disjoint_left.mp hu.uv hvA, Finset.disjoint_left.mp hu.uv huA]
  · exact hu.uv.mono_left ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have hh : z ∈ ({d} : Finset X)ᶜ := by simp [hz.1]
    rw [← hu.union] at hh
    exact (Finset.mem_union.mp hh).imp_left fun he =>
      (Finset.mem_insert.mp ((Finset.mem_insert.mp he).resolve_left hz.2.1)).resolve_left hz.2.2

end WantedExt.Biology.TBRKernelWanted.Kernel
