/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.InducedAbsorbingCut
public import MathlibExt.GraphTheory.RegularDiracCyclic.Classification
public import MathlibExt.GraphTheory.RegularDiracCyclic.SamplingMoments
import MathlibExt.GraphTheory.RegularDiracCyclic.InducedRectangle
import Mathlib.Tactic.Linarith

/-!
# Completion on a sampled nearly bipartite cut

Bounds on the sampled side sizes and cross-degrees, together with the original nonedge budget,
ensure that an internal matching of the required size gives a spanning cycle.
-/

open Finset
namespace SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem fixed_side {n b h g : ℕ} (hn : 10 ^ 12 ≤ n) (hb : 10 ^ 12 * b ≤ n * n)
    (hh : 10 ^ 6 * h ≤ n) (hm : Fintype.card V = 2 * n)
    (A D S : Finset V) (hcut : G.IsNearBipartiteCut A n b g) (hD : D = A ∨ D = Aᶜ)
    (hfit : HalfSizeFits h A S) (hfit' : HalfSizeFits h Aᶜ S)
    (hfa : ∀ v, HalfSizeFits h (G.neighborFinset v ∩ A) S)
    (hfb : ∀ v, HalfSizeFits h (G.neighborFinset v ∩ Aᶜ) S) :
    n ≤ 3 * (S ∩ Dᶜ).card ∧ (S ∩ D).card ≤ (S ∩ Dᶜ).card + n / 100000 ∧
    (S ∩ D).card * (S ∩ Dᶜ).card - (G.interedges (S ∩ D) (S ∩ Dᶜ)).card ≤ 56 * b ∧
    (∀ x ∈ S ∩ D, g ≤ 2 * (G.neighborFinset x ∩ (S ∩ Dᶜ)).card + h) ∧
    (∀ x ∈ S ∩ Dᶜ, g ≤ 2 * (G.neighborFinset x ∩ (S ∩ D)).card + h) := by
  obtain ⟨ha, hgap, hcross, ha', hb', _⟩ := hcut
  let k := A.card - n
  have hnk : n * k ≤ 32 * b := hgap
  have ksmall : 1000000 * k ≤ n := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ (by omega)
    nlinarith only [Nat.mul_le_mul_left 1000000 hnk, hb, Nat.zero_le b]
  have hlen : A.card = n + k := by dsimp [k]; omega
  have hs := card_add_card_compl A
  rw [hm, hlen] at hs
  have hsat := hfit.1
  have hsat' := hfit.2
  have hsb := hfit'.1
  have hsb' := hfit'.2
  have hprod : A.card * Aᶜ.card ≤ n * n := by
    have hsum : Aᶜ.card + k=n := by omega
    rw [hlen]
    nlinarith only [congrArg (n * ·) hsum, congrArg (k * ·) hsum, Nat.zero_le (k * k)]
  have hs₁ := G.interedges_deficit_mono (X := S ∩ A) (Y := S ∩ Aᶜ)
    inter_subset_right inter_subset_right
  have hcross' : (S ∩ A).card * (S ∩ Aᶜ).card - (G.interedges (S ∩ A) (S ∩ Aᶜ)).card ≤
      56 * b := by omega
  have hv (T : Finset V) (v) (hd : g ≤ (G.neighborFinset v ∩ T).card)
      (hf : HalfSizeFits h (G.neighborFinset v ∩ T) S) :
      g ≤ 2 * (G.neighborFinset v ∩ (S ∩ T)).card + h := by
    have he : S ∩ (G.neighborFinset v ∩ T) = G.neighborFinset v ∩ (S ∩ T) := by ext z; simp; tauto
    have ht := hf.1
    rw [he] at ht
    omega
  have h₁ (x) (hx : x ∈ S ∩ A) := hv Aᶜ x (ha' x (mem_inter.mp hx).2) (hfb x)
  have h₂ (x) (hx : x ∈ S ∩ Aᶜ) := hv A x (hb' x (mem_inter.mp hx).2) (hfa x)
  rcases hD with rfl | rfl
  · exact ⟨by omega, by omega, hcross', h₁, h₂⟩
  · rw [compl_compl]
    have hsym := G.symm
    rw [show (G.interedges (S ∩ Aᶜ) (S ∩ A)).card = (G.interedges (S ∩ A) (S ∩ Aᶜ)).card from
      Rel.card_interedges_comm .., mul_comm (S ∩ Aᶜ).card]
    exact ⟨by omega, by omega, hcross', h₂, h₁⟩

/-- A sample of a nearly bipartite cut is Hamiltonian if the larger sampled side contains
as many disjoint edges as its excess and all side and neighbourhood tests meet the tolerance. -/
public theorem hamiltonian_nearBipartite_sample {n : ℕ} (hn : 10 ^ 12 ≤ n)
    (hm : Fintype.card V = 2 * n)
    (A D S : Finset V) (hcut : G.IsNearBipartiteCut A n (n * n / 10 ^ 12) (n / 10000))
    (hD : D = A ∨ D = Aᶜ)
    (hfit : HalfSizeFits (n / 10 ^ 6) A S) (hfit' : HalfSizeFits (n / 10 ^ 6) Aᶜ S)
    (hfa : ∀ v, HalfSizeFits (n / 10 ^ 6) (G.neighborFinset v ∩ A) S)
    (hfb : ∀ v, HalfSizeFits (n / 10 ^ 6) (G.neighborFinset v ∩ Aᶜ) S)
    {F : Finset (Finset V)} (hd : (F : Set (Finset V)).PairwiseDisjoint id)
    (hf : ∀ E ∈ F, E ⊆ D ∧ ∃ x y, G.Adj x y ∧ E = {x, y})
    (hsign : (S ∩ Dᶜ).card ≤ (S ∩ D).card)
    (henough : (S ∩ D).card - (S ∩ Dᶜ).card ≤ (F.filter (· ⊆ S)).card) :
    3 ≤ S.card ∧ (G.induce (S : Set V)).IsHamiltonian := by
  have hb := Nat.mul_div_le (n * n) (10 ^ 12)
  have hh := Nat.mul_div_le n (10 ^ 6)
  obtain ⟨hY, hX, hmiss, ha', hb'⟩ := G.fixed_side hn hb hh hm A D S hcut hD hfit hfit' hfa hfb
  let X := S ∩ D
  let Y := S ∩ Dᶜ
  let t := X.card - Y.card
  let L := n / 100000
  change X.card * Y.card - (G.interedges X Y).card ≤ 56 * (n * n / 10 ^ 12) at hmiss
  have hk : t ≤ n / 100000 := by dsimp [t, X, Y]; omega
  have hs : 3 ≤ S.card := by
    have h : (S ∩ Dᶜ).card ≤ S.card := card_le_card inter_subset_left
    omega
  refine ⟨hs, ?_⟩
  have hyc : n ≤ 3 * Y.card := hY
  have hrel : n ≤ 4 * (Y.card - t) := by omega
  have hL : n ≤ 100001 * L := by dsimp [L]; omega
  have hc : 2 * (X.card * Y.card - (G.interedges X Y).card) ≤ L * (Y.card - t) := by
    have hprod := Nat.mul_le_mul hL hrel
    have hb' := Nat.mul_le_mul_left (4 * 100001)
      (show 2 * (X.card * Y.card - (G.interedges X Y).card) ≤ 112 * (n * n / 10 ^ 12) by omega)
    refine Nat.le_of_mul_le_mul_left (c := 4 * 100001) ?_ (by decide)
    nlinarith only [hprod, hb', hb, Nat.zero_le (n * n / 10 ^ 12)]
  have hpart : X ∪ Y = S := by ext z; simp only [X, Y, mem_inter, mem_union, mem_compl]; tauto
  have heq : X.card = Y.card + t := by dsimp [X, Y, t]; omega
  apply G.isHamiltonian_induce_of_absorbable hs hpart
    (disjoint_compl_right.mono inter_subset_right inter_subset_right)
    heq (by omega) hc (fun x hx ↦ by have hz := ha' x hx; dsimp [L, Y]; omega)
    (fun y hy ↦ by have hz := hb' y hy; dsimp [L, X]; omega) (F := F.filter (· ⊆ S))
    (fun _ hx _ hy hne ↦ hd (mem_filter.mp hx).1 (mem_filter.mp hy).1 hne) _ henough
  intro E hE
  obtain ⟨hEF, hES⟩ := mem_filter.mp hE
  obtain ⟨hED, hxy⟩ := hf E hEF
  exact ⟨fun x hx ↦ mem_inter.mpr ⟨hES hx, hED hx⟩, hxy⟩

end SimpleGraph
