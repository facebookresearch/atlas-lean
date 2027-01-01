/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.CutEmbedding
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Localizing a whole cut to its block and its actual owner tags
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem compact_chart {I W : Type*} [Fintype I] {m : ℕ} (g : Fin m ↪ W) (x : I ↪ W)
    [DecidableEq W] (out : ∀ i, x i ∉ Finset.univ.image g) :
    ∃ (n : ℕ) (g₀ : Fin m ↪ Fin n) (x₀ : I ↪ Fin n) (h : Fin n ↪ W), n = m + Fintype.card I ∧
      g₀.trans h = g ∧ x₀.trans h = x ∧ ∀ i, x₀ i ∉ Finset.univ.image g₀ := by
  classical
  let e := Fintype.equivFin (Fin m ⊕ I)
  let a : Fin m ↪ Fin (Fintype.card (Fin m ⊕ I)) := Function.Embedding.inl.trans e.toEmbedding
  let b : I ↪ Fin (Fintype.card (Fin m ⊕ I)) := Function.Embedding.inr.trans e.toEmbedding
  have ne (v : Fin m) (i : I) : g v ≠ x i := fun eq ↦ out i
    (eq ▸ Finset.mem_image_of_mem g (Finset.mem_univ v))
  let l : Fin m ⊕ I ↪ W := ⟨Sum.elim g x,by
    intro s t eq; cases s with
    | inl v => cases t with
      | inl w => exact congrArg Sum.inl (g.injective eq)
      | inr i => exact (ne v i eq).elim
    | inr i => cases t with
      | inl v => exact (ne v i eq.symm).elim
      | inr j => exact congrArg Sum.inr (x.injective eq)⟩
  let h := e.symm.toEmbedding.trans l
  refine ⟨_,a,b,h,by simp,Function.Embedding.ext (fun v ↦ ?_),
    Function.Embedding.ext (fun i ↦ ?_),fun i hi ↦ ?_⟩
  · change l (e.symm (e (Sum.inl v))) = g v; rw [e.symm_apply_apply]; rfl
  · change l (e.symm (e (Sum.inr i))) = x i; rw [e.symm_apply_apply]; rfl
  · obtain ⟨v,_,eq⟩ := Finset.mem_image.mp hi; exact Sum.inl_ne_inr (e.injective eq)

private theorem top {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
    [DecidableEq A] (g : V ↪ A) (x : I ↪ A) (S : Finset V) (r : ℕ)
    (out : ∀ i, x i ∉ Finset.univ.image g) :
    taggedCutLayers (Finset.univ.image g) (S.image g) x r r =
      sheetCones g x (fun _ ↦ Finset.univ.powersetCard r) := by
  classical
  rw [tagged_layers_coordinates g x S r r out]; apply congrArg (sheetCones g x); funext i
  exact Finset.filter_eq_self.mpr fun e he ↦ (Finset.card_le_card Finset.sdiff_subset).trans
    (Finset.mem_powersetCard.mp he).2.le

/-- **A complete cut at block scale in any physical alphabet.** The inner block has
$m$ letters, the represented population at most $bm$, and the child and its complement
have at least $m/c$ letters each. The filling pool in the child need only have size at
least $m/a$, irrespective of the whole ambient alphabet. For fixed $r,c,a>0$ choose
the input denominator before every output denominator $t>0$. On large enough blocks,
a tagged host missing at most $m/d$ extensions per physical $r$-set admits a complete
cut pass down to the tagged child, with both actual row caps $m/t$. All words and
spent edges lie in the original physical alphabet, including for a small population.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; compact local cut and ambient transport)][glockKuhnLoOsthus2023]. -/
public theorem block_scale_cut_pass (r c b a : ℕ) (hr : 0 < r) (hc : 0 < c) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ N : ℕ, 0 < N ∧ ∀ m ≥ N, ∀ (I W : Type) [Fintype I]
      [DecidableEq I] [DecidableEq W] (g : Fin m ↪ W) (x : I ↪ W) (S : Finset (Fin m))
      (Y : Finset W) (G : Finset (Finset W)),
      let K := sheetCones g x (fun _ ↦ Finset.univ.powersetCard r)
      Fintype.card I ≤ b*m → (∀ i, x i ∉ Finset.univ.image g) → Y ⊆ S.image g → m ≤ a*Y.card →
      m ≤ c*S.card → m ≤ c*(Finset.univ \ S).card → G ⊆ K → (∀ s : Finset W, s.card = r →
        ((K \ G).filter (s ⊆ ·)).card ≤ m/d) → ∃ (B : I → Finset (Finset (Fin m)))
        (R : Finset (CutRow r I W)), TaggedCutPass r (m/t) g x S Y G
          (sheetCones g x (fun _ ↦ S.powersetCard r)) B R := by
  classical
  let price := (b+1)*a
  obtain ⟨d,dp,choose⟩ := fixed_density_cut_pass r c b price hr hc (Nat.mul_pos (Nat.succ_pos _) ha)
  refine ⟨d,dp,fun t ht ↦ ?_⟩
  obtain ⟨N,np,go⟩ := choose t ht; refine ⟨N,np,?_⟩
  intro m big I W fi di dw g x S Y G K labels out ys room side other host holes
  obtain ⟨n,g₀,x₀,h,sz,ag,ax,out₀⟩ := compact_chart g x out
  let L := sheetCones g₀ x₀ (fun _ ↦ Finset.univ.powersetCard r)
  let G₀ := L.filter fun e ↦ e.image h ∈ G
  have liftK : L.image (Finset.image h) = K := by rw [← map_sheet_cones,ag,ax]
  have liftG : G₀.image (Finset.image h) = G := by
    ext e; constructor
    · intro he; obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he; exact (Finset.mem_filter.mp hf).2
    · intro he; obtain ⟨f,inL,eq⟩ := Finset.mem_image.mp (liftK.symm ▸ host he)
      exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨inL,eq.symm ▸ he⟩,eq⟩
  have same (s : Finset (Fin m)) : (s.image g₀).image h = s.image g := by
    rw [← ag,Finset.image_image]; rfl
  obtain ⟨Y₀,ys₀,imY⟩ := Finset.subset_image_iff.mp
    (show Y ⊆ (S.image g₀).image h by rw [same]; exact ys)
  have yc : Y₀.card = Y.card := (Finset.card_image_of_injective _ h.injective).symm.trans
    (congrArg Finset.card imY)
  have cost : n ≤ price*Y₀.card := calc
    _ = m+Fintype.card I := sz
    _ ≤ m+b*m := Nat.add_le_add_left labels _
    _ = (b+1)*m := by ring
    _ ≤ (b+1)*(a*Y.card) := Nat.mul_le_mul_left _ room
    _ = _ := by rw [yc]; dsimp only [price]; ring
  have loss : (L \ G₀).image (Finset.image h) = K \ G := by
    rw [Finset.image_sdiff _ _ (Finset.image_injective h.injective),liftK,liftG]
  obtain ⟨B,R,pass⟩ := go n m big I g₀ x₀ S Y₀ G₀ labels out₀ ys₀ cost side other
    (by rw [top g₀ x₀ S r out₀]; exact Finset.filter_subset ..) (fun s hs ↦ by
      rw [top g₀ x₀ S r out₀,← mapped_star_card h (L \ G₀) s,loss]
      exact holes (s.image h) ((Finset.card_image_of_injective _ h.injective).trans hs))
  rw [tagged_zero_layer g₀ x₀ S r out₀] at pass
  obtain ⟨map,_⟩ := embed_cut_pass g₀ x₀ h S Y₀ G₀ _ B R pass
  rw [← map_sheet_cones,ag,ax,imY,liftG] at map
  exact ⟨B,_,map⟩

end MathlibExt.Combinatorics.UniversalCycles
