/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.TransmutedBlocks
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset

private abbrev Kind := ℕ × ℕ × ℕ
private abbrev supp {Z : Type*} [Fintype Z] (d : Z → ℕ) := univ.filter (fun z => 0 < d z)
private abbrev tag {I J : Type*} (a : I → ℕ) (b : J → ℕ) (d : I × J → ℕ) (z : I × J) : Kind :=
  (a z.1, b z.2, d z)
private abbrev sig {I J : Type*} [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ)
    (d : I × J → ℕ) := (supp d).val.map (tag a b d)

/-- **Size-indexed overlap histogram.** For block sizes $a_i,b_j$ and an intersection table $t$,
record one triple $(a_i,b_j,t_{ij})$ for each cell with $t_{ij}\ge2$. The multiplicity of
$(u,v,x)$ counts the cells of size $x$ joining a row of size $u$ to a column of size $v$.
Common blocks must be removed separately when only transmuted overlaps are to be counted.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The formula above defines the version used here. -/
@[expose] public def overlapHistogram {I J : Type*} [Fintype I] [Fintype J] (a : I → ℕ)
    (b : J → ℕ) (t : I × J → ℕ) : Multiset (ℕ × ℕ × ℕ) :=
  let d := overlapCore t
  (univ.filter (fun z => 0 < d z)).val.map (fun z => (a z.1, b z.2, d z))

private abbrev places {I J : Type*} [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ)
    (k : Kind) := (univ.filter (fun i => a i = k.1)) ×ˢ (univ.filter (fun j => b j = k.2.1))
private abbrev occ {I J : Type*} [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ)
    (d : I × J → ℕ) (k : Kind) := (supp d).filter (fun z => k = tag a b d z)

private theorem sig_count {I J : Type*} [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ)
    (d : I × J → ℕ) (k : Kind) : (sig a b d).count k = (occ a b d k).card := by
  rw [sig, Multiset.count_map]; rfl

private theorem count_cores {I J : Type*} [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ)
    (D : Finset (I × J → ℕ)) (h : Multiset Kind) (H : ∀ d ∈ D, sig a b d = h) :
    D.card ≤ ∏ k ∈ h.toFinset, (places a b k).card.choose (h.count k) := by
  classical
  let U (k : h.toFinset) := (places a b k.val).powersetCard (h.count k.val)
  have hs (d : D) (k : h.toFinset) : occ a b d.val k.val ∈ U k := by
    apply mem_powersetCard.mpr; constructor
    · intro z hz
      have ht := (mem_filter.mp hz).2
      change k.val = (a z.1, b z.2, d.val z) at ht
      simp only [places, mem_product, mem_filter, mem_univ, true_and]
      exact ⟨(congrArg Prod.fst ht).symm, (congrArg (fun t : Kind => t.2.1) ht).symm⟩
    · rw [← sig_count, H d.val d.property]
  let f (d : D) (k : h.toFinset) : U k := ⟨occ a b d.val k.val, hs d k⟩
  have get {d e : D} (he : f d = f e) (z : I × J) (hz : 0 < d.val z) : d.val z = e.val z := by
    let k := tag a b d.val z
    have hm : k ∈ h := H d.val d.property ▸
      Multiset.mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, hz⟩)
    have hz' : z ∈ occ a b d.val k := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩
    have heq := congrArg Subtype.val (congrFun he ⟨k, Multiset.mem_toFinset.mpr hm⟩)
    change occ a b d.val k = occ a b e.val k at heq
    have hz'' : z ∈ occ a b e.val k := heq ▸ hz'
    exact congrArg (fun u : Kind => u.2.2) (mem_filter.mp hz'').2
  have hi : Function.Injective f := by
    intro d e he; apply Subtype.ext; funext z
    by_cases hd : 0 < d.val z
    · exact get he z hd
    · by_cases he' : 0 < e.val z
      · exact (get he.symm z he').symm
      · omega
  have hb := Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_coe, Fintype.card_pi, U, card_powersetCard,
    prod_coe_sort h.toFinset (fun k => (places a b k).card.choose (h.count k))] using hb

private abbrev W (k : Kind) := overlapBlockWeight k.1 k.2.1 k.2.2
private abbrev vol (h : Multiset Kind) := (h.map (fun z => z.2.2)).sum
private abbrev coeff (h : Multiset Kind) := (h.map W).prod

private theorem read_sig {I J : Type*} [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ)
    (d : I × J → ℕ) : vol (sig a b d) = ∑ z, d z ∧
      coeff (sig a b d) = ∏ z, overlapBlockWeight (a z.1) (b z.2) (d z) := by
  have hz {z : I × J} (h : z ∉ supp d) : d z = 0 := by
    have h' : ¬ 0 < d z := fun hp => h (mem_filter.mpr ⟨mem_univ _, hp⟩); omega
  simp only [vol, coeff, sig, Multiset.map_map, Function.comp_def, tag, W]
  refine ⟨sum_subset (subset_univ (supp d)) (fun z _ h => hz h), ?_⟩
  exact prod_subset (subset_univ (supp d)) (fun z _ h => by simp [hz h, overlapBlockWeight])

private theorem grouped_bound {I J : Type*} [Fintype I] [Fintype J] (n : ℕ)
    (a : I → ℕ) (b : J → ℕ) (S : Finset (I × J → ℕ)) (h : Multiset Kind)
    (ha : ∑ i, a i = n) (hr : ∀ t ∈ S, ∀ i, ∑ j, t (i, j) = a i)
    (hc : ∀ t ∈ S, ∀ j, ∑ i, t (i, j) = b j) (hf : ∀ t ∈ S, overlapHistogram a b t = h) :
    overlapTableMass n a b S ≤ (∏ k ∈ h.toFinset, ((places a b k).card.choose (h.count k) : ℝ)) *
      ((coeff h : ℝ) / n.descFactorial (vol h)) := by
  classical
  let D := S.image overlapCore
  have hsig d (hd : d ∈ D) : sig a b d = h := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd; exact hf t ht
  let T (d : I × J → ℕ) := S.filter (fun t => overlapCore t = d)
  let c := (coeff h : ℝ) / n.descFactorial (vol h)
  have h1 d (hd : d ∈ D) : overlapTableMass n a b (T d) ≤ c := by
    have hv := read_sig a b d
    rw [hsig d hd] at hv
    apply (overlap_core_product_bound n a b (T d) d ha
      (fun t ht => hr t (mem_filter.mp ht).1) (fun t ht => hc t (mem_filter.mp ht).1)
      (fun _ ht => (mem_filter.mp ht).2)).trans_eq
    dsimp only [c]; rw [← Nat.cast_prod, ← hv.1, ← hv.2]
  have he : (∑ d ∈ D, overlapTableMass n a b (T d)) = overlapTableMass n a b S :=
    sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem overlapCore ht) _
  rw [← he]
  apply (sum_le_sum h1).trans
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by dsimp only [c]; positivity)
  exact_mod_cast count_cores a b D h hsig

/-- **Master collision bound at a fixed size-indexed histogram.** Suppose a finite set $S$ of
intersection tables has row sizes $a_i$ totaling $n$, column sizes $b_j$, and common histogram
$h$ of cells of size at least two. For $k=(u,v,x)$ write $r_k$ for its multiplicity,
$N_k=|\{i:a_i=u\}|\,|\{j:b_j=v\}|$, and $v_h=\sum_k xr_k$. When $v_h\le n$, the full
collision weight of $S$, summed over placements and singleton completions, is at most
$\frac{1}{(n)_{v_h}}\prod_k (N_k W(u,v,x))^{r_k}/r_k!$, where
$W(u,v,x)=\binom ux\binom vx x!2^{\binom x2}$. An empty histogram is allowed.
If $v_h>n$, no table with these margins realizes $h$: the table sum and $(n)_{v_h}$ vanish.
The quotient is defined to be zero and the bound reads $0\le0$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
Here the size histogram is used to bound a weighted sum over tables. -/
public theorem weighted_overlap_histogram_bound {I J : Type*} [Fintype I] [Fintype J] (n : ℕ)
    (a : I → ℕ) (b : J → ℕ) (S : Finset (I × J → ℕ)) (h : Multiset (ℕ × ℕ × ℕ))
    (ha : ∑ i, a i = n) (hr : ∀ t ∈ S, ∀ i, ∑ j, t (i, j) = a i)
    (hc : ∀ t ∈ S, ∀ j, ∑ i, t (i, j) = b j) (hh : ∀ t ∈ S, overlapHistogram a b t = h) :
    overlapTableMass n a b S ≤ (∏ k ∈ h.toFinset,
      (((univ.filter (fun i => a i = k.1)).card * (univ.filter (fun j => b j = k.2.1)).card : ℕ) *
        (overlapBlockWeight k.1 k.2.1 k.2.2 : ℝ)) ^ h.count k / (h.count k).factorial) /
      n.descFactorial (h.map (fun k => k.2.2)).sum := by
  apply (grouped_bound n a b S h ha hr hc hh).trans
  have hp : (coeff h : ℝ) = ∏ k ∈ h.toFinset, (W k : ℝ) ^ h.count k := by
    exact_mod_cast (Finset.prod_multiset_map_count h W)
  rw [hp, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← prod_mul_distrib]
  refine Finset.prod_le_prod₀ ?_ fun k hk => ?_
  · intro k hk; positivity
  have h₁ := Nat.choose_le_pow_div (α := ℝ) (h.count k) (places a b k).card
  rw [places, card_product] at h₁ ⊢
  rw [mul_pow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right h₁ (by positivity)

end SimpleGraph.BoundedColoring
