/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.SheetCones
public import MathlibExt.Combinatorics.UniversalCycles.MatchedCorrection
public import MathlibExt.Combinatorics.UniversalCycles.ChildInvariant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correcting the actual common roots left by the fixed-density slice nibble
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem shape_cones {I : Type*} [Fintype I] {n m r j : ℕ} (g : Fin m ↪ Fin n)
    (x : I ↪ Fin n) (S₀ : Finset (Fin m)) (H : I → Finset (Finset (Fin m)))
    (out : ∀ i, x i ∉ Finset.univ.image g) (sub : ∀ i, H i ⊆ sliceEdges (Finset.univ \ S₀) r j) :
    let U := Finset.univ.image g
    let S := S₀.image g
    let C := sheetCones g x H
    ∃ owner : ↥C → I, ∀ e : ↥C, x (owner e) ∉ U ∧ x (owner e) ∈ e.val ∧ e.val.card = r + 1 ∧
      e.val.erase (x (owner e)) ⊆ U ∧ (e.val.erase (x (owner e)) \ S).card = j := by
  classical
  intro U S C
  choose i f hf eq using fun e : ↥C ↦ mem_sheetCones.mp e.property
  refine ⟨i,fun e ↦ ?_⟩
  have img : (f e).image g ⊆ U := Finset.image_mono g (Finset.subset_univ _)
  have fresh : x (i e) ∉ (f e).image g := fun h ↦ out _ (img h)
  obtain ⟨rank,prof⟩ := Finset.mem_filter.mp (sub _ (hf e))
  have trim : f e ∩ (Finset.univ \ S₀) = f e \ S₀ := by ext; simp
  rw [trim] at prof
  rw [← eq e,Finset.erase_insert fresh,Finset.card_insert_of_notMem fresh,
    Finset.card_image_of_injective _ g.injective,(Finset.mem_powersetCard.mp rank).2]
  refine ⟨out _,Finset.mem_insert_self ..,rfl,img,?_⟩
  change ((f e).image g \ S₀.image g).card = j
  rw [← Finset.image_sdiff _ _ g.injective,Finset.card_image_of_injective _ g.injective,prof]

/-- **Paired bulk and descending words on a positive slice.** Fix $r,c,a>0$ and natural $b$. Some
$d>0$ works before each $t>0$, for which there is a threshold $N>0$. Embed a block $U$ of $m\ge
N$ letters in $n$ letters, with at most $bm$ distinct exterior tags. For child $S$ and pool
$Y\subseteq S$ require $n\le a|Y|$, $m\le c|S|$ and $m\le c|U\setminus S|$. Fix $0<j\le r$. Each
top sheet consists of $r$-faces with exactly $j$ letters outside $S$, and every represented top
cone must be live in $G$. Per sheet, at most $\lfloor m/d\rfloor$ missing top faces contain any
$(r-1)$-set. In the lower reserve of represented one-exterior $(r+1)$-edges with at most $j$
letters outside $S$, at most $\lfloor n/d\rfloor$ missing edges contain any $r$-set. Each sheet
then has a paired bulk. All remaining tagged roots have owned forward words and their half-swaps.
Their disjoint forward fans lie in $G$; nonroots meet $Y$ and have fewer than $j+1$ letters
outside $S$. Tagged forward degree and opposite-face row count are both at most $\lfloor
m/t\rfloor$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; fixed-tolerance simultaneous slice correction)][glockKuhnLoOsthus2023]. -/
public theorem fixed_density_slice_rows (r c b a : ℕ) (hr : 0 < r) (hc : 0 < c) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ N : ℕ, 0 < N ∧ ∀ n m : ℕ, N ≤ m → ∀ (I : Type) [Fintype I]
      [DecidableEq I] (g : Fin m ↪ Fin n) (x : I ↪ Fin n) (S₀ : Finset (Fin m)) (j : ℕ)
      (Y : Finset (Fin n)) (H : I → Finset (Finset (Fin m))) (G : Finset (Finset (Fin n))),
      let U := Finset.univ.image g
      let S := S₀.image g
      let active := (lowerLayers Finset.univ S (r+1) j).filter fun e ↦
        (e \ U).card = 1 ∧ ∃ i, x i ∈ e
      Fintype.card I ≤ b*m → (∀ i, x i ∉ U) → Y ⊆ S → n ≤ a * Y.card → m ≤ c * S₀.card →
      m ≤ c * (Finset.univ \ S₀).card → 0 < j → j ≤ r →
      (∀ i, H i ⊆ sliceEdges (Finset.univ \ S₀) r j) → sheetCones g x H ⊆ G →
      (∀ i (s : Finset (Fin m)), s.card = r-1 →
        ((sliceEdges (Finset.univ \ S₀) r j \ H i).filter (s ⊆ ·)).card ≤ m / d) →
      (∀ s : Finset (Fin n), s.card = r → ((active \ G).filter (s ⊆ ·)).card ≤ n / d) →
      ∃ B : I → Finset (Finset (Fin m)), (∀ i, B i ⊆ H i ∧ HasPairedPathPartition r (B i)) ∧
        let roots := sheetCones g x (fun i ↦ H i \ B i)
        ∃ (owner : ↥roots → I) (p back : ↥roots → Fin (r + (r+1) - 1) ↪ Fin n),
          DescendingRowBatch r j (m / t) roots G U S Y (fun e ↦ x (owner e)) p back ∧
          ∀ e : ↥roots, x (owner e) ∈ e.val ∧
            (pathCopy r (r+1) (p e)).image (insert (x (owner e))) ⊆ G := by
  classical
  obtain ⟨d₀,dpos,nibble⟩ := fixed_density_joint_slices r c b hr hc
  let d := max d₀ (4*a*(r+1))
  have dp := dpos.trans_le (le_max_left d₀ (4*a*(r+1)))
  refine ⟨d,dp,fun t ht ↦ ?_⟩
  obtain ⟨v,M,vp,correct⟩ := capped_tagged_slice_rows r (4*a) (a*t) hr (by omega)
    (Nat.mul_pos ha ht)
  obtain ⟨K,kp,bulk⟩ := nibble v vp
  let N := max K (max M (4*a*(r+1)*r))
  refine ⟨N,kp.trans_le (le_max_left ..),?_⟩
  intro n m big I fi di g x S₀ j Y H G U S active labels out ys price side other jp jr
    shape top miss low
  have mn : m ≤ n := by simpa using Fintype.card_le_of_embedding g
  have su : S ⊆ U := Finset.image_mono g (Finset.subset_univ _)
  have cs : S.card = S₀.card := Finset.card_image_of_injective _ g.injective
  have nm : n ≤ a*m := price.trans (Nat.mul_le_mul_left _ ((Finset.card_le_card ys).trans
    (cs.le.trans (by simpa using Finset.card_le_univ S₀))))
  obtain ⟨B,good,loc,owners⟩ := bulk m ((le_max_left ..).trans big) I (fun _ ↦ Finset.univ \ S₀)
    (fun _ ↦ j) H labels (fun _ ↦ ⟨jr,other,by simpa using side⟩) shape (fun i s hs ↦
      (miss i s hs).trans (Nat.div_le_div_left (le_max_left ..) dpos))
  let L (i : I) := H i \ B i
  let C := sheetCones g x L
  have left (i) : L i ⊆ sliceEdges (Finset.univ \ S₀) r j := Finset.sdiff_subset.trans (shape i)
  have deg := cone_degree_of_joint_caps g x L r (m/v) out (fun i f hf ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (left i hf)).1).2) loc owners
  obtain ⟨owner,geom⟩ := shape_cones g x S₀ L out left
  let dummy := Finset.univ.filter fun e : Finset (Fin n) ↦ ∀ i, x i ∉ e
  let host := G ∪ dummy
  let legal := (lowerLayers Finset.univ S (r+1) j).filter fun e ↦ (e \ U).card = 1
  have inc : legal \ host ⊆ active \ G := by
    intro e h; obtain ⟨legalE,absent⟩ := Finset.mem_sdiff.mp h
    obtain ⟨layer,count⟩ := Finset.mem_filter.mp legalE
    have used : ∃ i, x i ∈ e := by
      by_contra! no
      exact absent (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩))
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨layer,count,used⟩,
      fun h ↦ absent (Finset.mem_union_left _ h)⟩
  have supply := child_supply_from_tagged_defect (j := j) hr ha S Y U ys su price
    ((le_max_right M _).trans ((le_max_right K _).trans (big.trans mn))) (le_max_right d₀ _) host
    (fun s hs ↦ (Finset.card_le_card (Finset.filter_subset_filter _ inc)).trans (low s hs))
  obtain ⟨p,back,inside,late,swap,facts,sep,bound⟩ := correct n
    ((le_max_left M _).trans ((le_max_right K _).trans (big.trans mn))) C host U S Y j
    (fun e ↦ x (owner e)) ys su jp (fun e ↦ (geom e).1) (fun e ↦ (geom e).2)
    (fun s hs ↦ (deg s hs).trans (Nat.div_le_div_right mn)) supply
  let F (e : ↥C) := (pathCopy r (r+1) (p e)).image (insert (x (owner e)))
  have keep (e : ↥C) (f : Finset (Fin n)) (hf : f ∈ F e) (ne : f ≠ e.val) : f ∈ G := by
    obtain ⟨z,_,eq⟩ := Finset.mem_image.mp hf
    exact (Finset.mem_union.mp ((facts e).2 f hf ne).1).resolve_right (fun h ↦
      (Finset.mem_filter.mp h).2 (owner e) (eq ▸ Finset.mem_insert_self ..))
  have costs : n / (a*t) ≤ m/t := by
    rw [← Nat.div_div_eq_div_mul]; apply Nat.div_le_div_right
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_div_le n a).trans nm) ha
  refine ⟨B,good,owner,p,back,⟨inside,late,swap,fun e ↦ ⟨(facts e).1,fun f hf ne ↦
    ⟨keep e f hf ne,((facts e).2 f hf ne).2⟩⟩,sep,fun s hs ↦
      ⟨((bound s hs).1.trans costs),((bound s hs).2.trans costs)⟩⟩,fun e ↦ ⟨(geom e).2.1,?_⟩⟩
  intro f hf; by_cases same : f = e.val
  · obtain ⟨i,z,hz,eq⟩ := mem_sheetCones.mp e.property
    exact same.symm ▸ top (mem_sheetCones.mpr ⟨i,z,(Finset.mem_sdiff.mp hz).1,eq⟩)
  · exact keep e f hf same

end MathlibExt.Combinatorics.UniversalCycles
