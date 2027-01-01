/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.CutPass

/-!
# Peeling the highest live slice while retaining the same correction words
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Peeling one live layer at block scale.** Fix $r,c,a>0$ and natural $b$. Choose $d>0$ before
$t>0$, then $N>0$. In an $n$-letter alphabet take an $m$-letter block $U$ with $m\ge N$, child
$S$, pool $Y\subseteq S$ and at most $bm$ distinct tags outside $U$. Require $n\le a|Y|$, $m\le
c|S|$ and $m\le c|U\setminus S|$. For $j<r$ assume $G$ lies in the tagged layer numbered $j+1$
and its missing $r$-degree there is at most $\lfloor m/d\rfloor$. A completed pass with cap
$\lfloor m/t\rfloor$ then leaves the host inside layer $j$. The tagged paired bulk is disjoint
from layer $j$; only recorded forward rows can spend edges there.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; physical peeling with retained words)][glockKuhnLoOsthus2023]. -/
public theorem peel_live_layer (r c b a : ℕ) (hr : 0 < r) (hc : 0 < c) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ N : ℕ, 0 < N ∧ ∀ n m : ℕ, N ≤ m → ∀ (I : Type) [Fintype I]
      [DecidableEq I] (g : Fin m ↪ Fin n) (x : I ↪ Fin n) (S₀ : Finset (Fin m)) (j : ℕ)
      (Y : Finset (Fin n)) (G : Finset (Finset (Fin n))), let U := Finset.univ.image g
      let S := S₀.image g
      let K := taggedCutLayers U S x r
      Fintype.card I ≤ b * m → (∀ i, x i ∉ U) → Y ⊆ S → n ≤ a * Y.card → m ≤ c * S₀.card →
      m ≤ c * (Finset.univ \ S₀).card → j < r → G ⊆ K (j + 1) →
      (∀ s : Finset (Fin n), s.card = r → ((K (j + 1) \ G).filter (s ⊆ ·)).card ≤ m / d) →
      ∃ (B : I → Finset (Finset (Fin m))) (R : Finset (CutRow r I (Fin n))),
        TaggedCutPass r (m / t) g x S₀ Y G (K j) B R ∧ Disjoint (sheetCones g x B) (K j) := by
  classical
  obtain ⟨d,hd,go⟩ := fixed_density_slice_rows r c b a hr hc ha
  refine ⟨d,hd,fun t ht ↦ ?_⟩
  obtain ⟨N,np,make⟩ := go t ht
  refine ⟨N,np,?_⟩
  intro n m big I fi di g x S₀ j Y G U S K labels out ys price side other jr sub miss
  let slice := sliceEdges (Finset.univ \ S₀) r (j+1)
  let H (i : I) := slice.filter fun f ↦ insert (x i) (f.image g) ∈ G
  obtain ⟨exactTop,rootHoles⟩ := read_live_slice (j := j) hr g x S₀ G out sub miss
  have exactH : sheetCones g x H = G \ K j := exactTop
  have physical (i : I) {f : Finset (Fin m)} (hf : f ∈ H i) : f.card = r ∧ (f \ S₀).card = j+1 := by
    obtain ⟨rank,pos⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hf).1
    have trim : f ∩ (Finset.univ \ S₀) = f \ S₀ := by ext; simp
    exact ⟨(Finset.mem_powersetCard.mp rank).2,trim ▸ pos⟩
  have height (e : Finset (Fin n)) (he : e ∈ sheetCones g x H) : (e \ S).card = j+1+1 := by
    obtain ⟨i,f,hf,rfl⟩ := mem_sheetCones.mp he
    exact (cone_cut_size g S₀ f (x i) (out i)).trans (congrArg (· + 1) (physical i hf).2)
  have mono : K j ⊆ K (j+1) := by
    intro e he; obtain ⟨low,rest⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp low).1,
      (Finset.mem_filter.mp low).2.trans (Nat.le_succ _)⟩,rest⟩
  have mn : m ≤ n := by simpa using Fintype.card_le_of_embedding g
  obtain ⟨B,good,owner,p,back,batch,live⟩ := make n m big I g x S₀ (j+1) Y H G labels out ys
    price side other (Nat.succ_pos _) jr (fun _ ↦ Finset.filter_subset ..)
    (exactH ▸ Finset.sdiff_subset) rootHoles (fun s hs ↦
      (Finset.card_le_card (Finset.filter_subset_filter (s ⊆ ·)
        (Finset.sdiff_subset_sdiff_left G mono))).trans
        ((miss s hs).trans (Nat.div_le_div_right mn)))
  let C := sheetCones g x (fun i ↦ H i \ B i)
  let P := sheetCones g x B
  have split : sheetCones g x H = P ∪ C := by
    rw [← sheet_cones_union]; apply congrArg (sheetCones g x); funext i
    exact Finset.eq_of_subset_of_card_le (fun f hf ↦ by
      by_cases inB : f ∈ B i
      · exact Finset.mem_union_left _ inB
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hf,inB⟩)) (Finset.card_le_card
          (Finset.union_subset (good i).1 Finset.sdiff_subset))
  have pb : P ⊆ sheetCones g x H := split ▸ Finset.subset_union_left
  have cg : C ⊆ sheetCones g x H := split ▸ Finset.subset_union_right
  have distinct : Disjoint P C := by
    apply Finset.disjoint_left.mpr; intro e h h'
    obtain ⟨i,f,hf,rfl⟩ := mem_sheetCones.mp h
    obtain ⟨l,u,hu,eq⟩ := mem_sheetCones.mp h'
    obtain ⟨il,uf⟩ := equal_cone_coordinates g x out eq; subst l; subst u
    exact (Finset.mem_sdiff.mp hu).2 hf
  let row (i : ↥C) : CutRow r I (Fin n) := (owner i,p i,back i)
  let R := Finset.univ.image row
  let F (i : ↥C) := cutFan r x (row i)
  obtain ⟨rows,record⟩ := record_descending_rows x owner p back batch (fun e ↦ by
    rw [height e.val (cg e.property)]; omega)
  have fans : R.biUnion (cutFan r x) = Finset.univ.biUnion F := record
  have covered : C ⊆ R.biUnion (cutFan r x) := fun e he ↦ fans.symm ▸ Finset.mem_biUnion.mpr
    ⟨⟨e,he⟩,Finset.mem_univ _,(batch.2.2.2.1 ⟨e,he⟩).1⟩
  have reserve : R.biUnion (cutFan r x) ⊆ G := by
    rw [fans]; intro e he; obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp he; exact (live i).2 h
  refine ⟨B,R,⟨fun i ↦ ⟨(good i).2,fun f hf ↦ ⟨(physical i ((good i).1 hf)).1,?_⟩⟩,
    rows,?_,Finset.union_subset (pb.trans (exactH ▸ Finset.sdiff_subset)) reserve,?_⟩,?_⟩
  · intro inc; have h := (physical i ((good i).1 hf)).2
    rw [Finset.sdiff_eq_empty_iff_subset.mpr inc, Finset.card_empty] at h; omega
  · apply Finset.disjoint_left.mpr; intro e h f; rw [fans] at f
    obtain ⟨i,_,hit⟩ := Finset.mem_biUnion.mp f
    by_cases same : e = i.val
    · exact Finset.disjoint_left.mp distinct h (same.symm ▸ i.property)
    · have lt := ((batch.2.2.2.1 i).2 e hit same).2.1
      change (e \ S).card < j+1+1 at lt
      exact lt.ne (height e (pb h))
  · intro e he; obtain ⟨eg,notUsed⟩ := Finset.mem_sdiff.mp he; by_contra high
    have hit : e ∈ G \ K j := Finset.mem_sdiff.mpr ⟨eg,high⟩
    rw [← exactH,split] at hit
    exact notUsed ((Finset.mem_union.mp hit).elim (Finset.mem_union_left _) (fun hc ↦
      Finset.mem_union_right _ (covered hc)))
  · exact Finset.disjoint_left.mpr fun e he low ↦ (Finset.mem_sdiff.mp (exactH ▸ pb he)).2 low

end MathlibExt.Combinatorics.UniversalCycles
