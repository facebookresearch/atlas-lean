/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.CommonFactor
import MathlibExt.Combinatorics.Erdos625.OverlapBudget
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Real

private abbrev Family (n : ℕ) := Finset (Finset (Fin n))
private abbrev homog {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  G.IsIndepSet S ∨ G.IsClique S
private abbrev meets {n : ℕ} (Q : Family n) (S : Finset (Fin n)) :=
  Q.filter (fun B => (B ∩ S).Nonempty)
private abbrev oneOff {n : ℕ} (Q : Family n) (S : Finset (Fin n)) :=
  ∃ B ∈ Q, (S \ B).card = 1 ∧ (B \ S).card ≤ 1
private abbrev Copies {n : ℕ} (Q : Family n) := Σ B : Q, Option B.val × (Σ C : Q, C.val)
private def shaped {n : ℕ} {Q : Family n} (v : Copies Q) :=
  v.2.1.elim v.1.val (fun x => v.1.val.erase x.val) ∪ {v.2.2.2.val}
private abbrev Valid {n : ℕ} (Q : Family n) (G : SimpleGraph (Fin n)) :=
  {v : Copies Q // v.1.val ≠ v.2.2.1.val ∧ G.IsIndepSet (shaped v)}

private theorem specify {n : ℕ} {Q : Family n} (hQ : Q.biUnion id = univ) {S : Finset (Fin n)}
    (h : oneOff Q S) : ∃ w : Copies Q, w.1.val ≠ w.2.2.1.val ∧ shaped w = S := by
  obtain ⟨B, hB, h1, h2⟩ := h
  obtain ⟨x, hx⟩ := card_eq_one.mp h1
  have hxB : x ∉ B := (mem_sdiff.mp (show x ∈ S \ B by rw [hx]; simp)).2
  have hxc : x ∈ Q.biUnion id := by rw [hQ]; exact mem_univ _
  obtain ⟨C, hC, hxc⟩ := mem_biUnion.mp hxc
  have hne : B ≠ C := fun he => hxB (he ▸ hxc)
  have hrest : ∃ opt : Option B, opt.elim B (fun v => B.erase v.val) = B ∩ S := by
    by_cases hz : B \ S = ∅
    · refine ⟨none, ?_⟩
      change B = B ∩ S; simpa only [hz, sdiff_empty] using sdiff_sdiff_self_left B S
    · have ho : (B \ S).card = 1 := by have hn := card_pos.mpr (nonempty_iff_ne_empty.mpr hz); omega
      obtain ⟨y, hy⟩ := card_eq_one.mp ho
      have hyB : y ∈ B := (mem_sdiff.mp (show y ∈ B \ S by rw [hy]; simp)).1
      exact ⟨some ⟨y, hyB⟩, by change B.erase y = B ∩ S; rw [erase_eq, ← hy, sdiff_sdiff_self_left]⟩
  obtain ⟨o, ho⟩ := hrest
  refine ⟨⟨⟨B,hB⟩, o, ⟨C,hC⟩, ⟨x,hxc⟩⟩, hne, ?_⟩
  change o.elim B (fun v => B.erase v.val) ∪ {x} = S
  rw [ho, ← hx, union_comm, inter_comm B S, sdiff_union_inter]

private theorem one_off_count {n : ℕ} {Q E : Family n} {G : SimpleGraph (Fin n)}
    (hc : Q.biUnion id = univ) (hE : ∀ S ∈ E, oneOff Q S ∧ homog G S) :
    E.card ≤ almostBlockCount Q G + almostBlockCount Q Gᶜ := by
  classical
  let T := Valid Q G ⊕ Valid Q Gᶜ
  let dec : T → Finset (Fin n) := Sum.elim (fun v => shaped v.val) (fun v => shaped v.val)
  have hh (S : E) : ∃ t : T, dec t = S.val := by
    obtain ⟨w, he, hw⟩ := specify hc (hE S.val S.property).1
    rcases (hE S.val S.property).2 with hI | hC
    · exact ⟨.inl ⟨w, he, hw ▸ hI⟩, hw⟩
    · have hI : Gᶜ.IsIndepSet S.val := by simpa only [isIndepSet_compl] using hC
      exact ⟨.inr ⟨w, he, hw ▸ hI⟩, hw⟩
  choose code hdec using hh
  have bound := Nat.card_le_card_of_injective code (fun x y he =>
    Subtype.ext ((hdec x).symm.trans ((congrArg dec he).trans (hdec y))))
  rw [Nat.card_eq_fintype_card (α := ↥E), Fintype.card_coe, Nat.card_sum] at bound
  exact bound

private theorem passing_meets {n a b : ℕ} {Q : Family n} {S : Finset (Fin n)}
    {G : SimpleGraph (Fin n)} (hg : passesBlockTests Q b a G) (hS : homog G S)
    (hb : b ≤ S.card) (ha : S.card ≤ a) :
    (meets Q S).card ≤ 2 ∨ S.card - (2 * (a - b) + 1) ≤ (meets Q S).card := by
  by_cases h : (meets Q S).card ≤ 2
  · exact Or.inl h
  · right; by_contra! hn
    have hi : S ∈ intermediateTests Q b a := mem_filter.mpr ⟨mem_univ _, hb, ha, by
      change 3 ≤ (meets Q S).card; omega, by
      change (meets Q S).card + 2 * (a - S.card) + 2 ≤ S.card; omega⟩
    exact hg (Or.inl ⟨S, hi, hS⟩)

/-- **Counting distinct nearly copied homogeneous sets.** Let $Q$ cover $n$ vertices, and let
$E$ be a family of distinct homogeneous sets of a graph $G$. Suppose each $S\in E$ differs from
some $B\in Q$ by adding exactly one vertex and omitting at most one. Then $|E|$ is bounded by
the sum of the almost-complete witness counts for $Q$ in $G$ and its complement.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, Definition 6.1)][heckelPanagiotou2024],
for restrictions on overlaps of ordinary partitions. -/
public theorem one_vertex_change_count {n : ℕ} {Q E : Finset (Finset (Fin n))}
    {G : SimpleGraph (Fin n)} (hc : Q.biUnion id = univ)
    (hE : ∀ S ∈ E, (∃ B ∈ Q, (S \ B).card = 1 ∧ (B \ S).card ≤ 1) ∧
      (G.IsIndepSet S ∨ G.IsClique S)) : E.card ≤ almostBlockCount Q G + almostBlockCount Q Gᶜ :=
  one_off_count hc hE

private theorem meets_bound {n : ℕ} {Q : Family n} {S B : Finset (Fin n)}
    (hd : (Q : Set (Finset (Fin n))).PairwiseDisjoint id) (hB : B ∈ Q) :
    (meets Q S).card ≤ (S \ B).card + 1 := by
  let T := (meets Q S).erase B
  have pick (A : T) : ∃ v ∈ S \ B, v ∈ A.val := by
    obtain ⟨hne, hmeet⟩ := mem_erase.mp A.property
    obtain ⟨hA, v, hv⟩ := mem_filter.mp hmeet
    obtain ⟨hva,hvs⟩ := mem_inter.mp hv
    exact ⟨v, mem_sdiff.mpr ⟨hvs, Finset.disjoint_left.mp (hd hA hB hne) hva⟩, hva⟩
  let enc (A : T) : ↥(S \ B) := ⟨(pick A).choose, (pick A).choose_spec.1⟩
  have he := Fintype.card_le_of_injective enc (fun A A' h => Subtype.ext (by
    by_contra hn
    have hA := (mem_filter.mp (mem_erase.mp A.property).2).1
    have hA' := (mem_filter.mp (mem_erase.mp A'.property).2).1
    have he' := congrArg Subtype.val h
    exact Finset.disjoint_left.mp (hd hA hA' hn) (pick A).choose_spec.2
      (show (enc A).val ∈ A'.val from he' ▸ (pick A').choose_spec.2)))
  simp only [Fintype.card_coe] at he
  by_cases hm : B ∈ meets Q S
  · rw [show T.card = (meets Q S).card - 1 from card_erase_of_mem hm] at he; omega
  · simpa only [T, erase_eq_of_notMem hm] using he.trans (Nat.le_succ _)

private theorem witness_in_two {n : ℕ} {Q : Family n} {S B : Finset (Fin n)}
    (hc : Q.biUnion id = univ) (hB : B ∈ Q) (hz : (meets Q S).card ≤ 2)
    (hbig : 2 ≤ (B ∩ S).card) (hrest : 2 ≤ (S \ B).card) :
    ∃ C ∈ Q, B ≠ C ∧ S \ B ⊆ C := by
  have hBm : B ∈ meets Q S := mem_filter.mpr ⟨hB, card_pos.mp (by omega)⟩
  let I := (meets Q S).erase B
  have hI : I.card ≤ 1 := by dsimp only [I]; rw [card_erase_of_mem hBm]; omega
  have get (v : Fin n) (hv : v ∈ S \ B) : ∃ C ∈ I, v ∈ C := by
    obtain ⟨hS, hNB⟩ := mem_sdiff.mp hv
    obtain ⟨C, hC, hvC⟩ := mem_biUnion.mp (show v ∈ Q.biUnion id by rw [hc]; exact mem_univ _)
    have hne : C ≠ B := fun e => hNB (e ▸ hvC)
    exact ⟨C, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hC, v, mem_inter.mpr ⟨hvC,hS⟩⟩⟩, hvC⟩
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (S \ B).card)
  obtain ⟨C, hC, _⟩ := get v hv
  refine ⟨C, (mem_filter.mp (mem_erase.mp hC).2).1, (mem_erase.mp hC).1.symm, fun x hx => ?_⟩
  obtain ⟨D, hD, hxD⟩ := get x hx
  exact Finset.card_le_one.mp hI D hD C hC ▸ hxD

private theorem large_near {n a b : ℕ} {Q : Family n} {S B : Finset (Fin n)}
    {G : SimpleGraph (Fin n)}
    (hd : (Q : Set (Finset (Fin n))).PairwiseDisjoint id) (hc : Q.biUnion id = univ)
    (hgood : passesBlockTests Q b a G) (hS : homog G S) (hb : b ≤ S.card) (ha : S.card ≤ a)
    (hB : B ∈ Q) (hbig : 2 * (a - b) + 2 < (B ∩ S).card) : (S \ B).card ≤ 1 := by
  by_contra! hlarge
  have hmeet := meets_bound (S := S) hd hB
  have hcut := card_inter_add_card_sdiff S B
  rw [inter_comm] at hcut
  rcases passing_meets hgood hS hb ha with hz | hz
  · obtain ⟨C,hC,hne,hsub⟩ := witness_in_two hc hB hz (by omega : 2 ≤ (B ∩ S).card) hlarge
    have he : B ∩ S ∪ S \ B = S := by rw [union_comm, inter_comm, sdiff_union_inter]
    have bad {H : SimpleGraph (Fin n)} (hI : H.IsIndepSet S) : badTwoBlock Q b H :=
      ⟨B, hB, C, hC, hne, B ∩ S, inter_subset_left, S \ B, hsub, by omega, hlarge, by omega,
        by rw [he]; exact hI⟩
    rcases hS with hI | hC
    · exact hgood (Or.inr (Or.inl (Or.inl (bad hI))))
    · have hh : Gᶜ.IsIndepSet S := by simpa only [isIndepSet_compl] using hC
      exact hgood (Or.inr (Or.inl (Or.inr (bad hh))))
  · omega

private theorem find_large {n a b : ℕ} {Q : Family n} {S : Finset (Fin n)}
    (hc : Q.biUnion id = univ) (hb : b ≤ S.card) (hgap : 2 * (2 * (a - b) + 2) < b)
    (hz : (meets Q S).card ≤ 2) : ∃ B ∈ Q, 2 * (a - b) + 2 < (B ∩ S).card := by
  by_contra! hn
  let I := meets Q S
  have hsub : S ⊆ I.biUnion (fun B => B ∩ S) := by
    intro x hx
    obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp (show x ∈ Q.biUnion id by rw [hc]; exact mem_univ _)
    exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hB, x, mem_inter.mpr ⟨hxB,hx⟩⟩,
      mem_inter.mpr ⟨hxB,hx⟩⟩
  have h := (card_le_card hsub).trans (card_biUnion_le.trans
    (I.sum_le_card_nsmul (fun B => (B ∩ S).card) _ (fun B hB => hn _ (mem_filter.mp hB).1)))
  have h' := Nat.mul_le_mul_right (2 * (a - b) + 2) hz
  change S.card ≤ (meets Q S).card * (2 * (a - b) + 2) at h
  omega

private noncomputable abbrev cap (n : ℕ) := ⌊(log n) ^ 3⌋₊
private theorem witness_cap {n a b : ℕ} {P : Family n} {G : SimpleGraph (Fin n)}
    (hg : passesBlockTests P b a G) : almostBlockCount P G + almostBlockCount P Gᶜ ≤ cap n := by
  by_contra! hn; exact hg (Or.inr (Or.inr hn))

private theorem exception_count {n a b : ℕ} {P Q E : Family n} {G : SimpleGraph (Fin n)}
    (hdP : (P : Set (Finset (Fin n))).PairwiseDisjoint id) (hPc : P.biUnion id = univ)
    (hQc : Q.biUnion id = univ) (hp : passesBlockTests P b a G) (hq : passesBlockTests Q b a G)
    (hgP : ∀ S ∈ P, homog G S) (hgQ : ∀ S ∈ Q, homog G S) (heP : E ⊆ P)
    (hs : ∀ S ∈ E, 2 ≤ S.card) (hd : ∀ S ∈ E, S ∉ Q)
    (hclose : ∀ S ∈ E, ∃ B ∈ Q, (S \ B).card ≤ 1 ∧ (B \ S).card ≤ 1) : E.card ≤ 2 * cap n := by
  classical
  let E₁ := E.filter (oneOff Q)
  let E₂ := E \ E₁
  let Z := Q.filter (oneOff P)
  have h1 : E₁.card ≤ cap n := (one_off_count hQc fun S hS =>
    ⟨(mem_filter.mp hS).2, hgP _ (heP (mem_filter.mp hS).1)⟩).trans (witness_cap hq)
  have hZ : Z.card ≤ cap n := (one_off_count hPc fun S hS =>
    ⟨(mem_filter.mp hS).2, hgQ _ (mem_filter.mp hS).1⟩).trans (witness_cap hp)
  have get (S : E₂) : ∃ B : Z, S.val ⊆ B.val ∧ (B.val \ S.val).card = 1 := by
    obtain ⟨he, hnot⟩ := mem_sdiff.mp S.property
    obtain ⟨B, hB, hleft, hright⟩ := hclose _ he
    have hn : ¬ oneOff Q S.val := fun hh => hnot (mem_filter.mpr ⟨he,hh⟩)
    have hzero : (S.val \ B).card = 0 := by
      by_contra! h; exact hn ⟨B,hB,by omega,hright⟩
    have hsub : S.val ⊆ B := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hzero)
    have ho : (B \ S.val).card = 1 := by
      by_contra! hx
      have hzero : (B \ S.val).card = 0 := by omega
      have hsub' := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hzero)
      exact hd _ he ((Finset.Subset.antisymm hsub hsub') ▸ hB)
    exact ⟨⟨B, mem_filter.mpr ⟨hB, S.val, heP he, ho, hleft⟩⟩, hsub, ho⟩
  choose pick hsub hrem using get
  have hinj : Function.Injective pick := by
    intro S T he
    apply Subtype.ext
    by_contra hne
    have hS := (mem_sdiff.mp S.property).1
    have hT := (mem_sdiff.mp T.property).1
    have dis : Disjoint T.val S.val := hdP (heP hT) (heP hS) (fun h => hne h.symm)
    have hsmall : T.val ⊆ (pick S).val \ S.val := subset_sdiff.mpr
      ⟨he ▸ hsub T, dis⟩
    have hcard := card_le_card hsmall
    rw [hrem] at hcard
    exact (by have h := hs T.val hT; omega)
  have h2 := Fintype.card_le_of_injective pick hinj
  simp only [Fintype.card_coe] at h2
  have hadd : E₂.card = E.card - E₁.card := card_sdiff_of_subset (filter_subset ..)
  have hle : E₁.card ≤ E.card := card_le_card (filter_subset ..)
  omega

/-- **Residual edge collisions for two good partitions.** Let $P,Q$ be partitions of the $n$
vertices into blocks of sizes in $[b,a]$, with $b>2(2(a-b)+2)$. Suppose both are homogeneous in
the same graph and pass all three partition tests. For any family $H\subseteq P$ of blocks not
in $Q$, put $s=\sum_{A\in H}|A|$. Then
$g(H,Q)\le\lfloor s/b\rfloor\binom{2(a-b)+2}{2}+2\lfloor(\log n)^3\rfloor\binom{a+1}{2}$.
The first term counts collisions in blocks meeting many partners; the second covers nearly
identical noncommon blocks in either direction.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, Definition 6.1)][heckelPanagiotou2024],
for restrictions on overlaps of ordinary partitions.
The combinatorial bounds here use the stated homogeneous-block tests. -/
public theorem good_residual_collisions {n a b : ℕ} (P Q H : Finset (Finset (Fin n)))
    (G : SimpleGraph (Fin n)) (hgap : 2 * (2 * (a - b) + 2) < b)
    (hp : (P : Set (Finset (Fin n))).PairwiseDisjoint id) (hPc : P.biUnion id = univ)
    (hq : (Q : Set (Finset (Fin n))).PairwiseDisjoint id) (hQc : Q.biUnion id = univ)
    (hP : ∀ A ∈ P, b ≤ A.card ∧ A.card ≤ a ∧ (G.IsIndepSet A ∨ G.IsClique A))
    (hQ : ∀ B ∈ Q, b ≤ B.card ∧ B.card ≤ a ∧ (G.IsIndepSet B ∨ G.IsClique B))
    (hgP : passesBlockTests P b a G) (hgQ : passesBlockTests Q b a G) (hH : H ⊆ P)
    (hnot : ∀ A ∈ H, A ∉ Q) : jointPairCount H Q ≤
      ((∑ A ∈ H, A.card) / b) * (2 * (a - b) + 2).choose 2 +
        2 * ⌊(log n) ^ 3⌋₊ * (a + 1).choose 2 := by
  classical
  let E := H.filter (fun S => (meets Q S).card ≤ 2)
  have hEH : E ⊆ H := filter_subset ..
  have hex : E.card ≤ 2 * cap n := by
    apply exception_count hp hPc hQc hgP hgQ (fun S hS => (hP S hS).2.2)
      (fun S hS => (hQ S hS).2.2) (hEH.trans hH)
      (fun S hS => (by omega : 2 ≤ b).trans (hP S (hH (hEH hS))).1)
      (fun S hS => hnot S (hEH hS))
    intro S hS
    obtain ⟨hSh, hz⟩ := mem_filter.mp hS
    obtain ⟨hl, hu, hg⟩ := hP S (hH hSh)
    obtain ⟨B,hB,hx⟩ := find_large hQc hl hgap hz
    obtain ⟨hlB, huB, hgB⟩ := hQ B hB
    refine ⟨B,hB,large_near hq hQc hgQ hg hl hu hB hx, ?_⟩
    exact large_near hp hPc hgP hgB hlB huB (hH hSh) (inter_comm B S ▸ hx)
  let d := 2 * (a - b) + 1
  have hb := Finset.overlap_pairs_le_budget H Q E (d := d) (a := a) (b := b) (by omega) hq
    (fun S hS => ⟨(hP S (hH hS)).1, (hP S (hH hS)).2.1⟩) (fun S hS hn => by
      have hx := hP S (hH hS)
      have hmeet := passing_meets hgQ hx.2.2 hx.1 hx.2.1
      have ht := hmeet.resolve_left (fun hz => hn (mem_filter.mpr ⟨hS,hz⟩))
      simpa only [d, meets, inter_comm S, Finset.card_pos] using ht)
  exact hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hex) _)

/-- **Exclusion and multiplicity of large transmuted cells.** Suppose partitions $P,Q$ of the
$n$ vertices are homogeneous in a single graph, pass the three block tests, and have sizes in
$[b,a]$ with $2(2(a-b)+2)<b$. Let $H\subseteq P$ contain only blocks not in $Q$. Of all pairs
$(A,B)\in H\times Q$, at most $2\lfloor(\log n)^3\rfloor$ have $|A\cap B|>2(a-b)+2$.
Every such intersection omits at most one vertex from each of $A,B$, so it has size at least
$b-1$. In particular no cell size lies strictly between $2(a-b)+2$ and $b-1$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, Definition 6.1)][heckelPanagiotou2024],
for restrictions on overlaps of ordinary partitions.
The combinatorial bounds here use the stated homogeneous-block tests. -/
public theorem good_large_overlap_cells {n a b : ℕ} (P Q H : Finset (Finset (Fin n)))
    (G : SimpleGraph (Fin n)) (hgap : 2 * (2 * (a - b) + 2) < b)
    (hp : (P : Set (Finset (Fin n))).PairwiseDisjoint id) (hPc : P.biUnion id = univ)
    (hq : (Q : Set (Finset (Fin n))).PairwiseDisjoint id) (hQc : Q.biUnion id = univ)
    (hP : ∀ A ∈ P, b ≤ A.card ∧ A.card ≤ a ∧ (G.IsIndepSet A ∨ G.IsClique A))
    (hQ : ∀ B ∈ Q, b ≤ B.card ∧ B.card ≤ a ∧ (G.IsIndepSet B ∨ G.IsClique B))
    (hgP : passesBlockTests P b a G) (hgQ : passesBlockTests Q b a G) (hH : H ⊆ P)
    (hnot : ∀ A ∈ H, A ∉ Q) :
    let K := (H ×ˢ Q).filter (fun z => 2 * (a - b) + 2 < (z.1 ∩ z.2).card)
    (∀ z ∈ K, (z.1 \ z.2).card ≤ 1 ∧ (z.2 \ z.1).card ≤ 1 ∧ b - 1 ≤ (z.1 ∩ z.2).card) ∧
      K.card ≤ 2 * ⌊(log n) ^ 3⌋₊ := by
  intro K
  have spec {z} (hz : z ∈ K) := mem_product.mp (mem_filter.mp hz).1
  have close (z) (hz : z ∈ K) : (z.1 \ z.2).card ≤ 1 ∧ (z.2 \ z.1).card ≤ 1 := by
    obtain ⟨hA, hB⟩ := spec hz
    obtain ⟨lA, uA, gA⟩ := hP z.1 (hH hA)
    obtain ⟨lB, uB, gB⟩ := hQ z.2 hB
    have h := (mem_filter.mp hz).2
    exact ⟨large_near hq hQc hgQ gA lA uA hB (by simpa only [inter_comm] using h),
      large_near hp hPc hgP gB lB uB (hH hA) h⟩
  constructor
  · intro z hz
    obtain ⟨hA, hB⟩ := close z hz
    have hs := (hP z.1 (hH (spec hz).1)).1
    have hc := card_inter_add_card_sdiff z.1 z.2
    exact ⟨hA, hB, by omega⟩
  let E := K.image Prod.fst
  have inj : Set.InjOn Prod.fst (K : Set (Finset (Fin n) × Finset (Fin n))) := by
    rintro ⟨A,B⟩ hz ⟨A',B'⟩ hz' he
    change A = A' at he; subst A'; apply congrArg (Prod.mk A)
    by_contra hn
    have dis := hq (spec hz').2 (spec hz).2 (fun eq => hn eq.symm)
    have sub : A ∩ B' ⊆ A \ B := fun x hx => mem_sdiff.mpr
      ⟨(mem_inter.mp hx).1, Finset.disjoint_left.mp dis (mem_inter.mp hx).2⟩
    have hsmall := (card_le_card sub).trans (close _ hz).1
    have hbig := (mem_filter.mp hz').2
    change 2 * (a - b) + 2 < (A ∩ B').card at hbig; omega
  have hEH : E ⊆ H := by
    intro A hA; obtain ⟨z, hz, rfl⟩ := mem_image.mp hA; exact (spec hz).1
  rw [← card_image_of_injOn inj]
  apply exception_count hp hPc hQc hgP hgQ (fun S hS => (hP S hS).2.2)
    (fun S hS => (hQ S hS).2.2) (hEH.trans hH)
    (fun S hS => (by omega : 2 ≤ b).trans (hP S (hH (hEH hS))).1) (fun S hS => hnot S (hEH hS))
  intro A hA
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hA
  exact ⟨z.2, (spec hz).2, close z hz⟩

private abbrev repeated {n : ℕ} (S B : Finset (Fin n)) :=
  if 2 ≤ (S ∩ B).card then (S ∩ B).card else 0

private theorem repeated_row {n : ℕ} (S : Finset (Fin n)) (Q : Family n)
    (hd : (Q : Set (Finset (Fin n))).PairwiseDisjoint id) :
    (∑ B ∈ Q, repeated S B) ≤ S.card ∧
    (∑ B ∈ Q, repeated S B) ≤ 2 * (S.card - (meets Q S).card) := by
  let d (B : Finset (Fin n)) := (S ∩ B).card
  have htotal : (∑ B ∈ Q, d B) ≤ S.card := by
    have hh : (Q : Set (Finset (Fin n))).PairwiseDisjoint (fun B => S ∩ B) :=
      fun A hA B hB hne => (hd hA hB hne).mono inter_subset_right inter_subset_right
    dsimp only [d]; rw [← card_biUnion hh]
    exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_left)
  have hc : (∑ B ∈ Q, (d B - 1)) + (meets Q S).card = ∑ B ∈ Q, d B := by
    rw [meets, card_filter, ← sum_add_distrib]; apply sum_congr rfl
    intro B hB
    change d B - 1 + (if (B ∩ S).Nonempty then 1 else 0) = d B
    simp only [inter_comm B S, ← Finset.card_pos, d]; split_ifs <;> omega
  constructor
  · apply le_trans _ htotal; exact sum_le_sum fun B _ => by
      dsimp only [repeated, d]; split_ifs <;> omega
  · have hh : (∑ B ∈ Q, repeated S B) ≤ ∑ B ∈ Q, 2 * (d B - 1) := sum_le_sum fun B _ => by
      dsimp only [repeated, d]; split_ifs <;> omega
    rw [← Finset.mul_sum] at hh; omega

/-- **Total volume in nonsingleton residual cells.** Under the joint goodness hypotheses for
partitions with block sizes in $[b,a]$, where $2(2(a-b)+2)<b$, let $H$ consist of noncommon
rows and $T$ be any subfamily of the columns. The total number of vertices in intersections
of $H\times T$ of size at least two is at most $2(2(a-b)+1)|H|+2\lfloor(\log n)^3\rfloor a$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, Definition 6.1)][heckelPanagiotou2024],
for restrictions on overlaps of ordinary partitions.
The combinatorial bounds here use the stated homogeneous-block tests. -/
public theorem good_residual_volume {n a b : ℕ} (P Q H T : Finset (Finset (Fin n)))
    (G : SimpleGraph (Fin n)) (hgap : 2 * (2 * (a - b) + 2) < b)
    (hp : (P : Set (Finset (Fin n))).PairwiseDisjoint id) (hPc : P.biUnion id = univ)
    (hq : (Q : Set (Finset (Fin n))).PairwiseDisjoint id) (hQc : Q.biUnion id = univ)
    (hP : ∀ A ∈ P, b ≤ A.card ∧ A.card ≤ a ∧ (G.IsIndepSet A ∨ G.IsClique A))
    (hQ : ∀ B ∈ Q, b ≤ B.card ∧ B.card ≤ a ∧ (G.IsIndepSet B ∨ G.IsClique B))
    (hgP : passesBlockTests P b a G) (hgQ : passesBlockTests Q b a G) (hH : H ⊆ P)
    (hnot : ∀ A ∈ H, A ∉ Q) (hT : T ⊆ Q) :
    (∑ A ∈ H, ∑ B ∈ T, if 2 ≤ (A ∩ B).card then (A ∩ B).card else 0) ≤
      2 * (2 * (a - b) + 1) * H.card + 2 * ⌊(log n)^3⌋₊ * a := by
  let K := (H ×ˢ Q).filter (fun z => 2 * (a - b) + 2 < (z.1 ∩ z.2).card)
  let E := H.filter (fun A => (meets Q A).card ≤ 2)
  have hk : K.card ≤ 2 * cap n :=
    (good_large_overlap_cells P Q H G hgap hp hPc hq hQc hP hQ hgP hgQ hH hnot).2
  have sub : E ⊆ K.image Prod.fst := by
    intro A hA
    obtain ⟨hA', ht⟩ := mem_filter.mp hA
    obtain ⟨B, hB, he⟩ := find_large hQc (hP A (hH hA')).1 hgap ht
    exact mem_image.mpr ⟨(A,B), mem_filter.mpr ⟨mem_product.mpr ⟨hA', hB⟩,
      by simpa only [inter_comm] using he⟩, rfl⟩
  have hE := (card_le_card sub).trans (card_image_le.trans hk)
  let d := 2 * (a - b) + 1
  have hrow (A : Finset (Fin n)) (hA : A ∈ H) : (∑ B ∈ T, repeated A B) ≤
      2 * d + (if A ∈ E then a else 0) := by
    apply (sum_le_sum_of_subset (f := repeated A) hT).trans
    obtain ⟨h1,h2⟩ := repeated_row A Q hq
    obtain ⟨hl, hu, hg⟩ := hP A (hH hA)
    split_ifs with he
    · omega
    · have hh := (passing_meets hgQ hg hl hu).resolve_left (fun h => he (mem_filter.mpr ⟨hA,h⟩))
      change A.card - d ≤ _ at hh; omega
  apply (sum_le_sum hrow).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hsub : H.filter (· ∈ E) ⊆ E := fun _ h => (mem_filter.mp h).2
  exact add_le_add (Nat.mul_comm ..).le (Nat.mul_le_mul_right a ((card_le_card hsub).trans hE))

end SimpleGraph.BoundedColoring
