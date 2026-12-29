/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GeneDuplicationSpeciesTreeDefs
import CSLibExt.Bioinformatics.Phylogenetics.Splits
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin

/-!
# Gene duplication belongs to NP

`geneDuplicationSpeciesTree_mem_NP` uses a species hierarchy and a list covering the
duplications, indexed by gene-tree occurrence. Nested polynomial-time scans check hierarchy
validity and duplication coverage. Species occurrence bounds the size of the hierarchy.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeneDuplicationSpeciesTree

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)
open Readable (input)

private abbrev Cluster := List ℕ
private abbrev Family := List Cluster

private def clusterFamily (h : Family) : Finset (Finset ℕ) :=
  (h.map List.toFinset).toFinset

private theorem cluster_mem {h : Family} {C : Finset ℕ} :
    C ∈ clusterFamily h ↔ ∃ c ∈ h, c.toFinset = C := by
  simp [clusterFamily]

section Tests

variable {α : Type} [BitstringEncoding α] {a b c : α → List ℕ} {n : α → ℕ}
  {f : α → List (List ℕ)}

private theorem subsetTest (ha : Readable a) (hb : Readable b) :
    Test (fun z => (a z).toFinset ⊆ (b z).toFinset) := by
  simp only [Finset.subset_iff, List.mem_toFinset]
  apply Test.all ha
  exact Test.mem input.snd hb.lift

private theorem equalityTest (ha : Readable a) (hb : Readable b) :
    Test (fun z => (a z).toFinset = (b z).toFinset) := by
  simpa only [le_antisymm_iff] using (subsetTest ha hb).and (subsetTest hb ha)

private theorem properTest (ha : Readable a) (hb : Readable b) :
    Test (fun z => (a z).toFinset ⊂ (b z).toFinset) := by
  simp only [Finset.ssubset_iff_subset_ne, ne_eq]
  exact (subsetTest ha hb).and (equalityTest ha hb).not

private theorem singletonTest (hn : Readable n) (ha : Readable a) :
    Test (fun z => (a z).toFinset = {n z}) := by
  simp only [Finset.eq_singleton_iff_unique_mem, List.mem_toFinset]
  apply Test.and (Test.mem hn ha)
  apply Test.all ha
  exact Test.eq input.snd hn.lift

private theorem disjointTest (ha : Readable a) (hb : Readable b) :
    Test (fun z => Disjoint (a z).toFinset (b z).toFinset) := by
  simp only [Finset.disjoint_left, List.mem_toFinset]
  apply Test.all ha
  exact (Test.mem input.snd hb.lift).not

private theorem splitTest (ha : Readable a) (hb : Readable b) (hc : Readable c) :
    Test (fun z => Disjoint (a z).toFinset (b z).toFinset ∧
      (a z).toFinset ∪ (b z).toFinset = (c z).toFinset) := by
  apply Test.and (disjointTest ha hb)
  simp only [le_antisymm_iff, Finset.union_subset_iff]
  apply Test.and ((subsetTest ha hc).and (subsetTest hb hc))
  simp only [Finset.subset_iff, Finset.mem_union, List.mem_toFinset]
  apply Test.all hc
  exact (Test.mem input.snd ha.lift).or (Test.mem input.snd hb.lift)

/-- An enumerated range contains zero when positive, stays inside its bound, and is closed under
successors inside the bound. Repeated entries are allowed. -/
private def rangeRules (n : ℕ) (xs : Cluster) : Prop :=
  (0 < n → 0 ∈ xs) ∧ ∀ x ∈ xs, x < n ∧ (x + 1 < n → x + 1 ∈ xs)

private theorem rangeRules_iff (n : ℕ) (xs : Cluster) :
    rangeRules n xs ↔ xs.toFinset = Finset.range n := by
  constructor
  · intro h
    have covered (x : ℕ) : x < n → x ∈ xs := by
      induction x with
      | zero => exact h.1
      | succ x ih =>
        intro hx
        exact (h.2 x (ih (by omega))).2 hx
    ext x
    simp only [List.mem_toFinset, Finset.mem_range]
    exact ⟨fun hx => (h.2 x hx).1, covered x⟩
  · intro h
    have hx (x : ℕ) : x ∈ xs ↔ x < n := by
      rw [← List.mem_toFinset, h, Finset.mem_range]
    exact ⟨(hx 0).mpr, fun x hmem => ⟨(hx x).mp hmem, (hx (x + 1)).mpr⟩⟩

private theorem rangeTest (hn : Readable n) (ha : Readable a) :
    Test (fun z => (a z).toFinset = Finset.range (n z)) := by
  simp only [← rangeRules_iff, rangeRules]
  apply Test.and ((Test.lt (.const 0) hn).imp (Test.mem (.const 0) ha))
  apply Test.all ha
  have next : Readable (fun z : α × ℕ => z.2 + 1) := input.snd.add (.const 1)
  exact (Test.lt input.snd hn.lift).and ((Test.lt next hn.lift).imp (Test.mem next ha.lift))

private theorem laminarTest (ha : Readable a) (hb : Readable b) :
    Test (fun z => (a z).toFinset ⊆ (b z).toFinset ∨ (b z).toFinset ⊆ (a z).toFinset ∨
      Disjoint (a z).toFinset (b z).toFinset) :=
  (subsetTest ha hb).or ((subsetTest hb ha).or (disjointTest ha hb))

private theorem canSplitTest (hf : Readable f) (ha : Readable a) :
    Test (fun z => ∃ D ∈ clusterFamily (f z), ∃ E ∈ clusterFamily (f z),
      Disjoint D E ∧ D ∪ E = (a z).toFinset) := by
  simp only [cluster_mem, exists_exists_and_eq_and]
  apply Test.ex hf
  apply Test.ex hf.lift
  exact splitTest input.fst.snd input.snd ha.lift.lift

private theorem smallClusterTest (ha : Readable a) :
    Test (fun z => (a z).toFinset.card ≤ 1) := by
  simp only [Finset.card_le_one, List.mem_toFinset]
  apply Test.all ha
  apply Test.all ha.lift
  exact Test.eq input.fst.snd input.snd

private def hierarchyRules (r : Finset ℕ) (h : Finset (Finset ℕ)) : Prop :=
  (∀ C ∈ h, C.Nonempty ∧ C ⊆ r ∧
    (∀ D ∈ h, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) ∧
    (1 < C.card → ∃ D ∈ h, ∃ E ∈ h, Disjoint D E ∧ D ∪ E = C)) ∧
  ∀ x ∈ r, {x} ∈ h

private theorem hierarchyRulesTest (ha : Readable a) (hf : Readable f) :
    Test (fun z => hierarchyRules (a z).toFinset (clusterFamily (f z))) := by
  unfold hierarchyRules
  apply Test.and
  · simp only [clusterFamily, List.mem_toFinset, List.forall_mem_map, List.toFinset_nonempty_iff,
      ← List.length_pos_iff]
    apply Test.all hf
    have hc : Readable (fun z : α × Cluster => z.2) := input.snd
    apply Test.and (Test.lt (.const 0) hc.len)
    apply Test.and (subsetTest hc ha.lift)
    apply Test.and
    · apply Test.all hf.lift
      exact laminarTest hc.lift input.snd
    · simpa only [clusterFamily, List.mem_toFinset, not_le] using
        (smallClusterTest hc).not.imp (canSplitTest hf.lift hc)
  · simp only [List.mem_toFinset, cluster_mem]
    apply Test.all ha
    apply Test.ex hf.lift
    exact singletonTest input.fst.snd input.snd

private theorem hierarchyTest (hn : Readable n) (hf : Readable f) :
    Test (fun z => IsBinaryHierarchy (Finset.range (n z)) (clusterFamily (f z))) := by
  have root (z : α) : (∃ r ∈ f z, r.toFinset = Finset.range (n z) ∧
      hierarchyRules r.toFinset (clusterFamily (f z))) ↔
      IsBinaryHierarchy (Finset.range (n z)) (clusterFamily (f z)) := by
    constructor
    · rintro ⟨r, hr, he, rules⟩
      rw [he] at rules
      obtain ⟨h, hs⟩ := rules
      exact ⟨cluster_mem.mpr ⟨r, hr, he⟩, fun C hc => ⟨(h C hc).1, (h C hc).2.1⟩, hs,
        fun C hc => (h C hc).2.2.1, fun C hc => (h C hc).2.2.2⟩
    · rintro ⟨hr, hsub, hsing, hlam, hsplit⟩
      obtain ⟨r, hr, he⟩ := cluster_mem.mp hr
      refine ⟨r, hr, he, ?_⟩
      rw [he]
      exact ⟨fun C hc => ⟨(hsub C hc).1, (hsub C hc).2, hlam C hc, hsplit C hc⟩, hsing⟩
  simp only [← root]
  apply Test.ex hf
  exact (rangeTest hn.lift input.snd).and (hierarchyRulesTest input.snd hf.lift)

private abbrev Instance := GeneDuplicationSpeciesTreeInstance
private abbrev Charges := List (ℕ × Cluster)
private abbrev Certificate := Family × Cluster × Charges
private abbrev Input := Instance × Certificate

variable {g : α → GeneTree}

private theorem geneTest (hn : Readable n) (hg : Readable g) :
    Test (fun z => (∀ s ∈ (g z).1, s < n z) ∧
      IsBinaryHierarchy (Finset.range (g z).1.length) (geneClusters (g z))) := by
  refine Test.and ?_ (hierarchyTest hg.fst.len hg.snd)
  apply Test.all hg.fst
  exact Test.lt input.snd hn.lift

private theorem instanceTest : Test (fun z : Input =>
    WellFormed z.1 ∧ IsBinaryHierarchy (Finset.range z.1.1) (clusterFamily z.2.1)) := by
  have valid (z : Input) :
      (0 < z.1.1 ∧ IsBinaryHierarchy (Finset.range z.1.1) (clusterFamily z.2.1) ∧
      (∀ G ∈ z.1.2.1, (∀ s ∈ G.1, s < z.1.1) ∧
        IsBinaryHierarchy (Finset.range G.1.length) (geneClusters G)) ∧
      ∀ r ∈ z.2.1, ∀ s ∈ r, ∃ G ∈ z.1.2.1, s ∈ G.1) ↔
      WellFormed z.1 ∧ IsBinaryHierarchy (Finset.range z.1.1) (clusterFamily z.2.1) := by
    constructor
    · rintro ⟨hpos, hs, hg, hcover⟩
      refine ⟨⟨hpos, ?_, ?_⟩, hs⟩
      · intro s hlt
        obtain ⟨r, hr, he⟩ := cluster_mem.mp hs.1
        exact hcover r hr s (List.mem_toFinset.mp (he ▸ Finset.mem_range.mpr hlt))
      · intro G hG
        refine ⟨(hg G hG).1, ?_, (hg G hG).2⟩
        intro c hc x hx
        have hC : c.toFinset ∈ geneClusters G := cluster_mem.mpr ⟨c, hc, rfl⟩
        exact Finset.mem_range.mp ((hg G hG).2.2.1 _ hC |>.2 (List.mem_toFinset.mpr hx))
    · rintro ⟨⟨hpos, hcover, hg⟩, hs⟩
      refine ⟨hpos, hs, fun G hG => ⟨(hg G hG).1, (hg G hG).2.2⟩, ?_⟩
      intro r hr s hm
      exact hcover s (Finset.mem_range.mp ((hs.2.1 _ (cluster_mem.mpr ⟨r, hr, rfl⟩)).2
        (List.mem_toFinset.mpr hm)))
  simp only [← valid]
  have hi : Readable (fun z : Input => z.1) := input.fst
  have hs : Readable (fun z : Input => z.2.1) := input.snd.fst
  apply Test.and (Test.lt (.const 0) hi.fst)
  apply Test.and (hierarchyTest hi.fst hs)
  apply Test.and
  · apply Test.all hi.snd.fst
    exact geneTest hi.fst.lift input.snd
  · apply Test.all hs
    apply Test.all input.snd
    apply Test.ex hi.snd.fst.lift.lift
    exact Test.mem input.fst.snd input.snd.fst

private theorem labelsInsideTest (hg : Readable g) (ha : Readable a) (hb : Readable b) :
    Test (fun z => species (g z) (a z).toFinset ⊆ (b z).toFinset) := by
  simp only [species, Finset.image_subset_iff, List.mem_toFinset]
  apply Test.all ha
  exact Test.mem (hg.fst.lift.get input.snd 0) hb.lift

private theorem duplicationTest (hf : Readable f) (hg : Readable g) (ha : Readable a) :
    Test (fun z => IsDuplication (clusterFamily (f z)) (g z) (a z).toFinset) := by
  simp only [IsDuplication, geneClusters, clusterFamily, List.mem_toFinset, List.forall_mem_map]
  simp only [List.mem_map, exists_exists_and_eq_and]
  apply Test.ex hg.snd
  apply Test.and (properTest input.snd ha.lift)
  apply Test.and
  · apply Test.all hg.snd.lift
    exact (properTest input.fst.snd input.snd).imp (properTest input.snd ha.lift.lift).not
  · apply Test.all hf.lift
    exact (labelsInsideTest hg.lift.lift input.fst.snd input.snd).imp
      (labelsInsideTest hg.lift.lift ha.lift.lift input.snd)

private theorem chargeTest {cs : α → Charges} (hc : Readable cs) (hn : Readable n)
    (ha : Readable a) :
    Test (fun z => ∃ row ∈ cs z, row.1 = n z ∧ row.2.toFinset = (a z).toFinset) := by
  apply Test.ex hc
  exact (Test.eq input.snd.fst hn.lift).and (equalityTest input.snd.snd ha.lift)

private def geneAt (gs : List GeneTree) (j : ℕ) : GeneTree :=
  gs.getD j ([], [])

private theorem coverageTest : Test (fun z : Input =>
    ∀ j ∈ z.2.2.1, ∀ C ∈ geneClusters (geneAt z.1.2.1 j),
      IsDuplication (clusterFamily z.2.1) (geneAt z.1.2.1 j) C →
        ∃ row ∈ z.2.2.2, row.1 = j ∧ row.2.toFinset = C) := by
  simp only [geneClusters, List.mem_toFinset, List.forall_mem_map]
  apply Test.all input.snd.snd.fst
  have hg : Readable (fun z : Input × ℕ => geneAt z.1.1.2.1 z.2) :=
    input.fst.fst.snd.fst.get input.snd ([], [])
  apply Test.all hg.snd
  exact (duplicationTest input.fst.fst.snd.fst hg.lift input.snd).imp
    (chargeTest input.fst.fst.snd.snd.snd input.fst.snd input.snd)

private def certifies (z : Input) : Prop :=
  (WellFormed z.1 ∧ IsBinaryHierarchy (Finset.range z.1.1) (clusterFamily z.2.1)) ∧
    z.2.2.1.toFinset = Finset.range z.1.2.1.length ∧ z.2.2.2.length ≤ z.1.2.2 ∧
    ∀ j ∈ z.2.2.1, ∀ C ∈ geneClusters (geneAt z.1.2.1 j),
      IsDuplication (clusterFamily z.2.1) (geneAt z.1.2.1 j) C →
        ∃ row ∈ z.2.2.2, row.1 = j ∧ row.2.toFinset = C

private theorem certificateTest : Test certifies := by
  unfold certifies
  apply Test.and instanceTest
  apply Test.and (rangeTest input.fst.snd.fst.len input.snd.snd.fst)
  exact (Test.le input.snd.snd.snd.len input.fst.snd.snd).and coverageTest

end Tests

open Classical in
/-- Each duplication is keyed by its gene-tree occurrence and its cluster. -/
private noncomputable def duplicationKeys (S : Finset (Finset ℕ)) (gs : List GeneTree) :
    Finset (ℕ × Finset ℕ) :=
  (Finset.range gs.length).biUnion fun j =>
    ((geneClusters (geneAt gs j)).filter (IsDuplication S (geneAt gs j))).image (j, ·)

private theorem geneAt_get (gs : List GeneTree) (j : Fin gs.length) :
    geneAt gs j = gs[j.val] :=
  List.getD_eq_getElem _ _ j.isLt

private theorem mem_keys {S : Finset (Finset ℕ)} {gs : List GeneTree} {j : ℕ} {C : Finset ℕ} :
    (j, C) ∈ duplicationKeys S gs ↔
      j < gs.length ∧ C ∈ geneClusters (geneAt gs j) ∧ IsDuplication S (geneAt gs j) C := by
  classical
  simp only [duplicationKeys, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, D, ⟨hD, hd⟩, rfl, rfl⟩
    exact ⟨hk, hD, hd⟩
  · rintro ⟨hj, hC, hd⟩
    exact ⟨j, hj, C, ⟨hC, hd⟩, rfl, rfl⟩

private theorem card_keys (S : Finset (Finset ℕ)) (gs : List GeneTree) :
    (duplicationKeys S gs).card = (gs.map (duplications S)).sum := by
  classical
  unfold duplicationKeys
  rw [Finset.card_biUnion]
  · simp only [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.sum_range]
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    simp [geneAt_get, duplications]
  · intro j _ k _ hjk
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image, Finset.mem_filter]
    rintro _ ⟨C, _, rfl⟩ ⟨D, _, he⟩
    exact hjk (Prod.mk.inj he).1.symm

private theorem certifies_sound {z : Input} (h : certifies z) :
    WellFormed z.1 ∧ GeneDuplicationSpeciesTreeFeasible z.1 := by
  obtain ⟨⟨hw, hs⟩, hi, hb, hc⟩ := h
  refine ⟨hw, clusterFamily z.2.1, hs, ?_⟩
  rw [← card_keys]
  let key : ℕ × Cluster → ℕ × Finset ℕ := fun row => (row.1, row.2.toFinset)
  refine (Finset.card_le_card (t := (z.2.2.2.map key).toFinset) ?_).trans
    ((List.toFinset_card_le _).trans (by simpa using hb))
  rintro ⟨j, C⟩ hmem
  obtain ⟨hj, hC, hd⟩ := mem_keys.mp hmem
  have hm : j ∈ z.2.2.1 := List.mem_toFinset.mp (hi ▸ Finset.mem_range.mpr hj)
  obtain ⟨row, hr, hj', hC'⟩ := hc j hm C hC hd
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨row, hr, Prod.ext hj' hC'⟩)

private theorem family_toList (S : Finset (Finset ℕ)) :
    clusterFamily (S.toList.map Finset.toList) = S := by
  simp [clusterFamily, List.map_map, Function.comp_def]

open Classical in
private noncomputable def makeCertificate (i : Instance) (S : Finset (Finset ℕ)) : Certificate :=
  (S.toList.map Finset.toList, List.range i.2.1.length,
    (duplicationKeys S i.2.1).toList.map fun row => (row.1, row.2.toList))

private theorem makeCertificate_certifies {i : Instance} {S : Finset (Finset ℕ)}
    (hw : WellFormed i) (hs : IsBinaryHierarchy (Finset.range i.1) S)
    (hc : (i.2.1.map (duplications S)).sum ≤ i.2.2) : certifies (i, makeCertificate i S) := by
  refine ⟨⟨hw, by simpa [makeCertificate, family_toList] using hs⟩, ?_, ?_, ?_⟩
  · ext x
    simp [makeCertificate]
  · simpa [makeCertificate, card_keys] using hc
  · intro j hj C hC hd
    have hj' : j < i.2.1.length := List.mem_range.mp hj
    have hd' : IsDuplication S (geneAt i.2.1 j) C := by
      simpa [makeCertificate, family_toList] using hd
    have hm := mem_keys.mpr ⟨hj', hC, hd'⟩
    refine ⟨(j, C.toList), List.mem_map.mpr ⟨(j, C), Finset.mem_toList.mpr hm, rfl⟩, rfl, ?_⟩
    simp

private theorem certificate_length {x : List Bool} {i : Instance} {S : Finset (Finset ℕ)}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (hs : IsBinaryHierarchy (Finset.range i.1) S) :
    (bitEncode (makeCertificate i S)).length ≤ 60 * (x.length + 1) ^ 3 := by
  classical
  let n := x.length + 1
  have hxn : x.length < n := by omega
  have hn : 1 ≤ n := by omega
  have hpow : n ^ 2 ≤ n ^ 3 := by
    rw [pow_succ _ 2]
    exact Nat.le_mul_of_pos_right _ hn
  have hn₂ : n ≤ n ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hn
  have hn₃ : n ≤ n ^ 3 := hn₂.trans hpow
  have h1 : 1 ≤ n ^ 3 := hn.trans hn₃
  have xt : bitDecode (α := List GeneTree) (firstFrame (afterFrame x)) = some i.2.1 :=
    (decode_pair_fields (decode_pair_fields hx).2).1
  have ht : (firstFrame (afterFrame x)).length ≤ x.length :=
    (Nat.le_trans (by have := length_frames (afterFrame x); omega) (length_afterFrame_le x))
  have hgs := (decoded_list_length_le xt).trans ht
  have hleaves := (sum_le_of_decode (fun G : GeneTree => G.1.length)
    (fun _ _ h => decoded_fst_list_length_le h) xt).trans ht
  have hclusters := (sum_le_of_decode (fun G : GeneTree => G.2.length)
    (fun _ _ h => decoded_snd_list_length_le h) xt).trans ht
  have hk : i.1 ≤ x.length := by
    let labels := (i.2.1.map Prod.fst).flatten
    have hsub : Finset.range i.1 ⊆ labels.toFinset := by
      intro s hm
      obtain ⟨G, hG, hmem⟩ := hw.2.1 s (Finset.mem_range.mp hm)
      exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨G.1, List.mem_map.mpr ⟨G, hG, rfl⟩, hmem⟩)
    have hb := (Finset.card_le_card hsub).trans (List.toFinset_card_le labels)
    have hl : labels.length ≤ x.length := by
      simpa [labels, List.length_flatten, List.map_map, Function.comp_def] using hleaves
    simpa using hb.trans hl
  have hfam : S.card ≤ 2 * n := by
    have hcard := Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.card_add_one hs
    rw [Finset.card_range] at hcard
    omega
  have listBound (C : Finset ℕ) (hC : C ⊆ Finset.range n) :
      (bitEncode C.toList).length ≤ 3 * n ^ 2 := by
    have hlen : C.toList.length ≤ n := by simpa using Finset.card_le_card hC
    have hl := bounded_nat_list_encode_length_le C.toList n hlen
      (fun _ h => Finset.mem_range.mp (hC (Finset.mem_toList.mp h)))
    exact hl.trans (by nlinarith)
  have famBits : (bitEncode (S.toList.map Finset.toList)).length ≤ 14 * n ^ 3 := by
    have hc := length_bitEncode_list_le (l := S.toList.map Finset.toList) (m := 3 * n ^ 2) (by
      rintro _ hm
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hm
      refine listBound C fun a ha => Finset.mem_range.mpr ?_
      exact (Finset.mem_range.mp ((hs.2.1 C (Finset.mem_toList.mp hC)).2 ha)).trans
        (hk.trans_lt hxn))
    rw [List.length_map, Finset.length_toList] at hc
    exact hc.trans ((Nat.mul_le_mul_right _ hfam).trans (by nlinarith))
  have indexBits : (bitEncode (List.range i.2.1.length)).length ≤ 3 * n ^ 2 := by
    have hl := bounded_nat_list_encode_length_le (List.range i.2.1.length) n
      (by simpa using hgs.trans hxn.le) (fun _ h => (List.mem_range.mp h).trans (hgs.trans_lt hxn))
    exact hl.trans (by nlinarith)
  have keyCount : (duplicationKeys S i.2.1).card ≤ x.length := by
    rw [card_keys]
    refine (List.sum_le_sum ?_).trans hclusters
    intro G _
    unfold duplications geneClusters
    exact (Finset.card_filter_le _ _).trans (by
      simpa using List.toFinset_card_le (G.2.map List.toFinset))
  have chargeBits : (bitEncode ((duplicationKeys S i.2.1).toList.map
      fun row => (row.1, row.2.toList))).length ≤ 13 * n ^ 3 := by
    have hc := length_bitEncode_list_le (l := (duplicationKeys S i.2.1).toList.map
      fun row => (row.1, row.2.toList)) (m := 6 * n ^ 2) (by
        rintro _ hm
        obtain ⟨⟨j, C⟩, hkey, rfl⟩ := List.mem_map.mp hm
        obtain ⟨hj, hC, -⟩ := mem_keys.mp (Finset.mem_toList.mp hkey)
        have hjn : j < n := hj.trans (hgs.trans_lt hxn)
        have hg : geneAt i.2.1 j ∈ i.2.1 := by
          rw [geneAt, List.getD_eq_getElem _ _ hj]
          exact List.getElem_mem hj
        have hl : (geneAt i.2.1 j).1.length ≤ x.length :=
          (List.single_le_sum (fun _ _ => Nat.zero_le _) _
            (List.mem_map_of_mem hg)).trans hleaves
        have hcb := listBound C (fun a ha => Finset.mem_range.mpr
          ((Finset.mem_range.mp (((hw.2.2 _ hg).2.2.2.1 C hC).2 ha)).trans (hl.trans_lt hxn)))
        have hsize := (size_le_self j).trans hjn.le
        simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
        nlinarith)
    rw [List.length_map, Finset.length_toList] at hc
    exact hc.trans ((Nat.mul_le_mul_right _ (keyCount.trans hxn.le)).trans (by nlinarith))
  simp only [makeCertificate, length_bitEncode_prod]
  change _ ≤ 60 * n ^ 3
  omega

/-- **GENE DUPLICATION (species tree inference) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem geneDuplicationSpeciesTree_mem_NP :
    geneDuplicationSpeciesTreeDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_list polyDecodable_nat
  have hF := polyDecodable_list hn
  have hg := polyDecodable_list (polyDecodable_prod hn hF)
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod hg polyDecodable_nat)
  have hc := polyDecodable_prod hF (polyDecodable_prod hn
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat hn)))
  refine DecodedInputTests.mem_NP_of_checks (check := fun i c => certifies (i, c))
    (good := fun i => WellFormed i ∧ GeneDuplicationSpeciesTreeFeasible i)
    hi hc (Polynomial.C 60 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    certificateTest (fun _ _ h => certifies_sound h) ?_
  · cases hx : bitDecode (α := Instance) x <;> simp [geneDuplicationSpeciesTreeDec, hx]
  · rintro x i hx ⟨hw, S, hs, hcost⟩
    exact ⟨_, makeCertificate_certifies hw hs hcost, by simpa using certificate_length hx hw hs⟩

end MetaMathlibExt.Complexity.NPComplete.GeneDuplicationSpeciesTree
