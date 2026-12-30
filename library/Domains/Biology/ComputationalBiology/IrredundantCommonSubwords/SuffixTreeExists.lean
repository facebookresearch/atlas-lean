/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.IrredundantCommonSubwords.Defs

/-! # Existence of compact generalized suffix trees

Every pair of strings has a compact generalized suffix tree in the format of
`GeneralizedSuffixTree`: the compact trie of the terminated suffixes of both strings, whose
nodes are labelled by the root, the terminated suffixes and the prefixes where two terminated
suffixes branch, numbered by increasing label length.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012), 34, Methods, "Discovery of the irredundant
common subwords" (the generalized suffix tree of the two strings),
https://doi.org/10.1186/1748-7188-7-34.
-/

@[expose] public section

namespace WantedExt.Biology.IrredundantCommonSubwordsWanted

section Construction

variable {α : Type*} [DecidableEq α] (s₁ s₂ : List α)

-- The terminated suffixes of both strings.
def suffixKeys : Finset (List (Sum α Bool)) :=
  ((Finset.range (s₁.length + 1)).image (suffixKey s₁ s₂ false)) ∪
    ((Finset.range (s₂.length + 1)).image (suffixKey s₁ s₂ true))

-- A prefix after which two terminated suffixes differ.
def IsBranching (P : List (Sum α Bool)) : Prop :=
  ∃ K₁ ∈ suffixKeys s₁ s₂, ∃ K₂ ∈ suffixKeys s₁ s₂, P <+: K₁ ∧ P <+: K₂ ∧
    K₁[P.length]? ≠ K₂[P.length]?

open Classical in
-- The node labels: the root, the terminated suffixes and the branching prefixes.
noncomputable def nodeKeys : Finset (List (Sum α Bool)) :=
  ((suffixKeys s₁ s₂).biUnion fun K => K.inits.toFinset).filter
    fun P => P = [] ∨ P ∈ suffixKeys s₁ s₂ ∨ IsBranching s₁ s₂ P

-- The node labels, by increasing length.
noncomputable def nodeList : List (List (Sum α Bool)) :=
  (nodeKeys s₁ s₂).toList.mergeSort fun P Q => decide (P.length ≤ Q.length)

-- The number of the node with a given label.
noncomputable def nodeIndex (P : List (Sum α Bool)) : ℕ :=
  (nodeList s₁ s₂).idxOf P

open Classical in
-- The label of the parent: the longest proper prefix that labels a node.
noncomputable def parentKey (P : List (Sum α Bool)) : List (Sum α Bool) :=
  P.take (Nat.findGreatest (fun j => j < P.length ∧ P.take j ∈ nodeKeys s₁ s₂) P.length)

open Classical in
-- A terminated suffix extending a label.
noncomputable def sampleOf (P : List (Sum α Bool)) : Bool × ℕ :=
  if h : ∃ ck : Bool × ℕ, ck.2 ≤ (sourceString s₁ s₂ ck.1).length ∧
      P <+: suffixKey s₁ s₂ ck.1 ck.2 then Classical.choose h else (false, 0)

open Classical in
-- The terminated suffix a label equals, if any.
noncomputable def leafOf (P : List (Sum α Bool)) : Option (Bool × ℕ) :=
  if h : ∃ ck : Bool × ℕ, ck.2 ≤ (sourceString s₁ s₂ ck.1).length ∧
      suffixKey s₁ s₂ ck.1 ck.2 = P then some (Classical.choose h) else none

-- The node with a given label.
noncomputable def mkNode (P : List (Sum α Bool)) : TreeNode :=
  ⟨nodeIndex s₁ s₂ (parentKey s₁ s₂ P), P.length, sampleOf s₁ s₂ P, leafOf s₁ s₂ P⟩

-- The compact generalized suffix tree of `s₁` and `s₂`.
noncomputable def suffixTreeArray : Array TreeNode :=
  ((nodeList s₁ s₂).map (mkNode s₁ s₂)).toArray

variable {s₁ s₂}

/-! ### Labels -/

theorem mem_suffixKeys {K : List (Sum α Bool)} :
    K ∈ suffixKeys s₁ s₂ ↔
      ∃ c k, k ≤ (sourceString s₁ s₂ c).length ∧ suffixKey s₁ s₂ c k = K := by
  simp only [suffixKeys, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨false, k, by rw [sourceString_false]; omega, rfl⟩
    · exact ⟨true, k, by rw [sourceString_true]; omega, rfl⟩
  · rintro ⟨c, k, hk, rfl⟩
    cases c
    · rw [sourceString_false] at hk
      exact Or.inl ⟨k, by omega, rfl⟩
    · rw [sourceString_true] at hk
      exact Or.inr ⟨k, by omega, rfl⟩

theorem suffixKey_mem_suffixKeys {c : Bool} {k : ℕ} (hk : k ≤ (sourceString s₁ s₂ c).length) :
    suffixKey s₁ s₂ c k ∈ suffixKeys s₁ s₂ :=
  mem_suffixKeys.mpr ⟨c, k, hk, rfl⟩

theorem mem_nodeKeys {P : List (Sum α Bool)} :
    P ∈ nodeKeys s₁ s₂ ↔ (∃ K ∈ suffixKeys s₁ s₂, P <+: K) ∧
      (P = [] ∨ P ∈ suffixKeys s₁ s₂ ∨ IsBranching s₁ s₂ P) := by
  simp only [nodeKeys, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset, List.mem_inits]

theorem suffixKey_mem_nodeKeys {c : Bool} {k : ℕ} (hk : k ≤ (sourceString s₁ s₂ c).length) :
    suffixKey s₁ s₂ c k ∈ nodeKeys s₁ s₂ :=
  mem_nodeKeys.mpr ⟨⟨_, suffixKey_mem_suffixKeys hk, List.prefix_rfl⟩,
    Or.inr (Or.inl (suffixKey_mem_suffixKeys hk))⟩

theorem nil_mem_nodeKeys : ([] : List (Sum α Bool)) ∈ nodeKeys s₁ s₂ :=
  mem_nodeKeys.mpr ⟨⟨_, suffixKey_mem_suffixKeys (c := false) (k := 0) (Nat.zero_le _),
    List.nil_prefix⟩, Or.inl rfl⟩

theorem mem_nodeKeys_of_isBranching {P : List (Sum α Bool)} (h : IsBranching s₁ s₂ P) :
    P ∈ nodeKeys s₁ s₂ := by
  obtain ⟨K₁, hK₁, -, -, hP, -⟩ := id h
  exact mem_nodeKeys.mpr ⟨⟨K₁, hK₁, hP⟩, Or.inr (Or.inr h)⟩

theorem exists_suffixKey_of_mem_nodeKeys {P : List (Sum α Bool)} (hP : P ∈ nodeKeys s₁ s₂) :
    ∃ c k, k ≤ (sourceString s₁ s₂ c).length ∧ P <+: suffixKey s₁ s₂ c k := by
  obtain ⟨⟨K, hK, hPK⟩, -⟩ := mem_nodeKeys.mp hP
  obtain ⟨c, k, hk, rfl⟩ := mem_suffixKeys.mp hK
  exact ⟨c, k, hk, hPK⟩

omit [DecidableEq α] in
theorem suffixKey_length_self (c : Bool) :
    suffixKey s₁ s₂ c (sourceString s₁ s₂ c).length = [Sum.inr c] := by
  simp [suffixKey]

theorem nil_isBranching : IsBranching s₁ s₂ [] := by
  refine ⟨_, suffixKey_mem_suffixKeys (c := false) le_rfl, _,
    suffixKey_mem_suffixKeys (c := true) le_rfl, List.nil_prefix, List.nil_prefix, ?_⟩
  rw [suffixKey_length_self, suffixKey_length_self]
  simp

-- A label that is a prefix of a terminated suffix of the same length is that suffix.
theorem eq_of_prefix_suffixKeys {P K : List (Sum α Bool)} (h : P <+: K)
    (hK : K ∈ suffixKeys s₁ s₂) (hP : P ∉ suffixKeys s₁ s₂) : P.length < K.length := by
  rcases Nat.lt_or_ge P.length K.length with hlt | hge
  · exact hlt
  · exact absurd (h.eq_of_length (le_antisymm h.length_le hge) ▸ hK) hP

/-! ### The sorted list of labels -/

theorem mem_nodeList {P : List (Sum α Bool)} : P ∈ nodeList s₁ s₂ ↔ P ∈ nodeKeys s₁ s₂ := by
  simp [nodeList]

theorem nodup_nodeList : (nodeList s₁ s₂).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem sorted_nodeList :
    (nodeList s₁ s₂).Pairwise fun P Q => decide (P.length ≤ Q.length) = true :=
  List.pairwise_mergeSort (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _

theorem length_le_of_lt {i j : ℕ} (hi : i < (nodeList s₁ s₂).length)
    (hj : j < (nodeList s₁ s₂).length) (hij : i < j) :
    ((nodeList s₁ s₂)[i]).length ≤ ((nodeList s₁ s₂)[j]).length := by
  have h := List.Pairwise.rel_getElem_of_lt hi hj sorted_nodeList hij
  simpa using h

theorem nodeIndex_lt {P : List (Sum α Bool)} (hP : P ∈ nodeKeys s₁ s₂) :
    nodeIndex s₁ s₂ P < (nodeList s₁ s₂).length :=
  List.idxOf_lt_length_of_mem (mem_nodeList.mpr hP)

theorem getElem_nodeIndex {P : List (Sum α Bool)} (hP : P ∈ nodeKeys s₁ s₂) :
    nodeIndex s₁ s₂ P < (nodeList s₁ s₂).length ∧
      (nodeList s₁ s₂)[nodeIndex s₁ s₂ P]'(nodeIndex_lt hP) = P :=
  ⟨nodeIndex_lt hP, List.getElem_idxOf _⟩

theorem nodeIndex_getElem {i : ℕ} (hi : i < (nodeList s₁ s₂).length) :
    nodeIndex s₁ s₂ ((nodeList s₁ s₂)[i]) = i :=
  nodup_nodeList.idxOf_getElem i hi

theorem getElem_mem_nodeKeys {i : ℕ} (hi : i < (nodeList s₁ s₂).length) :
    (nodeList s₁ s₂)[i] ∈ nodeKeys s₁ s₂ :=
  mem_nodeList.mp (List.getElem_mem hi)

theorem length_nodeList_pos : 0 < (nodeList s₁ s₂).length :=
  List.length_pos_of_mem (mem_nodeList.mpr nil_mem_nodeKeys)

theorem getElem_zero_nodeList : (nodeList s₁ s₂)[0]'length_nodeList_pos = [] := by
  obtain ⟨hj, hjP⟩ := getElem_nodeIndex (s₁ := s₁) (s₂ := s₂) nil_mem_nodeKeys
  rcases Nat.eq_zero_or_pos (nodeIndex s₁ s₂ []) with h0 | hpos
  · simp only [h0] at hjP
    exact hjP
  · have h1 := length_le_of_lt length_nodeList_pos hj hpos
    rw [hjP, List.length_nil] at h1
    exact List.eq_nil_of_length_eq_zero (by omega)

theorem getElem_ne_nil {i : ℕ} (hi : i < (nodeList s₁ s₂).length) (h0 : i ≠ 0) :
    (nodeList s₁ s₂)[i] ≠ [] := by
  intro h
  apply h0
  have h1 := nodeIndex_getElem hi
  have h2 := nodeIndex_getElem (s₁ := s₁) (s₂ := s₂) length_nodeList_pos
  rw [h, ← getElem_zero_nodeList (s₁ := s₁) (s₂ := s₂)] at h1
  omega

/-! ### Parents -/

theorem parentKey_spec {P : List (Sum α Bool)} (hP0 : P ≠ []) :
    parentKey s₁ s₂ P ∈ nodeKeys s₁ s₂ ∧ parentKey s₁ s₂ P <+: P ∧
      (parentKey s₁ s₂ P).length < P.length ∧
      ∀ R ∈ nodeKeys s₁ s₂, R <+: P → R.length < P.length →
        R.length ≤ (parentKey s₁ s₂ P).length := by
  have hlen : 0 < P.length := List.length_pos_iff.mpr hP0
  have hg := Nat.findGreatest_le (P := fun j => j < P.length ∧ P.take j ∈ nodeKeys s₁ s₂)
    P.length
  have h0 : 0 < P.length ∧ P.take 0 ∈ nodeKeys s₁ s₂ := ⟨hlen, by simpa using nil_mem_nodeKeys⟩
  have hspec := Nat.findGreatest_spec (P := fun j => j < P.length ∧ P.take j ∈ nodeKeys s₁ s₂)
    (n := P.length) (Nat.zero_le _) h0
  have hgl : (parentKey s₁ s₂ P).length =
      Nat.findGreatest (fun j => j < P.length ∧ P.take j ∈ nodeKeys s₁ s₂) P.length := by
    unfold parentKey
    rw [List.length_take]
    omega
  refine ⟨hspec.2, List.take_prefix _ _, by rw [hgl]; exact hspec.1, fun R hR hRP hRl => ?_⟩
  rw [hgl]
  refine Nat.le_findGreatest hRl.le ⟨hRl, ?_⟩
  rwa [← List.prefix_iff_eq_take.mp hRP]

theorem parentKey_nil : parentKey s₁ s₂ ([] : List (Sum α Bool)) = [] := by
  simp [parentKey]

/-! ### Nodes -/

theorem sampleOf_spec {P : List (Sum α Bool)} (hP : P ∈ nodeKeys s₁ s₂) :
    (sampleOf s₁ s₂ P).2 ≤ (sourceString s₁ s₂ (sampleOf s₁ s₂ P).1).length ∧
      P <+: suffixKey s₁ s₂ (sampleOf s₁ s₂ P).1 (sampleOf s₁ s₂ P).2 := by
  obtain ⟨c, k, hk, hPK⟩ := exists_suffixKey_of_mem_nodeKeys hP
  have h : ∃ ck : Bool × ℕ, ck.2 ≤ (sourceString s₁ s₂ ck.1).length ∧
      P <+: suffixKey s₁ s₂ ck.1 ck.2 := ⟨(c, k), hk, hPK⟩
  unfold sampleOf
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem nodeKey_mkNode {P : List (Sum α Bool)} (hP : P ∈ nodeKeys s₁ s₂) :
    nodeKey s₁ s₂ (mkNode s₁ s₂ P) = P :=
  (List.prefix_iff_eq_take.mp (sampleOf_spec hP).2).symm

omit [DecidableEq α] in
theorem leafOf_eq_some {P : List (Sum α Bool)} {c : Bool} {k : ℕ}
    (h : leafOf s₁ s₂ P = some (c, k)) :
    k ≤ (sourceString s₁ s₂ c).length ∧ suffixKey s₁ s₂ c k = P := by
  unfold leafOf at h
  by_cases h' : ∃ ck : Bool × ℕ, ck.2 ≤ (sourceString s₁ s₂ ck.1).length ∧
      suffixKey s₁ s₂ ck.1 ck.2 = P
  · rw [dite_eq_left h', Option.some.injEq] at h
    have := Classical.choose_spec h'
    rw [h] at this
    exact this
  · rw [dite_eq_right h'] at h
    cases h

omit [DecidableEq α] in
theorem leafOf_suffixKey {c : Bool} {k : ℕ} (hk : k ≤ (sourceString s₁ s₂ c).length) :
    leafOf s₁ s₂ (suffixKey s₁ s₂ c k) = some (c, k) := by
  have h : ∃ ck : Bool × ℕ, ck.2 ≤ (sourceString s₁ s₂ ck.1).length ∧
      suffixKey s₁ s₂ ck.1 ck.2 = suffixKey s₁ s₂ c k := ⟨(c, k), hk, rfl⟩
  unfold leafOf
  rw [dite_eq_left h]
  obtain ⟨hk', he⟩ := Classical.choose_spec h
  obtain ⟨h1, h2⟩ := suffixKey_prefix_suffixKey hk' hk (by simp only [he, List.prefix_rfl])
  rw [Option.some.injEq]
  exact Prod.ext h1 h2

theorem leafOf_eq_none {P : List (Sum α Bool)} (h : leafOf s₁ s₂ P = none) :
    P ∉ suffixKeys s₁ s₂ := by
  intro hP
  obtain ⟨c, k, hk, rfl⟩ := mem_suffixKeys.mp hP
  rw [leafOf_suffixKey hk] at h
  cases h

theorem size_suffixTreeArray : (suffixTreeArray s₁ s₂).size = (nodeList s₁ s₂).length := by
  simp [suffixTreeArray]

theorem getD_suffixTreeArray {v : ℕ} (hv : v < (nodeList s₁ s₂).length) :
    (suffixTreeArray s₁ s₂).getD v default = mkNode s₁ s₂ ((nodeList s₁ s₂)[v]) := by
  simp [suffixTreeArray, hv]

/-! ### Children and siblings -/

-- Below a label `P` on the path to a terminated suffix `K`, the first label is a child of `P`.
theorem exists_child_key {P K : List (Sum α Bool)} (hP : P ∈ nodeKeys s₁ s₂)
    (hK : K ∈ suffixKeys s₁ s₂) (hPK : P <+: K) (hlt : P.length < K.length) :
    ∃ Q ∈ nodeKeys s₁ s₂, P <+: Q ∧ P.length < Q.length ∧ Q <+: K ∧ parentKey s₁ s₂ Q = P := by
  have hKN : K ∈ nodeKeys s₁ s₂ :=
    mem_nodeKeys.mpr ⟨⟨K, hK, List.prefix_rfl⟩, Or.inr (Or.inl hK)⟩
  have hex : ∃ j, P.length < j ∧ K.take j ∈ nodeKeys s₁ s₂ :=
    ⟨K.length, hlt, by rw [List.take_length]; exact hKN⟩
  have hj := Nat.find_spec hex
  have hjK : Nat.find hex ≤ K.length := Nat.find_min' hex ⟨hlt, by rw [List.take_length]; exact hKN⟩
  have hQlen : (K.take (Nat.find hex)).length = Nat.find hex := by
    rw [List.length_take]
    omega
  have hPQ : P <+: K.take (Nat.find hex) := List.prefix_take_iff.mpr ⟨hPK, hj.1.le⟩
  have hQ0 : K.take (Nat.find hex) ≠ [] := by
    intro h
    rw [h, List.length_nil] at hQlen
    omega
  refine ⟨K.take (Nat.find hex), hj.2, hPQ, by omega, List.take_prefix _ _, ?_⟩
  obtain ⟨hR, hRQ, hRlen, hmax⟩ := parentKey_spec (s₁ := s₁) (s₂ := s₂) hQ0
  have h1 := hmax P hP hPQ (by omega)
  have h2 : (parentKey s₁ s₂ (K.take (Nat.find hex))).length ≤ P.length := by
    by_contra h
    push Not at h
    refine Nat.find_min hex (m := (parentKey s₁ s₂ (K.take (Nat.find hex))).length)
      (by omega) ⟨h, ?_⟩
    rw [← List.prefix_iff_eq_take.mp (hRQ.trans (List.take_prefix _ _))]
    exact hR
  exact (List.prefix_of_prefix_length_le hRQ hPQ h2).eq_of_length (by omega)

-- Distinct children of one node differ right after the label of the node.
theorem sibling_keys {U V : List (Sum α Bool)} (hU : U ∈ nodeKeys s₁ s₂)
    (hV : V ∈ nodeKeys s₁ s₂) (hU0 : U ≠ []) (hV0 : V ≠ []) (hUV : U ≠ V)
    (hR : parentKey s₁ s₂ U = parentKey s₁ s₂ V) :
    U[(parentKey s₁ s₂ U).length]? ≠ V[(parentKey s₁ s₂ U).length]? := by
  obtain ⟨hRU, hRUp, hRUl, hmaxU⟩ := parentKey_spec (s₁ := s₁) (s₂ := s₂) hU0
  obtain ⟨hRV, hRVp, hRVl, hmaxV⟩ := parentKey_spec (s₁ := s₁) (s₂ := s₂) hV0
  rw [← hR] at hRVp hRVl hmaxV
  set R := parentKey s₁ s₂ U with hRdef
  intro heq
  -- Neither label is a prefix of the other.
  have hnUV : ¬U <+: V := by
    intro h
    have hlt : U.length < V.length := by
      rcases Nat.lt_or_ge U.length V.length with h' | h'
      · exact h'
      · exact absurd (h.eq_of_length (le_antisymm h.length_le h')) hUV
    have := hmaxV U hU h hlt
    omega
  have hnVU : ¬V <+: U := by
    intro h
    have hlt : V.length < U.length := by
      rcases Nat.lt_or_ge V.length U.length with h' | h'
      · exact h'
      · exact absurd (h.eq_of_length (le_antisymm h.length_le h')).symm hUV
    have := hmaxU V hV h hlt
    omega
  -- The labels agree beyond `R`.
  have htake : U.take (R.length + 1) = V.take (R.length + 1) := by
    rw [List.take_add_one, List.take_add_one, heq, ← List.prefix_iff_eq_take.mp hRUp,
      ← List.prefix_iff_eq_take.mp hRVp]
  set g := Nat.findGreatest (fun j => U.take j = V.take j) (min U.length V.length) with hgdef
  have hRg : R.length + 1 ≤ g :=
    Nat.le_findGreatest (by omega) htake
  have hgspec : U.take g = V.take g :=
    Nat.findGreatest_spec (P := fun j => U.take j = V.take j) (by omega) htake
  have hgle : g ≤ min U.length V.length := Nat.findGreatest_le _
  have hgU : g < U.length := by
    by_contra h
    apply hnUV
    have hgU' : g = U.length := by omega
    rw [List.prefix_iff_eq_take]
    calc U = U.take g := by rw [hgU', List.take_length]
      _ = V.take g := hgspec
      _ = V.take U.length := by rw [hgU']
  have hgV : g < V.length := by
    by_contra h
    apply hnVU
    have hgV' : g = V.length := by omega
    rw [List.prefix_iff_eq_take]
    calc V = V.take g := by rw [hgV', List.take_length]
      _ = U.take g := hgspec.symm
      _ = U.take V.length := by rw [hgV']
  have hdiff : U[g]? ≠ V[g]? := by
    intro h
    refine Nat.findGreatest_is_greatest (P := fun j => U.take j = V.take j)
      (Nat.lt_succ_self g) (by omega) ?_
    change U.take (g + 1) = V.take (g + 1)
    rw [List.take_add_one, List.take_add_one, hgspec, h]
  -- The common prefix of length `g` is a branching label, longer than `R`.
  obtain ⟨cU, kU, hkU, hUK⟩ := exists_suffixKey_of_mem_nodeKeys hU
  obtain ⟨cV, kV, hkV, hVK⟩ := exists_suffixKey_of_mem_nodeKeys hV
  have hGU : U.take g <+: U := List.take_prefix _ _
  have hGV : U.take g <+: V := by rw [hgspec]; exact List.take_prefix _ _
  have hGlen : (U.take g).length = g := by rw [List.length_take]; omega
  have hbr : IsBranching s₁ s₂ (U.take g) := by
    refine ⟨_, suffixKey_mem_suffixKeys hkU, _, suffixKey_mem_suffixKeys hkV,
      hGU.trans hUK, hGV.trans hVK, ?_⟩
    rw [hGlen, getElem?_eq_of_prefix hUK hgU, getElem?_eq_of_prefix hVK hgV]
    exact hdiff
  have := hmaxU (U.take g) (mem_nodeKeys_of_isBranching hbr) hGU (by omega)
  omega

/-! ### The tree -/

theorem generalizedSuffixTree_suffixTreeArray :
    GeneralizedSuffixTree s₁ s₂ (suffixTreeArray s₁ s₂) := by
  have hsize := size_suffixTreeArray (s₁ := s₁) (s₂ := s₂)
  have hnode : ∀ v (hv : v < (nodeList s₁ s₂).length),
      (suffixTreeArray s₁ s₂).getD v default = mkNode s₁ s₂ ((nodeList s₁ s₂)[v]) :=
    fun v hv => getD_suffixTreeArray hv
  -- The parent of a node other than the root.
  have hpar : ∀ w (hw : w < (nodeList s₁ s₂).length), w ≠ 0 →
      (suffixTreeArray s₁ s₂).getD ((suffixTreeArray s₁ s₂).getD w default).parent default =
        mkNode s₁ s₂ (parentKey s₁ s₂ ((nodeList s₁ s₂)[w])) ∧
      ((suffixTreeArray s₁ s₂).getD w default).parent =
        nodeIndex s₁ s₂ (parentKey s₁ s₂ ((nodeList s₁ s₂)[w])) := by
    intro w hw hw0
    obtain ⟨hQ, -⟩ := parentKey_spec (s₁ := s₁) (s₂ := s₂) (getElem_ne_nil hw hw0)
    obtain ⟨hqi, hqP⟩ := getElem_nodeIndex hQ
    rw [hnode w hw]
    refine ⟨?_, rfl⟩
    change (suffixTreeArray s₁ s₂).getD (nodeIndex s₁ s₂ (parentKey s₁ s₂ _)) default = _
    rw [hnode _ hqi, hqP]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsize]
    exact length_nodeList_pos
  · rw [hnode 0 length_nodeList_pos]
    change nodeIndex s₁ s₂ (parentKey s₁ s₂ _) = 0
    have h := nodeIndex_getElem (s₁ := s₁) (s₂ := s₂) length_nodeList_pos
    rw [getElem_zero_nodeList] at h ⊢
    rw [parentKey_nil]
    exact h
  · rw [hnode 0 length_nodeList_pos]
    change ((nodeList s₁ s₂)[0]'length_nodeList_pos).length = 0
    simp [getElem_zero_nodeList]
  · intro v hv
    rw [hsize] at hv
    have hP := getElem_mem_nodeKeys hv
    dsimp only
    refine ⟨?_, ?_, fun hv0 => ?_, ?_⟩
    · rw [hnode v hv]
      exact (sampleOf_spec hP).1
    · rw [hnode v hv]
      exact congrArg List.length (nodeKey_mkNode hP)
    · obtain ⟨hpn, hpi⟩ := hpar v hv hv0
      rw [hpn, hpi, hnode v hv]
      have hP0 := getElem_ne_nil hv hv0
      obtain ⟨hQ, hQP, hQlen, -⟩ := parentKey_spec (s₁ := s₁) (s₂ := s₂) hP0
      obtain ⟨hqi, hqP⟩ := getElem_nodeIndex hQ
      refine ⟨?_, hQlen, ?_⟩
      · by_contra hle
        push Not at hle
        rcases Nat.lt_or_ge v (nodeIndex s₁ s₂ (parentKey s₁ s₂ ((nodeList s₁ s₂)[v]))) with
          hlt | hge
        · have := length_le_of_lt hv hqi hlt
          rw [hqP] at this
          omega
        · have hvq : v = nodeIndex s₁ s₂ (parentKey s₁ s₂ ((nodeList s₁ s₂)[v])) := by omega
          have h2 : (nodeList s₁ s₂)[v] = parentKey s₁ s₂ ((nodeList s₁ s₂)[v]) := by
            rw [← hqP]
            simp only [← hvq]
          have := congrArg List.length h2
          omega
      · rw [nodeKey_mkNode hQ, nodeKey_mkNode hP]
        exact hQP
    · rw [hnode v hv]
      have hleaf : (mkNode s₁ s₂ ((nodeList s₁ s₂)[v])).leaf =
          leafOf s₁ s₂ ((nodeList s₁ s₂)[v]) := rfl
      cases hl : leafOf s₁ s₂ ((nodeList s₁ s₂)[v]) with
      | some ck =>
        obtain ⟨c, k⟩ := ck
        simp only [hleaf, hl]
        obtain ⟨hk, hck⟩ := leafOf_eq_some hl
        refine ⟨hk, by rw [nodeKey_mkNode hP, hck], ?_⟩
        rintro ⟨u, hu, hu0, hup⟩
        rw [hsize] at hu
        rw [(hpar u hu hu0).2] at hup
        have hU0 := getElem_ne_nil hu hu0
        obtain ⟨hR, hRU, hRlen, -⟩ := parentKey_spec (s₁ := s₁) (s₂ := s₂) hU0
        have hRP : parentKey s₁ s₂ ((nodeList s₁ s₂)[u]) = (nodeList s₁ s₂)[v] := by
          have h := (getElem_nodeIndex hR).2
          simp only [hup] at h
          exact h.symm
        obtain ⟨c', k', hk', hUK⟩ := exists_suffixKey_of_mem_nodeKeys (getElem_mem_nodeKeys hu)
        have hpre : suffixKey s₁ s₂ c k <+: suffixKey s₁ s₂ c' k' := by
          rw [hck, ← hRP]
          exact hRU.trans hUK
        obtain ⟨rfl, rfl⟩ := suffixKey_prefix_suffixKey hk hk' hpre
        have h1 := hUK.length_le
        rw [hck, ← hRP] at h1
        omega
      | none =>
        simp only [hleaf, hl]
        have hPnot := leafOf_eq_none hl
        have hbr : IsBranching s₁ s₂ ((nodeList s₁ s₂)[v]) := by
          rcases (mem_nodeKeys.mp hP).2 with h | h | h
          · rw [h]
            exact nil_isBranching
          · exact absurd h hPnot
          · exact h
        obtain ⟨K₁, hK₁, K₂, hK₂, hP₁, hP₂, hne⟩ := hbr
        obtain ⟨Q₁, hQ₁, hPQ₁, hlt₁, hQK₁, hpar₁⟩ :=
          exists_child_key hP hK₁ hP₁ (eq_of_prefix_suffixKeys hP₁ hK₁ hPnot)
        obtain ⟨Q₂, hQ₂, hPQ₂, hlt₂, hQK₂, hpar₂⟩ :=
          exists_child_key hP hK₂ hP₂ (eq_of_prefix_suffixKeys hP₂ hK₂ hPnot)
        obtain ⟨hi₁, he₁⟩ := getElem_nodeIndex hQ₁
        obtain ⟨hi₂, he₂⟩ := getElem_nodeIndex hQ₂
        have hne0 : ∀ {Q : List (Sum α Bool)} (hQ : Q ∈ nodeKeys s₁ s₂),
            ((nodeList s₁ s₂)[v]).length < Q.length → nodeIndex s₁ s₂ Q ≠ 0 := by
          intro Q hQ hlt h0
          obtain ⟨hi, he⟩ := getElem_nodeIndex hQ
          simp only [h0, getElem_zero_nodeList] at he
          rw [← he, List.length_nil] at hlt
          omega
        have hparent : ∀ {Q : List (Sum α Bool)} (hQ : Q ∈ nodeKeys s₁ s₂),
            parentKey s₁ s₂ Q = (nodeList s₁ s₂)[v] →
            ((suffixTreeArray s₁ s₂).getD (nodeIndex s₁ s₂ Q) default).parent = v := by
          intro Q hQ hpQ
          obtain ⟨hi, he⟩ := getElem_nodeIndex hQ
          rw [hnode _ hi]
          change nodeIndex s₁ s₂ (parentKey s₁ s₂ _) = v
          rw [he, hpQ, nodeIndex_getElem hv]
        refine ⟨nodeIndex s₁ s₂ Q₁, nodeIndex s₁ s₂ Q₂, by rw [hsize]; exact hi₁,
          by rw [hsize]; exact hi₂, hne0 hQ₁ hlt₁, hne0 hQ₂ hlt₂, ?_, hparent hQ₁ hpar₁,
          hparent hQ₂ hpar₂⟩
        intro h12
        apply hne
        have hQQ : Q₁ = Q₂ := by
          rw [← he₁, ← he₂]
          simp only [h12]
        rw [getElem?_eq_of_prefix hQK₁ hlt₁, getElem?_eq_of_prefix hQK₂ hlt₂, hQQ]
  · intro u v hu hv hu0 hv0 huv hp
    rw [hsize] at hu hv
    obtain ⟨hpnu, hpiu⟩ := hpar u hu hu0
    obtain ⟨hpnv, hpiv⟩ := hpar v hv hv0
    rw [hpiu, hpiv] at hp
    rw [hpnu, hpnv, hnode u hu, hnode v hv]
    have hU := getElem_mem_nodeKeys hu
    have hV := getElem_mem_nodeKeys hv
    obtain ⟨hRU, -⟩ := parentKey_spec (s₁ := s₁) (s₂ := s₂) (getElem_ne_nil hu hu0)
    obtain ⟨hRV, -⟩ := parentKey_spec (s₁ := s₁) (s₂ := s₂) (getElem_ne_nil hv hv0)
    have hR : parentKey s₁ s₂ ((nodeList s₁ s₂)[u]) = parentKey s₁ s₂ ((nodeList s₁ s₂)[v]) := by
      rw [← (getElem_nodeIndex hRU).2, ← (getElem_nodeIndex hRV).2]
      simp only [hp]
    change ((nodeKey s₁ s₂ (mkNode s₁ s₂ _))[(parentKey s₁ s₂ _).length]? ≠
      (nodeKey s₁ s₂ (mkNode s₁ s₂ _))[(parentKey s₁ s₂ _).length]?)
    rw [nodeKey_mkNode hU, nodeKey_mkNode hV, ← hR]
    refine sibling_keys hU hV (getElem_ne_nil hu hu0) (getElem_ne_nil hv hv0) ?_ hR
    intro h
    apply huv
    rw [← nodeIndex_getElem hu, ← nodeIndex_getElem hv, h]
  · intro c k hk
    have hK := suffixKey_mem_nodeKeys hk
    obtain ⟨hi, he⟩ := getElem_nodeIndex hK
    refine ⟨nodeIndex s₁ s₂ (suffixKey s₁ s₂ c k), ⟨by rw [hsize]; exact hi, ?_⟩, ?_⟩
    · rw [hnode _ hi]
      change leafOf s₁ s₂ _ = _
      rw [he]
      exact leafOf_suffixKey hk
    · rintro y ⟨hy, hyl⟩
      rw [hsize] at hy
      rw [hnode y hy] at hyl
      have h := (leafOf_eq_some (s₁ := s₁) (s₂ := s₂) hyl).2
      rw [← nodeIndex_getElem hy, ← h]

omit [DecidableEq α] in
theorem exists_generalizedSuffixTree : ∃ t : Array TreeNode, GeneralizedSuffixTree s₁ s₂ t := by
  classical
  exact ⟨_, generalizedSuffixTree_suffixTreeArray⟩

end Construction

end WantedExt.Biology.IrredundantCommonSubwordsWanted
