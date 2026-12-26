/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.Finset.Sort

/-!
# MAXIMUM AGREEMENT SUBTREE for three trees belongs to NP

The certificate lists the selected leaves `Y` in increasing order. It also lists the whole
leaf set `X` in increasing order: this lets the verifier check the root and singleton clusters
without iterating up to a potentially huge binary `n`. In a well-formed instance even the first
tree has at least `n` clusters, since it has a different singleton for every leaf.

To check inclusion of two restricted families, scan the clusters of the first tree. Each must
miss `Y` or match a cluster of the second tree on every leaf of `Y`. Three such inclusions in a
cycle suffice. This ignores repetitions at both levels, even when restriction makes previously
distinct clusters coincide.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)

/-! ### Reading sets from lists of frames -/

/-- The frames of `b` represent precisely the elements of `S` under `R`, in any order and
with arbitrary multiplicities. -/
private def Lists {α : Type} (R : Bits → α → Prop) (b : Bits) (S : Finset α) : Prop :=
  ∃ ps, undelimitBlocks b = some ps ∧
    (∀ p ∈ ps, ∃ a ∈ S, R p a) ∧ (∀ a ∈ S, ∃ p ∈ ps, R p a)

private theorem lists_of_decode {α β : Type} [BitstringEncoding α] {R : Bits → β → Prop}
    {b : Bits} {l : List α} {S : Finset β} (h : bitDecode b = some l)
    (h₁ : ∀ a ∈ l, ∀ p, bitDecode p = some a → ∃ y ∈ S, R p y)
    (h₂ : ∀ y ∈ S, ∃ a ∈ l, ∀ p, bitDecode p = some a → R p y) : Lists R b S := by
  change (undelimitBlocks b).bind (List.mapM bitDecode) = some l at h
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp hm)
  refine ⟨ps, hp, ?_, ?_⟩
  · intro p hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hj : i < l.length := hlen ▸ hi
    exact h₁ _ (List.getElem_mem hj) _ (hget i hi hj)
  · intro y hy
    obtain ⟨a, ha, hr⟩ := h₂ y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hj : i < ps.length := hlen.symm ▸ hi
    exact ⟨_, List.getElem_mem hj, hr _ (hget i hj hi)⟩

variable {α : Type} {R : Bits → α → Prop} {b d : Bits} {S : Finset α}
    {P : Bits → Bits → Bool} {Q : α → Prop}

private theorem Lists.all (h : Lists R b S)
    (hp : ∀ p a, R p a → (P d p = true ↔ Q a)) :
    allF P d b = true ↔ ∀ a ∈ S, Q a := by
  obtain ⟨ps, hs, h₁, h₂⟩ := h
  simp only [allF, hs, List.all_eq_true]
  constructor
  · intro ht a ha
    obtain ⟨p, hmem, hr⟩ := h₂ a ha
    exact (hp p a hr).mp (ht p hmem)
  · intro ht p hmem
    obtain ⟨a, ha, hr⟩ := h₁ p hmem
    exact (hp p a hr).mpr (ht a ha)

private theorem Lists.any (h : Lists R b S)
    (hp : ∀ p a, R p a → (P d p = true ↔ Q a)) :
    anyF P d b = true ↔ ∃ a ∈ S, Q a := by
  obtain ⟨ps, hs, h₁, h₂⟩ := h
  simp only [anyF, hs, List.any_eq_true]
  constructor
  · rintro ⟨p, hmem, ht⟩
    obtain ⟨a, ha, hr⟩ := h₁ p hmem
    exact ⟨a, ha, (hp p a hr).mp ht⟩
  · rintro ⟨a, ha, ht⟩
    obtain ⟨p, hmem, hr⟩ := h₂ a ha
    exact ⟨p, hmem, (hp p a hr).mpr ht⟩

private abbrev Leaf {n : ℕ} (p : Bits) (x : Fin n) := decodeNat p = x.val

private def leaves (n : ℕ) (l : List ℕ) := Finset.univ.filter fun x : Fin n => x.val ∈ l

variable {n : ℕ} {l : List ℕ} {t : List (List ℕ)} {u v c e y x : Bits}
    {C D X Y : Finset (Fin n)} {T U : Finset (Finset (Fin n))}

private theorem lists_leaves (h : bitDecode b = some l) (hl : ∀ a ∈ l, a < n) :
    Lists Leaf b (leaves n l) := by
  apply lists_of_decode h
  · intro a ha p hp
    exact ⟨⟨a, hl a ha⟩, by simp [leaves, ha], Option.some.inj hp⟩
  · intro a ha
    exact ⟨a.val, (Finset.mem_filter.mp ha).2, fun _ hp => Option.some.inj hp⟩

private theorem lists_clusters (h : bitDecode b = some t) (ht : ∀ a ∈ t, ∀ j ∈ a, j < n) :
    Lists (Lists Leaf) b (clusters n t) := by
  apply lists_of_decode h
  · intro a ha p hp
    exact ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩), lists_leaves hp (ht a ha)⟩
  · intro A hA
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hA)
    exact ⟨a, ha, fun _ hp => lists_leaves hp (ht a ha)⟩

/-! ### Checking hierarchies -/

private def within (N u : Bits) :=
  allF (fun m a => allF (fun k j => decide (decodeNat j < decodeNat k)) m a) N u

private theorem within_iff (h : bitDecode u = some t) (N : Bits) :
    within N u = true ↔ ∀ a ∈ t, ∀ j ∈ a, j < decodeNat N := by
  unfold within
  rw [allF_decode h (Q := fun a => a.all fun j => decide (j < decodeNat N))]
  · simp
  intro p a hp
  apply allF_decode hp
  intro q j hq
  rw [show decodeNat q = j from Option.some.inj hq]

private def has (p c : Bits) := anyF (fun a b => decide (decodeNat b = decodeNat a)) p c

private theorem has_iff {a : Fin n} (hx : Leaf x a) (hc : Lists Leaf c C) :
    has x c = true ↔ a ∈ C := by
  unfold has
  rw [hc.any (Q := fun z => z = a)]
  · simp
  intro p z hz
  simpa only [decide_eq_true_eq, show decodeNat p = z.val from hz,
    show decodeNat x = a.val from hx] using (Fin.ext_iff (a := z) (b := a)).symm

private def included (c e : Bits) := allF (fun a p => has p a) e c

private def apart (c e : Bits) := allF (fun a p => !has p a) e c

private theorem included_iff (hc : Lists Leaf c C) (he : Lists Leaf e D) :
    included c e = true ↔ C ⊆ D := by
  unfold included
  rw [hc.all (Q := fun z => z ∈ D)]
  · exact ⟨fun h _ => h _, fun h _ hz => h hz⟩
  exact fun _ _ hz => has_iff hz he

private theorem apart_iff (hc : Lists Leaf c C) (he : Lists Leaf e D) :
    apart c e = true ↔ Disjoint C D := by
  unfold apart
  rw [hc.all (Q := fun z => z ∉ D)]
  · exact ⟨fun h => Finset.disjoint_left.mpr fun _ => h _,
      fun h _ hz => Finset.disjoint_left.mp h hz⟩
  intro p z hz
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, has_iff hz he]

private def single (p c : Bits) :=
  has p c && allF (fun a b => decide (decodeNat b = decodeNat a)) p c

private theorem single_iff {a : Fin n} (hx : Leaf x a) (hc : Lists Leaf c C) :
    single x c = true ↔ C = {a} := by
  rw [single, Bool.and_eq_true, has_iff hx hc, hc.all (Q := fun z => z = a)]
  · exact ⟨fun ⟨ha, h⟩ => Finset.ext fun z => by
      rw [Finset.mem_singleton]; exact ⟨h z, fun e => e.symm ▸ ha⟩, by simp_all⟩
  intro p z hz
  rw [decide_eq_true_eq, show decodeNat p = z.val from hz, show decodeNat x = a.val from hx]
  exact Fin.ext_iff.symm

private def compatible (c e : Bits) := included c e || included e c || apart c e

private def hierarchy (x u : Bits) :=
  anyF included x u &&
    (allF (fun _ a => !apart a a) x u &&
    (allF (fun t p => anyF single p t) u x &&
      allF (fun t a => allF compatible a t) u u))

private theorem hierarchy_iff (hx : Lists Leaf x (Finset.univ : Finset (Fin n)))
    (hu : Lists (Lists Leaf) u T) : hierarchy x u = true ↔ IsHierarchy Finset.univ T := by
  simp only [hierarchy, Bool.and_eq_true, IsHierarchy]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · rw [hu.any (Q := fun C => Finset.univ ⊆ C) (fun _ _ hc => included_iff hx hc)]
    simp
  · apply hu.all
    intro p A ha
    rw [show ((!apart p p) = true) ↔ ¬ apart p p = true from by
      cases apart p p <;> decide, apart_iff ha ha]
    simp only [Finset.disjoint_self_iff_empty, Finset.nonempty_iff_ne_empty,
      Finset.subset_univ, and_true]
  · apply hx.all
    intro p a ha
    rw [hu.any (Q := fun C => C = {a}) (fun _ _ hc => single_iff ha hc)]
    simp
  · apply hu.all
    intro p A ha
    apply hu.all
    intro q B hb
    simp only [compatible, Bool.or_eq_true, included_iff ha hb, included_iff hb ha,
      apart_iff ha hb, or_assoc]

/-! ### Restricted cluster families -/

private def sameOn (z e : Bits) :=
  allF (fun s p => has p (firstFrame s) == has p (afterFrame s))
    (delimit (afterFrame z) ++ e) (firstFrame z)

private def covered (y u v : Bits) :=
  allF (fun z a => apart (firstFrame z) a ||
    anyF sameOn (delimit (firstFrame z) ++ a) (afterFrame z)) (delimit y ++ v) u

private theorem sameOn_iff (hy : Lists Leaf y Y) (hc : Lists Leaf c C) (he : Lists Leaf e D) :
    sameOn (delimit y ++ c) e = true ↔ C ∩ Y = D ∩ Y := by
  simp only [sameOn, firstFrame_delimit, afterFrame_delimit]
  rw [hy.all (Q := fun a => a ∈ C ↔ a ∈ D)]
  · constructor
    · intro h
      ext a
      by_cases ha : a ∈ Y
      · simp [ha, h a ha]
      · simp [ha]
    · intro h a ha
      simpa [ha] using Finset.ext_iff.mp h a
  intro p a hp
  rw [firstFrame_delimit, afterFrame_delimit, beq_iff_eq, Bool.eq_iff_iff, has_iff hp hc,
    has_iff hp he]

private theorem covered_iff (hy : Lists Leaf y Y) (hu : Lists (Lists Leaf) u T)
    (hv : Lists (Lists Leaf) v U) : covered y u v = true ↔ restrict T Y ⊆ restrict U Y := by
  unfold covered
  rw [hu.all (Q := fun A => Disjoint Y A ∨ ∃ B ∈ U, A ∩ Y = B ∩ Y)]
  · constructor
    · intro h A ha
      obtain ⟨hm, hn⟩ := Finset.mem_filter.mp ha
      obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp hm
      obtain hd | ⟨D, hd, he⟩ := h B hb
      · exact (Finset.not_disjoint_iff_nonempty_inter.mpr hn hd.symm).elim
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨D, hd, he.symm⟩, hn⟩
    · intro h A ha
      by_cases hd : Disjoint Y A
      · exact Or.inl hd
      have hn : (A ∩ Y).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp fun e => hd e.symm
      obtain ⟨B, hb, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp
        (h (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨A, ha, rfl⟩, hn⟩))).1
      exact Or.inr ⟨B, hb, he.symm⟩
  intro p A hp
  rw [firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, apart_iff hy hp]
  exact or_congr Iff.rfl (hv.any (P := sameOn) (d := delimit y ++ p)
    fun _ _ hq => sameOn_iff hy hp hq)

/-! ### The sorted leaf lists -/

/-- Compare each entry with its successor, using `n` as the final upper bound. -/
private def increasing (N b : Bits) :=
  all2 (fun _ a d => decide (decodeNat a < decodeNat d)) N b (afterFrame (b ++ delimit N))

private theorem zip_lt (l : List ℕ) (n : ℕ) :
    (l.zip (l ++ [n]).tail).all (fun p => decide (p.1 < p.2)) = true ↔
      (l ++ [n]).IsChain (· < ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp [List.isChain_cons_cons]
    | cons b l => simpa [List.isChain_cons_cons] using and_congr_right' (a := a < b) ih

private theorem increasing_iff (h : bitDecode b = some l) (N : Bits) :
    increasing N b = true ↔ l.Pairwise (· < ·) ∧ ∀ j ∈ l, j < decodeNat N := by
  have hd : bitDecode (afterFrame (b ++ delimit N)) = some (l ++ [decodeNat N]).tail := by
    rw [decode_list_nat] at h ⊢
    obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [blocks_decode_sound hp]
    cases ps with
    | nil =>
      simp [show afterFrame (delimit N) = [] by simpa using afterFrame_delimit N []]
      rfl
    | cons p ps =>
      have he : (ps.map delimit).flatten ++ delimit N = ((ps ++ [N]).map delimit).flatten := by
        simp
      rw [List.map_cons, List.flatten_cons, List.append_assoc, afterFrame_delimit, he,
        undelimitBlocks_flatten_delimit]
      simp
  rw [increasing, all2_decode h hd (Q := fun a d => decide (a < d))]
  · rw [Bool.and_eq_true, zip_lt, List.isChain_iff_pairwise, List.pairwise_append]
    simp
  intro p q a d hp hq
  rw [show decodeNat p = a from Option.some.inj hp, show decodeNat q = d from Option.some.inj hq]

private theorem card_leaves (hs : l.Pairwise (· < ·)) (hl : ∀ a ∈ l, a < n) :
    (leaves n l).card = l.length := by
  have he : (leaves n l).map Fin.valEmbedding = l.toFinset := by
    ext a
    simp only [Finset.mem_map, leaves, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, List.mem_toFinset]
    exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨⟨a, hl a h⟩, h, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, he, List.toFinset_card_of_nodup (hs.imp ne_of_lt)]

private def sortedLeaves (Y : Finset (Fin n)) : List ℕ := (Y.sort).map Fin.val

private theorem sorted_spec (Y : Finset (Fin n)) :
    (sortedLeaves Y).Pairwise (· < ·) ∧ (∀ a ∈ sortedLeaves Y, a < n) ∧
    leaves n (sortedLeaves Y) = Y ∧ (sortedLeaves Y).length = Y.card := by
  refine ⟨List.pairwise_map.mpr (Y.sortedLT_sort.pairwise.imp fun h => h), ?_, ?_, by
    simp [sortedLeaves]⟩
  · intro a ha
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha
    exact z.isLt
  · ext a
    simp [leaves, sortedLeaves, ← Fin.ext_iff]

/-! ### The verifier and its specification -/

private abbrev Certificate := List ℕ × List ℕ

private def check (s w : Bits) :=
  let N := firstFrame s
  let u := firstFrame (afterFrame s)
  let v := firstFrame (afterFrame (afterFrame s))
  let r := firstFrame (afterFrame (afterFrame (afterFrame s)))
  let k := afterFrame (afterFrame (afterFrame (afterFrame s)))
  let x := firstFrame w
  let y := afterFrame w
  (increasing N x && frameCountEq N x && increasing N y) &&
    ((within N u && within N v && within N r) &&
    ((hierarchy x u && hierarchy x v && hierarchy x r) &&
    ((frameLt k y || frameCountEq k y) && (covered y u v && covered y v r && covered y r u))))

private def verify (q : Bits × Bits) :=
  (bitDecode (α := MaximumAgreementSubtreeThreeTreesInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && check q.1 q.2

private theorem cycle_iff (A B C : Finset (Finset (Fin n))) :
    A ⊆ B ∧ B ⊆ C ∧ C ⊆ A ↔ A = B ∧ B = C := by
  constructor
  · rintro ⟨h, k, l⟩
    exact ⟨le_antisymm h (k.trans l), le_antisymm k (l.trans h)⟩
  · rintro ⟨rfl, rfl⟩
    simp

private theorem check_iff {s w : Bits} {i : MaximumAgreementSubtreeThreeTreesInstance}
    {L M : List ℕ} (hs : bitDecode s = some i) (hw : bitDecode w = some (L, M)) :
    check s w = true ↔
      ((L.Pairwise (· < ·) ∧ ∀ a ∈ L, a < i.1) ∧ L.length = i.1) ∧
      (M.Pairwise (· < ·) ∧ ∀ a ∈ M, a < i.1) ∧ WellFormed i ∧
      i.2.2.2.2 ≤ (leaves i.1 M).card ∧
      restrict (clusters i.1 i.2.1) (leaves i.1 M) =
        restrict (clusters i.1 i.2.2.1) (leaves i.1 M) ∧
      restrict (clusters i.1 i.2.2.1) (leaves i.1 M) =
        restrict (clusters i.1 i.2.2.2.1) (leaves i.1 M) := by
  obtain ⟨n, A, B, C, k⟩ := i
  obtain ⟨hN, h₁⟩ := decode_pair_fields hs
  obtain ⟨ha, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hb, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hc, hk⟩ := decode_pair_fields h₃
  obtain ⟨hL, hM⟩ := decode_pair_fields hw
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, increasing_iff hL, increasing_iff hM,
    frameCountEq_decode hL, frameCountEq_decode hM, frameLt_decode hM, within_iff ha, within_iff hb,
    within_iff hc, show decodeNat (firstFrame s) = n from Option.some.inj hN,
    show decodeNat (afterFrame (afterFrame (afterFrame (afterFrame s)))) = k from
      Option.some.inj hk, decide_eq_true_eq]
  rw [and_assoc (a := (_ ∧ L.length = n))]
  apply and_congr_right
  rintro ⟨⟨hl, hl'⟩, hlen⟩
  apply and_congr_right
  rintro ⟨hm, hm'⟩
  have hfull : leaves n L = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [card_leaves hl hl', hlen, Fintype.card_fin])
  have hx := lists_leaves hL hl'
  rw [hfull] at hx
  have hy := lists_leaves hM hm'
  simp only [WellFormed, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, and_assoc]
  apply and_congr_right
  intro hA
  apply and_congr_right
  intro hB
  apply and_congr_right
  intro hC
  have hu := lists_clusters ha hA
  have hv := lists_clusters hb hB
  have hr := lists_clusters hc hC
  rw [hierarchy_iff hx hu, hierarchy_iff hx hv, hierarchy_iff hx hr, card_leaves hm hm',
    covered_iff hy hu hv, covered_iff hy hv hr, covered_iff hy hr hu, cycle_iff]
  have hle : k < M.length ∨ M.length = k ↔ k ≤ M.length := by omega
  rw [hle]

/-! ### Polynomial time on all bit strings -/

variable {f g j : Bits → Bits}

private theorem polyHas (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => has (f s) (g s) :=
  polyAnyF (P := fun a b => decide (decodeNat b = decodeNat a))
    (polyNatEq polyAfterFrame polyFirstFrame) hf hg

private theorem polyIncluded (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => included (f s) (g s) :=
  polyAllF (P := fun a p => has p a) (polyHas polyAfterFrame polyFirstFrame) hg hf

private theorem polyApart (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => apart (f s) (g s) :=
  polyAllF (P := fun a p => !has p a) (polyNotB (polyHas polyAfterFrame polyFirstFrame)) hg hf

private theorem polyHierarchy (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => hierarchy (f s) (g s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hs : IsPolyTime fun s => single (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyHas F A) (polyAllF (P := fun a b => decide (decodeNat b = decodeNat a))
      (polyNatEq A F) F A)
  have ht : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyIncluded F A) (polyIncluded A F)) (polyApart F A)
  exact combine Bool.and (polyAnyF (P := included) (polyIncluded F A) hf hg)
    (combine Bool.and (polyAllF (P := fun _ a => !apart a a) (polyNotB (polyApart A A)) hf hg)
      (combine Bool.and (polyAllF (P := fun t p => anyF single p t) (polyAnyF hs A F) hg hf)
        (polyAllF (P := fun t a => allF compatible a t) (polyAllF ht A F) hg hg)))

private theorem polyCovered (hf : IsPolyTime f) (hg : IsPolyTime g) (hj : IsPolyTime j) :
    IsPolyTime fun s => covered (f s) (g s) (j s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hs : IsPolyTime fun s => sameOn (firstFrame s) (afterFrame s) :=
    polyAllF (P := fun z p => has p (firstFrame z) == has p (afterFrame z))
      (combine (fun a b => a == b) (polyHas A (F.comp F)) (polyHas A (F.comp A)))
      (polyPack (F.comp A) A) (F.comp F)
  unfold covered
  apply polyAllF _ (polyPack hf hj) hg
  exact combine Bool.or (polyApart (F.comp F) A) (polyAnyF hs (polyPack (F.comp F) A) (F.comp A))

private theorem polyIncreasing (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => increasing (f s) (g s) := by
  have hd : IsPolyTime fun s => delimit (f s) := by
    simpa using polyPack hf (polyConst [])
  exact polyAll2 (P := fun _ a d => decide (decodeNat a < decodeNat d))
    (polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)) hf hg
    ((StreamScan.polyAppend hg hd).comp polyAfterFrame)

private theorem polyCheck (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => check (f s) (g s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have N := hf.comp F
  have u := (hf.comp A).comp F
  have v := ((hf.comp A).comp A).comp F
  have r := (((hf.comp A).comp A).comp A).comp F
  have k := (((hf.comp A).comp A).comp A).comp A
  have x := hg.comp F
  have y := hg.comp A
  have hw {p : Bits → Bits} (hp : IsPolyTime p) :
      IsPolyTime fun s => within (firstFrame (f s)) (p s) := by
    unfold within
    apply polyAllF _ N hp
    apply polyAllF _ F A
    exact polyNatLt A F
  exact combine Bool.and
    (combine Bool.and (combine Bool.and (polyIncreasing N x) (polyFrameCountEq N x))
      (polyIncreasing N y))
    (combine Bool.and (combine Bool.and (combine Bool.and (hw u) (hw v)) (hw r))
      (combine Bool.and (combine Bool.and (combine Bool.and (polyHierarchy x u)
        (polyHierarchy x v)) (polyHierarchy x r))
        (combine Bool.and (combine Bool.or (polyFrameLt k y) (polyFrameCountEq k y))
          (combine Bool.and (combine Bool.and (polyCovered y u v) (polyCovered y v r))
            (polyCovered y r u)))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hs := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hl := polyDecodable_list polyDecodable_nat
  have ht := polyDecodable_list hl
  have hi : PolyDecodable MaximumAgreementSubtreeThreeTreesInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod ht (polyDecodable_prod ht
      (polyDecodable_prod ht polyDecodable_nat)))
  have hc : PolyDecodable Certificate := polyDecodable_prod hl hl
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hs) (hc _ hw))
    (polyCheck hs hw)) ?_
  rintro ⟨s, w⟩
  simp only [show bitEncode (s, w) = delimit (bitEncode s) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]

/-! ### Certificate size and membership -/

private theorem leaf_bound {s : Bits} {i : MaximumAgreementSubtreeThreeTreesInstance}
    (hs : bitDecode s = some i) (hi : WellFormed i) : i.1 ≤ s.length := by
  obtain ⟨n, A, B, C, k⟩ := i
  let f : Fin n → ↥(clusters n A) := fun a => ⟨{a}, hi.2.1.2.2.1 a (Finset.mem_univ a)⟩
  have hf : Function.Injective f := fun a b h => by
    simpa [f] using congrArg Subtype.val h
  calc
    n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ ≤ Fintype.card ↥(clusters n A) := Fintype.card_le_of_injective f hf
    _ = (clusters n A).card := Fintype.card_coe _
    _ ≤ A.length := by
      unfold clusters
      refine le_trans (List.toFinset_card_le _) ?_
      rw [List.length_map]
    _ ≤ s.length := decoded_middle_list_length_le hs

private theorem cert_bound (Y : Finset (Fin n)) {m : ℕ} (hn : n ≤ m) :
    (bitEncode (sortedLeaves (Finset.univ : Finset (Fin n)), sortedLeaves Y)).length ≤
      6 * (m + 1) ^ 2 := by
  have bound (Z : Finset (Fin n)) :
      (bitEncode (sortedLeaves Z)).length ≤ m * (2 * m + 1) := by
    obtain ⟨-, hz, -, hlen⟩ := sorted_spec Z
    refine (list_nat_encode_length_le _ m fun a ha => Nat.size_le.mpr
      (((hz a ha).trans_le hn).trans Nat.lt_two_pow_self)).trans ?_
    rw [hlen]
    exact Nat.mul_le_mul_right _ (Z.card_le_univ.trans (by simpa using hn))
  have h₁ := bound Finset.univ
  have h₂ := bound Y
  change (delimit (bitEncode (sortedLeaves (Finset.univ : Finset (Fin n)))) ++
    bitEncode (sortedLeaves Y)).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-- **MAXIMUM AGREEMENT SUBTREE for three trees belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maximumAgreementSubtreeThreeTrees_mem_NP :
    maximumAgreementSubtreeThreeTreesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 6 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun s => ?_⟩
  cases hs : bitDecode (α := MaximumAgreementSubtreeThreeTreesInstance) s with
  | none => simp [maximumAgreementSubtreeThreeTreesDec, hs, verify]
  | some i =>
    simp only [maximumAgreementSubtreeThreeTreesDec, hs, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, Y, hk, ha, hb⟩
      let X : Finset (Fin i.1) := Finset.univ
      refine ⟨bitEncode (sortedLeaves X, sortedLeaves Y), ?_, ?_⟩
      · simpa [X] using cert_bound Y (leaf_bound hs hi)
      · obtain ⟨hx, hx', -, hlen⟩ := sorted_spec X
        obtain ⟨hy, hy', he, -⟩ := sorted_spec Y
        simp only [verify, hs, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        rw [check_iff hs (bitDecode_bitEncode (sortedLeaves X, sortedLeaves Y)), he]
        exact ⟨⟨⟨hx, hx'⟩, by simpa [X] using hlen⟩, ⟨hy, hy'⟩, hi, hk, ha, hb⟩
    · rintro ⟨w, -, hw⟩
      cases hd : bitDecode (α := Certificate) w with
      | none => simp [verify, hd] at hw
      | some c =>
        obtain ⟨L, M⟩ := c
        simp only [verify, hs, hd, Option.isSome_some, Bool.true_and] at hw
        obtain ⟨-, -, hi, h⟩ := (check_iff hs hd).mp hw
        exact ⟨hi, leaves i.1 M, h⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees
