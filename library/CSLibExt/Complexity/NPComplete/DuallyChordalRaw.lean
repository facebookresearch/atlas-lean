/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DuallyChordalDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.NodupEquivFin
-- `DuallyChordal` and `IsMaximumNeighbourhoodOrdering` are unfolded below.
import all CSLibExt.Complexity.NPComplete.DuallyChordalDefs

/-!
# Checking maximum neighbourhood orderings on raw bit strings

Proves that a list of rows describing a maximum neighbourhood ordering of the vertices that lie
on an edge certifies that an edge-list graph on `Fin n` is dually chordal, and conversely, with a
polynomial-time check on raw bit strings. Membership results are derived from it elsewhere.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.DuallyChordalRaw

open MetaMathlibExt.BitstringEncoding

-- A row `(p, v, j, u)`: the position `p` of the vertex `v` in the ordering, and the position `j`
-- and the vertex `u` of a maximum neighbour of `v`. Only vertices on an edge get a row; the
-- other vertices are placed after them.
abbrev Row := ℕ × ℕ × ℕ × ℕ

-- `u` and `v` are joined by an edge of the list, in either direction.
def Joined (es : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

-- The check on decoded data: positions increase strictly and stay below `n`, vertices are
-- below `n` and distinct, every endpoint of an edge has a row, every row names the row of its
-- maximum neighbour at a position not before its own, and the maximum neighbour condition holds
-- for the rows at positions not before the current one.
def OrderingOK (n : ℕ) (es : List (ℕ × ℕ)) (rs : List Row) : Prop :=
  (rs.map (·.1)).Pairwise (· < ·) ∧ (∀ r ∈ rs, r.1 < n ∧ r.2.1 < n) ∧
    (∀ r ∈ rs, ∀ s ∈ rs, r.2.1 = s.2.1 → r.1 = s.1) ∧
    (∀ e ∈ es, (∃ r ∈ rs, r.2.1 = e.1) ∧ ∃ r ∈ rs, r.2.1 = e.2) ∧
    (∀ r ∈ rs, r.1 ≤ r.2.2.1 ∧ (∃ s ∈ rs, s.1 = r.2.2.1 ∧ s.2.1 = r.2.2.2) ∧
      (r.2.2.1 = r.1 ∨ Joined es r.2.1 r.2.2.2)) ∧
    ∀ r ∈ rs, ∀ s ∈ rs, r.1 ≤ s.1 → (s.1 = r.1 ∨ Joined es r.2.1 s.2.1) →
      ∀ t ∈ rs, r.1 ≤ t.1 → (t.1 = s.1 ∨ Joined es s.2.1 t.2.1) →
        (t.1 = r.2.2.1 ∨ Joined es r.2.2.2 t.2.1)

-- Unfolding `Joined`.
theorem joined_iff {es : List (ℕ × ℕ)} {u v : ℕ} : Joined es u v ↔ (u, v) ∈ es ∨ (v, u) ∈ es :=
  Iff.rfl

-- Unfolding `OrderingOK`.
theorem orderingOK_iff {n : ℕ} {es : List (ℕ × ℕ)} {rs : List Row} :
    OrderingOK n es rs ↔
      (rs.map (·.1)).Pairwise (· < ·) ∧ (∀ r ∈ rs, r.1 < n ∧ r.2.1 < n) ∧
      (∀ r ∈ rs, ∀ s ∈ rs, r.2.1 = s.2.1 → r.1 = s.1) ∧
      (∀ e ∈ es, (∃ r ∈ rs, r.2.1 = e.1) ∧ ∃ r ∈ rs, r.2.1 = e.2) ∧
      (∀ r ∈ rs, r.1 ≤ r.2.2.1 ∧ (∃ s ∈ rs, s.1 = r.2.2.1 ∧ s.2.1 = r.2.2.2) ∧
        (r.2.2.1 = r.1 ∨ Joined es r.2.1 r.2.2.2)) ∧
      ∀ r ∈ rs, ∀ s ∈ rs, r.1 ≤ s.1 → (s.1 = r.1 ∨ Joined es r.2.1 s.2.1) →
        ∀ t ∈ rs, r.1 ≤ t.1 → (t.1 = s.1 ∨ Joined es s.2.1 t.2.1) →
          (t.1 = r.2.2.1 ∨ Joined es r.2.2.2 t.2.1) :=
  Iff.rfl

-- The vertices of the rows are distinct.
theorem nodup_vertices {n : ℕ} {es : List (ℕ × ℕ)} {rs : List Row} (h : OrderingOK n es rs) :
    (rs.map (·.2.1)).Nodup := by
  obtain ⟨hk, -, hd, -⟩ := h
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  rw [List.pairwise_map] at hk
  exact hk.imp_of_mem fun {a b} ha hb hab he => (hab.ne (hd a ha b hb he))

-- A vertex without a row has no neighbour.
theorem not_adj_of_not_mem {n : ℕ} {es : List (ℕ × ℕ)} {rs : List Row}
    (h : OrderingOK n es rs) {x : Fin n} (hx : x.val ∉ rs.map (·.2.1)) (y : Fin n) :
    ¬(Cslib.Complexity.Karp.edgeGraph n es).Adj x y := by
  intro hxy
  obtain ⟨-, hj⟩ := hxy
  obtain ⟨-, -, -, hcov, -⟩ := h
  rcases hj with he | he
  · obtain ⟨r, hr, hre⟩ := (hcov _ he).1
    exact hx (List.mem_map.mpr ⟨r, hr, hre⟩)
  · obtain ⟨r, hr, hre⟩ := (hcov _ he).2
    exact hx (List.mem_map.mpr ⟨r, hr, hre⟩)

-- Soundness. Assumes a simple edge list (the first conjunct of the instances' `WellFormed`).
theorem duallyChordal_of_orderingOK {n : ℕ} {es : List (ℕ × ℕ)} {rs : List Row}
    (hs : es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es)
    (h : OrderingOK n es rs) :
    IndependentSetDuallyChordal.DuallyChordal (Cslib.Complexity.Karp.edgeGraph n es) := by
  classical
  set G := Cslib.Complexity.Karp.edgeGraph n es
  have hnd := nodup_vertices h
  have hiso := @not_adj_of_not_mem n es rs h
  obtain ⟨hk, hlt, -, -, hjrow, htri⟩ := h
  have hne : ∀ a b, Joined es a b → a ≠ b := by
    rintro a b (h | h)
    · exact (hs.2 _ h).2.2.1
    · exact fun e => (hs.2 _ h).2.2.1 e.symm
  -- Positions compare like indices.
  rw [List.pairwise_map, List.pairwise_iff_getElem] at hk
  have key_lt : ∀ a b (ha : a < rs.length) (hb : b < rs.length), rs[a].1 < rs[b].1 ↔ a < b := by
    intro a b ha hb
    refine ⟨fun h => ?_, hk a b ha hb⟩
    by_contra hab
    rcases Nat.lt_or_ge b a with h' | h'
    · exact absurd (hk b a hb ha h') (by omega)
    · have : a = b := by omega
      subst this
      omega
  have key_le : ∀ a b (ha : a < rs.length) (hb : b < rs.length), rs[a].1 ≤ rs[b].1 ↔ a ≤ b := by
    intro a b ha hb
    rw [← not_lt, ← not_lt, key_lt b a hb ha]
  have key_eq : ∀ a b (ha : a < rs.length) (hb : b < rs.length), rs[a].1 = rs[b].1 → a = b := by
    intro a b ha hb h
    have h1 := (key_le a b ha hb).mp h.le
    have h2 := (key_le b a hb ha).mp h.ge
    omega
  -- The ordering: the vertices of the rows, then the others.
  let vs := rs.map (·.2.1)
  have hv : ∀ x ∈ vs, x < n := fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact (hlt r hr).2
  let L : List (Fin n) := vs.pmap (fun x hx => ⟨x, hx⟩) hv
  let rest : List (Fin n) := (List.finRange n).filter fun x => x.val ∉ vs
  let full := L ++ rest
  have hLl : L.length = rs.length := by simp [L, vs]
  have hLv : ∀ a (ha : a < L.length), (L[a]).val = (rs[a]'(hLl ▸ ha)).2.1 := by
    intro a ha
    simp [L, vs, List.getElem_pmap]
  have hmemL : ∀ x : Fin n, x ∈ L ↔ x.val ∈ vs := by
    intro x
    simp only [L, List.mem_pmap]
    exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun h => ⟨x.val, h, rfl⟩⟩
  have hmemR : ∀ x : Fin n, x ∈ rest ↔ x.val ∉ vs := by simp [rest]
  have hfnd : full.Nodup := by
    refine List.nodup_append.mpr ⟨hnd.pmap fun a _ b _ h => congrArg Fin.val h,
      (List.nodup_finRange n).filter _, fun x hx y hy hxy => ?_⟩
    subst hxy
    exact (hmemR x).mp hy ((hmemL x).mp hx)
  have hcov : ∀ x, x ∈ full := by
    intro x
    by_cases hx : x.val ∈ vs
    · exact List.mem_append_left _ ((hmemL x).mpr hx)
    · exact List.mem_append_right _ ((hmemR x).mpr hx)
  have hfl : full.length = n := by
    have h1 := List.toFinset_card_of_nodup hfnd
    have h2 : full.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x =>
      List.mem_toFinset.mpr (hcov x)
    rw [h2, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  let σ : Equiv.Perm (Fin n) := (finCongr hfl.symm).trans (hfnd.getEquivOfForallMemList full hcov)
  have hσ : ∀ i : Fin n, σ i = full[i.val]'(by omega) := fun i => rfl
  have hm : rs.length ≤ n := by
    have : L.length ≤ full.length := by simp [full]
    omega
  -- Values at the positions of the rows, and isolation after them.
  have hval : ∀ i : Fin n, (hi : i.val < rs.length) → (σ i).val = (rs[i.val]).2.1 := by
    intro i hi
    rw [hσ, List.getElem_append_left (by omega), hLv]
  have hisol : ∀ i : Fin n, rs.length ≤ i.val → ∀ y, ¬G.Adj (σ i) y := by
    intro i hi y
    apply hiso
    have hmem : σ i ∈ rest := by
      rw [hσ, List.getElem_append_right (by omega)]
      exact List.getElem_mem _
    exact (hmemR _).mp hmem
  have hadj : ∀ a b : Fin n, (ha : a.val < rs.length) → (hb : b.val < rs.length) →
      (G.Adj (σ a) (σ b) ↔ Joined es (rs[a.val]).2.1 (rs[b.val]).2.1) := by
    intro a b ha hb
    rw [← hval a ha, ← hval b hb]
    exact ⟨fun h => h.2, fun h => ⟨fun e => hne _ _ h (congrArg Fin.val e), h⟩⟩
  refine ⟨σ, fun i => ?_⟩
  by_cases hi : i.val < rs.length
  · obtain ⟨hle, ⟨t, ht, ht1, ht2⟩, hj⟩ := hjrow _ (List.getElem_mem hi)
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp ht
    let j : Fin n := ⟨b, by omega⟩
    have hjb : j.val = b := rfl
    refine ⟨j, ?_, ?_, ?_⟩
    · rw [Fin.le_def, hjb, ← key_le _ _ hi hb, ht1]
      exact hle
    · rcases hj with h | h
      · left
        apply Fin.ext
        rw [hjb]
        exact key_eq _ _ hb hi (ht1.trans h)
      · right
        rw [hadj i j hi hb]
        simp only [hjb]
        rw [ht2]
        exact h
    · intro k hik hk' l hil hl'
      have hk : k.val < rs.length := by
        by_contra hk
        rcases hk' with h | h
        · exact hk (h ▸ hi)
        · exact hisol k (by omega) _ h.symm
      have hl : l.val < rs.length := by
        by_contra hl
        rcases hl' with h | h
        · exact hl (h ▸ hk)
        · exact hisol l (by omega) _ h.symm
      have h1 : rs[i.val].1 ≤ rs[k.val].1 := (key_le _ _ hi hk).mpr hik
      have h2 : rs[k.val].1 = rs[i.val].1 ∨ Joined es rs[i.val].2.1 rs[k.val].2.1 := by
        rcases hk' with h | h
        · left
          subst h
          rfl
        · exact Or.inr ((hadj i k hi hk).mp h)
      have h3 : rs[i.val].1 ≤ rs[l.val].1 := (key_le _ _ hi hl).mpr hil
      have h4 : rs[l.val].1 = rs[k.val].1 ∨ Joined es rs[k.val].2.1 rs[l.val].2.1 := by
        rcases hl' with h | h
        · left
          subst h
          rfl
        · exact Or.inr ((hadj k l hk hl).mp h)
      rcases htri _ (List.getElem_mem hi) _ (List.getElem_mem hk) h1 h2 _ (List.getElem_mem hl)
          h3 h4 with h | h
      · left
        apply Fin.ext
        rw [hjb]
        exact key_eq _ _ hl hb (h.trans ht1.symm)
      · right
        rw [hadj j l hb hl]
        simp only [hjb]
        rw [ht2]
        exact h
  · refine ⟨i, le_rfl, Or.inl rfl, fun k _ hk' l _ hl' => ?_⟩
    have hk : k = i := by
      rcases hk' with h | h
      · exact h
      · exact absurd h (hisol i (by omega) _)
    subst hk
    rcases hl' with h | h
    · exact Or.inl h
    · exact absurd h (hisol k (by omega) _)

-- Completeness, with the length and entry bounds. Assumes a simple edge list.
theorem exists_orderingOK {n : ℕ} {es : List (ℕ × ℕ)}
    (hs : es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es)
    (h : IndependentSetDuallyChordal.DuallyChordal (Cslib.Complexity.Karp.edgeGraph n es)) :
    ∃ rs : List Row, OrderingOK n es rs ∧ rs.length ≤ 2 * es.length ∧
      ∀ r ∈ rs, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n := by
  classical
  obtain ⟨σ, hσ⟩ := h
  set G := Cslib.Complexity.Karp.edgeGraph n es
  have hne : ∀ a b, Joined es a b → a ≠ b := by
    rintro a b (h | h)
    · exact (hs.2 _ h).2.2.1
    · exact fun e => (hs.2 _ h).2.2.1 e.symm
  have hJadj : ∀ x y : Fin n, Joined es x.val y.val → G.Adj x y := fun x y h =>
    ⟨fun e => hne _ _ h (congrArg Fin.val e), h⟩
  choose jf hjle hjadj hjcond using hσ
  let ends : List ℕ := es.flatMap fun e => [e.1, e.2]
  have hends : ∀ e ∈ es, e.1 ∈ ends ∧ e.2 ∈ ends := fun e he =>
    ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩
  have hadjends : ∀ x y : Fin n, G.Adj x y → x.val ∈ ends := by
    rintro x y ⟨-, h | h⟩
    · exact (hends _ h).1
    · exact (hends _ h).2
  let P : List (Fin n) := (List.finRange n).filter fun i => (σ i).val ∈ ends
  have hmemP : ∀ i, i ∈ P ↔ (σ i).val ∈ ends := by simp [P]
  let row : Fin n → Row := fun i => (i.val, (σ i).val, (jf i).val, (σ (jf i)).val)
  have hjP : ∀ i ∈ P, jf i ∈ P := by
    intro i hi
    rcases hjadj i with h | h
    · rw [h]
      exact hi
    · exact (hmemP _).mpr (hadjends _ _ h.symm)
  have hP : P.Pairwise (· < ·) := (List.pairwise_lt_finRange n).sublist List.filter_sublist
  refine ⟨P.map row, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.map_map, List.pairwise_map]
    exact hP.imp fun h => h
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨i.2, (σ i).2⟩
  · intro r hr t ht he
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hr
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ht
    have : σ a = σ b := Fin.ext he
    exact congrArg Fin.val (σ.injective this)
  · intro e he
    obtain ⟨h1, h2, -, -⟩ := hs.2 e he
    refine ⟨⟨row (σ.symm ⟨e.1, h1⟩), List.mem_map.mpr ⟨_, (hmemP _).mpr ?_, rfl⟩, ?_⟩,
      ⟨row (σ.symm ⟨e.2, h2⟩), List.mem_map.mpr ⟨_, (hmemP _).mpr ?_, rfl⟩, ?_⟩⟩
    · simpa using (hends e he).1
    · simp [row]
    · simpa using (hends e he).2
    · simp [row]
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    refine ⟨hjle i, ⟨row (jf i), List.mem_map.mpr ⟨_, hjP i hi, rfl⟩, rfl, rfl⟩, ?_⟩
    rcases hjadj i with h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr h.2
  · intro r hr t ht hle hrt u hu hle' htu
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hr
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ht
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hu
    have hb : b = a ∨ G.Adj (σ a) (σ b) := by
      rcases hrt with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (hJadj _ _ h)
    have hc : c = b ∨ G.Adj (σ b) (σ c) := by
      rcases htu with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (hJadj _ _ h)
    rcases hjcond a b hle hb c hle' hc with h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr h.2
  · rw [List.length_map]
    have hsub : P.map (fun i => (σ i).val) ⊆ ends := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      exact (hmemP i).mp hi
    have hnd : (P.map fun i => (σ i).val).Nodup :=
      ((List.nodup_finRange n).filter _).map_on fun a _ b _ h => σ.injective (Fin.ext h)
    have := hnd.length_le_of_subset hsub
    simp only [List.length_map] at this
    refine this.trans ?_
    have hl : ends.length = 2 * es.length := by
      simp only [ends]
      induction es with
      | nil => rfl
      | cons e es ih => simp; omega
    omega
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨i.2, (σ i).2, (jf i).2, (σ (jf i)).2⟩

-- The bits of a list of rows with entries below `n`.
theorem length_bitEncode_rows_le {n : ℕ} {rs : List Row}
    (h : ∀ r ∈ rs, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n) :
    (bitEncode rs).length ≤ rs.length * (14 * n.size + 7) := by
  have hb : ∀ a, a < n → (bitEncode a).length ≤ n.size := fun a ha => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le_size ha.le
  have := MaximumLeafSpanningTree.length_encode_list_le rs (B := 7 * n.size + 3) fun r hr => by
    obtain ⟨h1, h2, h3, h4⟩ := h r hr
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
      (delimit (bitEncode r.2.2.1) ++ bitEncode r.2.2.2))).length ≤ _
    simp only [List.length_append, length_delimit]
    have := hb _ h1
    have := hb _ h2
    have := hb _ h3
    have := hb _ h4
    omega
  calc (bitEncode rs).length ≤ rs.length * (2 * (7 * n.size + 3) + 1) := this
    _ = rs.length * (14 * n.size + 7) := by ring

/-! ### The check on raw bit strings

Numbers are compared after decoding, so noncanonical payloads are read correctly. In each loop
the first argument is the context and the second the current frame. A raw row is
`delimit p ++ (delimit v ++ (delimit j ++ u))`. -/

section Raw

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Computability (decodeNat)

private def eqN (a b : List Bool) : Bool := decide (decodeNat a = decodeNat b)
private def ltN (a b : List Bool) : Bool := decide (decodeNat a < decodeNat b)

private def fP (ρ : List Bool) : List Bool := firstFrame ρ
private def fV (ρ : List Bool) : List Bool := firstFrame (afterFrame ρ)
private def fJ (ρ : List Bool) : List Bool := firstFrame (afterFrame (afterFrame ρ))
private def fU (ρ : List Bool) : List Bool := afterFrame (afterFrame (afterFrame ρ))

private def joinedRaw (E a b : List Bool) : Bool :=
  MaximumLeafSpanningTree.inListRaw E (delimit a ++ b) ||
    MaximumLeafSpanningTree.inListRaw E (delimit b ++ a)

-- The context is `N`.
private def ltRow (N ρ : List Bool) : Bool := ltN (fP ρ) N && ltN (fV ρ) N

-- The context is the row `ρ`.
private def distRow₂ (ρ σ : List Bool) : Bool := !eqN (fV ρ) (fV σ) || eqN (fP ρ) (fP σ)

-- The context is `R`.
private def distRow (R ρ : List Bool) : Bool := allF distRow₂ ρ R

-- The context is a number `a`.
private def hasV (a ρ : List Bool) : Bool := eqN (fV ρ) a

-- The context is `R`, the frame an edge.
private def coverRaw (R e : List Bool) : Bool :=
  anyF hasV (firstFrame e) R && anyF hasV (afterFrame e) R

-- The context is `delimit j ++ u`.
private def isRow (c σ : List Bool) : Bool := eqN (fP σ) (firstFrame c) && eqN (fV σ) (afterFrame c)

-- The context is `delimit E ++ R`.
private def jRaw (c ρ : List Bool) : Bool :=
  !ltN (fJ ρ) (fP ρ) && anyF isRow (delimit (fJ ρ) ++ fU ρ) (afterFrame c) &&
    (eqN (fJ ρ) (fP ρ) || joinedRaw (firstFrame c) (fV ρ) (fU ρ))

-- The context is `delimit ρ ++ (delimit σ ++ E)`.
private def triRaw₃ (c τ : List Bool) : Bool :=
  let ρ := firstFrame c
  let σ := firstFrame (afterFrame c)
  let E := afterFrame (afterFrame c)
  ltN (fP τ) (fP ρ) || !(eqN (fP τ) (fP σ) || joinedRaw E (fV σ) (fV τ)) ||
    eqN (fP τ) (fJ ρ) || joinedRaw E (fU ρ) (fV τ)

-- The context is `delimit ρ ++ (delimit E ++ R)`.
private def triRaw₂ (c σ : List Bool) : Bool :=
  let ρ := firstFrame c
  let E := firstFrame (afterFrame c)
  let R := afterFrame (afterFrame c)
  ltN (fP σ) (fP ρ) || !(eqN (fP σ) (fP ρ) || joinedRaw E (fV ρ) (fV σ)) ||
    allF triRaw₃ (delimit ρ ++ (delimit σ ++ E)) R

-- The context is `delimit E ++ R`.
private def triRaw (c ρ : List Bool) : Bool := allF triRaw₂ (delimit ρ ++ c) (afterFrame c)

-- The check on raw bit strings: `N` the vertex count, `E` the edge list, `R` the rows. It does
-- not test that `E` and `R` decode; callers test that first.
def orderingRaw (N E R : List Bool) : Bool :=
  (!frameLt [] R || all2 MaximumLeafSpanningTree.keyLtRaw [] R
      (afterFrame R ++ delimit (MaximumLeafSpanningTree.sentinel N))) &&
    allF ltRow N R && allF distRow R R && allF coverRaw R E && allF jRaw (delimit E ++ R) R &&
    allF triRaw (delimit E ++ R) R

private theorem of_decode {b : List Bool} {a : ℕ} (h : bitDecode b = some a) : decodeNat b = a :=
  Option.some.inj h

private theorem row_fields {ρ : List Bool} {r : Row} (h : bitDecode ρ = some r) :
    decodeNat (fP ρ) = r.1 ∧ decodeNat (fV ρ) = r.2.1 ∧ decodeNat (fJ ρ) = r.2.2.1 ∧
      decodeNat (fU ρ) = r.2.2.2 := by
  obtain ⟨h1, h2⟩ := decode_pair_fields h
  obtain ⟨h21, h22⟩ := decode_pair_fields h2
  obtain ⟨h221, h222⟩ := decode_pair_fields h22
  exact ⟨of_decode h1, of_decode h21, of_decode h221, of_decode h222⟩

private theorem inList_eq {E : List Bool} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (a b : List Bool) :
    MaximumLeafSpanningTree.inListRaw E (delimit a ++ b) =
      decide ((decodeNat a, decodeNat b) ∈ es) := by
  rw [MaximumLeafSpanningTree.inListRaw, anyF_decode
    (Q := fun q => decide ((decodeNat a, decodeNat b) = q)) hE fun f q hf => by
      obtain ⟨h1, h2⟩ := decode_pair_fields hf
      rw [Bool.eq_iff_iff]
      simp [MaximumLeafSpanningTree.pairEqRaw, of_decode h1, of_decode h2, Prod.ext_iff]]
  rw [Bool.eq_iff_iff]
  simp

open Classical in
private theorem joinedRaw_eq {E : List Bool} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (a b : List Bool) : joinedRaw E a b = decide (Joined es (decodeNat a) (decodeNat b)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp [joinedRaw, inList_eq hE, Joined]

open Classical in
private theorem distRow_eq {R ρ : List Bool} {rs : List Row} {r : Row}
    (hR : bitDecode R = some rs) (hρ : bitDecode ρ = some r) :
    distRow R ρ = decide (∀ s ∈ rs, r.2.1 = s.2.1 → r.1 = s.1) := by
  obtain ⟨hp, hv, -, -⟩ := row_fields hρ
  rw [distRow, allF_decode (Q := fun s => decide (r.2.1 = s.2.1 → r.1 = s.1)) hR fun σ t hσ => by
    obtain ⟨hp', hv', -, -⟩ := row_fields hσ
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [distRow₂, eqN, hp, hv, hp', hv', Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    tauto]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  exact forall₂_congr fun _ _ => decide_eq_true_iff

private theorem anyV_eq {R a : List Bool} {rs : List Row} (hR : bitDecode R = some rs) :
    anyF hasV a R = decide (∃ s ∈ rs, s.2.1 = decodeNat a) := by
  rw [anyF_decode (Q := fun s => decide (s.2.1 = decodeNat a)) hR fun σ t hσ => by
    rw [hasV, eqN, (row_fields hσ).2.1]]
  rw [Bool.eq_iff_iff]
  simp

private theorem coverRaw_eq {R e : List Bool} {rs : List Row} {p : ℕ × ℕ}
    (hR : bitDecode R = some rs) (he : bitDecode e = some p) :
    coverRaw R e = decide ((∃ r ∈ rs, r.2.1 = p.1) ∧ ∃ r ∈ rs, r.2.1 = p.2) := by
  obtain ⟨h1, h2⟩ := decode_pair_fields he
  rw [coverRaw, anyV_eq hR, anyV_eq hR, of_decode h1, of_decode h2]
  rw [Bool.eq_iff_iff]
  simp

open Classical in
private theorem jRaw_eq {E R ρ : List Bool} {es : List (ℕ × ℕ)} {rs : List Row} {r : Row}
    (hE : bitDecode E = some es) (hR : bitDecode R = some rs) (hρ : bitDecode ρ = some r) :
    jRaw (delimit E ++ R) ρ = decide (r.1 ≤ r.2.2.1 ∧ (∃ s ∈ rs, s.1 = r.2.2.1 ∧ s.2.1 = r.2.2.2) ∧
      (r.2.2.1 = r.1 ∨ Joined es r.2.1 r.2.2.2)) := by
  obtain ⟨hp, hv, hj, hu⟩ := row_fields hρ
  simp only [jRaw, firstFrame_delimit, afterFrame_delimit, joinedRaw_eq hE]
  rw [anyF_decode (Q := fun s => decide (s.1 = r.2.2.1 ∧ s.2.1 = r.2.2.2)) hR fun σ t hσ => by
    obtain ⟨hp', hv', -, -⟩ := row_fields hσ
    rw [Bool.eq_iff_iff]
    simp [isRow, eqN, hp', hv', hj, hu]]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [ltN, eqN, hp, hv, hj, hu, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, not_lt, List.any_eq_true, and_assoc]

open Classical in
private theorem triRaw_eq {E R ρ : List Bool} {es : List (ℕ × ℕ)} {rs : List Row} {r : Row}
    (hE : bitDecode E = some es) (hR : bitDecode R = some rs) (hρ : bitDecode ρ = some r) :
    triRaw (delimit E ++ R) ρ = decide (∀ s ∈ rs, r.1 ≤ s.1 →
      (s.1 = r.1 ∨ Joined es r.2.1 s.2.1) → ∀ t ∈ rs, r.1 ≤ t.1 →
        (t.1 = s.1 ∨ Joined es s.2.1 t.2.1) → (t.1 = r.2.2.1 ∨ Joined es r.2.2.2 t.2.1)) := by
  obtain ⟨hp, hv, hj, hu⟩ := row_fields hρ
  simp only [triRaw, afterFrame_delimit]
  rw [allF_decode (Q := fun s => decide (r.1 ≤ s.1 → (s.1 = r.1 ∨ Joined es r.2.1 s.2.1) →
      ∀ t ∈ rs, r.1 ≤ t.1 → (t.1 = s.1 ∨ Joined es s.2.1 t.2.1) →
        (t.1 = r.2.2.1 ∨ Joined es r.2.2.2 t.2.1))) hR fun σ s hσ => by
    obtain ⟨hp', hv', -, -⟩ := row_fields hσ
    simp only [triRaw₂, firstFrame_delimit, afterFrame_delimit, joinedRaw_eq hE]
    rw [allF_decode (Q := fun t => decide (r.1 ≤ t.1 → (t.1 = s.1 ∨ Joined es s.2.1 t.2.1) →
        (t.1 = r.2.2.1 ∨ Joined es r.2.2.2 t.2.1))) hR fun τ t hτ => by
      obtain ⟨hp'', hv'', -, -⟩ := row_fields hτ
      simp only [triRaw₃, firstFrame_delimit, afterFrame_delimit, joinedRaw_eq hE]
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      simp only [ltN, eqN, hp, hj, hu, hp', hv', hp'', hv'', Bool.or_eq_true,
        Bool.not_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      constructor
      · rintro (((h | h) | h) | h) h1 h2
        · omega
        · exact absurd h2 (by tauto)
        · exact Or.inl h
        · exact Or.inr h
      · intro h
        by_cases h1 : t.1 < r.1
        · exact Or.inl (Or.inl (Or.inl h1))
        by_cases h2 : t.1 = s.1 ∨ Joined es s.2.1 t.2.1
        · rcases h (by omega) h2 with h' | h'
          · exact Or.inl (Or.inr h')
          · exact Or.inr h'
        · exact Or.inl (Or.inl (Or.inr (by tauto)))]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [ltN, eqN, hp, hv, hp', hv', Bool.or_eq_true, Bool.not_or, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true]
    constructor
    · rintro ((h | h) | h) h1 h2
      · omega
      · exact absurd h2 (by tauto)
      · exact h
    · intro h
      by_cases h1 : s.1 < r.1
      · exact Or.inl (Or.inl h1)
      by_cases h2 : s.1 = r.1 ∨ Joined es r.2.1 s.2.1
      · exact Or.inr (h (by omega) h2)
      · exact Or.inl (Or.inr (by tauto))]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  exact forall₂_congr fun _ _ => decide_eq_true_iff

theorem orderingRaw_iff {N E R : List Bool} {es : List (ℕ × ℕ)} {rs : List Row}
    (hE : bitDecode E = some es) (hR : bitDecode R = some rs) :
    orderingRaw N E R = true ↔ OrderingOK (Computability.decodeNat N) es rs := by
  classical
  have h0 : decodeNat ([] : List Bool) = 0 := rfl
  have hasc : (!frameLt [] R || all2 MaximumLeafSpanningTree.keyLtRaw [] R
      (afterFrame R ++ delimit (MaximumLeafSpanningTree.sentinel N))) = true ↔
      (rs.map (·.1)).Pairwise (· < ·) ∧ ∀ r ∈ rs, r.1 < decodeNat N := by
    rw [frameLt_decode hR, all2_decode hR (MaximumLeafSpanningTree.decode_shift hR
      (MaximumLeafSpanningTree.decode_sentinel N))
      fun _ _ _ _ ha hb => MaximumLeafSpanningTree.keyLtRaw_eq [] ha hb]
    have hA : (decide (rs.length = (rs.tail ++ [(decodeNat N, 0, 0, 0)]).length) &&
        (rs.zip (rs.tail ++ [(decodeNat N, 0, 0, 0)])).all fun p => decide (p.1.1 < p.2.1)) =
        MaximumLeafSpanningTree.ascending (·.1) rs (decodeNat N, 0, 0, 0) := rfl
    rw [hA]
    simp only [h0, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      Nat.le_zero, List.length_eq_zero_iff, MaximumLeafSpanningTree.ascending_iff]
    constructor
    · rintro (rfl | ⟨-, hp, hb⟩)
      · simp
      · exact ⟨hp, hb⟩
    · rintro ⟨hp, hb⟩
      by_cases hrs : rs = []
      · exact Or.inl hrs
      · exact Or.inr ⟨hrs, hp, hb⟩
  have hlt : allF ltRow N R = true ↔ ∀ r ∈ rs, r.1 < decodeNat N ∧ r.2.1 < decodeNat N := by
    rw [allF_decode (Q := fun r => decide (r.1 < decodeNat N ∧ r.2.1 < decodeNat N)) hR
      fun ρ r hρ => by
        rw [Bool.eq_iff_iff]
        simp [ltRow, ltN, (row_fields hρ).1, (row_fields hρ).2.1]]
    simp
  have hdist : allF distRow R R = true ↔ ∀ r ∈ rs, ∀ s ∈ rs, r.2.1 = s.2.1 → r.1 = s.1 := by
    rw [allF_decode hR fun ρ r hρ => distRow_eq hR hρ, List.all_eq_true]
    exact forall₂_congr fun _ _ => decide_eq_true_iff
  have hcov : allF coverRaw R E = true ↔
      ∀ e ∈ es, (∃ r ∈ rs, r.2.1 = e.1) ∧ ∃ r ∈ rs, r.2.1 = e.2 := by
    rw [allF_decode hE fun e p he => coverRaw_eq hR he, List.all_eq_true]
    exact forall₂_congr fun _ _ => decide_eq_true_iff
  have hj : allF jRaw (delimit E ++ R) R = true ↔ ∀ r ∈ rs, r.1 ≤ r.2.2.1 ∧
      (∃ s ∈ rs, s.1 = r.2.2.1 ∧ s.2.1 = r.2.2.2) ∧ (r.2.2.1 = r.1 ∨ Joined es r.2.1 r.2.2.2) := by
    rw [allF_decode hR fun ρ r hρ => jRaw_eq hE hR hρ, List.all_eq_true]
    exact forall₂_congr fun _ _ => decide_eq_true_iff
  have htri : allF triRaw (delimit E ++ R) R = true ↔ ∀ r ∈ rs, ∀ s ∈ rs, r.1 ≤ s.1 →
      (s.1 = r.1 ∨ Joined es r.2.1 s.2.1) → ∀ t ∈ rs, r.1 ≤ t.1 →
        (t.1 = s.1 ∨ Joined es s.2.1 t.2.1) → (t.1 = r.2.2.1 ∨ Joined es r.2.2.2 t.2.1) := by
    rw [allF_decode hR fun ρ r hρ => triRaw_eq hE hR hρ, List.all_eq_true]
    exact forall₂_congr fun _ _ => decide_eq_true_iff
  unfold orderingRaw OrderingOK
  simp only [Bool.and_eq_true, hasc, hlt, hdist, hcov, hj, htri]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hp, -⟩, hl⟩, hd⟩, hc⟩, hjj⟩, ht⟩
    exact ⟨hp, hl, hd, hc, hjj, ht⟩
  · rintro ⟨hp, hl, hd, hc, hjj, ht⟩
    exact ⟨⟨⟨⟨⟨⟨hp, fun r hr => (hl r hr).1⟩, hl⟩, hd⟩, hc⟩, hjj⟩, ht⟩

end Raw

/-! ### The raw check is polynomial-time -/

section Poly

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

variable {X Y Z : List Bool → List Bool}

private theorem polyFields (hX : IsPolyTime X) :
    IsPolyTime (fun s => fP (X s)) ∧ IsPolyTime (fun s => fV (X s)) ∧
      IsPolyTime (fun s => fJ (X s)) ∧ IsPolyTime (fun s => fU (X s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact ⟨hX.comp f, (hX.comp a).comp f, ((hX.comp a).comp a).comp f, ((hX.comp a).comp a).comp a⟩

private theorem polyInList (hX : IsPolyTime X) (hY : IsPolyTime Y) :
    IsPolyTime fun s => MaximumLeafSpanningTree.inListRaw (X s) (Y s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hp : IsPolyTime fun s =>
      MaximumLeafSpanningTree.pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  exact polyAnyF hp hY hX

private theorem polyJoined (hX : IsPolyTime X) (hY : IsPolyTime Y) (hZ : IsPolyTime Z) :
    IsPolyTime fun s => joinedRaw (X s) (Y s) (Z s) :=
  combine Bool.or (polyInList hX (polyAppend (hY.comp polyDelimit) hZ))
    (polyInList hX (polyAppend (hZ.comp polyDelimit) hY))

theorem polyOrderingRaw {N E R : List Bool → List Bool}
    (hN : MetaMathlibExt.ComplexityTheory.IsPolyTime N)
    (hE : MetaMathlibExt.ComplexityTheory.IsPolyTime E)
    (hR : MetaMathlibExt.ComplexityTheory.IsPolyTime R) :
    MetaMathlibExt.ComplexityTheory.IsPolyTime fun s => orderingRaw (N s) (E s) (R s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  obtain ⟨aP, aV, aJ, aU⟩ := polyFields a
  obtain ⟨fP', fV', fJ', fU'⟩ := polyFields f
  have hkey : IsPolyTime fun s => MaximumLeafSpanningTree.keyLtRaw (firstFrame s)
      (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatLt ((a.comp f).comp f) ((a.comp a).comp f)
  have hasc := combine Bool.or (polyNotB (polyFrameLt (polyConst []) hR))
    (polyAll2 hkey (polyConst []) hR (polyAppend (hR.comp a)
      ((polyAppend (hN.comp polyDelimit) (polyConst [false, false])).comp polyDelimit)))
  have hlt : IsPolyTime fun s => ltRow (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt aP f) (polyNatLt aV f)
  have hd2 : IsPolyTime fun s => distRow₂ (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq fV' aV)) (polyNatEq fP' aP)
  have hdist : IsPolyTime fun s => distRow (firstFrame s) (afterFrame s) :=
    polyAllF hd2 a f
  have hhas : IsPolyTime fun s => hasV (firstFrame s) (afterFrame s) := polyNatEq aV f
  have hcov : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF hhas (a.comp f) f) (polyAnyF hhas (a.comp a) f)
  have hisRow : IsPolyTime fun s => isRow (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq aP (f.comp f)) (polyNatEq aV (f.comp a))
  have hj : IsPolyTime fun s => jRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNotB (polyNatLt aJ aP))
      (polyAnyF hisRow (polyAppend (aJ.comp polyDelimit) aU) (f.comp a)))
      (combine Bool.or (polyNatEq aJ aP) (polyJoined (f.comp f) aV aU))
  -- In `triRaw₃` the context `c` is `delimit ρ ++ (delimit σ ++ E)`.
  have cρ := f.comp f
  have cσ := (f.comp a).comp f
  have cE := (f.comp a).comp a
  obtain ⟨ρP, -, ρJ, ρU⟩ := polyFields cρ
  obtain ⟨σP, σV, -, -⟩ := polyFields cσ
  have h3 : IsPolyTime fun s => triRaw₃ (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (combine Bool.or (polyNatLt aP ρP)
      (polyNotB (combine Bool.or (polyNatEq aP σP) (polyJoined cE σV aV))))
      (polyNatEq aP ρJ)) (polyJoined cE ρU aV)
  -- In `triRaw₂` the context `c` is `delimit ρ ++ (delimit E ++ R)`.
  have dE := (f.comp a).comp f
  have dR := (f.comp a).comp a
  obtain ⟨dP, dV, -, -⟩ := polyFields cρ
  have h2 : IsPolyTime fun s => triRaw₂ (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNatLt aP dP)
      (polyNotB (combine Bool.or (polyNatEq aP dP) (polyJoined dE dV aV))))
      (polyAllF h3 (polyAppend (cρ.comp polyDelimit) (polyAppend (a.comp polyDelimit) dE)) dR)
  have h1 : IsPolyTime fun s => triRaw (firstFrame s) (afterFrame s) :=
    polyAllF h2 (polyAppend (a.comp polyDelimit) f) (f.comp a)
  have hER := polyAppend (hE.comp polyDelimit) hR
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    hasc (polyAllF hlt hN hR)) (polyAllF hdist hR hR)) (polyAllF hcov hR hE))
    (polyAllF hj hER hR)) (polyAllF h1 hER hR)

end Poly

end MetaMathlibExt.Complexity.NPComplete.DuallyChordalRaw
