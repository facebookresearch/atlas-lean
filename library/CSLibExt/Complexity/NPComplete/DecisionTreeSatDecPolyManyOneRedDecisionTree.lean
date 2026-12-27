/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DecisionTreeDefs
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# SAT reduces to DECISION TREE

`satDec_polyManyOneRed_decisionTree` uses vertex cover. Vertex tests select incident
edges. Extra objects requiring individual tests make the cost of the all-zero path
dominate the cost of separating the selected edges.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DecisionTree

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

section Helpers

private abbrev Word := List Bool
private abbrev Edges := List (ℕ × ℕ)

private def part (i : DecisionTreeInstance) (t : ℕ) (s : Finset ℕ) (b : Bool) :=
  s.filter fun x => test i t x = b

private theorem splitSize (i : DecisionTreeInstance) (t : ℕ) (s : Finset ℕ) :
    (part i t s false).card + (part i t s true).card = s.card := by
  simpa [part] using s.card_filter_add_card_filter_not (fun x => test i t x = false)

private theorem depth {i : DecisionTreeInstance} {s : Finset ℕ} {a : Tree}
    (h : Identifies i s a) (d : ℕ) :
    externalPathLength d a = externalPathLength 0 a + s.card * d ∧ s.Nonempty := by
  induction a generalizing s d with
  | leaf x =>
    rw [Identifies] at h
    simp [h, externalPathLength]
  | node t z o iz io =>
    rw [Identifies] at h
    have h₀ : Identifies i (part i t s false) z := h.2.1
    have h₁ : Identifies i (part i t s true) o := h.2.2
    constructor
    · rw [externalPathLength, externalPathLength, (iz h₀ (d + 1)).1, (io h₁ (d + 1)).1,
        (iz h₀ 1).1, (io h₁ 1).1, ← splitSize i t s]
      ring
    · exact (iz h₀ 0).2.mono (Finset.filter_subset _ _)

private theorem cost {i : DecisionTreeInstance} {s : Finset ℕ} {t : ℕ} {z o : Tree}
    (hz : Identifies i (part i t s false) z) (ho : Identifies i (part i t s true) o) :
    externalPathLength 0 (.node t z o) =
      externalPathLength 0 z + externalPathLength 0 o + s.card := by
  rw [externalPathLength, (depth hz 1).1, (depth ho 1).1, mul_one, mul_one]
  have := splitSize i t s
  omega

private def chain : ℕ → ℕ
  | 0 => 0
  | r + 1 => chain r + (r + 2)

private theorem chainBound (r : ℕ) : chain r ≤ (r + 1) * (r + 1) := by
  induction r with
  | zero => simp [chain]
  | succ r ih => rw [chain]; nlinarith

private def row (N : ℕ) (p : ℕ → Bool) := (List.range N).map p

private def table (n N : ℕ) (p : ℕ → ℕ → Bool) :=
  (List.range n).map fun v => row N (p v)

private def make (n M K : ℕ) (p : ℕ → ℕ → Bool) : DecisionTreeInstance :=
  (M + 1, table n (M + 1) p ++ table M (M + 1) (fun y x => decide (x = y)), K)

private theorem readRow {i : DecisionTreeInstance} {p : ℕ → Bool}
    (h : row i.1 p ∈ i.2.1) :
    ∃ t < i.2.1.length, ∀ x < i.1, test i t x = p x := by
  obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.mp h
  refine ⟨t, ht, fun x hx => ?_⟩
  rw [test, List.getD_eq_getElem _ _ ht, he, row, List.getD_eq_getElem _ _ (by simpa),
    List.getElem_map, List.getElem_range]

private theorem isolate {n M K : ℕ} {p : ℕ → ℕ → Bool}
    {s : Finset ℕ} (hs : s ⊆ Finset.range (M + 1)) (hne : s.Nonempty)
    (r : ℕ) (hr : s.card ≤ r + 1) :
    ∃ a, Identifies (make n M K p) s a ∧ externalPathLength 0 a ≤ chain r := by
  induction r generalizing s with
  | zero =>
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by
      have := Finset.card_pos.mpr hne
      omega)
    exact ⟨.leaf x, by simp [Identifies], Nat.zero_le _⟩
  | succ r ih =>
    by_cases h : s.card ≤ r + 1
    · obtain ⟨a, ha, hl⟩ := ih hs hne h
      exact ⟨a, ha, hl.trans (by rw [chain]; omega)⟩
    obtain ⟨y, hy, hyM⟩ : ∃ y ∈ s, y < M := by
      by_contra! bad
      have sub : s ⊆ {M} := fun x hx => Finset.mem_singleton.mpr
        (by have := Finset.mem_range.mp (hs hx); have := bad x hx; omega)
      have := Finset.card_le_card sub
      simp only [Finset.card_singleton] at this
      omega
    let i := make n M K p
    obtain ⟨t, ht, he⟩ := readRow (i := i) (p := fun x => decide (x = y))
      (List.mem_append_right _ (List.mem_map.mpr ⟨y, List.mem_range.mpr hyM, rfl⟩))
    have h₁ : part i t s true = {y} := by
      ext x
      simp only [part, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hx, ha⟩ => by simpa [he x (Finset.mem_range.mp (hs hx))] using ha,
        by rintro rfl; exact ⟨hy, by simp [he _ (Finset.mem_range.mp (hs hy))]⟩⟩
    have hc := splitSize i t s
    rw [h₁, Finset.card_singleton] at hc
    obtain ⟨a, ha, hl⟩ := ih (s := part i t s false) ((Finset.filter_subset _ _).trans hs)
      (Finset.card_pos.mp (by omega : 0 < (part i t s false).card)) (by omega)
    have ho : Identifies i (part i t s true) (.leaf y) := by rwa [Identifies]
    refine ⟨.node t a (.leaf y), by rw [Identifies]; exact ⟨ht, ha, ho⟩, ?_⟩
    rw [cost ha ho, externalPathLength, chain]
    omega

private def Covers (p : ℕ → ℕ → Bool) (s c : Finset ℕ) (m : ℕ) :=
  ∀ x ∈ s, x < m → ∃ v ∈ c, p v x = true

private def extra (m : ℕ) := m + (m + 1) * (m + 1)

private theorem build {n m d K : ℕ} {p : ℕ → ℕ → Bool}
    (hp : ∀ v x, m ≤ x → p v x = false)
    (c s : Finset ℕ) (hc : c ⊆ Finset.range n)
    (hs : s ⊆ Finset.range (m + d + 1)) (hl : m + d ∈ s) (h : Covers p s c m) :
    ∃ a, Identifies (make n (m + d) K p) s a ∧
      externalPathLength 0 a ≤ chain d + c.card * (d + 1 + extra m) := by
  induction c using Finset.induction_on generalizing s with
  | empty =>
    have sub : s ⊆ Finset.Ico m (m + d + 1) := by
      intro x hx
      refine Finset.mem_Ico.mpr ⟨?_, Finset.mem_range.mp (hs hx)⟩
      by_contra! lt
      simpa using h x hx lt
    have sz := Finset.card_le_card sub
    rw [Nat.card_Ico] at sz
    simpa using isolate (n := n) (K := K) (p := p) hs ⟨_, hl⟩ d (by omega)
  | @insert v c hv ih =>
    let i := make n (m + d) K p
    obtain ⟨t, ht, he⟩ := readRow (i := i) (p := p v)
      (List.mem_append_left _ (List.mem_map.mpr ⟨v,
        List.mem_range.mpr (Finset.mem_range.mp (hc (Finset.mem_insert_self _ _))), rfl⟩))
    have eq (x) (hx : x ∈ s) := he x (Finset.mem_range.mp (hs hx))
    have sub (b) : part i t s b ⊆ Finset.range (m + d + 1) := (Finset.filter_subset _ _).trans hs
    have keep : m + d ∈ part i t s false :=
      Finset.mem_filter.mpr ⟨hl, (eq _ hl).trans (hp _ _ (by omega))⟩
    have cov : Covers p (part i t s false) c m := by
      intro x hx lt
      obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
      obtain ⟨u, hu, hu'⟩ := h x hx lt
      rcases Finset.mem_insert.mp hu with rfl | hu
      · rw [eq _ hx, hu'] at hx'
        contradiction
      exact ⟨u, hu, hu'⟩
    obtain ⟨z, hz, lz⟩ := ih _ (fun _ hu => hc (Finset.mem_insert_of_mem hu))
      (sub false) keep cov
    rw [Finset.card_insert_of_notMem hv, Nat.succ_mul]
    by_cases ho : (part i t s true).Nonempty
    · have small : part i t s true ⊆ Finset.range m := by
        intro x hx
        obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
        apply Finset.mem_range.mpr
        by_contra! le
        rw [eq _ hx, hp _ _ le] at hx'
        contradiction
      obtain ⟨o, ho, lo⟩ := isolate (n := n) (p := p) (K := K) (sub true) ho m
        ((Finset.card_le_card small).trans (by simp))
      refine ⟨.node t z o, by rw [Identifies]; exact ⟨ht, hz, ho⟩, ?_⟩
      rw [cost hz ho]
      have sz := Finset.card_le_card hs
      rw [Finset.card_range] at sz
      have := chainBound m
      unfold extra at *
      omega
    · have heq : part i t s false = s := by
        apply Finset.filter_true_of_mem
        intro x hx
        cases htx : test i t x
        · rfl
        · exact (ho ⟨x, Finset.mem_filter.mpr ⟨hx, htx⟩⟩).elim
      rw [heq] at hz
      exact ⟨z, hz, by omega⟩

private theorem classify {n M K : ℕ} {p : ℕ → ℕ → Bool} {t : ℕ}
    (ht : t < (make n M K p).2.1.length) :
    (∃ v < n, ∀ x ≤ M, test (make n M K p) t x = p v x) ∨
    (∃ y < M, ∀ x ≤ M, test (make n M K p) t x = decide (x = y)) := by
  have h := List.getElem_mem ht
  simp only [make, List.mem_append, table, List.mem_map, List.mem_range] at h
  rcases h with ⟨v, hv, he⟩ | ⟨v, hv, he⟩
  · left
    refine ⟨v, hv, fun x hx => ?_⟩
    change row (M + 1) (p v) = (make n M K p).2.1[t] at he
    rw [test, List.getD_eq_getElem _ _ ht, ← he, row,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  · right
    refine ⟨v, hv, fun x hx => ?_⟩
    change row (M + 1) (fun x => decide (x = v)) = (make n M K p).2.1[t] at he
    rw [test, List.getD_eq_getElem _ _ ht, ← he, row,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]

-- Follow the zero branch. Each step either pays for one vertex or removes one
-- padding object. In the second case the remaining edges pay the lost unit per vertex.
private theorem extractCover {n m M K : ℕ} {p : ℕ → ℕ → Bool}
    (hp : ∀ v x, m ≤ x → p v x = false) (hit : ∀ x < m, ∃ v, p v x = true)
    {s : Finset ℕ} {a : Tree} (h : Identifies (make n M K p) s a)
    (hs : s ⊆ Finset.range (M + 1)) (hl : M ∈ s)
    (D : Finset ℕ) (hd : D ⊆ s) (hdm : ∀ x ∈ D, m ≤ x) (hm : M ∈ D)
    (r : ℕ) (hr : D.card = r + 1) :
    ∃ c, Covers p s c m ∧ c.card + D.card ≤ s.card ∧
      chain r + c.card * (r + 1) ≤ externalPathLength 0 a := by
  let i := make n M K p
  induction a generalizing s D r with
  | leaf x =>
    rw [Identifies] at h
    subst s
    simp only [Finset.mem_singleton] at hl
    have := Finset.card_le_card hd
    rw [Finset.card_singleton] at this
    have hM := hdm M hm
    have : r = 0 := by omega
    subst r
    refine ⟨∅, ?_, by simp [hr], by simp [chain, externalPathLength]⟩
    intro y hy lt
    rw [Finset.mem_singleton] at hy
    omega
  | node t z o iz _ =>
    rw [Identifies] at h
    have hz : Identifies i (part i t s false) z := h.2.1
    have ho : Identifies i (part i t s true) o := h.2.2
    rw [cost hz ho]
    have sz := splitSize i t s
    have pos := Finset.card_pos.mpr (depth ho 0).2
    have sub : part i t s false ⊆ Finset.range (M + 1) := (Finset.filter_subset _ _).trans hs
    have lim (x) (hx : x ∈ s) : x ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp (hs hx))
    have step (v : ℕ) (keep : D ⊆ part i t s false)
        (take : ∀ x ∈ s, x < m → test i t x = true → p v x = true) :
        ∃ c, Covers p s c m ∧ c.card + D.card ≤ s.card ∧
          chain r + c.card * (r + 1) ≤
            externalPathLength 0 z + externalPathLength 0 o + s.card := by
      obtain ⟨c, hc, hsz, hcst⟩ := iz hz sub (keep hm) D keep hdm hm r hr
      refine ⟨insert v c, ?_, ?_, ?_⟩
      · intro x hx lt
        cases he : test i t x with
        | false =>
          obtain ⟨u, hu, he'⟩ := hc x (Finset.mem_filter.mpr ⟨hx, he⟩) lt
          exact ⟨u, Finset.mem_insert_of_mem hu, he'⟩
        | true => exact ⟨v, Finset.mem_insert_self _ _, take x hx lt he⟩
      · have := Finset.card_insert_le v c
        omega
      · have := Nat.mul_le_mul_right (r + 1) (Finset.card_insert_le v c)
        rw [Nat.succ_mul] at this
        omega
    rcases classify h.1 with ⟨v, _, he⟩ | ⟨y, hy, he⟩
    · apply step v
      · exact fun x hx => Finset.mem_filter.mpr
          ⟨hd hx, (he x (lim _ (hd hx))).trans (hp v x (hdm x hx))⟩
      · exact fun x hx _ ht => (he x (lim x hx)).symm.trans ht
    · have keep (x) (hx : x ∈ D) (hne : x ≠ y) : x ∈ part i t s false :=
        Finset.mem_filter.mpr ⟨hd hx, (he x (lim _ (hd hx))).trans (decide_eq_false hne)⟩
      by_cases hyD : y ∈ D
      · have hm' := Finset.mem_erase.mpr ⟨hy.ne', hm⟩
        have he' := Finset.card_erase_of_mem hyD
        have := Finset.card_pos.mpr (show (D.erase y).Nonempty from ⟨M, hm'⟩)
        cases r with
        | zero => omega
        | succ r =>
          obtain ⟨c, hc, hsz, hcst⟩ := iz hz sub (keep M hm hy.ne') (D.erase y)
            (fun x hx => keep x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1)
            (fun x hx => hdm x (Finset.mem_erase.mp hx).2) hm' r (by omega)
          refine ⟨c, ?_, by omega, ?_⟩
          · intro x hx lt
            have hne : x ≠ y := by have := hdm y hyD; omega
            exact hc x (Finset.mem_filter.mpr
              ⟨hx, (he x (lim x hx)).trans (decide_eq_false hne)⟩) lt
          · rw [chain, Nat.mul_succ c.card (r + 1)]
            omega
      · have take (u) (hu : u ∈ s) (ht : test i t u = true) : u = y :=
          of_decide_eq_true ((he u (lim u hu)).symm.trans ht)
        by_cases lt : y < m
        · obtain ⟨v, hv⟩ := hit y lt
          exact step v (fun u hu => keep u hu (by rintro rfl; contradiction))
            (fun u hu _ ht => by rwa [take u hu ht])
        · exact step 0 (fun u hu => keep u hu (by rintro rfl; contradiction))
            (fun u hu hu' ht => by have := take u hu ht; omega)

private def half (k m : ℕ) := k * extra m + 1
private def pad (k m : ℕ) := 2 * half k m
private def budget (k m : ℕ) := chain (pad k m) + k * (pad k m + 1 + extra m)

private theorem chainEven (q : ℕ) : chain (2 * q) = q * (2 * q + 3) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ, chain, chain, ih]
    ring

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Computability (encodeNat decodeNat)

private def incident (w : Word) (v x : ℕ) : Bool :=
  let e := frameAt (encodeNat x) w
  frameLt (encodeNat x) w &&
    (decide (decodeNat (firstFrame e) = v) || decide (decodeNat (afterFrame e) = v))

private theorem incidentAt (es : Edges) {x : ℕ} (hx : x < es.length) (v : ℕ) :
    incident (bitEncode es) v x = true ↔ es[x].1 = v ∨ es[x].2 = v := by
  have h : frameAt (encodeNat x) (bitEncode es) = bitEncode es[x] := by
    change frameAt _ ((es.map bitEncode).map delimit).flatten = _
    simp only [frameAt, undelimitBlocks_flatten_delimit, Computability.decode_encodeNat]
    rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_map]
  rw [incident, h, frameLt_decode (bitDecode_bitEncode es)]
  change (decide (decodeNat (encodeNat x) < es.length) &&
    (decide (decodeNat (firstFrame (delimit (encodeNat es[x].1) ++ encodeNat es[x].2)) = v) ||
    decide (decodeNat (afterFrame (delimit (encodeNat es[x].1) ++ encodeNat es[x].2)) = v))) =
      true ↔ _
  simp [Computability.decode_encodeNat, hx]

private theorem outside (es : Edges) (v x : ℕ) (hx : es.length ≤ x) :
    incident (bitEncode es) v x = false := by
  simp [incident, frameLt_decode (bitDecode_bitEncode es), Computability.decode_encodeNat,
    Nat.not_lt.mpr hx]

private def graphTree (n k : ℕ) (es : Edges) :=
  make n (es.length + pad k es.length) (budget k es.length) (incident (bitEncode es))

private theorem valid (n k : ℕ) (es : Edges) : WellFormed (graphTree n k es) := by
  constructor
  · simp only [graphTree, make, table, List.mem_append, List.mem_map, List.mem_range]
    rintro T (⟨v, _, rfl⟩ | ⟨v, _, rfl⟩) <;> simp [row]
  · change 0 < budget k es.length
    unfold budget pad
    rw [chainEven]
    unfold half
    positivity

private theorem forward {n k : ℕ} {bits : Word} (hb : bits.length = (pairs n).length)
    {s : Finset (Fin n)} (hs : s.card = k) (hc : (toGraph n bits).IsVertexCover ↑s) :
    DecisionTreeFeasible (graphTree n k (edgesOfBits n bits)) := by
  let es := edgesOfBits n bits
  let d := pad k es.length
  let c := s.image Fin.val
  have sub : c ⊆ Finset.range n := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr a.isLt
  have cov : Covers (incident (bitEncode es)) (Finset.range (es.length + d + 1)) c es.length := by
    intro x _ hx
    have he : es[x] ∈ edgesOfBits n bits := List.getElem_mem hx
    obtain ⟨h₁, h₂⟩ := edge_increasing he
    have ha : (toGraph n bits).Adj ⟨es[x].1, h₁.trans h₂⟩ ⟨es[x].2, h₂⟩ :=
      ⟨fun h => h₁.ne (congrArg Fin.val h), (mem_edges hb h₁ h₂).mp he⟩
    rcases hc ha with hu | hu
    · exact ⟨_, Finset.mem_image_of_mem Fin.val hu, (incidentAt es hx _).mpr (.inl rfl)⟩
    · exact ⟨_, Finset.mem_image_of_mem Fin.val hu, (incidentAt es hx _).mpr (.inr rfl)⟩
  have h := build (K := budget k es.length) (d := d) (outside es) c _ sub
    (Finset.Subset.refl _) (Finset.mem_range.mpr (Nat.lt_succ_self _)) cov
  rw [show c.card = k from (Finset.card_image_of_injective _ Fin.val_injective).trans hs] at h
  exact h

private theorem backward {n k : ℕ} {bits : Word} (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) (h : DecisionTreeFeasible (graphTree n k (edgesOfBits n bits))) :
    ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover ↑s := by
  let es := edgesOfBits n bits
  let d := pad k es.length
  let M := es.length + d
  let D := Finset.Ico es.length (M + 1)
  have hit (x) (hx : x < es.length) : ∃ v, incident (bitEncode es) v x = true :=
    ⟨es[x].1, (incidentAt es hx _).mpr (.inl rfl)⟩
  obtain ⟨a, ha, hl⟩ := h
  change Identifies (make n M (budget k es.length) (incident (bitEncode es)))
    (Finset.range (M + 1)) a at ha
  change externalPathLength 0 a ≤ chain d + k * (d + 1 + extra es.length) at hl
  obtain ⟨c, hc, _, hcost⟩ := extractCover (outside es) hit ha (Finset.Subset.refl _)
    (Finset.mem_range.mpr (Nat.lt_succ_self _)) D
    (fun _ hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
    (fun _ hx => (Finset.mem_Ico.mp hx).1)
    (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.lt_succ_self _⟩) d
    (by simp [D, M, Nat.add_assoc])
  have small : c.card ≤ k := by
    by_contra! lt
    have := Nat.mul_le_mul_right (d + 1) lt
    rw [Nat.succ_mul] at this
    rw [Nat.mul_add k (d + 1)] at hl
    have hd : k * extra es.length < d := by unfold d pad half; omega
    omega
  let s := Finset.univ.filter fun u : Fin n => u.val ∈ c
  have hs : s.card ≤ c.card := Finset.card_le_card_of_injOn Fin.val
    (fun _ hu => (Finset.mem_filter.mp hu).2) Fin.val_injective.injOn
  obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s)
    (hs.trans small) (by simpa using hk)
  refine ⟨t, ht, ?_⟩
  have edge (u v : Fin n) (huv : u.val < v.val) (ha : (toGraph n bits).Adj u v) :
      u ∈ t ∨ v ∈ t := by
    have hem : (u.val, v.val) ∈ es := (mem_edges hb huv v.isLt).mpr ha.2
    obtain ⟨x, hx, he⟩ := List.mem_iff_getElem.mp hem
    obtain ⟨w, hw, hw'⟩ := hc x (Finset.mem_range.mpr (by unfold M; omega)) hx
    have h' := (incidentAt es hx w).mp hw'
    rw [he] at h'
    rcases h' with rfl | rfl
    · exact .inl (hst (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩))
    · exact .inr (hst (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩))
  intro u v ha
  rcases lt_or_gt_of_ne (show u.val ≠ v.val from fun he => ha.ne (Fin.ext he)) with lt | gt
  · exact edge u v lt ha
  · exact (edge v u gt ha.symm).symm

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyLengthLe polyConst polyEncode)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames marksStep)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

-- Unary counters suffice for the dimensions and cost bound.
private def U (f : Word → ℕ) := IsPolyTime fun x => List.replicate (f x) false

private theorem usize {f : Word → Word} (hf : IsPolyTime f) : U fun x => (f x).length := by
  simpa [U, Function.comp_def] using hf.comp (polySize Polynomial.X)

private theorem uconst (a : ℕ) : U fun _ => a := polyConst _

private theorem uadd {f g : Word → ℕ} (hf : U f) (hg : U g) : U fun x => f x + g x := by
  unfold U at *
  simpa only [List.replicate_add] using polyAppend hf hg

private theorem umul {f g : Word → ℕ} (hf : U f) (hg : U g) : U fun x => f x * g x := by
  unfold U at *
  have h := polyTabulate hf hg (f := fun _ w => w) polyAfterFrame
  have eq (n m : ℕ) : ((List.range n).flatMap fun _ => List.replicate m false) =
      List.replicate (n * m) false := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.replicate_add]
      simp
  simpa only [List.length_replicate, eq] using h

private theorem binary {f : Word → ℕ} (hf : U f) :
    IsPolyTime fun x => encodeNat (f x) := by
  unfold U at hf
  have h := (hf.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  convert h using 2 with x
  simp only [Function.comp_apply, List.length_replicate]
  simpa using (firstFrame_delimit (encodeNat (f x)) []).symm

private theorem arithmetic {k m : Word → ℕ} (hk : U k) (hm : U m) :
    U (fun x => m x + pad (k x) (m x)) ∧ U (fun x => budget (k x) (m x)) := by
  have h := uadd hm (uconst 1)
  have he : U fun x => extra (m x) := uadd hm (umul h h)
  have hq : U fun x => half (k x) (m x) := uadd (umul hk he) (uconst 1)
  have hd : U fun x => pad (k x) (m x) := umul (uconst 2) hq
  refine ⟨uadd hm hd, ?_⟩
  simp only [budget, pad, chainEven]
  exact uadd (umul hq (uadd hd (uconst 3))) (umul hk (uadd (uadd hd (uconst 1)) he))

private theorem encodedMap {α : Type} [BitstringEncoding α] (l : List ℕ) (f : ℕ → α) :
    bitEncode (l.map f) = l.flatMap fun j => delimit (bitEncode (f j)) := by
  change (((l.map f).map bitEncode).map delimit).flatten = _
  rw [List.map_map, List.map_map]
  rfl

private theorem polyRow (p : Word → ℕ → ℕ → Bool)
    (hp : IsPolyTime fun s => p (afterFrame (afterFrame s))
      (firstFrame (afterFrame s)).length (firstFrame s).length) :
    IsPolyTime fun s => bitEncode (row (firstFrame (afterFrame s)).length
      (p (afterFrame (afterFrame s)) (firstFrame s).length)) := by
  have h := polyTabulate (polyAfterFrame.comp polyFirstFrame)
    (polyPack polyFirstFrame (polyAfterFrame.comp polyAfterFrame))
    (f := fun x w => delimit (bitEncode (p (afterFrame w) (firstFrame w).length x.length)))
    ((hp.comp polyEncode).comp polyDelimit)
  simpa only [row, encodedMap, Function.comp_def, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate] using h

private theorem polyTable {n N : Word → ℕ} {w : Word → Word} (hn : U n) (hN : U N)
    (hw : IsPolyTime w) (p : Word → ℕ → ℕ → Bool)
    (hp : IsPolyTime fun s => p (afterFrame (afterFrame s))
      (firstFrame (afterFrame s)).length (firstFrame s).length) :
    IsPolyTime fun s => bitEncode (table (n s) (N s) (p (w s))) := by
  unfold U at hn hN
  have h := polyTabulate hn (polyPack hN hw)
    (f := fun v z => delimit (bitEncode (row (firstFrame z).length
      (p (afterFrame z) v.length)))) ((polyRow p hp).comp polyDelimit)
  simpa only [table, encodedMap, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate] using h

private theorem polyIncident :
    IsPolyTime fun s => incident (afterFrame (afterFrame s))
      (firstFrame (afterFrame s)).length (firstFrame s).length := by
  have hv := binary (usize (polyAfterFrame.comp polyFirstFrame))
  have hx := binary (usize polyFirstFrame)
  have hw := polyAfterFrame.comp polyAfterFrame
  have he := polyFrameAt hx hw
  have h := IsPolyTime.combine Bool.and (polyFrameLt hx hw)
    (IsPolyTime.combine Bool.or (polyNatEq (he.comp polyFirstFrame) hv)
      (polyNatEq (he.comp polyAfterFrame) hv))
  simpa only [incident, Function.comp_def, Computability.decode_encodeNat] using h

private def assemble (n k : ℕ) (w : Word) : Word :=
  let m := (frameMarks w).length
  bitEncode (make n (m + pad k m) (budget k m) (incident w))

private theorem polyAssemble {n k : Word → ℕ} {w : Word → Word}
    (hn : U n) (hk : U k) (hw : IsPolyTime w) :
    IsPolyTime fun s => assemble (n s) (k s) (w s) := by
  have hm : U fun s => (frameMarks (w s)).length :=
    usize (hw.comp (polyScan marksStep _ false))
  obtain ⟨hM, hK⟩ := arithmetic hk hm
  have hN := uadd hM (uconst 1)
  have h₁ := polyTable hn hN hw incident polyIncident
  have h₂ := polyTable hM hN hw (fun _ y x => decide (x = y)) (by
    simpa only [Function.comp_def, Computability.decode_encodeNat] using
      polyNatEq (binary (usize polyFirstFrame))
        (binary (usize (polyAfterFrame.comp polyFirstFrame))))
  have app (a b : List Word) : bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
    change (((a ++ b).map bitEncode).map delimit).flatten =
      ((a.map bitEncode).map delimit).flatten ++ ((b.map bitEncode).map delimit).flatten
    simp
  have h := polyPack (binary hN) (polyPack (polyAppend h₁ h₂) (binary hK))
  simp only [← app] at h
  exact h

private theorem assemble_eq (n k : ℕ) (es : Edges) :
    assemble n k (bitEncode es) = bitEncode (graphTree n k es) := by
  have h : (frameMarks (bitEncode es)).length = es.length := by
    change (frameMarks ((es.map bitEncode).map delimit).flatten).length = es.length
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  simp only [assemble, h, graphTree]

-- Retain just the two unary counts, framing the first.
private def countStep : Option Bool → Bool → Option Bool × Word
  | some false, true => (some false, [true, true])
  | some false, false => (some true, [false])
  | some true, true => (some true, [true])
  | _, _ => (none, [])

private def counts := scan countStep (fun _ => []) (some false)

private theorem countsKG (k n : ℕ) (bits : Word) :
    counts (encodeKG k n bits) =
      delimit (List.replicate k true) ++ List.replicate n true := by
  have stop : scan countStep (fun _ => []) none bits = [] := by
    induction bits with
    | nil => rfl
    | cons b l ih => cases b <;> exact ih
  have second : scan countStep (fun _ => []) (some true)
      (List.replicate n true ++ false :: bits) = List.replicate n true := by
    induction n with
    | zero => exact stop
    | succ n ih =>
      rw [List.replicate_succ]
      exact congrArg (true :: ·) ih
  induction k with
  | zero => exact congrArg (false :: ·) second
  | succ k ih =>
    unfold encodeKG at *
    rw [List.replicate_succ]
    exact congrArg (true :: true :: ·) ih

private def convertInput (x : Word) : Word :=
  let y := cliqueToDensest x
  let k := (firstFrame (counts x)).length
  let n := (afterFrame (counts x)).length
  if y.isEmpty then [] else if decide (k ≤ n) then
    assemble n k (firstFrame (afterFrame y)) else []

private theorem polyConvert : IsPolyTime convertInput := by
  have h : IsPolyTime counts := polyScan _ _ _
  have hk := h.comp polyFirstFrame
  have hn := h.comp polyAfterFrame
  have he := (isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame
  exact polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [])
    (polyIte ((polyPair hn hk).comp polyLengthLe)
      (polyAssemble (usize hn) (usize hk) he) (polyConst []))

private theorem convertKG {bits : Word} {n : ℕ} (k : ℕ) (hb : bits.length = (pairs n).length) :
    convertInput (encodeKG k n bits) =
      if k ≤ n then bitEncode (graphTree n k (edgesOfBits n bits)) else [] := by
  have hy : cliqueToDensest (encodeKG k n bits) =
      delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
        bitEncode (k, k.choose 2)) := by
    simp only [cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]
    rfl
  have ne : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
    rw [hy]
    cases encodeNat n <;> rfl
  simp only [convertInput, ne, Bool.false_eq_true, ↓reduceIte, countsKG, firstFrame_delimit,
    afterFrame_delimit, List.length_replicate, decide_eq_true_eq]
  rw [hy, afterFrame_delimit, firstFrame_delimit, assemble_eq]

private theorem correct (x : Word) : vertexCoverDec x = decisionTreeDec (convertInput x) := by
  have reject (h : cliqueToDensest x = []) : decisionTreeDec (convertInput x) = false := by
    rw [show convertInput x = [] by simp [convertInput, h]]
    rfl
  cases hx : decodeKG x with
  | none =>
    rw [reject (by simp [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  | some g =>
    obtain ⟨k, n, bits⟩ := g
    obtain rfl := decodeKG_eq_some_iff.mp hx
    apply Bool.eq_iff_iff.mpr
    rw [vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · rw [and_iff_right hb, convertKG k hb]
      split
      · rename_i hk
        rw [decisionTreeDec, bitDecode_bitEncode]
        simp only [decide_eq_true_eq, valid, true_and]
        exact ⟨fun ⟨_, hs, hc⟩ => forward hb hs hc, backward hb hk⟩
      · rename_i hk
        refine iff_of_false ?_ Bool.false_ne_true
        rintro ⟨s, hs, _⟩
        exact hk (by simpa [hs] using Finset.card_le_univ s)
    · rw [reject (by simp [cliqueToDensest, hb])]
      simp [hb]

end Helpers

/-- **SAT reduces to DECISION TREE.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MS15]; Hyafil and Rivest (1976).
-/
public theorem satDec_polyManyOneRed_decisionTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec decisionTreeDec
    := by
  obtain ⟨f, hf, h⟩ := vertexCoverDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact ⟨convertInput ∘ f, hf.comp polyConvert, fun x => (h x).trans (correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.DecisionTree
