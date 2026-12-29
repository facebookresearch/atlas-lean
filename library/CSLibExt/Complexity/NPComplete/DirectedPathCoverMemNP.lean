/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedPathCoverDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedKMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith

/-!
# DIRECTED PATH COVER belongs to NP

A certificate for an instance `(n, E, K)` lists only the paths with at least two vertices of a
path cover, so that it stays short when `n` is large and most vertices are on no arc: every other
vertex is a one-vertex path, counted but never listed. With the number `a` of listed paths and the
number `b` of their vertices, the cover has `a + (n - b)` paths, and the certificate carries a
slack `s` and a total `T` with `a + n + s = T = K + b`. The check `check i c` asks that the
instance is well formed; that the listed paths have `a` paths and `b` vertices, all distinct and
below `n`; that consecutive vertices of a listed path are joined by arcs; and these two sums.

* `check_sound`: the listed paths and the one-vertex paths of the other vertices form a cover by
  at most `K` paths.
* `check_complete`: the paths with at least two vertices of a cover by at most `K` paths, each
  once, pass the check; their vertices are ends of arcs, so there are at most `2 |E|` of them, and
  the certificate has at most `64 (|x| + 1)²` bits on an encoding `x` (`length_cert_le`).
* `checkPoly`: the decoded checks compare consecutive vertices by shifting each path and
  appending `n`. Distinctness is tested on decoded vertices and arcs, even for noncanonical
  binary representations.
* `directedPathCover_mem_NP`: DIRECTED PATH COVER belongs to NP. As in
  `CSLibExt.Complexity.NPComplete.TreewidthLocallyConnectedMemNP`, the outer verifier comes
  from `DecodedInputTests.mem_NP_of_checks`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedPathCover

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory

/-! ### The certificate and its check -/

/-- A certificate: the paths with at least two vertices of a path cover, the number `a` of these
paths, the number `b` of their vertices, and a slack `s` and a total `T` with
`a + n + s = T = K + b`. -/
private abbrev Certificate := List (List ℕ) × ℕ × ℕ × ℕ × ℕ

/-- Every vertex of the path `p` but the last is followed by an out-neighbour: reading `p` against
its tail followed by the end marker `n`, every pair is an arc or ends at the marker. -/
private def arcsOk (i : DirectedPathCoverInstance) (p : List ℕ) : Bool :=
  p.isEmpty || (decide (p.length = (p.tail ++ [i.1]).length) &&
    (p.zip (p.tail ++ [i.1])).all fun q => decide (q.2 = i.1) || DAdj i.2.1 q.1 q.2)

/-- The well-formedness of an instance, as a test. -/
private def wfB (i : DirectedPathCoverInstance) : Bool :=
  decide i.2.1.Nodup &&
    i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2)

/-- The check of a certificate `(P, a, b, s, T)` against a decoded instance `(n, E, K)`: the
instance is well formed; `P` has `a` paths and `b` vertices, all distinct and below `n`; every
path follows arcs; and `a + n + s = T = K + b`, so that the paths of `P` and the one-vertex paths
of the other `n - b` vertices are at most `K`. -/
private def check (i : DirectedPathCoverInstance) (c : Certificate) : Bool :=
  wfB i && decide (c.1.length = c.2.1) && decide (c.1.flatten.length = c.2.2.1) &&
    decide (c.2.1 + i.1 + c.2.2.2.1 = c.2.2.2.2) && decide (i.2.2 + c.2.2.1 = c.2.2.2.2) &&
    decide c.1.flatten.Nodup && c.1.all (fun p => p.all fun v => decide (v < i.1)) &&
    c.1.all (arcsOk i)

/-! ### Facts about lists -/

private theorem wfB_iff (i : DirectedPathCoverInstance) : wfB i = true ↔ WellFormed i := by
  simp [wfB, WellFormed, and_assoc]

private theorem zip_all_get {α β : Type} {l₁ : List α} {l₂ : List β} {f : α × β → Bool}
    (h : (l₁.zip l₂).all f = true) {k : ℕ} (h₁ : k < l₁.length) (h₂ : k < l₂.length) :
    f (l₁[k], l₂[k]) = true := by
  rw [List.all_eq_true] at h
  apply h
  have := List.getElem_mem (l := l₁.zip l₂) (n := k) (by simp [h₁, h₂])
  simpa [List.getElem_zip] using this

private theorem zip_all_of_get {α β : Type} {l₁ : List α} {l₂ : List β} {f : α × β → Bool}
    (h : ∀ k (h₁ : k < l₁.length) (h₂ : k < l₂.length), f (l₁[k], l₂[k]) = true) :
    (l₁.zip l₂).all f = true := by
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  simp only [List.length_zip, lt_min_iff] at hk
  rw [List.getElem_zip]
  exact h k hk.1 hk.2

-- Two lists of a list with a duplicate-free concatenation that share an element are equal.
private theorem eq_of_mem_flatten {P : List (List ℕ)} (h : P.flatten.Nodup) {p q : List ℕ}
    {v : ℕ} (hp : p ∈ P) (hq : q ∈ P) (hvp : v ∈ p) (hvq : v ∈ q) : p = q := by
  by_contra hne
  exact (List.nodup_flatten.1 h).2.forall hp hq hne hvp hvq

-- The vertices below `n` outside a duplicate-free list `S` of vertices below `n`.
private theorem length_uncovered {n : ℕ} {S : List ℕ} (hS : S.Nodup) (hlt : ∀ v ∈ S, v < n) :
    ((List.range n).filter fun v => !decide (v ∈ S)).length + S.length = n := by
  have hperm : List.Perm ((List.range n).filter fun v => decide (v ∈ S)) S := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) hS]
    intro v
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hlt v h, h⟩⟩
  have hsplit := List.length_eq_length_filter_add (l := List.range n) (fun v => decide (v ∈ S))
  rw [List.length_range, hperm.length_eq] at hsplit
  omega

/-! ### Soundness -/

private theorem arc_of_arcsOk {i : DirectedPathCoverInstance} {p : List ℕ}
    (h : arcsOk i p = true) (hlt : ∀ v ∈ p, v < i.1) {j : ℕ} (hj : j + 1 < p.length) :
    DAdj i.2.1 (p.getD j 0) (p.getD (j + 1) 0) = true := by
  have hne : p ≠ [] := by
    rintro rfl
    simp at hj
  simp only [arcsOk, Bool.or_eq_true, List.isEmpty_iff, hne, false_or, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have hlen : j < (p.tail ++ [i.1]).length := by simp; omega
  have hq := zip_all_get h.2 (by omega : j < p.length) hlen
  have he : (p.tail ++ [i.1])[j] = p[j + 1] := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_tail]
  simp only [he, Bool.or_eq_true, decide_eq_true_eq] at hq
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
  rcases hq with hq | hq
  · exact absurd hq (Nat.ne_of_lt (hlt _ (List.getElem_mem _)))
  · exact hq

/-- **Soundness.** A passing certificate gives a well-formed instance with a cover by at most `K`
paths: the paths of the certificate and a one-vertex path for every other vertex. -/
private theorem check_sound {i : DirectedPathCoverInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ DirectedPathCoverFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨P, a, b, s, T⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hwf, ha⟩, hb⟩, hs₁⟩, hs₂⟩, hnd⟩, hlt⟩, harcs⟩ := h
  refine ⟨(wfB_iff _).1 hwf, ?_⟩
  have hSlt : ∀ v ∈ P.flatten, v < n := by
    intro v hv
    obtain ⟨p, hp, hvp⟩ := List.mem_flatten.1 hv
    exact hlt p hp v hvp
  have hU := length_uncovered hnd hSlt
  refine ⟨P ++ ((List.range n).filter fun v => !decide (v ∈ P.flatten)).map fun v => [v], ?_,
    fun p hp => ?_, fun v hv => ?_⟩
  · simp only [List.length_append, List.length_map]
    omega
  · rcases List.mem_append.1 hp with hp | hp
    · exact ⟨(List.nodup_flatten.1 hnd).1 p hp, hlt p hp, fun j hj => arc_of_arcsOk (harcs p hp)
        (hlt p hp) hj⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
      simp only [List.mem_filter, List.mem_range] at hv
      refine ⟨List.nodup_singleton v, fun u hu => ?_, fun j hj => ?_⟩
      · rw [List.mem_singleton] at hu
        exact hu ▸ hv.1
      · simp at hj
  · by_cases hvS : v ∈ P.flatten
    · obtain ⟨p, hp, hvp⟩ := List.mem_flatten.1 hvS
      refine ⟨p, List.mem_append_left _ hp, hvp, fun p' hp' hvp' => ?_⟩
      rcases List.mem_append.1 hp' with hp' | hp'
      · exact eq_of_mem_flatten hnd hp' hp hvp' hvp
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp'
        rw [List.mem_singleton] at hvp'
        subst hvp'
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hu
        exact absurd hvS hu.2
    · refine ⟨[v], List.mem_append_right _ (List.mem_map.2 ⟨v, ?_, rfl⟩), List.mem_singleton_self _,
        fun p' hp' hvp' => ?_⟩
      · simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨hv, hvS⟩
      · rcases List.mem_append.1 hp' with hp' | hp'
        · exact absurd (List.mem_flatten.2 ⟨p', hp', hvp'⟩) hvS
        · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hp'
          rw [List.mem_singleton] at hvp'
          rw [hvp']

/-! ### Completeness -/

private theorem arcsOk_of_arcs {i : DirectedPathCoverInstance} {p : List ℕ}
    (h : ∀ j, j + 1 < p.length → DAdj i.2.1 (p.getD j 0) (p.getD (j + 1) 0) = true) :
    arcsOk i p = true := by
  cases p with
  | nil => rfl
  | cons x p =>
    simp only [arcsOk, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by simp, zip_all_of_get fun k h₁ h₂ => ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases hk : k + 1 < (x :: p).length
    · right
      have he : ((x :: p).tail ++ [i.1])[k] = (x :: p)[k + 1] := by
        rw [List.getElem_append_left (by simp at hk ⊢; omega), List.getElem_tail]
      rw [he]
      have := h k hk
      rwa [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ hk] at this
    · left
      rw [List.getElem_append_right (by simp at hk ⊢; omega)]
      simp

-- Every vertex of a path with at least two vertices that follows arcs is an end of an arc.
private theorem mem_ends {E : List (ℕ × ℕ)} {p : List ℕ} (h2 : 2 ≤ p.length)
    (h : ∀ j, j + 1 < p.length → DAdj E (p.getD j 0) (p.getD (j + 1) 0) = true) {v : ℕ}
    (hv : v ∈ p) : v ∈ E.map Prod.fst ++ E.map Prod.snd := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  by_cases hj' : j + 1 < p.length
  · have ha := h j hj'
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at ha
    simp only [DAdj, List.contains_iff_mem] at ha
    exact List.mem_append_left _ (List.mem_map.2 ⟨_, ha, rfl⟩)
  · have hj0 : j - 1 + 1 < p.length := by omega
    have ha := h (j - 1) hj0
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj0] at ha
    simp only [DAdj, List.contains_iff_mem] at ha
    refine List.mem_append_right _ (List.mem_map.2 ⟨_, ha, ?_⟩)
    change p[j - 1 + 1] = p[j]
    congr 1
    omega

/-- **Completeness.** A well-formed instance with a cover by at most `K` paths has a passing
certificate: the paths with at least two vertices of the cover, each once, whose vertices are ends
of arcs. -/
private theorem check_complete {i : DirectedPathCoverInstance} (hw : WellFormed i)
    (hf : DirectedPathCoverFeasible i) :
    ∃ P : List (List ℕ), (∀ v ∈ P.flatten, v ∈ i.2.1.map Prod.fst ++ i.2.1.map Prod.snd) ∧
      (∀ p ∈ P, 2 ≤ p.length) ∧ P.flatten.Nodup ∧ (∀ v ∈ P.flatten, v < i.1) ∧
      check i (P, P.length, P.flatten.length, i.2.2 + P.flatten.length - P.length - i.1,
        i.2.2 + P.flatten.length) = true := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨paths, hlen, hpaths, hcov⟩ := hf
  dsimp only at hlen hpaths hcov ⊢
  set P := (paths.filter fun p => decide (2 ≤ p.length)).dedup with hP
  have hmemP (p : List ℕ) : p ∈ P ↔ p ∈ paths ∧ 2 ≤ p.length := by
    simp [hP, List.mem_dedup, List.mem_filter]
  have hPnd : P.Nodup := List.nodup_dedup _
  have hSnd : P.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun p hp => (hpaths p ((hmemP p).1 hp).1).1,
      hPnd.pairwise_of_forall_ne fun p hp q hq hne => ?_⟩
    intro v hvp hvq
    have hv : v < n := (hpaths p ((hmemP p).1 hp).1).2.1 v hvp
    obtain ⟨r, -, -, huniq⟩ := hcov v hv
    exact hne ((huniq p ((hmemP p).1 hp).1 hvp).trans (huniq q ((hmemP q).1 hq).1 hvq).symm)
  have hSlt : ∀ v ∈ P.flatten, v < n := by
    intro v hv
    obtain ⟨p, hp, hvp⟩ := List.mem_flatten.1 hv
    exact (hpaths p ((hmemP p).1 hp).1).2.1 v hvp
  have hU := length_uncovered hSnd hSlt
  -- The paths of `P` and the one-vertex paths of the other vertices are distinct paths of the
  -- cover.
  have hcount : P.length + ((List.range n).filter fun v => !decide (v ∈ P.flatten)).length ≤ K := by
    set U := (List.range n).filter fun v => !decide (v ∈ P.flatten) with hUdef
    have hsub : P ++ U.map (fun v => [v]) ⊆ paths := by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact ((hmemP q).1 hq).1
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq
        simp only [hUdef, List.mem_filter, List.mem_range, Bool.not_eq_true',
          decide_eq_false_iff_not] at hv
        obtain ⟨r, hr, hvr, -⟩ := hcov v hv.1
        have hr1 : r.length < 2 := by
          by_contra h2
          exact hv.2 (List.mem_flatten.2 ⟨r, (hmemP r).2 ⟨hr, by omega⟩, hvr⟩)
        have hrv : r = [v] := by
          match r, hr1, hvr with
          | [u], _, hvr => rw [List.mem_singleton] at hvr; rw [hvr]
          | [], _, hvr => simp at hvr
        rw [← hrv]
        exact hr
    have hnd : (P ++ U.map (fun v => [v])).Nodup := by
      rw [List.nodup_append]
      refine ⟨hPnd, ((List.nodup_range).filter _).map List.singleton_injective, ?_⟩
      intro a ha b hb hab
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb
      have h2 := ((hmemP a).1 ha).2
      rw [hab] at h2
      simp at h2
    have hle := (hnd.subperm hsub).length_le
    simp only [List.length_append, List.length_map] at hle
    omega
  refine ⟨P, fun v hv => ?_, fun p hp => ((hmemP p).1 hp).2, hSnd, hSlt, ?_⟩
  · obtain ⟨p, hp, hvp⟩ := List.mem_flatten.1 hv
    have hp' := (hmemP p).1 hp
    exact mem_ends hp'.2 (hpaths p hp'.1).2.2 hvp
  · simp only [check, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨(wfB_iff _).2 hw, by simp⟩, by simp⟩, decide_eq_true (by omega)⟩, by simp⟩,
      decide_eq_true hSnd⟩, fun p hp v hv => decide_eq_true ?_⟩, fun p hp => ?_⟩
    · exact (hpaths p ((hmemP p).1 hp).1).2.1 v hv
    · exact arcsOk_of_arcs (hpaths p ((hmemP p).1 hp).1).2.2

/-! ### Polynomial-time checks on decoded inputs -/

open DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod size_add_le size_le_self)

-- Pair the path with its shift, keeping the instance in scope for every comparison.
private theorem checkArcs {α : Type} [enc : BitstringEncoding α]
    {i : α → DirectedPathCoverInstance} {p : α → List ℕ} (hi : Reads i) (hp : Reads p) :
    Checks (fun x => arcsOk (i x) (p x) = true) := by
  have shift : Reads (fun x => (p x).tail ++ [(i x).1]) := by
    obtain ⟨_, hP, eP⟩ := hp
    obtain ⟨_, hN, eN⟩ := hi.fst
    exact ⟨_, StreamScan.polyAppend (hP.comp polyAfterFrame) (hN.comp StreamScan.polyDelimit),
      fun h => MaximumLeafSpanningTree.decode_shift (eP h) (eN h)⟩
  have h : Reads (fun z : α × ℕ × ℕ => z) := Reads.self
  have pairs := BusRouting.Reads.zip hp shift
    (p := fun x u v => v = (i x).1 ∨ (u, v) ∈ (i x).2.1)
    ((Checks.eq h.snd.snd hi.fst.lift).or (Checks.edge hi.snd.fst.lift h.snd.fst h.snd.snd))
  simp only [arcsOk, Bool.or_eq_true, List.isEmpty_iff, ← List.length_eq_zero_iff,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, DAdj, List.contains_iff_mem]
  apply Checks.or (Checks.lengthEq hp (Reads.const 0))
  simpa only [List.forall₂_iff_zip, Prod.forall] using! pairs

private theorem checkPoly :
    Checks (fun z : DirectedPathCoverInstance × Certificate => check z.1 z.2 = true) := by
  have h : Reads (fun z : DirectedPathCoverInstance × Certificate => z) := Reads.self
  have hn := h.fst.fst
  have he := h.fst.snd.fst
  have hp := h.snd.fst
  have ha := h.snd.snd.fst
  have hb := h.snd.snd.snd.fst
  have hs := h.snd.snd.snd.snd.fst
  have ht := h.snd.snd.snd.snd.snd
  have hv : Reads (fun z : DirectedPathCoverInstance × Certificate => z.2.1.flatten) := by
    obtain ⟨_, hP, eP⟩ := hp
    exact ⟨_, hP.comp (show IsPolyTime StreamScan.unframeBits from StreamScan.polyBlocks _ _ _),
      fun hx => MaximumFixedLengthDisjointPathsFixedK.flatten_decode (eP hx)⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, wfB_iff, WellFormed,
    and_assoc]
  apply Checks.and
  · obtain ⟨_, hE, eE⟩ := he
    exact ⟨_, BanksWinner.polyNodupRaw false hE, fun hx => by
      rw [BanksWinner.nodupRaw_pair (eE hx), decide_eq_true_eq]⟩
  apply Checks.and
  · apply Checks.all he
    apply Checks.and (Checks.lt Reads.self.snd.fst hn.lift)
    apply Checks.and (Checks.lt Reads.self.snd.snd hn.lift)
    exact (Checks.eq Reads.self.snd.fst Reads.self.snd.snd).not
  apply Checks.and (Checks.lengthEq hp ha)
  apply Checks.and (Checks.lengthEq hv hb)
  apply Checks.and (Checks.eq (Decoded.Reads.add (Decoded.Reads.add ha hn) hs) ht)
  apply Checks.and (Checks.eq (Decoded.Reads.add h.fst.snd.snd hb) ht)
  apply Checks.and
  · obtain ⟨_, hV, eV⟩ := hv
    exact ⟨_, BanksWinner.polyNodupRaw true hV, fun hx => by
      rw [BanksWinner.nodupRaw_nat (eV hx), decide_eq_true_eq]⟩
  apply Checks.and
  · apply Checks.all hp
    apply Checks.all Reads.self.snd
    exact Checks.lt Reads.self.snd hn.lift.lift
  · apply Checks.all hp
    exact checkArcs h.fst.lift Reads.self.snd

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of an instance, a certificate whose paths
have at least two vertices, all distinct ends of arcs below `n`, has at most `64 (|x| + 1)²`
bits. -/
private theorem length_cert_le {x : List Bool} {i : DirectedPathCoverInstance}
    (hx : bitDecode x = some i) {P : List (List ℕ)}
    (hends : ∀ v ∈ P.flatten, v ∈ i.2.1.map Prod.fst ++ i.2.1.map Prod.snd)
    (h2 : ∀ p ∈ P, 2 ≤ p.length) (hnd : P.flatten.Nodup) (hlt : ∀ v ∈ P.flatten, v < i.1) :
    (bitEncode ((P, P.length, P.flatten.length, i.2.2 + P.flatten.length - P.length - i.1,
      i.2.2 + P.flatten.length) : Certificate)).length ≤ 64 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, K⟩ := i
  dsimp only at hends hlt ⊢
  obtain ⟨Np, r₁, rfl, hNp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ep, Kp, rfl, hEp, hKp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  generalize hX : (delimit Np ++ (delimit Ep ++ Kp)).length = X
  have hlen : Np.length + Ep.length + Kp.length ≤ X := by
    rw [← hX]
    simp only [List.length_append, length_delimit]
    omega
  have hn := MinimumEquivalentDigraph.size_decodeNat_le Np
  have hK := MinimumEquivalentDigraph.size_decodeNat_le Kp
  rw [Option.some.inj hNp] at hn
  rw [Option.some.inj hKp] at hK
  have hE : E.length ≤ Ep.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hEp
  have hS : P.flatten.length ≤ 2 * E.length := by
    have := (hnd.subperm fun v hv => hends v hv).length_le
    simp only [List.length_append, List.length_map] at this
    omega
  have hPS : P.length ≤ P.flatten.length := by
    simpa [List.length_flatten] using List.length_le_sum_of_one_le (P.map List.length)
      (by simpa using fun p hp => (h2 p hp).trans' (by norm_num))
  -- the paths
  have hpath : ∀ p ∈ P, (bitEncode p).length ≤ p.length * (2 * X + 3) := fun p hp =>
    Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le p (X + 1) fun v hv => by
      have := Nat.size_le_size (hlt v (List.mem_flatten.2 ⟨p, hp, hv⟩)).le
      omega
  have hP : (bitEncode P).length ≤ 2 * (2 * X + 3) * P.flatten.length + P.length := by
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.length_flatMap,
      List.length_flatten]
    simp only [length_delimit]
    calc (P.map fun p => 2 * (bitEncode p).length + 1).sum
        ≤ (P.map fun p => 1 + 2 * (2 * X + 3) * p.length).sum := by
          apply List.sum_le_sum
          intro p hp
          have := hpath p hp
          nlinarith
      _ = 2 * (2 * X + 3) * (P.map List.length).sum + P.length := by
          rw [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate,
            smul_eq_mul]
          ring
  have hsa := size_le_self P.length
  have hsb := size_le_self P.flatten.length
  have hsT : (K + P.flatten.length).size ≤ K.size + P.flatten.length + 1 := by
    have := size_add_le K P.flatten.length
    omega
  have hss := Nat.size_le_size (Nat.sub_le (K + P.flatten.length - P.length) n)
  have hss' := Nat.size_le_size (Nat.sub_le (K + P.flatten.length) P.length)
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **DIRECTED PATH COVER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem directedPathCover_mem_NP :
    directedPathCoverDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hpair := polyDecodable_prod hn hn
  have hi : PolyDecodable DirectedPathCoverInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hpair) hn)
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list hn))
      (polyDecodable_prod hn (polyDecodable_prod hn hpair))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ DirectedPathCoverFeasible i)
    (check := fun i c => check i c = true) hi hc (Polynomial.C 64 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ => check_sound) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := DirectedPathCoverInstance) x <;> simp [directedPathCoverDec, hx]
  · obtain ⟨P, hends, h2, hnd, hlt, hcheck⟩ := check_complete hg.1 hg.2
    exact ⟨_, hcheck, by simpa using length_cert_le hx hends h2 hnd hlt⟩

end MetaMathlibExt.Complexity.NPComplete.DirectedPathCover
