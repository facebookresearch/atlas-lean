/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedPathCoverDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.SSVerifierSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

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
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`. The arcs, and the vertices of the
  listed paths, are distinct when their codes, normalized by a finite-state scan mapped over the
  frames (`Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap`), pass the multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`; the SUBSET-SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck` checks the sums (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `directedPathCover_mem_NP`: DIRECTED PATH COVER belongs to NP.

`decodeNat_eq_of_decode` and `size_decodeNat_le` are copied from the private declarations of the
same names in `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and `verify`, its
three decoding lemmas, `polyVerify` and the proof of `directedPathCover_mem_NP` are adapted from
the declarations of that module. `unframeBits_frames` is copied from the private lemma of the same
name in `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`; `frames_of_decode` is the forward
direction of its `bitDecode_list_iff`, whose backward direction `decode_append` follows;
`scan_tail` and `scan_nat` follow its `scan_nat_aux` and `scan_nat`; `countCheck_frames` follows
its lemma of that name; and `addOk`, `add3Ok`, `addOk_eq`, `add3Ok_eq`, `polyAddOk` and
`polyAdd3Ok` follow its SUBSET-SUM guard `guardSS`, `guard`, `guard_iff` and `polyGuard`. The
scan `nStep` and `nFinish` of an arc, `edgeR` and `isArcR` follow the private `arcStep`,
`arcFinish`, `arcOkRaw` and `pairEqRaw` of
`CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP`, and `size_add_le` follows the
private lemma of that name in `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`.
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

/-! ### A scan that normalizes binary numbers -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (scan polyScan polyPair polyAppend polyDelimit blocks blocks_frame polyBlocks unframeBits)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-- The state of the normalizing scan: whether it is past the frame of the first number, whether a
data bit of that frame comes next, and the last data bit read. -/
private abbrev NState := Bool × Bool × Option Bool

/-- One step of the normalizing scan. On `delimit A ++ B` it copies the frame of `A`, adding the
bit `true` to `A` when its last bit is `false`, and then copies `B`; started past the frame, it
copies its input. -/
private def nStep : NState → Bool → NState × List Bool
  | (true, _, _), b => ((true, false, some b), [b])
  | (false, true, _), b => ((false, false, some b), [true, b])
  | (false, false, l), true => ((false, true, l), [])
  | (false, false, l), false =>
    ((true, false, none), (if l = some false then [true, true] else []) ++ [false])

/-- The end of the normalizing scan: the bit `true` after a last bit `false` past the frame. -/
private def nFinish : NState → List Bool
  | (true, _, l) => if l = some false then [true] else []
  | _ => []

private theorem scan_tail (l : Option Bool) (B : List Bool) :
    scan nStep nFinish (true, false, l) B =
      B ++ if B.getLast?.or l = some false then [true] else [] := by
  induction B generalizing l with
  | nil =>
    rcases l with _ | _ | _ <;> rfl
  | cons b B ih =>
    simp only [scan, nStep, ih, List.cons_append]
    cases B <;> simp [List.getLast?_cons]

private theorem scan_nat (B : List Bool) :
    scan nStep nFinish (true, false, none) B = normalizeNat B := by
  rw [scan_tail, normalizeNat]
  cases h : B.getLast? with
  | none => simp
  | some b => cases b <;> simp

private theorem scan_head (l : Option Bool) (A B : List Bool) :
    scan nStep nFinish (false, false, l) (delimit A ++ B) =
      A.flatMap (fun a => [true, a]) ++
        ((if A.getLast?.or l = some false then [true, true] else []) ++ [false]) ++
        normalizeNat B := by
  induction A generalizing l with
  | nil =>
    change scan nStep nFinish (false, false, l) (false :: B) = _
    simp only [scan, nStep, scan_nat, List.flatMap_nil, List.getLast?_nil, Option.none_or,
      List.nil_append]
    rcases l with _ | _ | _ <;> rfl
  | cons a A ih =>
    simp only [delimit, List.cons_append, scan, nStep, List.nil_append, ih, List.flatMap_cons,
      List.append_assoc]
    cases A <;> simp [List.getLast?_cons]

private theorem scan_pair (A B : List Bool) :
    scan nStep nFinish (false, false, none) (delimit A ++ B) =
      delimit (normalizeNat A) ++ normalizeNat B := by
  rw [scan_head, Option.or_none]
  congr 1
  unfold normalizeNat
  split_ifs with h
  · rw [Cslib.Complexity.DenseSAT.Converter.delimit_eq]
    simp
  · rw [Cslib.Complexity.DenseSAT.Converter.delimit_eq]
    simp

/-! ### Reading decoded lists -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem frames_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  have h' : (undelimitBlocks x).bind (List.mapM (bitDecode (α := α))) = some as := h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h'
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem decode_append {α : Type} [BitstringEncoding α] {x y : List Bool}
    {as bs : List α} (hx : bitDecode (α := List α) x = some as)
    (hy : bitDecode (α := List α) y = some bs) :
    bitDecode (α := List α) (x ++ y) = some (as ++ bs) := by
  obtain ⟨cs, rfl, hc⟩ := frames_of_decode hx
  obtain ⟨ds, rfl, hd⟩ := frames_of_decode hy
  rw [← List.flatten_append, ← List.map_append]
  change (undelimitBlocks _).bind (List.mapM (bitDecode (α := α))) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append,
    List.mapM_eq_some_iff_forall₂.2 hc, List.mapM_eq_some_iff_forall₂.2 hd]
  rfl

private theorem decode_afterFrame_append {α : Type} [BitstringEncoding α] {xs : List Bool}
    {as : List α} (h : bitDecode (α := List α) xs = some as) {p : List Bool} {a : α}
    (hp : bitDecode (α := α) p = some a) :
    bitDecode (α := List α) (afterFrame xs ++ delimit p) = some (as.tail ++ [a]) := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  have hs : bitDecode (α := List α) (delimit p) = some [a] := by
    change (undelimitBlocks _).bind (List.mapM (bitDecode (α := α))) = _
    have he : delimit p = ([p].map delimit).flatten := by simp
    rw [he, undelimitBlocks_flatten_delimit]
    simp [hp]
  cases hf with
  | nil => simpa using hs
  | @cons b a' bs as' hb hrest =>
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit, List.tail_cons]
    exact decode_append (by
      change (undelimitBlocks _).bind (List.mapM (bitDecode (α := α))) = _
      rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_eq_some_iff_forall₂.2 hrest])
      hs

private theorem isEmpty_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) : x.isEmpty = as.isEmpty := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  cases hf with
  | nil => rfl
  | cons => simp [Cslib.Complexity.DenseSAT.Converter.delimit_eq]

-- Copied from the private `unframeBits_frames` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
private theorem unframeBits_frames (zs : List (List Bool)) :
    unframeBits (zs.map delimit).flatten = zs.flatten := by
  induction zs with
  | nil => simp [unframeBits]
  | cons z zs ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

private theorem unframe_decode {w : List Bool} {P : List (List ℕ)}
    (h : bitDecode (α := List (List ℕ)) w = some P) :
    bitDecode (α := List ℕ) (unframeBits w) = some P.flatten := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  clear h
  rw [unframeBits_frames]
  induction hf with
  | nil => rfl
  | @cons b p bs P hb _ ih =>
    rw [List.flatten_cons, List.flatten_cons]
    exact decode_append hb ih

private theorem countCheck_frames (L : List (List Bool)) :
    countCheck false (L.map delimit).flatten [true, true] = decide L.Nodup := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.nodup_iff_count_le_one]
  simp only [countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true, List.length_cons,
    List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ L
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

-- The normalized edges of an encoded edge list.
private theorem normEdges {e : List Bool} {E : List (ℕ × ℕ)}
    (h : bitDecode (α := List (ℕ × ℕ)) e = some E) :
    frameMap nStep nFinish (false, false, none) e = ((E.map bitEncode).map delimit).flatten := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  clear h
  rw [frameMap_frames]
  induction hf with
  | nil => rfl
  | @cons b ed bs E hb _ ih =>
    simp only [List.map_cons, List.flatten_cons, ih]
    obtain ⟨A, B, rfl, hA, hB⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
    rw [scan_pair, normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode,
      decodeNat_eq_of_decode hA, decodeNat_eq_of_decode hB]
    rfl

-- The normalized vertices of an encoded list of numbers.
private theorem normNats {x : List Bool} {S : List ℕ} (h : bitDecode (α := List ℕ) x = some S) :
    frameMap nStep nFinish (true, false, none) x = ((S.map bitEncode).map delimit).flatten := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  clear h
  rw [frameMap_frames]
  induction hf with
  | nil => rfl
  | @cons b v bs S hb _ ih =>
    simp only [List.map_cons, List.flatten_cons, ih]
    rw [scan_nat, normalizeNat_eq_encode_decode, decodeNat_eq_of_decode hb]
    rfl

private theorem nodupR_eq {α : Type} [BitstringEncoding α] [DecidableEq α] (L : List α) :
    countCheck false ((L.map bitEncode).map delimit).flatten [true, true] = decide L.Nodup := by
  rw [countCheck_frames]
  exact decide_eq_decide.2
    (List.nodup_map_iff (BitstringEncoding.toEncoding (α := α)).encode_injective)

/-! ### Sums of naturals, decided by the SUBSET-SUM verifier -/

/-- `a + b = c` on the binary payloads `a`, `b`, `c`, decided by the SUBSET-SUM verifier on the
instance with the numbers `a`, `b` and the target `c`, both numbers chosen. -/
private def addOk (a b c : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (normalizeNat c) ++ (delimit (normalizeNat a) ++ delimit (normalizeNat b)))
    [true, true]

/-- `a + b + c = t` on binary payloads, decided by the SUBSET-SUM verifier on the instance with
the numbers `a`, `b`, `c` and the target `t`, all three numbers chosen. -/
private def add3Ok (a b c t : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (normalizeNat t) ++
      (delimit (normalizeNat a) ++ (delimit (normalizeNat b) ++ delimit (normalizeNat c))))
    [true, true, true]

private theorem addOk_eq (a b c : List Bool) :
    addOk a b c = decide (decodeNat a + decodeNat b = decodeNat c) := by
  have he : delimit (normalizeNat c) ++ (delimit (normalizeNat a) ++ delimit (normalizeNat b)) =
      Cslib.Complexity.Karp.encodeSS [decodeNat a, decodeNat b] (decodeNat c) := by
    simp [Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode]
  have hp := Cslib.Complexity.SSVerifierSum.pick_all [decodeNat a, decodeNat b] 2 (by simp)
  rw [Bool.eq_iff_iff, addOk, he, show [true, true] = List.replicate 2 true from rfl,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode, hp, decide_eq_true_eq]
  simp

private theorem add3Ok_eq (a b c t : List Bool) :
    add3Ok a b c t = decide (decodeNat a + decodeNat b + decodeNat c = decodeNat t) := by
  have he : delimit (normalizeNat t) ++
      (delimit (normalizeNat a) ++ (delimit (normalizeNat b) ++ delimit (normalizeNat c))) =
      Cslib.Complexity.Karp.encodeSS [decodeNat a, decodeNat b, decodeNat c] (decodeNat t) := by
    simp [Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode]
  have hp := Cslib.Complexity.SSVerifierSum.pick_all [decodeNat a, decodeNat b, decodeNat c] 3
    (by simp)
  rw [Bool.eq_iff_iff, add3Ok, he, show [true, true, true] = List.replicate 3 true from rfl,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode, hp, decide_eq_true_eq]
  simp [Nat.add_assoc]

private theorem polyAddOk {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) : IsPolyTime fun s => addOk (a s) (b s) (c s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hx : IsPolyTime fun s => delimit (normalizeNat (c s)) ++
      (delimit (normalizeNat (a s)) ++ delimit (normalizeNat (b s))) :=
    polyAppend ((hc.comp hn).comp polyDelimit)
      (polyAppend ((ha.comp hn).comp polyDelimit) ((hb.comp hn).comp polyDelimit))
  exact (polyPair hx (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyAdd3Ok {a b c t : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) (ht : IsPolyTime t) :
    IsPolyTime fun s => add3Ok (a s) (b s) (c s) (t s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hx : IsPolyTime fun s => delimit (normalizeNat (t s)) ++
      (delimit (normalizeNat (a s)) ++ (delimit (normalizeNat (b s)) ++
        delimit (normalizeNat (c s)))) :=
    polyAppend ((ht.comp hn).comp polyDelimit)
      (polyAppend ((ha.comp hn).comp polyDelimit)
        (polyAppend ((hb.comp hn).comp polyDelimit) ((hc.comp hn).comp polyDelimit)))
  exact (polyPair hx (polyConst [true, true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

/-! ### The check on raw bit strings -/

-- An arc `e` against the context `nb` holding `n`: both ends below `n`, and no loop.
private def edgeR (nb e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat nb) &&
    decide (decodeNat (afterFrame e) < decodeNat nb) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e))

-- An arc `e` against the context `delimit u ++ v`: it is the arc `(u, v)`.
private def isArcR (uv e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame uv)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame uv))

-- Consecutive entries `u`, `v` of a path against the context `delimit nb ++ E`: `v` is the end
-- marker `n`, or `(u, v)` is an arc of `E`.
private def stepR (ctx u v : List Bool) : Bool :=
  decide (decodeNat v = decodeNat (firstFrame ctx)) || anyF isArcR (delimit u ++ v) (afterFrame ctx)

-- A path against the context `delimit nb ++ E`.
private def pathR (ctx p : List Bool) : Bool :=
  p.isEmpty || all2 stepR ctx p (afterFrame p ++ delimit (firstFrame ctx))

-- A vertex, and all vertices of a path, against the context `nb` holding `n`.
private def vertR (nb v : List Bool) : Bool := decide (decodeNat v < decodeNat nb)

private def pathLtR (nb p : List Bool) : Bool := allF vertR nb p

/-- The well-formedness of a raw instance `x = delimit n ++ (delimit E ++ K)`: its normalized arcs
are distinct, and every arc has distinct ends below `n`. -/
private def wfR (x : List Bool) : Bool :=
  countCheck false (frameMap nStep nFinish (false, false, none) (firstFrame (afterFrame x)))
      [true, true] &&
    allF edgeR (firstFrame x) (firstFrame (afterFrame x))

/-- The check on a raw instance `x = delimit n ++ (delimit E ++ K)` and a raw certificate
`w = delimit P ++ (delimit a ++ (delimit b ++ (delimit s ++ T)))`. -/
private def checkRaw (x w : List Bool) : Bool :=
  let n := firstFrame x
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  let P := firstFrame w
  let a := firstFrame (afterFrame w)
  let b := firstFrame (afterFrame (afterFrame w))
  let s := firstFrame (afterFrame (afterFrame (afterFrame w)))
  let T := afterFrame (afterFrame (afterFrame (afterFrame w)))
  wfR x && frameCountEq a P && frameCountEq b (unframeBits P) && add3Ok a n s T && addOk K b T &&
    countCheck false (frameMap nStep nFinish (true, false, none) (unframeBits P)) [true, true] &&
    allF pathLtR n P && allF pathR (delimit n ++ E) P

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := DirectedPathCoverInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem inst_fields {x : List Bool} {i : DirectedPathCoverInstance}
    (h : bitDecode x = some i) :
    decodeNat (firstFrame x) = i.1 ∧
      bitDecode (α := List (ℕ × ℕ)) (firstFrame (afterFrame x)) = some i.2.1 ∧
      decodeNat (afterFrame (afterFrame x)) = i.2.2 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hn, h₁⟩ := decode_pair_fields h
  obtain ⟨hE, hK⟩ := decode_pair_fields h₁
  exact ⟨decodeNat_eq_of_decode hn, hE, decodeNat_eq_of_decode hK⟩

private theorem cert_fields {w : List Bool} {c : Certificate} (h : bitDecode w = some c) :
    bitDecode (α := List (List ℕ)) (firstFrame w) = some c.1 ∧
      decodeNat (firstFrame (afterFrame w)) = c.2.1 ∧
      decodeNat (firstFrame (afterFrame (afterFrame w))) = c.2.2.1 ∧
      decodeNat (firstFrame (afterFrame (afterFrame (afterFrame w)))) = c.2.2.2.1 ∧
      decodeNat (afterFrame (afterFrame (afterFrame (afterFrame w)))) = c.2.2.2.2 := by
  obtain ⟨P, a, b, s, T⟩ := c
  obtain ⟨hP, h₁⟩ := decode_pair_fields h
  obtain ⟨ha, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hb, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hs, hT⟩ := decode_pair_fields h₃
  exact ⟨hP, decodeNat_eq_of_decode ha, decodeNat_eq_of_decode hb, decodeNat_eq_of_decode hs,
    decodeNat_eq_of_decode hT⟩

private theorem edge_fields {e : List Bool} {ed : ℕ × ℕ} (h : bitDecode e = some ed) :
    decodeNat (firstFrame e) = ed.1 ∧ decodeNat (afterFrame e) = ed.2 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := ed.1) (b := ed.2) h
  exact ⟨decodeNat_eq_of_decode h₁, decodeNat_eq_of_decode h₂⟩

private theorem wfR_eq {x : List Bool} {i : DirectedPathCoverInstance}
    (h : bitDecode x = some i) : wfR x = wfB i := by
  obtain ⟨en, eE, -⟩ := inst_fields h
  rw [wfR, wfB, normEdges eE, nodupR_eq,
    allF_decode eE fun b ed hb => by rw [edgeR, (edge_fields hb).1, (edge_fields hb).2, en]]

private theorem dadj_eq (E : List (ℕ × ℕ)) (u v : ℕ) :
    E.any (fun e => decide (e.1 = u) && decide (e.2 = v)) = DAdj E u v := by
  rw [DAdj, List.contains_eq_any_beq]
  congr 1
  funext e
  obtain ⟨a, b⟩ := e
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]
  constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

private theorem pathR_eq {x p : List Bool} {i : DirectedPathCoverInstance} {q : List ℕ}
    (hx : bitDecode x = some i) (hp : bitDecode p = some q) :
    pathR (delimit (firstFrame x) ++ firstFrame (afterFrame x)) p = arcsOk i q := by
  obtain ⟨en, eE, -⟩ := inst_fields hx
  have hy := decode_afterFrame_append hp (p := firstFrame x) (a := i.1) (by
    change some (decodeNat (firstFrame x)) = _
    rw [en])
  rw [pathR, arcsOk, isEmpty_of_decode hp, firstFrame_delimit,
    all2_decode hp hy (Q := fun u v => decide (v = i.1) || DAdj i.2.1 u v)
      fun u v a b hu hv => ?_]
  rw [stepR, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hv, en,
    anyF_decode eE (Q := fun e => decide (e.1 = a) && decide (e.2 = b)) fun e ed he => by
      rw [isArcR, firstFrame_delimit, afterFrame_delimit, (edge_fields he).1, (edge_fields he).2,
        decodeNat_eq_of_decode hu, decodeNat_eq_of_decode hv], dadj_eq]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : DirectedPathCoverInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨en, -, ek⟩ := inst_fields hx
  obtain ⟨eP, ea, eb, es, eT⟩ := cert_fields hw
  have eS := unframe_decode eP
  rw [checkRaw, check]
  dsimp only
  rw [wfR_eq hx, frameCountEq_decode eP, frameCountEq_decode eS, add3Ok_eq,
    addOk_eq, normNats eS, nodupR_eq, ea, eb, es, eT, en, ek,
    allF_decode eP (Q := fun q => q.all fun v => decide (v < i.1)) fun b q hb => by
      rw [pathLtR, allF_decode hb fun v k hv => by rw [vertR, decodeNat_eq_of_decode hv, en]],
    allF_decode eP fun b q hb => pathR_eq hx hb]

private theorem verify_of_decode {x w : List Bool} {i : DirectedPathCoverInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := DirectedPathCoverInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyStepR :
    IsPolyTime fun s => stepR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hIs : IsPolyTime fun s => isArcR (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  exact combine Bool.or (polyNatEq (hA.comp hA) (hF.comp hF))
    (polyAnyF hIs (polyPack (hA.comp hF) (hA.comp hA)) (hF.comp hA))

private theorem polyPathR : IsPolyTime fun s => pathR (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.or (hA.comp polyIsEmpty)
    (polyAll2 polyStepR hF hA (polyAppend (hA.comp hA) ((hF.comp hF).comp polyDelimit)))

private theorem polyPathLtR : IsPolyTime fun s => pathLtR (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyAllF (polyNatLt hA hF) hF hA

private theorem polyEdgeR : IsPolyTime fun s => edgeR (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.and
    (combine Bool.and (polyNatLt (hA.comp hF) hF) (polyNatLt (hA.comp hA) hF))
    (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA)))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn : IsPolyTime fun s => firstFrame (X s) := hX.comp hF
  have he : IsPolyTime fun s => firstFrame (afterFrame (X s)) := (hX.comp hA).comp hF
  have hk : IsPolyTime fun s => afterFrame (afterFrame (X s)) := (hX.comp hA).comp hA
  have hp : IsPolyTime fun s => firstFrame (W s) := hW.comp hF
  have ha : IsPolyTime fun s => firstFrame (afterFrame (W s)) := (hW.comp hA).comp hF
  have hb : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (W s))) :=
    ((hW.comp hA).comp hA).comp hF
  have hs : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (afterFrame (W s)))) :=
    (((hW.comp hA).comp hA).comp hA).comp hF
  have ht : IsPolyTime fun s => afterFrame (afterFrame (afterFrame (afterFrame (W s)))) :=
    (((hW.comp hA).comp hA).comp hA).comp hA
  have hU : IsPolyTime fun s => unframeBits (firstFrame (W s)) := hp.comp (polyBlocks _ _ _)
  have hwf : IsPolyTime fun s => wfR (X s) :=
    combine Bool.and
      ((polyPair (he.comp (polyFrameMap nStep nFinish _)) (polyConst [true, true])).comp
        (isPolyTime_countCheck false))
      (polyAllF polyEdgeR hn he)
  have hnd : IsPolyTime fun s => countCheck false
      (frameMap nStep nFinish (true, false, none) (unframeBits (firstFrame (W s)))) [true, true] :=
    (polyPair (hU.comp (polyFrameMap nStep nFinish _)) (polyConst [true, true])).comp
      (isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and hwf (polyFrameCountEq ha hp)) (polyFrameCountEq hb hU))
    (polyAdd3Ok ha hn hs ht)) (polyAddOk hk hb ht)) hnd) (polyAllF polyPathLtR hn hp))
    (polyAllF polyPathR (polyPack hn he) hp)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hNN : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hinst : PolyDecodable DirectedPathCoverInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hNN) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat hNN))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem size_add_le (k b : ℕ) : (k + b).size ≤ k.size + b + 1 := by
  rw [Nat.size_le]
  have h₁ : k < 2 ^ k.size := Nat.lt_size_self k
  have h₂ : b < 2 ^ b := Nat.lt_two_pow_self
  have h₃ : 2 ^ k.size ≤ 2 ^ (k.size + b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h₄ : 2 ^ b ≤ 2 ^ (k.size + b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

private theorem length_bitEncode_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem length_bitEncode_list {α : Type} [BitstringEncoding α] (l : List α) :
    (bitEncode l).length = (l.map fun a => 2 * (bitEncode a).length + 1).sum := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.length_flatMap]
  simp only [length_delimit]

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
  have hn := size_decodeNat_le Np
  have hK := size_decodeNat_le Kp
  rw [decodeNat_eq_of_decode hNp] at hn
  rw [decodeNat_eq_of_decode hKp] at hK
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
    rw [length_bitEncode_list, List.length_flatten]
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
  have hsa := Cslib.Complexity.Karp.EmitSS.encodeNat_length_le P.length
  have hsb := Cslib.Complexity.Karp.EmitSS.encodeNat_length_le P.flatten.length
  rw [BinaryNatEncoding.length_encodeNat] at hsa hsb
  have hsT := size_add_le K P.flatten.length
  have hss := Nat.size_le_size (Nat.sub_le (K + P.flatten.length - P.length) n)
  have hss' := Nat.size_le_size (Nat.sub_le (K + P.flatten.length) P.length)
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **DIRECTED PATH COVER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem directedPathCover_mem_NP :
    directedPathCoverDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DirectedPathCoverInstance) x with
  | none =>
    have h0 : directedPathCoverDec x = false := by
      unfold directedPathCoverDec
      rw [hx]
    rw [h0]
    refine ⟨fun h => absurd h Bool.false_ne_true, fun ⟨w, _, hv⟩ => ?_⟩
    rw [verify_of_decode_none_left hx] at hv
    exact absurd hv Bool.false_ne_true
  | some i =>
    simp only [directedPathCoverDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨P, hends, h2, hnd, hlt, hc⟩ := check_complete hw hf
      refine ⟨bitEncode ((P, P.length, P.flatten.length,
        i.2.2 + P.flatten.length - P.length - i.1, i.2.2 + P.flatten.length) : Certificate), ?_,
        ?_⟩
      · simpa using length_cert_le hx hends h2 hnd hlt
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.DirectedPathCover
