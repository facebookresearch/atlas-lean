/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KStackerCraneDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Cyclic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Data.List.FirstMarkedSplit
import Mathlib.Data.Fintype.Card

/-!
# K-STACKER CRANE belongs to NP

Neither the binary number of cranes nor the cost bound limits the size of an explicit solution
polynomially. Keep only cycles needed to cover directed edges, and shorten the connectors between
first visits to moves, even when their cost is zero. The verifier checks at most `k` cycles;
empty cycles supply the rest. It reads each traversal as an oriented triple with the cost of the
remaining walk, including that traversal. On replay, the first occurrence of a triple in the move
list takes priority, so a directed edge is served even when an undirected edge offers the same
traversal. The well-formedness check rules out duplicate directed endpoints.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KStackerCrane

open StackerCrane (moves StackerCraneInstance)
open Cslib.Algorithms.Lean.StackerCrane
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Row := ℕ × Edge
private abbrev Route := List Row
private abbrev Certificate := List Route

/-! ### Short witnesses in the original move model -/

private theorem cycle_iff {i : StackerCraneInstance} {s : ℕ} {c : List (Id (moves i))} :
    IsCycleAt i s c ↔ Walk (moves i) s s c := by
  constructor
  · rintro ⟨h, start⟩
    obtain ⟨v, hv⟩ := (closed_iff_mod (moves i) c).2 h
    cases c with
    | nil => rfl
    | cons e c =>
      have he : v = s := (List.cons.inj hv).1.trans (start (by simp))
      exact he ▸ hv
  · intro h
    refine ⟨(closed_iff_mod (moves i) c).1 ⟨s, h⟩, ?_⟩
    cases c with
    | nil => simp
    | cons e c => exact fun _ => (List.cons.inj h).1.symm

-- Mark one occurrence per required move; only unmarked stretches are shortened.
private theorem short_walk {M : Catalog} {s t : ℕ} {c : List (Id M)} (S : Finset (Id M))
    (h : Walk M s t c) (cov : Covers S c) :
    ∃ d, Walk M s t d ∧ Covers S d ∧ charge M d ≤ charge M c ∧
      d.length ≤ S.card * (M.length + 1) + M.length := by
  induction S using Finset.strongInductionOn generalizing s c with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨e, he, p, q, rfl, -, rest⟩ := List.exists_first_mark_split c ne cov
      obtain ⟨v, hp, hq⟩ := (walk_append _ _).mp h
      obtain ⟨a, ha, nd, ca⟩ := shorten hp
      obtain ⟨b, hb, cb, cost, len⟩ := ih _ (Finset.erase_ssubset he)
        (s := dst M e) (c := q) (List.cons.inj hq).2 rest
      refine ⟨a ++ e :: b, (walk_append _ _).mpr ⟨v, ha,
        congrArg₂ List.cons (List.cons.inj hq).1 hb⟩, ?_, ?_, ?_⟩
      · intro j hj
        apply List.mem_append_right
        by_cases eq : j = e
        · simp [eq]
        · exact .tail _ (cb j (Finset.mem_erase.mpr ⟨eq, hj⟩))
      · rw [charge_append, charge_append]
        exact Nat.add_le_add ca (Nat.add_le_add_left cost _)
      · have la : a.length ≤ M.length := by
          simpa [Cslib.Algorithms.Lean.StackerCrane.Id] using nd.length_le_card
        rw [← Finset.card_erase_add_one he, Nat.add_mul, one_mul, List.length_append,
          List.length_cons]
        omega
    · obtain ⟨d, hd, nd, le⟩ := shorten h
      have ld : d.length ≤ M.length := by
        simpa [Cslib.Algorithms.Lean.StackerCrane.Id] using nd.length_le_card
      exact ⟨d, hd, fun j hj => (ne ⟨j, hj⟩).elim, le, by omega⟩

-- Keep a cycle only if it covers a move still needed.
private theorem select_cycles {M : Catalog} (cs : List (List (Id M))) (S : Finset (Id M))
    (h : ∀ e ∈ S, ∃ c ∈ cs, e ∈ c) :
    ∃ ds : List (List (Id M)), ds.Sublist cs ∧ ds.length ≤ S.card ∧ ∀ e ∈ S, ∃ c ∈ ds, e ∈ c := by
  induction cs generalizing S with
  | nil => exact ⟨[], .refl _, Nat.zero_le _, h⟩
  | cons c cs ih =>
    by_cases hit : ∃ e ∈ S, e ∈ c
    · let T := S.filter fun e => e ∉ c
      obtain ⟨ds, sub, len, cov⟩ := ih T fun e he => by
        obtain ⟨hs, hn⟩ := Finset.mem_filter.mp he
        obtain ⟨d, hd, m⟩ := h e hs
        exact ⟨d, (List.mem_cons.mp hd).resolve_left (fun eq => hn (eq ▸ m)), m⟩
      refine ⟨c :: ds, sub.cons_cons _, ?_, ?_⟩
      · obtain ⟨e, he, m⟩ := hit
        have lt : T ⊂ S := ⟨Finset.filter_subset _ _, fun hs => (Finset.mem_filter.mp (hs he)).2 m⟩
        exact Nat.succ_le_of_lt (lt_of_le_of_lt len (Finset.card_lt_card lt))
      · intro e he
        by_cases m : e ∈ c
        · exact ⟨_, .head _, m⟩
        obtain ⟨d, hd, hd'⟩ := cov e (Finset.mem_filter.mpr ⟨he, m⟩)
        exact ⟨d, .tail _ hd, hd'⟩
    · obtain ⟨ds, sub, rest⟩ := ih S fun e he => by
        obtain ⟨d, hd, m⟩ := h e he
        exact ⟨d, (List.mem_cons.mp hd).resolve_left (fun eq => hit ⟨e, he, eq ▸ m⟩), m⟩
      exact ⟨ds, sub.cons _, rest⟩

private def small (n : ℕ) := n * (n + 1) + n

private theorem bounded {i : KStackerCraneInstance} (hf : KStackerCraneFeasible i) :
    ∃ cs : List (List (Id (moves i.1))), cs.length ≤ i.2.2 ∧ cs.length ≤ (moves i.1).length ∧
      (∀ c ∈ cs, Walk (moves i.1) i.2.1 i.2.1 c ∧ charge (moves i.1) c ≤ i.1.2.2.2 ∧
        c.length ≤ small (moves i.1).length) ∧
      ∀ a : Id (moves i.1), a.val < i.1.2.1.length → ∃ c ∈ cs, a ∈ c := by
  classical
  obtain ⟨cs, hk, ok, cov⟩ := hf
  let M := moves i.1
  let S := Finset.univ.filter fun e : Id M => e.val < i.1.2.1.length
  obtain ⟨ds, sub, len, full⟩ := select_cycles cs S fun e he => cov e (Finset.mem_filter.mp he).2
  have cap (T : Finset (Id M)) : T.card ≤ M.length := by
    simpa [Cslib.Algorithms.Lean.StackerCrane.Id] using T.card_le_univ
  have replace (c : List (Id M)) (hc : c ∈ ds) :
      ∃ d, Walk M i.2.1 i.2.1 d ∧ charge M d ≤ i.1.2.2.2 ∧ d.length ≤ small M.length ∧
        ∀ e ∈ c, e ∈ d := by
    obtain ⟨hw, cost⟩ := ok c (sub.subset hc)
    obtain ⟨d, hd, cover, le, l⟩ := short_walk c.toFinset (cycle_iff.mp hw)
      (fun _ he => List.mem_toFinset.mp he)
    exact ⟨d, hd, le.trans cost, l.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (cap c.toFinset)) _), fun e he => cover e (List.mem_toFinset.mpr he)⟩
  choose! f h using replace
  refine ⟨ds.map f, by rw [List.length_map]; exact sub.length_le.trans_eq hk,
    by rw [List.length_map]; exact len.trans (cap S), List.forall_mem_map.mpr ?_, ?_⟩
  · intro c hc
    exact ⟨(h c hc).1, (h c hc).2.1, (h c hc).2.2.1⟩
  · intro a ha
    obtain ⟨c, hc, ac⟩ := full a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    exact ⟨_, List.mem_map_of_mem hc, (h c hc).2.2.2 a ac⟩

/-! ### Certificates of traversals with suffix costs -/

private def front (t : ℕ) (c : Route) : Row := c.headD (0, t, t, 0)

private def Links (t : ℕ) : Route → Prop
  | [] => True
  | e :: c => e.2.2.1 = (front t c).2.1 ∧ e.2.2.2 + (front t c).1 = e.1 ∧ Links t c

private def Pass (i : KStackerCraneInstance) (C : Certificate) : Prop :=
  C.length ≤ i.2.2 ∧
    (∀ c ∈ C, (front i.2.1 c).2.1 = i.2.1 ∧ (front i.2.1 c).1 ≤ i.1.2.2.2 ∧
      Links i.2.1 c ∧ ∀ e ∈ c, e.2 ∈ moves i.1) ∧
    ∀ a ∈ i.1.2.1, ∃ c ∈ C, ∃ e ∈ c, e.2 = a

private def annotate (M : Catalog) : List (Id M) → Route
  | [] => []
  | e :: c => (charge M (e :: c), M[e.val]) :: annotate M c

private theorem annotate_spec {M : Catalog} {s t : ℕ} {c : List (Id M)} (hw : Walk M s t c) :
    (front t (annotate M c)).2.1 = s ∧ (front t (annotate M c)).1 = charge M c ∧
    Links t (annotate M c) ∧ (annotate M c).length = c.length ∧
    (∀ e ∈ annotate M c, e.2 ∈ M ∧ e.1 ≤ charge M c) ∧
    ∀ a ∈ c, ∃ e ∈ annotate M c, e.2 = M[a.val] := by
  induction c generalizing s with
  | nil => simp [Walk] at hw; simp [annotate, front, charge, Links, hw]
  | cons a c ih =>
    obtain ⟨start, rest⟩ := List.cons.inj hw
    obtain ⟨src', cost, chain, len, rows, visits⟩ := ih (s := dst M a) rest
    rw [annotate]
    refine ⟨start.symm, rfl, ⟨src'.symm, ?_, chain⟩, by simp [len], ?_, ?_⟩
    · rw [cost]; rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨List.getElem_mem _, le_rfl⟩
      · exact ⟨(rows e he).1, (rows e he).2.trans (Nat.le_add_left _ _)⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, List.mem_cons_self, rfl⟩
      obtain ⟨e, he, eq⟩ := visits b hb
      exact ⟨_, .tail _ he, eq⟩

private theorem complete {i : KStackerCraneInstance} (hf : KStackerCraneFeasible i) :
    ∃ C : Certificate, Pass i C ∧ C.length ≤ (moves i.1).length ∧
      ∀ c ∈ C, c.length ≤ small (moves i.1).length ∧ ∀ e ∈ c, e.1 ≤ i.1.2.2.2 := by
  obtain ⟨cs, hk, len, ok, cov⟩ := bounded hf
  refine ⟨cs.map (annotate (moves i.1)), ⟨by simpa using hk, List.forall_mem_map.mpr ?_, ?_⟩,
    by simpa using len, List.forall_mem_map.mpr ?_⟩
  · intro c hc
    obtain ⟨hw, cost, -⟩ := ok c hc
    obtain ⟨start, eq, chain, -, rows, -⟩ := annotate_spec hw
    exact ⟨start, eq.trans_le cost, chain, fun e he => (rows e he).1⟩
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    have h : j < (moves i.1).length := by simp [moves]; omega
    obtain ⟨c, hc, m⟩ := cov ⟨j, h⟩ hj
    obtain ⟨e, he, eq⟩ := (annotate_spec (ok c hc).1).2.2.2.2.2 _ m
    refine ⟨_, List.mem_map_of_mem hc, e, he, eq.trans ?_⟩
    simp only [moves, List.append_assoc, List.getElem_append_left hj]
  · intro c hc
    obtain ⟨hw, cost, bound⟩ := ok c hc
    obtain ⟨-, -, -, eq, rows, -⟩ := annotate_spec hw
    exact ⟨eq.trans_le bound, fun e he => (rows e he).2.trans cost⟩

-- Choose the first matching move, not an arbitrary copy of a directed edge.
private theorem replay_route {i : StackerCraneInstance} (nd : i.2.1.Nodup) {t : ℕ} {c : Route}
    (chain : Links t c) (rows : ∀ e ∈ c, e.2 ∈ moves i) :
    ∃ d, Walk (moves i) (front t c).2.1 t d ∧ charge (moves i) d = (front t c).1 ∧
      ∀ a : Id (moves i), a.val < i.2.1.length → (∃ e ∈ c, e.2 = (moves i)[a.val]) → a ∈ d := by
  induction c with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons e c ih =>
    obtain ⟨join, add, rest⟩ := chain
    obtain ⟨d, hd, cost, cov⟩ := ih rest fun r hr => rows r (.tail _ hr)
    let m : Id (moves i) := ⟨(moves i).idxOf e.2, List.idxOf_lt_length_iff.mpr
      (rows e List.mem_cons_self)⟩
    have read : (moves i)[m.val] = e.2 := List.getElem_idxOf _
    refine ⟨m :: d, ?_, ?_, ?_⟩
    · have dst' : dst (moves i) m = (front t c).2.1 := by rw [dst, read, join]
      have src' : (front t (e :: c)).2.1 = src (moves i) m := by rw [src, read]; rfl
      exact congrArg₂ List.cons src' (dst' ▸ hd : Walk (moves i) (dst (moves i) m) t d)
    · change (moves i)[m.val].2.2 + charge (moves i) d = e.1
      rw [read, cost, add]
    · rintro a ha ⟨r, hr, eq⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · apply List.mem_cons.mpr; left
        apply Fin.ext
        change a.val = (moves i).idxOf _
        rw [eq]
        simp only [moves, List.append_assoc, List.getElem_append_left ha,
          List.idxOf_append_of_mem (List.getElem_mem ha), nd.idxOf_getElem]
      · exact .tail _ (cov a ha ⟨_, hr, eq⟩)

private theorem sound {i : KStackerCraneInstance} (hw : WellFormed i) {C : Certificate}
    (h : Pass i C) : KStackerCraneFeasible i := by
  classical
  obtain ⟨hk, ok, cov⟩ := h
  have nd : i.1.2.1.Nodup := List.Nodup.of_map _ hw.1.2.1
  have replay (c : Route) (hc : c ∈ C) := replay_route nd (ok c hc).2.2.1 (ok c hc).2.2.2
  choose! f spec using replay
  refine ⟨C.map f ++ List.replicate (i.2.2 - C.length) [], by simp [Nat.add_sub_of_le hk], ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      obtain ⟨start, cost, -⟩ := ok c hc
      obtain ⟨walk, eq, -⟩ := spec c hc
      rw [start] at walk
      exact ⟨cycle_iff.mpr walk, eq.trans_le cost⟩
    · rw [(List.mem_replicate.mp hd).2]
      exact ⟨cycle_iff.mpr rfl, Nat.zero_le _⟩
  · intro a ha
    obtain ⟨c, hc, m⟩ := cov i.1.2.1[a.val] (List.getElem_mem ha)
    refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem hc), (spec c hc).2.2 a ha ?_⟩
    simpa only [moves, List.append_assoc, List.getElem_append_left ha] using m

/-! ### Checking the decoded instance and certificate -/

private def unique (E : List Edge) : Bool :=
  let ends := E.map fun e => (e.1, e.2.1)
  decide (ends.dedup = ends)

private def valid (i : KStackerCraneInstance) : Bool :=
  let good := fun e : Edge =>
    decide (e.1 < i.1.1) && decide (e.2.1 < i.1.1) && !decide (e.1 = e.2.1)
  let A := i.1.2.1
  let E := i.1.2.2.1
  A.all good && unique A && E.all good && unique E &&
    (E.all fun e => !decide ((e.2.1, e.1) ∈ E.map fun f => (f.1, f.2.1))) &&
    decide (0 < i.1.2.2.2) && decide (i.2.1 < i.1.1) && decide (0 < i.2.2)

-- Pair each traversal with its successor, using a zero-cost stop at the depot for the last.
private def checkLinks (t : ℕ) (c : Route) : Bool :=
  (c.zip (c ++ [(0, t, t, 0)]).tail).all fun p =>
    decide (p.1.2.2.1 = p.2.2.1) && decide (p.1.2.2.2 + p.2.1 = p.1.1)

private theorem checkLinks_iff (t : ℕ) (c : Route) : checkLinks t c = true ↔ Links t c := by
  unfold checkLinks
  induction c with
  | nil => simp [Links]
  | cons e c ih =>
    have h : c ++ [(0, t, t, 0)] = front t c :: (c ++ [(0, t, t, 0)]).tail := by
      cases c <;> rfl
    rw [List.cons_append, List.tail_cons, h, List.zip_cons_cons, List.all_cons]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ih, Links, and_assoc]

private def verify (z : KStackerCraneInstance × Certificate) : Bool :=
  let i := z.1
  let C := z.2
  valid i && decide (C.length ≤ i.2.2) &&
    (C.all fun c => decide ((front i.2.1 c).2.1 = i.2.1) &&
      decide ((front i.2.1 c).1 ≤ i.1.2.2.2) && checkLinks i.2.1 c &&
      c.all fun e => decide (e.2 ∈ moves i.1)) &&
    i.1.2.1.all fun a => C.any fun c => c.any fun e => decide (e.2 = a)

private theorem verify_iff (i : KStackerCraneInstance) (C : Certificate) :
    verify (i, C) = true ↔ WellFormed i ∧ Pass i C := by
  simp only [verify, valid, unique, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq, List.dedup_eq_self, checkLinks_iff,
    WellFormed, StackerCrane.WellFormed, Pass, and_assoc]

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.tail

private theorem polyVerify : PolyRaw verify := by
  have first (t : ℕ) (c : Route) : front t c = (c ++ [(0, t, t, 0)]).headD (0, 0, 0, 0) := by
    cases c <;> rfl
  unfold verify
  simp only [valid, unique, first, checkLinks, moves]
  fun_prop

/-! ### Encoded length of the witness constructed by `complete` -/

private noncomputable def bound : Polynomial ℕ :=
  let X := Polynomial.X (R := ℕ)
  X * (Polynomial.C 2 * ((X * (X + 1) + X) * (Polynomial.C 6 * X + Polynomial.C 3)) + 1)

private theorem certificate_size {i : KStackerCraneInstance} {C : Certificate}
    (pass : Pass i C) (len : C.length ≤ (moves i.1).length)
    (rows : ∀ c ∈ C, c.length ≤ small (moves i.1).length ∧ ∀ e ∈ c, e.1 ≤ i.1.2.2.2) :
    (bitEncode C).length ≤ bound.eval (bitEncode i).length := by
  let n := (bitEncode i).length
  have size : (bitEncode i.1.2.1).length + 2 * (bitEncode i.1.2.2.1).length +
      (bitEncode i.1.2.2.2).length ≤ n := by
    simp only [n, PolyRaw.length_encode_prod]
    omega
  have m : (moves i.1).length ≤ n := by
    have := PolyRaw.length_le_encode_list i.1.2.1
    have := PolyRaw.length_le_encode_list i.1.2.2.1
    simp only [moves, List.length_append, List.length_map]
    omega
  have edgeSize (e : Edge) (mem : e ∈ moves i.1) : (bitEncode e).length ≤ n := by
    simp only [moves, List.mem_append, List.mem_map] at mem
    rcases mem with (a | b) | ⟨d, hd, rfl⟩
    · exact (PolyRaw.length_encode_mem_le a).trans (by omega)
    · exact (PolyRaw.length_encode_mem_le b).trans (by omega)
    · have := PolyRaw.length_encode_mem_le hd
      simp only [PolyRaw.length_encode_prod] at this ⊢
      omega
  have route (c : Route) (hc : c ∈ C) : (bitEncode c).length ≤ small n * (6 * n + 3) := by
    obtain ⟨cl, cost⟩ := rows c hc
    have lim : c.length ≤ small n := cl.trans
      (Nat.add_le_add (Nat.mul_le_mul m (Nat.add_le_add_right m 1)) m)
    have entry (e : Row) (mem : e ∈ c) : (bitEncode e).length ≤ 3 * n + 1 := by
      have := edgeSize e.2 ((pass.2.1 c hc).2.2.2 e mem)
      have := PolyRaw.length_encode_nat_mono (cost e mem)
      rw [PolyRaw.length_encode_prod]
      omega
    exact (PolyRaw.length_encode_list_le c _ entry).trans (Nat.mul_le_mul lim (by omega))
  simp only [bound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X]
  exact (PolyRaw.length_encode_list_le C _ route).trans (Nat.mul_le_mul_right _ (len.trans m))

/-- **K-STACKER CRANE PROBLEM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem kStackerCrane_mem_NP :
    kStackerCraneDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ KStackerCraneFeasible i)
    ?canI ?decI ?canC ?decC ?_ polyVerify ?_ bound ?_
  case canI | canC =>
    repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  case decI | decC =>
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  · intro x
    cases h : bitDecode (α := KStackerCraneInstance) x <;> simp [kStackerCraneDec, h]
  · intro i C h
    obtain ⟨hw, pass⟩ := (verify_iff i C).mp h
    exact ⟨hw, sound hw pass⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨C, pass, len, rows⟩ := complete hf
    exact ⟨C, (verify_iff i C).mpr ⟨hw, pass⟩, certificate_size pass len rows⟩

end MetaMathlibExt.Complexity.NPComplete.KStackerCrane
