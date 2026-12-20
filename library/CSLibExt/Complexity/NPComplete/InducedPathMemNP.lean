/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
public import CSLibExt.Complexity.NPComplete.InducedPathDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.SatVerifierSpec

/-!
# INDUCED PATH belongs to NP

A certificate lists the vertices `p₀, …, p_{m-1}` of an induced path, as the pair `(D, l)` with
`D ++ [l] = [p₀, …, p_{m-1}]`, each vertex written in canonical binary form. The verifier asks that

* the edge list is well formed: this is the GRAPH COLORING check
  `GraphColoring.Verification.gcCheck` of the instance `(n, E, n)` with the edge list itself as the
  list of endpoint colors, which passes exactly on well-formed edge lists, since every graph on
  `n` vertices is `n`-colorable (`ok_self`, `GraphColoring.Verification.sound`);
* `0 < K ≤ n`, every `pᵢ` is below `n`, and `K ≤ m`;
* the vertices are distinct: their canonical frames are pairwise different, which
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` decides;
* consecutive vertices `pᵢ`, `pᵢ₊₁` are joined by a listed edge, and every listed edge with both
  ends among the `pᵢ` joins two consecutive ones.

Then `i ↦ pᵢ` embeds the path graph on `m` vertices in the instance graph as an induced subgraph
(`main_sound`). Conversely, an induced path on `m ≥ K` vertices gives such a certificate, whose
`m ≤ 2 |E| + 1` vertices lie below `n` (`main_complete`), so that it has at most
`16 (|x| + 1)²` bits on an encoding `x`. The verifier reads the raw input and certificate with the
polynomial-time loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`
(`polyCheckRaw`); vertex numbers are only compared, never enumerated, so the certificate stays
short when `n` is large.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.InducedPath

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification (ok gcCheck)
open Cslib.Complexity.SatVerifier (encodeNat_decodeNat_eq_iff)

/-! ### The check on decoded data -/

/-- The edge `e` joins the vertices `a` and `b`, in one of its two orientations.

Source: derived here. -/
def joins (e : ℕ × ℕ) (a b : ℕ) : Bool :=
  (decide (e.1 = a) && decide (e.2 = b)) || (decide (e.1 = b) && decide (e.2 = a))

-- The check of a vertex list `P` against an instance `(n, E, K)`, distinctness of the vertices
-- apart: the edge list is well formed (GRAPH COLORING's check of `(n, E, n)` with `E` as its own
-- list of colors), `0 < K ≤ n`, the vertices lie below `n`, `K ≤ |P|`, consecutive vertices are
-- joined by an edge, and an edge with both ends on `P` joins two consecutive vertices.
private def main (n K : ℕ) (E : List (ℕ × ℕ)) (P : List ℕ) : Bool :=
  ok n n E E && decide (0 < K) && !decide (n < K) && P.all (fun v => decide (v < n)) &&
    decide (K < (P ++ [0]).length) &&
    (decide (P.dropLast.length = P.tail.length) &&
      (P.dropLast.zip P.tail).all fun p => E.any fun e => joins e p.1 p.2) &&
    E.all fun e => !(P.any fun u => decide (u = e.1)) || !(P.any fun u => decide (u = e.2)) ||
      !(decide (P.dropLast.length = P.tail.length) &&
        (P.dropLast.zip P.tail).all fun p => !joins e p.1 p.2)

-- The pairs of consecutive entries of a list.
private theorem mem_dropLast_zip_tail {P : List ℕ} {p : ℕ × ℕ} :
    p ∈ P.dropLast.zip P.tail ↔ ∃ k, ∃ hk : k + 1 < P.length, (P[k], P[k + 1]) = p := by
  rw [List.mem_iff_getElem]
  simp only [List.length_zip, List.length_dropLast, List.length_tail, min_self, List.getElem_zip,
    List.getElem_dropLast, List.getElem_tail]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by omega, rfl⟩

private theorem joins_iff (e : ℕ × ℕ) (a b : ℕ) :
    joins e a b = true ↔ e = (a, b) ∨ e = (b, a) := by
  obtain ⟨u, v⟩ := e
  simp [joins]

-- An edge of the instance graph comes from a listed pair, in one of its two orientations.
private theorem graph_adj {n K : ℕ} {E : List (ℕ × ℕ)} {u v : Fin n} :
    (Graph (n, E, K)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) :=
  SimpleGraph.fromRel_adj _ _ _

/-- **Soundness.** A vertex list without repetitions that passes `main` is an induced path of at
least `K` vertices of a well-formed instance. -/
private theorem main_sound {n K : ℕ} {E : List (ℕ × ℕ)} {P : List ℕ} (h : main n K E P = true)
    (hP : P.Nodup) : WellFormed (n, E, K) ∧ InducedPathFeasible (n, E, K) := by
  simp only [main, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, List.length_append, List.length_singleton] at h
  obtain ⟨⟨⟨⟨⟨⟨hok, hK⟩, hKn⟩, hlt⟩, hKP⟩, -, hstep⟩, hind⟩ := h
  have hv : ∀ j : Fin P.length, P[j] < n := fun j => hlt _ (List.getElem_mem _)
  refine ⟨⟨(GraphColoring.Verification.sound hok).1, hK, show K ≤ n by omega⟩, P.length,
    show K ≤ P.length by omega,
    ⟨{ toFun := fun j => ⟨P[j], hv j⟩
       inj' := fun a b hab => Fin.ext ((hP.getElem_inj_iff).1 (congrArg Fin.val hab))
       map_rel_iff' := fun {a b} => ?_ }⟩⟩
  simp only [graph_adj, SimpleGraph.pathGraph_adj, ne_eq, Fin.ext_iff]
  constructor
  · rintro ⟨-, he⟩
    obtain ⟨e, he, hab⟩ : ∃ e ∈ E, joins e P[a] P[b] = true := by
      rcases he with he | he
      · exact ⟨_, he, (joins_iff _ _ _).2 (Or.inl rfl)⟩
      · exact ⟨_, he, (joins_iff _ _ _).2 (Or.inr rfl)⟩
    have h := hind e he
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq,
      Bool.and_eq_false_iff, decide_eq_false_iff_not, List.all_eq_false, Bool.not_eq_false,
      List.length_dropLast, List.length_tail, not_true_eq_false, false_or] at h
    rcases (joins_iff _ _ _).1 hab with rfl | rfl
    all_goals
      rcases h with (h | h) | h
      · exact absurd rfl (h _ (List.getElem_mem _))
      · exact absurd rfl (h _ (List.getElem_mem _))
      · obtain ⟨p, hp, hj⟩ := h
        obtain ⟨k, hk, rfl⟩ := mem_dropLast_zip_tail.1 hp
        rcases (joins_iff _ _ _).1 hj with h' | h'
        all_goals
          simp only [Prod.mk.injEq] at h'
          have h₁ := (hP.getElem_inj_iff).1 h'.1
          have h₂ := (hP.getElem_inj_iff).1 h'.2
          omega
  · intro hab
    refine ⟨fun h => by have := (hP.getElem_inj_iff).1 h; omega, ?_⟩
    have hstep' : ∀ k (hk : k + 1 < P.length), ∃ e ∈ E, joins e P[k] P[k + 1] = true := by
      intro k hk
      have := hstep _ (mem_dropLast_zip_tail.2 ⟨k, hk, rfl⟩)
      simpa only [List.any_eq_true] using this
    rcases hab with hab | hab
    · obtain ⟨e, he, hj⟩ := hstep' a (by omega)
      have hb : P[a.val + 1] = P[b] := by simp only [hab, Fin.getElem_fin]
      rw [hb] at hj
      rcases (joins_iff _ _ _).1 hj with rfl | rfl
      · exact Or.inl he
      · exact Or.inr he
    · obtain ⟨e, he, hj⟩ := hstep' b (by omega)
      have ha : P[b.val + 1] = P[a] := by simp only [hab, Fin.getElem_fin]
      rw [ha] at hj
      rcases (joins_iff _ _ _).1 hj with rfl | rfl
      · exact Or.inr he
      · exact Or.inl he

-- With each edge colored by its own endpoints, GRAPH COLORING's check of `(n, E, n)` passes on a
-- well-formed edge list.
theorem ok_self {n K : ℕ} {E : List (ℕ × ℕ)} (hw : GraphColoring.WellFormed (n, E, K)) :
    ok n n E E = true := by
  obtain ⟨hnd, hE⟩ := hw
  have hr : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) :=
    List.zipWith_self
  simp only [ok, hr, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, List.all_map,
    List.all_eq_true, Function.comp_apply, GraphColoring.Verification.allPairs_iff,
    List.pairwise_map]
  refine ⟨⟨by cases n <;> rfl, fun e he => ?_⟩, hnd.imp_of_mem fun he he' hne => ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hE e he
    exact (GraphColoring.Verification.single_iff _ _ _).2 ⟨h₁, h₂, h₁, h₂, h₃, h₃⟩
  · rw [GraphColoring.Verification.pairOk_iff]
    dsimp only
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hE _ he).2.2.2 ?_, fun h => h,
      fun h => h, fun h => h, fun h => h⟩
    rw [h.1, h.2]
    exact he'

/-- **Completeness.** An induced path on `m ≥ K` vertices of a well-formed instance gives a vertex
list without repetitions, of at most `2 |E| + 1` vertices below `n`, that passes `main`. -/
private theorem main_complete {n K : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, K)) {m : ℕ}
    (hm : K ≤ m) (f : SimpleGraph.pathGraph m ↪g Graph (n, E, K)) :
    ∃ P : List ℕ, main n K E P = true ∧ P.Nodup ∧ P ≠ [] ∧ P.length ≤ 2 * E.length + 1 ∧
      ∀ v ∈ P, v < n := by
  obtain ⟨hgc, hK, hKn⟩ : GraphColoring.WellFormed (n, E, n) ∧ 0 < K ∧ K ≤ n := hw
  set P := List.ofFn fun j => (f j).val with hPdef
  have hlen : P.length = m := List.length_ofFn
  have hget (k : ℕ) (hk : k < P.length) : P[k] = (f ⟨k, hlen ▸ hk⟩).val := List.getElem_ofFn _
  have hinj : P.Nodup := List.nodup_ofFn.2 fun a b h => f.injective (Fin.ext h)
  -- Two vertices of the path are joined by a listed edge exactly when they are consecutive.
  have hadj (a b : Fin m) : ((f a).val, (f b).val) ∈ E ∨ ((f b).val, (f a).val) ∈ E ↔
      a.val + 1 = b.val ∨ b.val + 1 = a.val := by
    rw [← SimpleGraph.pathGraph_adj, ← f.map_rel_iff, graph_adj]
    refine ⟨fun h => ⟨fun hab => ?_, h⟩, fun h => h.2⟩
    rcases h with h | h
    · exact (hgc.2 _ h).2.2.1 (by rw [hab])
    · exact (hgc.2 _ h).2.2.1 (by rw [hab])
  have hmem (v : ℕ) : v ∈ P ↔ ∃ j : Fin m, (f j).val = v := by
    simp [hPdef, List.mem_ofFn]
  refine ⟨P, ?_, hinj, ?_, ?_, ?_⟩
  · simp only [main, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, List.all_eq_true, List.length_append, List.length_singleton,
      List.length_dropLast, List.length_tail, List.any_eq_true]
    refine ⟨⟨⟨⟨⟨⟨ok_self hgc, hK⟩, by omega⟩, ?_⟩, by omega⟩, trivial, ?_⟩, ?_⟩
    · intro v hv
      obtain ⟨j, rfl⟩ := (hmem v).1 hv
      exact (f j).isLt
    · intro p hp
      obtain ⟨k, hk, rfl⟩ := mem_dropLast_zip_tail.1 hp
      have h := (hadj ⟨k, by omega⟩ ⟨k + 1, by omega⟩).2 (Or.inl rfl)
      rw [hget k (by omega), hget (k + 1) hk]
      rcases h with h | h
      · exact ⟨_, h, (joins_iff _ _ _).2 (Or.inl rfl)⟩
      · exact ⟨_, h, (joins_iff _ _ _).2 (Or.inr rfl)⟩
    · intro e he
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq,
        Bool.and_eq_false_iff, decide_eq_false_iff_not, List.all_eq_false, Bool.not_eq_false,
        not_true_eq_false, false_or]
      by_cases h₁ : e.1 ∈ P
      · by_cases h₂ : e.2 ∈ P
        · right
          obtain ⟨a, ha⟩ := (hmem _).1 h₁
          obtain ⟨b, hb⟩ := (hmem _).1 h₂
          have hPa (j : Fin m) : P[j.val]'(by omega) = (f j).val := hget j (by omega)
          have hj : joins e P[a.val] P[b.val] = true := by
            rw [hPa a, hPa b, ha, hb, joins_iff]
            exact Or.inl rfl
          rcases (hadj a b).1 (Or.inl (by rw [ha, hb]; exact he)) with hab | hab
          · exact ⟨(P[a.val], P[b.val]), mem_dropLast_zip_tail.2 ⟨a, by omega, by simp only [hab]⟩,
              hj⟩
          · refine ⟨(P[b.val], P[a.val]),
              mem_dropLast_zip_tail.2 ⟨b, by omega, by simp only [hab]⟩, ?_⟩
            rw [joins_iff] at hj ⊢
            exact hj.symm
        · left; right; exact fun u hu h => h₂ (h ▸ hu)
      · left; left; exact fun u hu h => h₁ (h ▸ hu)
  · rw [← List.length_pos_iff, hlen]
    omega
  · -- When `m ≥ 2`, every vertex of the path is an end of a listed edge.
    by_cases hm2 : m ≤ 1
    · omega
    have hsub : P ⊆ E.map Prod.fst ++ E.map Prod.snd := by
      intro v hv
      obtain ⟨j, rfl⟩ := (hmem v).1 hv
      obtain ⟨j', hj'⟩ : ∃ j' : Fin m, j.val + 1 = j'.val ∨ j'.val + 1 = j.val := by
        by_cases hj : j.val + 1 < m
        · exact ⟨⟨j.val + 1, hj⟩, Or.inl rfl⟩
        · exact ⟨⟨j.val - 1, by omega⟩, Or.inr (by simp only; omega)⟩
      rcases (hadj j j').2 hj' with h | h
      · exact List.mem_append_left _ (List.mem_map.2 ⟨_, h, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)
    have := hinj.length_le_of_subset hsub
    simp only [List.length_append, List.length_map] at this
    omega
  · intro v hv
    obtain ⟨j, rfl⟩ := (hmem v).1 hv
    exact (f j).isLt

/-! ### Helpers matching private helpers of other modules

The two definitions of this section match private definitions of
`MaximumWeightConnectedSubgraphMemNP.lean`, which checks its edge list with the same GRAPH COLORING
glue and compares edges with pairs of vertices in the same way. -/

-- The same as the private `reduce` of `MaximumWeightConnectedSubgraphMemNP.lean`: the GRAPH
-- COLORING instance `(n, E, n)` of a raw instance `(n, E, K)`.
private def reduce (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

/-- On `delimit a ++ b`, the raw edge `e` joins the raw vertices `a` and `b`. Adapted from the
private `joinedRaw` of `MaximumWeightConnectedSubgraphMemNP.lean`.

Source: derived here. -/
def joinsRaw (ab e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame ab)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame ab))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame ab)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame ab)))

/-! ### The check on raw bit strings -/

/-- Some raw edge of the list `E` joins the raw vertices `a` and `b`.

Source: derived here. -/
def stepRaw (E a b : List Bool) : Bool := anyF joinsRaw (delimit a ++ b) E

-- The raw edge `e` does not join the raw vertices `a` and `b`.
private def offRaw (e a b : List Bool) : Bool := !joinsRaw (delimit a ++ b) e

-- The raw vertex `v` is listed in the raw list `P`.
private def memRaw (v P : List Bool) : Bool :=
  anyF (fun v u => decide (decodeNat u = decodeNat v)) v P

-- On `c = delimit P ++ (delimit D ++ T)`: an end of the raw edge `e` is not listed in `P`, or `e`
-- joins the entries of `D` and `T` at some common position.
private def inducedRaw (c e : List Bool) : Bool :=
  !memRaw (firstFrame e) (firstFrame c) || !memRaw (afterFrame e) (firstFrame c) ||
    !all2 offRaw e (firstFrame (afterFrame c)) (afterFrame (afterFrame c))

-- A raw number is empty or ends in `true`, that is, it is written in canonical binary form
-- (`encodeNat_decodeNat_eq_iff`).
private def lastOk (b : List Bool) : Bool := decide (b = [] ∨ b.getLast? = some true)

-- The raw vertex list `D ++ [l]` of a raw certificate `delimit D ++ l`.
private def pathRaw (w : List Bool) : List Bool := firstFrame w ++ delimit (afterFrame w)

-- The check `main` on a raw instance `x` and a raw certificate `w`.
private def mainRaw (x w : List Bool) : Bool :=
  gcCheck (reduce x) (firstFrame (afterFrame x)) && !(afterFrame (afterFrame x)).isEmpty &&
    !decide (decodeNat (firstFrame x) < decodeNat (afterFrame (afterFrame x))) &&
    allF (fun N v => decide (decodeNat v < decodeNat N)) (firstFrame x) (pathRaw w) &&
    frameLt (afterFrame (afterFrame x)) (pathRaw w ++ delimit []) &&
    all2 stepRaw (firstFrame (afterFrame x)) (firstFrame w) (afterFrame (pathRaw w)) &&
    allF inducedRaw (delimit (pathRaw w) ++ (delimit (firstFrame w) ++ afterFrame (pathRaw w)))
      (firstFrame (afterFrame x))

-- The verifier: the instance and the certificate decode, the vertices of the certificate are
-- written in canonical form and pairwise different, and `mainRaw` passes.
private def checkRaw (x w : List Bool) : Bool :=
  (bitDecode (α := InducedPathInstance) x).isSome && (bitDecode (α := List ℕ × ℕ) w).isSome &&
    allF (fun _ b => lastOk b) [] (pathRaw w) && countCheck false (pathRaw w) [true, true] &&
    mainRaw x w

/-! ### The raw check reads the decoded data -/

-- Two raw lists of numbers, written one after the other, list their values one after the other.
private theorem decode_append {q r : List Bool} {D R : List ℕ} (hq : bitDecode q = some D)
    (hr : bitDecode r = some R) : bitDecode (α := List ℕ) (q ++ r) = some (D ++ R) := by
  rw [decode_list_nat] at hq hr ⊢
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.1 hq
  obtain ⟨cs, hc, rfl⟩ := Option.map_eq_some_iff.1 hr
  rw [blocks_decode_sound hb, blocks_decode_sound hc, ← List.flatten_append, ← List.map_append,
    undelimitBlocks_flatten_delimit, Option.map_some, List.map_append]

-- One frame is the raw list of one number.
private theorem decode_delimit (s : List Bool) :
    bitDecode (α := List ℕ) (delimit s) = some [decodeNat s] := by
  have h := decode_list_delimit (α := ℕ) s []
  rw [List.append_nil] at h
  exact h

-- Dropping the first frame of a raw list of numbers drops its first value.
private theorem decode_afterFrame {r : List Bool} {L : List ℕ} (h : bitDecode r = some L) :
    bitDecode (α := List ℕ) (afterFrame r) = some L.tail := by
  rw [decode_list_nat] at h ⊢
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [blocks_decode_sound hb]
  cases bs with
  | nil => rfl
  | cons b bs => simp [undelimitBlocks_flatten_delimit]

private theorem joinsRaw_eq (a b e : List Bool) {p : ℕ × ℕ} (he : bitDecode e = some p) :
    joinsRaw (delimit a ++ b) e = joins p (decodeNat a) (decodeNat b) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := p.1) (b := p.2) he
  simp only [joinsRaw, joins, firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁,
    Option.some.inj h₂]

theorem stepRaw_eq {Ew : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Ew = some E)
    (a b : List Bool) :
    stepRaw Ew a b = E.any fun e => joins e (decodeNat a) (decodeNat b) :=
  anyF_decode hE fun e _ he => joinsRaw_eq a b e he

private theorem memRaw_eq (v : List Bool) {Pw : List Bool} {P : List ℕ}
    (hP : bitDecode Pw = some P) : memRaw v Pw = P.any fun u => decide (u = decodeNat v) :=
  anyF_decode hP fun b u hb => by rw [← Option.some.inj hb]

private theorem inducedRaw_eq {Pw Dw Tw e : List Bool} {P D T : List ℕ} {p : ℕ × ℕ}
    (hP : bitDecode Pw = some P) (hD : bitDecode Dw = some D) (hT : bitDecode Tw = some T)
    (he : bitDecode e = some p) :
    inducedRaw (delimit Pw ++ (delimit Dw ++ Tw)) e =
      (!(P.any fun u => decide (u = p.1)) || !(P.any fun u => decide (u = p.2)) ||
        !(decide (D.length = T.length) && (D.zip T).all fun q => !joins p q.1 q.2)) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := p.1) (b := p.2) he
  simp only [inducedRaw, firstFrame_delimit, afterFrame_delimit, memRaw_eq _ hP,
    Option.some.inj h₁, Option.some.inj h₂]
  rw [all2_decode (Q := fun a b => !joins p a b) hD hT fun a b u v ha hb => by
    rw [offRaw, joinsRaw_eq a b e he, Option.some.inj ha, Option.some.inj hb]]

-- The GRAPH COLORING check of `(n, E, n)`, with `E` as its own list of colors.
private theorem gcCheck_reduce {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, K)) :
    gcCheck (reduce x) (firstFrame (afterFrame x)) = ok n n E E := by
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hx₁
  have hr : bitDecode (α := GraphColoring.GraphColoringInstance) (reduce x) = some (n, E, n) := by
    simp only [reduce, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hN, hE, Option.map_some]
  simp only [gcCheck, hr, hE]

/-- On a decoded instance `(n, E, K)`, the GRAPH COLORING check with `n` colours and
`E` as its own list of colour pairs accepts exactly the well-formed edge lists. -/
theorem selfColoring_iff {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, K)) :
    gcCheck (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x))
      (firstFrame (afterFrame x)) = true ↔ GraphColoring.WellFormed (n, E, K) := by
  change gcCheck (reduce x) _ = true ↔ _
  rw [gcCheck_reduce hx]
  exact ⟨fun h => (GraphColoring.Verification.sound h).1, ok_self⟩

private theorem decode_pathRaw {w : List Bool} {D : List ℕ} {l : ℕ}
    (hw : bitDecode w = some (D, l)) : bitDecode (α := List ℕ) (pathRaw w) = some (D ++ [l]) := by
  obtain ⟨hD, hl⟩ := decode_pair_fields hw
  rw [pathRaw, decode_append hD (decode_delimit _), ← Option.some.inj hl]

private theorem mainRaw_eq {x w : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)} {D : List ℕ} {l : ℕ}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (D, l)) :
    mainRaw x w = main n K E (D ++ [l]) := by
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hD, -⟩ := decode_pair_fields hw
  have hP := decode_pathRaw hw
  have hT := decode_afterFrame hP
  have hK' : (afterFrame (afterFrame x)).isEmpty = decide (K = 0) := by
    rw [← Option.some.inj hK, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq,
      decodeNat_eq_zero_iff]
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have ek : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  simp only [mainRaw, main, gcCheck_reduce hx, hK', en, ek,
    frameLt_decode (decode_append hP (decode_delimit [])), List.dropLast_concat]
  rw [allF_decode (Q := fun v => decide (v < n)) hP fun b v hb => by
      rw [Option.some.inj hb, en],
    all2_decode (Q := fun a b => E.any fun e => joins e a b) hD hT fun a b u v ha hb => by
      rw [stepRaw_eq hE, Option.some.inj ha, Option.some.inj hb],
    allF_decode hE fun e p he => inducedRaw_eq hP hD hT he]
  simp [Nat.pos_iff_ne_zero]

/-! ### Distinct vertices -/

-- On a list of frames, the multiplicity check with the bound `2` asks that the frames are pairwise
-- different.
private theorem countCheck_two (bs : List (List Bool)) :
    countCheck false (bs.map delimit).flatten [true, true] = decide bs.Nodup := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.nodup_iff_count_le_one]
  simp only [countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true, List.length_cons,
    List.length_nil]
  constructor
  · intro h a
    by_cases ha : a ∈ bs
    · have := h a ha
      simp only [beq_false, Bool.not_eq_true', decide_eq_false_iff_not] at this
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h s _
    have := h s
    simp only [beq_false, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

-- Canonical, pairwise different frames carry pairwise different numbers.
private theorem nodup_of_countCheck {r : List Bool} {P : List ℕ} (h : bitDecode r = some P)
    (hc : allF (fun _ b => lastOk b) [] r = true) (hn : countCheck false r [true, true] = true) :
    P.Nodup := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [blocks_decode_sound hb] at hc hn
  rw [countCheck_two, decide_eq_true_eq] at hn
  simp only [allF, undelimitBlocks_flatten_delimit, List.all_eq_true] at hc
  refine hn.map_on fun a ha b hb' hab => ?_
  rw [← (encodeNat_decodeNat_eq_iff a).2 (of_decide_eq_true (hc a ha)),
    ← (encodeNat_decodeNat_eq_iff b).2 (of_decide_eq_true (hc b hb')), hab]

private theorem pathRaw_bitEncode (D : List ℕ) (l : ℕ) :
    pathRaw (bitEncode (D, l)) = (((D ++ [l]).map encodeNat).map delimit).flatten := by
  change firstFrame (delimit (bitEncode D) ++ bitEncode l) ++
    delimit (afterFrame (delimit (bitEncode D) ++ bitEncode l)) = _
  rw [firstFrame_delimit, afterFrame_delimit]
  change ((D.map bitEncode).map delimit).flatten ++ delimit (bitEncode l) = _
  have he : (bitEncode : ℕ → List Bool) = encodeNat := funext BinaryNatEncoding.bitEncode_nat
  simp [he]

/-! ### The verifier is polynomial-time -/

theorem polyJoinsRaw {X Y : List Bool → List Bool} (hX : IsPolyTime X)
    (hY : IsPolyTime Y) : IsPolyTime fun s => joinsRaw (X s) (Y s) :=
  combine Bool.or
    (combine Bool.and (polyNatEq (hY.comp polyFirstFrame) (hX.comp polyFirstFrame))
      (polyNatEq (hY.comp polyAfterFrame) (hX.comp polyAfterFrame)))
    (combine Bool.and (polyNatEq (hY.comp polyFirstFrame) (hX.comp polyAfterFrame))
      (polyNatEq (hY.comp polyAfterFrame) (hX.comp polyFirstFrame)))

private theorem polyMemRaw {V Q : List Bool → List Bool} (hV : IsPolyTime V)
    (hQ : IsPolyTime Q) : IsPolyTime fun s => memRaw (V s) (Q s) :=
  polyAnyF (P := fun v u => decide (decodeNat u = decodeNat v))
    (polyNatEq polyAfterFrame polyFirstFrame) hV hQ

private theorem polyLastOk : IsPolyTime lastOk := by
  let step : Bool → Bool → Bool × List Bool := fun _ c => (c, [])
  have he (b : List Bool) (q : Bool) :
      StreamScan.scan step (fun q => [q]) q b = [b.getLast?.getD q] := by
    induction b generalizing q with
    | nil => rfl
    | cons c b ih => simp [StreamScan.scan, step, ih, List.getLast?_cons]
  have hl : lastOk = fun b => (StreamScan.scan step (fun q => [q]) true b).headD false := by
    funext b
    rw [he]
    cases hb : b.getLast? with
    | none => simp [lastOk, List.getLast?_eq_none_iff.1 hb]
    | some c => cases c <;> simp [lastOk, hb, ← List.getLast?_eq_none_iff]
  rw [hl]
  exact polyHead (StreamScan.polyScan step (fun q => [q]) true)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hD := hW.comp hF
  have hP : IsPolyTime fun s => pathRaw (W s) :=
    StreamScan.polyAppend hD ((hW.comp hA).comp StreamScan.polyDelimit)
  have hT := hP.comp hA
  have hStep : IsPolyTime fun s => stepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAnyF (polyJoinsRaw hF hA) (polyPack (hA.comp hF) (hA.comp hA)) hF
  have hOff : IsPolyTime fun s => offRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNotB (polyJoinsRaw (polyPack (hA.comp hF) (hA.comp hA)) hF)
  have hInd : IsPolyTime fun s => inducedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNotB (polyMemRaw (hA.comp hF) (hF.comp hF)))
      (polyNotB (polyMemRaw (hA.comp hA) (hF.comp hF))))
      (polyNotB (polyAll2 hOff hA ((hF.comp hA).comp hF) ((hF.comp hA).comp hA)))
  have hgc := (StreamScan.polyPair (polyPack hN (polyPack hE hN)) hE).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hcount := (StreamScan.polyPair hP (polyConst [true, true])).comp
    (isPolyTime_countCheck false)
  have hinst : PolyDecodable InducedPathInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) polyDecodable_nat)
  have hcert : PolyDecodable (List ℕ × ℕ) :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat
  have hmain : IsPolyTime fun s => mainRaw (X s) (W s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and hgc (polyNotB (hK.comp polyIsEmpty))) (polyNotB (polyNatLt hN hK)))
      (polyAllF (P := fun N v => decide (decodeNat v < decodeNat N)) (polyNatLt hA hF) hN hP))
      (polyFrameLt hK (StreamScan.polyAppend hP (polyConst (delimit [])))))
      (polyAll2 hStep hE hD hT))
      (polyAllF hInd (polyPack hP (polyPack hD hT)) hE)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX)
    (hcert _ hW)) (polyAllF (P := fun _ b => lastOk b) (hA.comp polyLastOk) (polyConst []) hP))
    hcount) hmain

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify : IsPolyTime fun q : List Bool × List Bool => checkRaw q.1 q.2 := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  refine polyFromRaw (polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]

/-! ### INDUCED PATH belongs to NP -/

/-- **INDUCED PATH belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem inducedPath_mem_NP :
    inducedPathDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, fun q => checkRaw q.1 q.2, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := InducedPathInstance) x with
  | none => simp [inducedPathDec, hx, checkRaw]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [inducedPathDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, m, hm, ⟨f⟩⟩
      obtain ⟨P, hmain, hnd, hne, hlen, hlt⟩ := main_complete hw hm f
      have hP : P.dropLast ++ [P.getLast hne] = P := List.dropLast_append_getLast hne
      refine ⟨bitEncode (P.dropLast, P.getLast hne), ?_, ?_⟩
      · -- The certificate has at most `2 |E|` vertices before its last one, all below `n`.
        obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
        have hs : n.size ≤ p.length + 1 := by
          rw [← Option.some.inj hp, ← BinaryNatEncoding.length_encodeNat,
            ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
          exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
        have hE := decoded_middle_list_length_le hx
        have hsize : ∀ v ∈ P, v.size ≤ n.size := fun v hv => Nat.size_le_size (hlt v hv).le
        have hD := list_nat_encode_length_le P.dropLast n.size fun v hv =>
          hsize v (List.dropLast_subset _ hv)
        have hl := hsize _ (List.getLast_mem hne)
        have hlenD : P.dropLast.length ≤ 2 * E.length := by
          rw [List.length_dropLast]
          omega
        change (delimit (bitEncode P.dropLast) ++ bitEncode (P.getLast hne)).length ≤ _
        simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one] at hD hE ⊢
        have h₁ : P.dropLast.length * (2 * n.size + 1) ≤
            (2 * (delimit p ++ r).length) * (2 * ((delimit p ++ r).length + 1) + 1) := by
          simp only [List.length_append, length_delimit] at hE ⊢
          exact Nat.mul_le_mul (by omega) (by omega)
        simp only [List.length_append, length_delimit] at h₁ hE ⊢
        nlinarith
      · have hc : allF (fun _ b => lastOk b) [] ((P.map encodeNat).map delimit).flatten = true := by
          rw [allF, undelimitBlocks_flatten_delimit]
          simpa [lastOk] using fun k (_ : k ∈ P) =>
            (encodeNat_decodeNat_eq_iff (encodeNat k)).1 (by rw [decode_encodeNat])
        simp only [checkRaw, hx, Option.isSome_some, bitDecode_bitEncode, hc, pathRaw_bitEncode,
          countCheck_two, List.nodup_map_iff (f := encodeNat) encodingNatBool.encode_injective, hP,
          hnd, decide_true,
          mainRaw_eq hx (bitDecode_bitEncode _), hmain, Bool.and_self]
    · rintro ⟨w, -, hv⟩
      simp only [checkRaw, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hv
      obtain ⟨⟨⟨hw, hc⟩, hn⟩, hm⟩ := hv
      obtain ⟨⟨D, l⟩, hdw⟩ := Option.isSome_iff_exists.1 hw
      rw [mainRaw_eq hx hdw] at hm
      exact main_sound hm (nodup_of_countCheck (decode_pathRaw hdw) hc hn)

end MetaMathlibExt.Complexity.NPComplete.InducedPath
