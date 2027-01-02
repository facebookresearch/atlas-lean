/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LongestCycleDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# LONGEST CYCLE belongs to NP

A certificate for an instance `(n, E, K)` is a list `c` of vertices: the vertices of a cycle, in
order. The check `check (n, E, K) c` works on decoded data and asks that

* the instance is well formed: `E` has no repeated entry, no loop, no entry together with its
  reverse, and no endpoint outside `{0, …, n - 1}`;
* `c` lists vertices below `n`, with no repetition;
* `c` has at least `K` and at least three entries;
* every vertex of `c` is joined by an entry `(u, v)` or `(v, u)` of `E` to the next one, and the
  last one to the first one.

The proof has these parts:

* `check_map_iff`: the check passes the numbers of a list of vertices exactly when the instance is
  well formed and the list is a simple cycle of its graph with at least `K` and at least three
  vertices.
* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  long enough cycle. Conversely, the vertex list of such a cycle of a well-formed instance passes.
  Its vertices are distinct endpoints of entries of `E`, so there are at most `2 |E|` of them, each
  below `n`. So a yes-instance has an accepted certificate of encoded length at most `s²`, where `s`
  is the length of the canonical encoding of the instance.
* `longestCycle_mem_NP`: LONGEST CYCLE belongs to NP. The tactic `fun_prop` proves that the check is
  raw polynomial-time (`Cslib.Complexity.PolynomialEncoding.PolyRaw`), and
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` turns such a check into membership in NP.

The layout of the module (a check on decoded data with its soundness and completeness lemmas and a
certificate bound) follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LongestCycle

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- `(u, v)` or `(v, u)` is an entry of `E`. -/
private abbrev Joined (E : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

/-- The check of a certificate, the vertices `c` of a cycle in order, against a decoded instance
`(n, E, K)`: the instance is well formed, the entries of `c` are below `n` and distinct, there are
at least `K` and at least three of them, and for every entry `u` of `c` and the next one `v`, where
the first entry comes after the last one, `(u, v)` or `(v, u)` is an entry of `E`. -/
private def check (i : LongestCycleInstance) (c : List ℕ) : Bool :=
  decide ((i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    (∀ v ∈ c, v < i.1) ∧ c.Nodup ∧ i.2.2 ≤ c.length ∧ 3 ≤ c.length ∧
    ∀ j ∈ List.range c.length,
      Joined i.2.1 (c.getD j 0) (c.getD (if j + 1 < c.length then j + 1 else 0) 0))

/-- For a list `L` of vertices of the graph of an instance `(n, E, K)`, the check passes the numbers
of these vertices exactly when the instance is well formed, the vertices are distinct, there are at
least `K` and at least three of them, each one is adjacent to the next one, and the last one is
adjacent to the first one. -/
private theorem check_map_iff {i : LongestCycleInstance} {L : List (Fin i.1)} :
    check i (L.map Fin.val) = true ↔ WellFormed i ∧ L.Nodup ∧ i.2.2 ≤ L.length ∧ 3 ≤ L.length ∧
      (∀ j (h : j + 1 < L.length), (Graph i).Adj (L[j]'(by omega)) (L[j + 1]'h)) ∧
        ∀ h : L ≠ [], (Graph i).Adj (L.getLast h) (L.head h) := by
  rw [check, decide_eq_true_iff]
  refine and_congr_right fun hw => (and_iff_right (by simp)).trans ?_
  -- A well-formed instance has no loop, so adjacency is membership of a pair in the edge list.
  have hadj (u v : Fin i.1) : (Graph i).Adj u v ↔ Joined i.2.1 u v := by
    refine (SimpleGraph.fromRel_adj _ _ _).trans (and_iff_right_of_imp ?_)
    rintro h rfl
    exact h.elim (fun h => (hw.2 _ h).2.2.1 rfl) fun h => (hw.2 _ h).2.2.1 rfl
  have hget (j : ℕ) (hj : j < L.length) : (L.map Fin.val).getD j 0 = L[j] := by simp [hj]
  simp only [List.nodup_map_iff Fin.val_injective, List.length_map, hadj, List.mem_range,
    List.getLast_eq_getElem, List.head_eq_getElem]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h3 => ⟨fun h => ?_,
    fun h j hj => ?_⟩
  · refine ⟨fun j hj => ?_, fun _ => ?_⟩
    · have := h j (by omega)
      rwa [ite_eq_left hj, hget, hget] at this
    · have := h (L.length - 1) (by omega)
      rwa [ite_eq_right (by omega), hget, hget] at this
  · split_ifs with hj'
    · rw [hget, hget]
      exact h.1 j hj'
    · obtain rfl : j = L.length - 1 := by omega
      rw [hget, hget]
      exact h.2 (List.ne_nil_of_length_pos (by omega))

/-- **Soundness.** A passing certificate gives a well-formed instance whose graph has a simple
cycle with at least `K` and at least three vertices. -/
private theorem check_sound {i : LongestCycleInstance} {c : List ℕ}
    (h : check i c = true) : WellFormed i ∧ LongestCycleFeasible i := by
  have hlt := (of_decide_eq_true h).2.1
  lift c to List (Fin i.1) using hlt
  exact (check_map_iff.1 h).imp_right fun h => ⟨c, h⟩

/-- **Completeness and size bound.** A well-formed instance whose graph has a simple cycle with at
least `K` and at least three vertices has a passing certificate of encoded length at most `s²`,
where `s` is the length of the canonical encoding of the instance. -/
private theorem check_complete {i : LongestCycleInstance} (hw : WellFormed i)
    (hf : LongestCycleFeasible i) :
    ∃ c, check i c = true ∧ (bitEncode c).length ≤ (bitEncode i).length ^ 2 := by
  obtain ⟨L, hL⟩ := hf
  have hc := check_map_iff.2 ⟨hw, hL⟩
  refine ⟨_, hc, ?_⟩
  obtain ⟨-, hlt, hnd, -, -, hj⟩ := of_decide_eq_true hc
  obtain ⟨n, E, K⟩ := i
  generalize L.map Fin.val = c at *
  -- The vertices are distinct endpoints of the pairs in `E`, so there are at most `2 |E|` of them.
  have hsub : c ⊆ E.flatMap fun e => [e.1, e.2] := by
    intro v hv
    obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.1 hv
    have := hj j (List.mem_range.2 hj')
    rw [List.getD_eq_getElem _ _ hj'] at this
    exact List.mem_flatMap.2 (this.elim (fun h => ⟨_, h, by simp⟩) fun h => ⟨_, h, by simp⟩)
  have h₁ : c.length ≤ E.length * 2 := by
    simpa [List.length_flatMap] using hnd.length_le_of_subset hsub
  have h₂ := PolyRaw.length_encode_list_le c (bitEncode n).length fun v hv =>
    PolyRaw.length_encode_nat_mono (hlt v hv).le
  have h₃ := PolyRaw.length_le_encode_list E
  refine h₂.trans ?_
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit, sq]
  exact Nat.mul_le_mul (by omega) (by omega)

/-! ### Membership in NP -/

/-- **LONGEST CYCLE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem longestCycle_mem_NP :
    longestCycleDec ∈ Cslib.Complexity.NP := by
  have hV : PolyRaw fun z : LongestCycleInstance × List ℕ => check z.1 z.2 := by
    unfold check
    simp only [← List.dedup_eq_self, ← not_lt, ↓List.decide_forall_mem, Bool.decide_and,
      Bool.decide_or, decide_not, ne_eq]
    fun_prop
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ LongestCycleFeasible i)
    (polyCanonical_prod hc (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc hc)) hc))
    (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd hd)) hd))
    (polyCanonical_list hc) (polyDecodable_list hd) (fun x => ?_) hV (fun _ _ => check_sound)
    (Polynomial.X ^ 2) fun i hi => ?_
  · cases hx : bitDecode (α := LongestCycleInstance) x <;> simp [longestCycleDec, hx]
  · simpa using check_complete hi.1 hi.2

end MetaMathlibExt.Complexity.NPComplete.LongestCycle
