/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RuralPostmanDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# RURAL POSTMAN belongs to NP

Mark the last traversal of every edge in a feasible walk. Shorten each gap between marks to a
simple path, and do the same before the first mark. This keeps every edge, does not increase
cost and bounds the number of steps in terms of the *listed edges*, not the binary vertex count.

The certificate lists the vertices of a closed walk in order; a list of one vertex is the walk
without steps. The check `Pass` runs on the decoded instance and certificate. It tests that the
instance is well formed, that the list is nonempty, ends where it starts and names vertices only,
that consecutive vertices are the ends of a listed edge, that every required pair is a step in one
direction or the other, and that the listed lengths of the steps sum to at most the bound. The
check is raw polynomial-time, so `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` gives
membership in NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RuralPostman

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open SimpleGraph Walk

/-! ### Shortening walks -/

private theorem gap_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v x : V}
    {p : G.Walk u x} {q : G.Walk x v} {w : G.Walk u v}
    (hs : (p.edges ++ q.edges).Sublist w.edges) : p.bypass.length ≤ w.edges.toFinset.card := by
  rw [← length_edges, ← List.toFinset_card_of_nodup p.bypass_isPath.isTrail.edges_nodup]
  apply Finset.card_le_card
  intro e hmem
  exact List.mem_toFinset.mpr (hs.subset (List.mem_append_left _
    (p.edges_bypass_subset_edges (List.mem_toFinset.mp hmem))))

-- The prefix `p` is still waiting to be shortened. All marked edges are in `q`.
private theorem markLast {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) :
    ∃ x, ∃ p : G.Walk u x, ∃ q : G.Walk x v,
      (p.edges ++ q.edges).Sublist w.edges ∧ w.edges ⊆ q.edges ∧
        q.length ≤ w.edges.toFinset.card * (w.edges.toFinset.card + 1) := by
  induction w with
  | nil => exact ⟨_, .nil, .nil, .refl _, fun _ h => h, le_rfl⟩
  | @cons u v z h w ih =>
    obtain ⟨x, p, q, hs, hc, hl⟩ := ih
    rw [edges_cons]
    by_cases he : s(u, v) ∈ w.edges
    · refine ⟨x, .cons h p, q, hs.cons_cons _, ?_, ?_⟩
      · exact List.cons_subset.mpr ⟨hc he, hc⟩
      · simpa [he] using hl
    · have hp := gap_bound hs
      refine ⟨u, .nil, .cons h (p.bypass.append q), ?_, ?_, ?_⟩
      · simp only [edges_nil, List.nil_append, edges_cons, edges_append]
        exact ((p.edges_bypass_sublist_edges.append_right _).trans hs).cons_cons _
      · rw [edges_cons, edges_append]
        exact List.cons_subset_cons _ (fun _ he' => List.mem_append_right _ (hc he'))
      · rw [length_cons, length_append, List.toFinset_cons,
          Finset.card_insert_of_notMem (by simpa using he)]
        nlinarith

private theorem shorten {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) :
    ∃ t : G.Walk u v, t.edges.Sublist w.edges ∧ w.edges ⊆ t.edges ∧
      t.length ≤ (w.edges.toFinset.card + 1) ^ 2 := by
  obtain ⟨x, p, q, hs, hc, hl⟩ := markLast w
  refine ⟨p.bypass.append q, ?_, ?_, ?_⟩
  · rw [edges_append]
    exact (p.edges_bypass_sublist_edges.append_right _).trans hs
  · rw [edges_append]
    exact fun _ he' => List.mem_append_right _ (hc he')
  · have hp := gap_bound hs
    rw [length_append]
    nlinarith

/-! ### Listed edges -/

private abbrev Edge := ℕ × ℕ × ℕ

variable {i : RuralPostmanInstance} {u v : Fin i.1}

private theorem listed_iff (a b : ℕ) :
    (∃ e ∈ i.2.1, s(a, b) = s(e.1, e.2.1)) ↔ (a, b) ∈ i.2.1.map (fun e => (e.1, e.2.1)) ∨
      (b, a) ∈ i.2.1.map fun e => (e.1, e.2.1) := by
  simp only [List.mem_map, Prod.mk.injEq, Sym2.eq_iff]
  grind

public theorem listed (h : (Graph i).Adj u v) :
    ∃ e ∈ i.2.1, s(u.val, v.val) = s(e.1, e.2.1) ∧ edgeLength i s(u, v) = e.2.2 := by
  let f : Edge → Bool := fun e => decide (s(u.val, v.val) = s(e.1, e.2.1))
  have hex := (listed_iff (i := i) u.val v.val).mpr h.2
  have hf : (i.2.1.find? f).isSome := List.find?_isSome.mpr (by simpa [f] using hex)
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hf
  have hfe := List.find?_some he
  refine ⟨e, List.mem_of_find?_eq_some he, of_decide_eq_true hfe, ?_⟩
  change ((i.2.1.find? f).map (fun a => a.2.2)).getD 0 = _
  rw [he]; rfl

private theorem edge_card_le (w : (Graph i).Walk u v) : w.edges.toFinset.card ≤ i.2.1.length := by
  let L := i.2.1.map fun e => s(e.1, e.2.1)
  rw [← Finset.card_image_of_injective _ (Sym2.map.injective (Fin.val_injective (n := i.1)))]
  refine le_trans (Finset.card_le_card (t := L.toFinset) ?_) (by
    simpa [L] using List.toFinset_card_le L)
  intro e he
  obtain ⟨⟨a, b⟩, hm, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨g, hg, heq, -⟩ := listed (i := i) (u := a) (v := b)
    (w.edges_subset_edgeSet (List.mem_toFinset.mp hm))
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, heq.symm⟩)

private theorem adj_iff (hw : WellFormed i) :
    (Graph i).Adj u v ↔ ∃ e ∈ i.2.1, s(u.val, v.val) = s(e.1, e.2.1) := by
  refine ⟨fun h => let ⟨e, he, hm, _⟩ := listed h; ⟨e, he, hm⟩,
    fun h => ⟨?_, (listed_iff _ _).mp h⟩⟩
  rintro rfl
  obtain ⟨e, he, hm⟩ := h
  have := (hw.1.2 e he).2.2.1
  rcases Sym2.eq_iff.mp hm with h | h <;> omega

/-! ### The certificate on decoded data -/

/-- The pairs of consecutive entries of `C`. -/
private abbrev steps (C : List ℕ) : List (ℕ × ℕ) := C.zip C.tail

/-- The length of the first entry of `E` whose ends are the two entries of `p`, in either order, or
`0` if `E` has no such entry. -/
private abbrev price (E : List Edge) (p : ℕ × ℕ) : ℕ :=
  ((E.filter fun e => s(p.1, p.2) = s(e.1, e.2.1)).map fun e => e.2.2).headD 0

private instance instDecidableWellFormed : Decidable (WellFormed i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The test of the certificate `C` for the instance `i`: `i` is well formed, and `C` lists the
vertices of a closed walk in its graph that covers the required edges at total length at most the
bound of `i`. -/
private abbrev Pass (i : RuralPostmanInstance) (C : List ℕ) : Prop :=
  WellFormed i ∧ C ≠ [] ∧ C.headD 0 = C.reverse.headD 0 ∧ (∀ a ∈ C, a < i.1) ∧
    (∀ p ∈ steps C, ∃ e ∈ i.2.1, s(p.1, p.2) = s(e.1, e.2.1)) ∧
    (∀ r ∈ i.2.2.1, ∃ p ∈ steps C, s(p.1, p.2) = s(r.1, r.2)) ∧
    ((steps C).map (price i.2.1)).sum ≤ i.2.2.2

-- If `f s(a, b) = g (a, b)` for all vertices `a` and `b`, then the values of `f` along the edges of
-- a walk are those of `g` along the steps of its vertex list.
private theorem edges_map {γ : Type} (w : (Graph i).Walk u v) (f : Sym2 (Fin i.1) → γ)
    (g : ℕ × ℕ → γ) (h : ∀ a b : Fin i.1, f s(a, b) = g (a.val, b.val)) :
    w.edges.map f = (steps (w.support.map Fin.val)).map g := by
  rw [edges_eq_zipWith_support, steps, List.map_zipWith, ← List.map_tail, List.zip_map,
    List.map_map, List.map_zip_eq_zipWith]
  exact congrArg (List.zipWith · _ _) (funext₂ h)

-- For a closed walk in the graph of a well-formed instance, the vertex list passes the test exactly
-- when the walk covers the required edges at total length at most the bound.
private theorem pass_iff (hw : WellFormed i) (w : (Graph i).Walk v v) :
    Pass i (w.support.map Fin.val) ↔
      (∀ r ∈ i.2.2.1, s(r.1, r.2) ∈ w.edges.map (Sym2.map Fin.val)) ∧
        (w.edges.map (edgeLength i)).sum ≤ i.2.2.2 := by
  have hr := edges_map w (Sym2.map Fin.val) (fun p => s(p.1, p.2)) fun _ _ => rfl
  rw [hr, edges_map w (edgeLength i) (price i.2.1) fun a b => by simp [edgeLength]]
  refine ⟨fun h => ⟨fun r hmem => List.mem_map.mpr (h.2.2.2.2.2.1 r hmem), h.2.2.2.2.2.2⟩,
    fun h => ⟨hw, by simp, ?_, by simp, fun p hp => ?_, fun r hmem => List.mem_map.mp (h.1 r hmem),
      h.2⟩⟩
  · simp [List.head?_eq_some_head]
  · have hm := List.mem_map_of_mem (f := fun p => s(p.1, p.2)) hp
    rw [← hr] at hm
    obtain ⟨⟨a, b⟩, he, hm⟩ := List.mem_map.mp hm
    obtain ⟨e, he, hk, -⟩ := listed (w.adj_of_mem_edges he)
    exact ⟨e, he, hm.symm.trans hk⟩

private theorem sound {C : List ℕ} (h : Pass i C) : RuralPostmanFeasible i := by
  obtain ⟨hw, hne, hc, hn, hs, -⟩ := id h
  lift C to List (Fin i.1) using hn
  have hne' : C ≠ [] := by simpa using hne
  have hchain : C.IsChain (Graph i).Adj := List.isChain_iff_getElem.mpr fun k hk =>
    (adj_iff hw).mpr (hs (C[k].val, C[k + 1].val) (List.mem_iff_getElem.mpr
      ⟨k, by simp; omega, by simp⟩))
  have he : C.head hne' = C.getLast hne' :=
    Fin.ext (by simpa [List.head?_eq_some_head, hne'] using hc)
  exact ⟨_, _, (pass_iff hw ((ofSupport C hne' hchain).copy rfl he.symm)).mp (by simpa using h)⟩

-- A well-formed feasible instance with `m` listed edges has an accepted certificate of at most
-- `(m + 1) ^ 2 + 1` vertices.
private theorem complete (hw : WellFormed i) (hf : RuralPostmanFeasible i) :
    ∃ C, Pass i C ∧ C.length ≤ (i.2.1.length + 1) ^ 2 + 1 := by
  obtain ⟨v, w, hr, hl⟩ := hf
  obtain ⟨t, hs, hc, ht⟩ := shorten w
  refine ⟨t.support.map Fin.val, (pass_iff hw t).mpr ⟨fun r hmem => ?_, ?_⟩, ?_⟩
  · exact List.map_subset _ hc (hr r hmem)
  · exact ((hs.map (edgeLength i)).sum_le_sum fun _ _ => Nat.zero_le _).trans hl
  · rw [List.length_map, length_support]
    exact Nat.succ_le_succ (ht.trans (Nat.pow_le_pow_left (Nat.succ_le_succ (edge_card_le w)) _))

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.tail PolyRaw.reverse PolyRaw.listSum

private theorem polyRaw_pass :
    PolyRaw fun z : RuralPostmanInstance × List ℕ => decide (Pass z.1 z.2) := by
  unfold Pass WellFormed steps price
  simp only [← List.dedup_eq_self, Sym2.eq_iff, ne_eq, Bool.decide_and, Bool.decide_or, decide_not,
    List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-- **RURAL POSTMAN belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem ruralPostman_mem_NP :
    ruralPostmanDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ RuralPostmanFeasible i)
    ?canI ?decI (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (fun x => ?_) polyRaw_pass (fun i C h => ?_) ((Polynomial.X ^ 2 + 1) * Polynomial.X)
    fun i ⟨hw, hf⟩ => ?_
  case canI =>
    repeat' first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  case decI =>
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases h : bitDecode (α := RuralPostmanInstance) x <;> simp [ruralPostmanDec, h]
  · exact ⟨(of_decide_eq_true h).1, sound (of_decide_eq_true h)⟩
  · obtain ⟨C, hp, hl⟩ := complete hw hf
    refine ⟨C, decide_eq_true hp, (PolyRaw.length_encode_list_le C _ fun a ha =>
      PolyRaw.length_encode_nat_mono (hp.2.2.2.1 a ha).le).trans ?_⟩
    have he := PolyRaw.length_le_encode_list i.2.1
    have hi := PolyRaw.length_encode_prod i
    have hj := PolyRaw.length_encode_prod i.2
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    refine Nat.mul_le_mul (hl.trans (Nat.succ_le_succ (Nat.pow_le_pow_left ?_ 2))) ?_ <;> omega

end MetaMathlibExt.Complexity.NPComplete.RuralPostman
