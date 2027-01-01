/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeComparabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# STEINER TREE IN GRAPHS (unit weights) on comparability graphs belongs to NP

This module proves `steinerTreeComparability_mem_NP`, establishing that
`steinerTreeComparabilityDec` belongs to `Cslib.Complexity.NP`. The verifier and proof are derived
here.

A certificate of an instance `(n, E, R, K)` is a pair `(A, T)`: the list `A` of the arcs `(u, v)` of
a transitive orientation of the graph, and a list `T` of edges that connect the terminals. The
verifier computes the vertices that the edges of `T` connect to the first terminal.

## References

- [Garey and Johnson, *Computers and Intractability* (problem ND12)][garey1979computers]
  (not read; unverified): cited for problem `[ND12]` STEINER TREE IN GRAPHS and its equal-weight
  bipartite comment.
- [D. S. Johnson, *The NP-completeness column: an ongoing guide*][johnson1985np]
  (not read; unverified): cited for Table 1 listing unweighted STEINER TREE IN GRAPHS as
  NP-complete for comparability graphs.
- [H. Müller and A. Brandstädt, *The NP-completeness of Steiner tree and dominating set for chordal
  bipartite graphs*][muller1987steiner] (not read; unverified): cited for NP-completeness on
  chordal bipartite graphs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeComparability

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_sublist)
open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

/-- The arcs of a transitive orientation and a list of edges that connect the terminals. -/
private abbrev Certificate := List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)

/-! ### The verifier -/

/-- The pairs `(u, v)` and `(v, u)` of the edges `(u, v, w)` of `T`. -/
private def arcs (T : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  (T.map fun e => (e.1, e.2.1)) ++ T.map fun e => (e.2.1, e.1)

/-- The vertex `r` and the neighbors in `T` of the vertices in `S`. -/
private def step (T : List (ℕ × ℕ × ℕ)) (r : ℕ) (S : List ℕ) : List ℕ :=
  r :: ((arcs T).filter fun p => p.1 ∈ S).map Prod.snd

/-- The ends of the walks along edges of `T` from `r` with at most as many steps as `T` has
entries. -/
private def reach (T : List (ℕ × ℕ × ℕ)) (r : ℕ) : List ℕ := (step T r)^[T.length] [r]

/-- The check of a certificate `(A, T)` against an instance. Only the edges of the instance that
are listed in `T` count. -/
private def verify (z : SteinerTreeInstance × Certificate) : Bool :=
  let E := z.1.2.1
  let R := z.1.2.2.1
  let T := E.filter fun e => decide (e ∈ z.2.2)
  decide (E.dedup = E) &&
    E.all (fun e => decide (e.1 < z.1.1 ∧ e.2.1 < z.1.1) && !decide (e.1 = e.2.1) &&
      decide (e.2.2 = 1)) &&
    E.all (fun e => E.all fun f =>
      !(decide (e.1 = f.1 ∧ e.2.1 = f.2.1) || decide (e.1 = f.2.1 ∧ e.2.1 = f.1)) ||
        decide (e = f)) &&
    decide (R.dedup = R) && R.all (fun t => decide (t < z.1.1)) &&
    decide (0 < z.1.1 ∧ 0 < z.1.2.2.2) &&
    z.2.1.all (fun p => decide (p ∈ arcs E)) &&
    (arcs E).all (fun p => decide (p ∈ z.2.1) || decide ((p.2, p.1) ∈ z.2.1)) &&
    z.2.1.all (fun p => z.2.1.all fun q => !decide (p.2 = q.1) || decide ((p.1, q.2) ∈ z.2.1)) &&
    decide ((T.map fun e => e.2.2).sum ≤ z.1.2.2.2) &&
    R.all fun t => decide (t ∈ reach T (R.headD 0))

/-- The verifier accepts `(A, T)` exactly when the instance is a well-formed STEINER TREE instance
with unit weights, at least one vertex and a positive budget; `A` consists of arcs of the instance,
contains every edge in at least one direction and is transitive; and the edges of the instance that
are listed in `T` have total weight at most the budget and lead from the first terminal to every
terminal, in the sense of `reach`. -/
private theorem verify_iff {i : SteinerTreeInstance} {A : List (ℕ × ℕ)} {T : List (ℕ × ℕ × ℕ)} :
    verify (i, A, T) = true ↔ SteinerTree.WellFormed i ∧ (∀ e ∈ i.2.1, e.2.2 = 1) ∧
      (0 < i.1 ∧ 0 < i.2.2.2) ∧ (∀ p ∈ A, p ∈ arcs i.2.1) ∧
      (∀ p ∈ arcs i.2.1, p ∈ A ∨ (p.2, p.1) ∈ A) ∧
      (∀ p ∈ A, ∀ q ∈ A, p.2 = q.1 → (p.1, q.2) ∈ A) ∧
      ((i.2.1.filter (· ∈ T)).map fun e => e.2.2).sum ≤ i.2.2.2 ∧
      ∀ t ∈ i.2.2.1, t ∈ reach (i.2.1.filter (· ∈ T)) (i.2.2.1.headD 0) := by
  simp only [verify, SteinerTree.WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.dedup_eq_self, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not, and_assoc, ← not_or, ← imp_iff_not_or]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨h₁, fun e he => by have := h₂ e he; omega, h₃, h₄, h₅, fun e he => (h₂ e he).2.2.2, h₆⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨h₁, fun e he => by have := h₂ e he; have := h₆ e he; omega, h₃, h₄, h₅, h₇⟩

/-! ### Polynomial time -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-- If `T` is a raw polynomial-time map to lists of edges, then so is `a ↦ arcs (T a)`. -/
@[local fun_prop]
private theorem polyArcs {α : Type} [BitstringEncoding α] {T : α → List (ℕ × ℕ × ℕ)}
    (hT : PolyRaw T) : PolyRaw fun a => arcs (T a) := by
  unfold arcs
  fun_prop

/-- If `T` and `r` are raw polynomial-time maps to lists of edges and to vertices, then so is
`a ↦ reach (T a) (r a)`: every iterate is a sublist of `r a` followed by the ends of the arcs. -/
@[local fun_prop]
private theorem polyReach {α : Type} [BitstringEncoding α] {T : α → List (ℕ × ℕ × ℕ)} {r : α → ℕ}
    (hT : PolyRaw T) (hr : PolyRaw r) : PolyRaw fun a => reach (T a) (r a) := by
  obtain ⟨q, hq⟩ := PolyRaw.length_bound (f := fun a => r a :: (arcs (T a)).map Prod.snd)
    (by fun_prop)
  refine PolyRaw.iterate_ctx (by fun_prop) hT (by unfold step; fun_prop) q fun a t _ =>
    (length_bitEncode_sublist ?_).trans (hq a)
  cases t with
  | zero => simp
  | succ t =>
    rw [Function.iterate_succ_apply']
    exact (List.filter_sublist.map _).cons_cons _

private theorem polyVerify : PolyRaw verify := by
  unfold verify
  fun_prop

/-! ### Walks along the edges of a list -/

/-- If no edge in `T` is a loop, then two vertices are adjacent in the graph of `T` exactly when
they form an arc of `T`. -/
private theorem adj_iff {i : SteinerTreeInstance} {T : List (ℕ × ℕ × ℕ)}
    (hT : ∀ e ∈ T, e.1 ≠ e.2.1) (u v : Fin i.1) :
    (SteinerTree.Graph i T).Adj u v ↔ (u.val, v.val) ∈ arcs T := by
  have h : (SteinerTree.Graph i T).Adj u v ↔ u ≠ v ∧ (u.val, v.val) ∈ arcs T := by
    simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, arcs, and_comm]
  refine h.trans (and_iff_right_of_imp ?_)
  rintro h rfl
  simp only [arcs, List.mem_append, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨e, he, h₁, h₂⟩ | ⟨e, he, h₁, h₂⟩ := h
  · exact hT e he (h₁.trans h₂.symm)
  · exact hT e he (h₂.trans h₁.symm)

/-- If the ends of the edges in `T` are less than `n`, then so are the ends of its arcs. -/
private theorem lt_of_mem_arcs {n : ℕ} {T : List (ℕ × ℕ × ℕ)}
    (hT : ∀ e ∈ T, e.1 < n ∧ e.2.1 < n) {p : ℕ × ℕ} (hp : p ∈ arcs T) : p.1 < n ∧ p.2 < n := by
  simp only [arcs, List.mem_append, List.mem_map] at hp
  obtain ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ := hp
  · exact hT e he
  · exact (hT e he).symm

/-- If the edges in `T` are not loops and have ends below the number of vertices, then every vertex
in an iterate of `step T r` from `[r]` is reachable from the vertex `r` in the graph of `T`. -/
private theorem reachable_of_mem {i : SteinerTreeInstance} {T : List (ℕ × ℕ × ℕ)}
    (hT : ∀ e ∈ T, e.1 ≠ e.2.1) (hlt : ∀ e ∈ T, e.1 < i.1 ∧ e.2.1 < i.1) (r : Fin i.1) (k : ℕ) :
    ∀ v : Fin i.1, v.val ∈ (step T r)^[k] [r.val] → (SteinerTree.Graph i T).Reachable r v := by
  induction k with
  | zero => intro v hv; rw [Fin.ext (List.mem_singleton.1 hv)]
  | succ k ih =>
    intro v hv
    rw [Function.iterate_succ_apply', step, List.mem_cons, List.mem_map] at hv
    obtain hv | ⟨⟨u, w⟩, hp, hv⟩ := hv
    · rw [Fin.ext hv]
    · obtain rfl : v.val = w := hv.symm
      obtain ⟨hp, hu⟩ := List.mem_filter.1 hp
      exact (ih ⟨u, (lt_of_mem_arcs hlt hp).1⟩ (of_decide_eq_true hu)).trans
        ((adj_iff hT _ _).2 hp).reachable

/-- If no edge in `T` is a loop, then the start of a walk to `r` with at most `k` steps in the graph
of `T` belongs to the iterate `k` of `step T r` from `[r]`. -/
private theorem mem_of_walk {i : SteinerTreeInstance} {T : List (ℕ × ℕ × ℕ)}
    (hT : ∀ e ∈ T, e.1 ≠ e.2.1) {v r : Fin i.1} (p : (SteinerTree.Graph i T).Walk v r) :
    ∀ k, p.length ≤ k → v.val ∈ (step T r)^[k] [r.val] := by
  induction p with
  | nil => rintro (_ | k) - <;> simp [Function.iterate_succ_apply', step]
  | @cons v u r h p ih =>
    rintro (_ | k) hk
    · simp at hk
    · rw [Function.iterate_succ_apply', step, List.mem_cons, List.mem_map]
      exact .inr ⟨(u.val, v.val), List.mem_filter.2 ⟨(adj_iff hT _ _).1 h.symm,
        decide_eq_true (ih k (by simpa using hk))⟩, rfl⟩

/-- If no edge in `T` is a loop, then `reach T r` contains every vertex from which `r` is reachable
in the graph of `T`: the edges of a path are distinct, so it has at most `T.length` steps. -/
private theorem mem_reach {i : SteinerTreeInstance} {T : List (ℕ × ℕ × ℕ)}
    (hT : ∀ e ∈ T, e.1 ≠ e.2.1) {v r : Fin i.1} (h : (SteinerTree.Graph i T).Reachable v r) :
    v.val ∈ reach T r := by
  classical
  obtain ⟨p, hp⟩ := h.exists_isPath
  refine mem_of_walk hT p _ ?_
  have hsub : p.edges.map (Sym2.map Fin.val) ⊆ T.map fun e => s(e.1, e.2.1) := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
    have h := p.edges_subset_edgeSet he
    induction e with | _ u v
    have h := (adj_iff hT u v).1 h
    simp only [arcs, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨e, he, h₁, h₂⟩ | ⟨e, he, h₁, h₂⟩ := h <;>
      exact List.mem_map.2 ⟨e, he, by simp [h₁, h₂]⟩
  simpa using ((hp.isTrail.edges_nodup.map (Sym2.map.injective Fin.val_injective)).subperm
    hsub).length_le

/-! ### Soundness and completeness -/

/-- An instance with an accepted certificate is a well-formed yes-instance. -/
private theorem sound (i : SteinerTreeInstance) (c : Certificate) (h : verify (i, c) = true) :
    WellFormed i ∧ SteinerTreeFeasible i := by
  obtain ⟨hw, h₁, h₀, hA, hE, htr, hB, hR⟩ := verify_iff.1 h
  have hne : ∀ e ∈ i.2.1, e.1 ≠ e.2.1 := fun e he => (hw.2.1 e he).2.2.1
  have hsub : (i.2.1.filter (· ∈ c.2)).Sublist i.2.1 := List.filter_sublist
  refine ⟨⟨hw, h₁, ⟨fun u v => (u.val, v.val) ∈ c.1, { irrefl := ?_, trans := ?_ }, ?_⟩, h₀⟩,
    _, hsub, hB, hw.2.2.2.2, ?_⟩
  · exact fun u hu => ((adj_iff hne u u).2 (hA _ hu)).ne rfl
  · exact fun u v w huv hvw => htr _ huv _ hvw rfl
  · refine fun u v => (adj_iff hne u v).trans ⟨hE _, ?_⟩
    rintro (h | h)
    · exact hA _ h
    · exact (adj_iff hne u v).1 ((adj_iff hne v u).2 (hA _ h)).symm
  · intro a ha ha' b hb hb'
    cases hr : i.2.2.1 with
    | nil => simp [hr] at ha
    | cons r R =>
      have key (t : ℕ) (ht : t ∈ i.2.2.1) (ht' : t < i.1) :
          (SteinerTree.Graph i (i.2.1.filter (· ∈ c.2))).Reachable
            ⟨r, hw.2.2.2.2 r (by simp [hr])⟩ ⟨t, ht'⟩ :=
        reachable_of_mem (fun e he => hne e (hsub.subset he)) (fun e he =>
          (hw.2.1 e (hsub.subset he)).imp_right And.left) _ _ _ (by simpa [hr, reach] using hR t ht)
      exact (key a ha ha').symm.trans (key b hb hb')

/-- A well-formed yes-instance has an accepted certificate `(A, T)` in which `A` is a sublist of
the arcs and `T` a sublist of the edges of the instance. -/
private theorem complete (i : SteinerTreeInstance) (h : WellFormed i ∧ SteinerTreeFeasible i) :
    ∃ c : Certificate, verify (i, c) = true ∧ c.1.Sublist (arcs i.2.1) ∧ c.2.Sublist i.2.1 := by
  classical
  obtain ⟨⟨hw, h₁, ⟨r, hr, hadj⟩, h₀⟩, T, hsub, hB, -, hT⟩ := h
  have hne : ∀ e ∈ i.2.1, e.1 ≠ e.2.1 := fun e he => (hw.2.1 e he).2.2.1
  have hlt {p : ℕ × ℕ} (hp : p ∈ arcs i.2.1) : p.1 < i.1 ∧ p.2 < i.1 :=
    lt_of_mem_arcs (fun e he => (hw.2.1 e he).imp_right And.left) hp
  let A := (arcs i.2.1).filter fun p => ∃ (h : p.1 < i.1) (h' : p.2 < i.1), r ⟨p.1, h⟩ ⟨p.2, h'⟩
  have hA : A.Sublist (arcs i.2.1) := List.filter_sublist
  have mem_A (u v : Fin i.1) : (u.val, v.val) ∈ A ↔ r u v := by
    simp only [A, List.mem_filter, ← adj_iff hne u v, hadj u v, decide_eq_true_eq]
    exact ⟨fun h => h.2.2.2, fun h => ⟨.inl h, u.2, v.2, h⟩⟩
  -- The entries of `T` are distinct, so they are exactly the edges listed in `T`.
  have hTe : i.2.1.filter (· ∈ T) = T := by
    have h : T.Sublist (i.2.1.filter (· ∈ T)) := by
      simpa [List.filter_eq_self.2] using hsub.filter (· ∈ T)
    exact (h.eq_of_length_le ((hw.1.filter _).subperm fun e he => by
      simpa using (List.mem_filter.1 he).2).length_le).symm
  refine ⟨(A, T), verify_iff.2 ⟨hw, h₁, h₀, fun p hp => hA.subset hp, fun p hp => ?_, ?_,
    by rwa [hTe], ?_⟩, hA, hsub⟩
  · obtain ⟨h, h'⟩ := hlt hp
    exact ((hadj _ _).1 ((adj_iff hne ⟨p.1, h⟩ ⟨p.2, h'⟩).2 hp)).imp (mem_A _ _).2 (mem_A _ _).2
  · rintro ⟨u, v⟩ hp ⟨_, w⟩ hq rfl
    obtain ⟨hu, hv⟩ := hlt (hA.subset hp)
    have hw := (hlt (hA.subset hq)).2
    exact (mem_A ⟨u, hu⟩ ⟨w, hw⟩).2 (hr.trans _ _ _ ((mem_A ⟨u, hu⟩ ⟨v, hv⟩).1 hp)
      ((mem_A ⟨v, hv⟩ ⟨w, hw⟩).1 hq))
  · rw [hTe]
    cases hR : i.2.2.1 with
    | nil => simp
    | cons a R =>
      intro t ht
      rw [← hR] at ht
      have ha : a ∈ i.2.2.1 := by simp [hR]
      exact mem_reach (fun e he => hne e (hsub.subset he))
        (hT t ht (hw.2.2.2.2 t ht) a ha (hw.2.2.2.2 a ha))

/-- **STEINER TREE IN GRAPHS (unit weights) on comparability graphs belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem steinerTreeComparability_mem_NP :
    steinerTreeComparabilityDec ∈ Cslib.Complexity.NP := by
  -- The certificate that `complete` builds has lists that are sublists of the arcs and the edges
  -- of the instance, which bounds its length.
  obtain ⟨q, hq⟩ := PolyRaw.length_bound
    (f := fun i : SteinerTreeInstance => (arcs i.2.1, i.2.1)) (by fun_prop)
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  have hc₂ := polyCanonical_prod hc hc
  have hd₂ := polyDecodable_prod hd hd
  have hcE := polyCanonical_list (polyCanonical_prod hc hc₂)
  have hdE := polyDecodable_list (polyDecodable_prod hd hd₂)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod hc (polyCanonical_prod hcE (polyCanonical_prod (polyCanonical_list hc) hc)))
    (polyDecodable_prod hd (polyDecodable_prod hdE (polyDecodable_prod (polyDecodable_list hd) hd)))
    (polyCanonical_prod (polyCanonical_list hc₂) hcE)
    (polyDecodable_prod (polyDecodable_list hd₂) hdE)
    (P := fun i => WellFormed i ∧ SteinerTreeFeasible i) (fun x => ?_) polyVerify sound q
    fun i hi => ?_
  · unfold steinerTreeComparabilityDec
    cases bitDecode (α := SteinerTreeInstance) x <;> simp
  · obtain ⟨c, hc, hA, hT⟩ := complete i hi
    refine ⟨c, hc, le_trans ?_ (hq i)⟩
    have hA := length_bitEncode_sublist hA
    have hT := length_bitEncode_sublist hT
    rw [length_bitEncode_prod, length_bitEncode_prod]
    dsimp only
    omega

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeComparability
