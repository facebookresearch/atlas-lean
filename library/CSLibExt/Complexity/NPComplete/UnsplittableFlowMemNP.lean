/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnsplittableFlowDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# UNSPLITTABLE FLOW belongs to NP

The certificate gives, for each commodity, the vertices strictly between the source and the sink on
a walk. The verifier checks that the instance is well formed and that every step of every walk is an
edge, and adds up the demands of the walks that use each edge. It is a check on decoded values, and
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` turns it into membership in NP.

* Soundness: erasing the cycles of a walk gives a path that uses no other edge, so no load grows.
* Completeness: a path uses each edge at most once, so it has at most as many inner vertices as the
  edge list has entries, irrespective of the binary vertex count. For a yes-instance, the inner
  vertices of paths that meet the capacity bound, each below the vertex count, therefore form an
  accepted certificate of polynomially bounded encoded length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnsplittableFlow

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity PolyTimeKit PolynomialEncoding FrameLoop

/-! ### The check on decoded data -/

-- The pair `a` or its swap lists the ends of an entry of the edge list.
private def IsEdge (i : UnsplittableFlowInstance) (a : ℕ × ℕ) : Prop :=
  a ∈ i.2.1.map (fun e => (e.1, e.2.1)) ∨ (a.2, a.1) ∈ i.2.1.map fun e => (e.1, e.2.1)

-- The steps of the walk from `s` to `t` with the inner vertices `w`.
private def steps (s t : ℕ) (w : List ℕ) : List (ℕ × ℕ) := (s :: (w ++ [t])).zip (w ++ [t])

-- The steps of the walk that the certificate `c` gives commodity `k`: entry `k` lists the inner
-- vertices, and a missing entry is read as `[]`.
private def route (i : UnsplittableFlowInstance) (c : List (List ℕ)) (k : ℕ) : List (ℕ × ℕ) :=
  steps i.2.2.1 (i.2.2.2.1.getD k (0, 0)).1 (c.getD k [])

-- The instance is well formed, every step of every walk is an edge, and the demands of the walks
-- that use an edge, in either direction, add up to at most `K` times its capacity.
private def Accept (i : UnsplittableFlowInstance) (c : List (List ℕ)) : Prop :=
  WellFormed i ∧ (∀ k ∈ List.range i.2.2.2.1.length, ∀ a ∈ route i c k, IsEdge i a) ∧
    ∀ e ∈ i.2.1, ((List.range i.2.2.2.1.length).map fun k =>
      if (e.1, e.2.1) ∈ route i c k || (e.2.1, e.1) ∈ route i c k then
        (i.2.2.2.1.getD k (0, 0)).2 else 0).sum ≤ i.2.2.2.2 * e.2.2

open Classical in
attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.listSum in
private theorem polyRaw_accept :
    PolyRaw fun z : UnsplittableFlowInstance × List (List ℕ) => decide (Accept z.1 z.2) := by
  simp only [Accept, WellFormed, IsEdge, route, steps, ne_eq, ← List.dedup_eq_self,
    ↓List.decide_forall_mem, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-! ### Walks and their steps -/

variable {i : UnsplittableFlowInstance}

-- The unordered pair of the two entries of `a`.
private def link (a : ℕ × ℕ) : Sym2 ℕ := s(a.1, a.2)

private theorem link_mem_iff {l : List (ℕ × ℕ)} {a : ℕ × ℕ} :
    link a ∈ l.map link ↔ a ∈ l ∨ (a.2, a.1) ∈ l := by
  simp only [link, List.mem_map, Sym2.eq_iff, Prod.exists]
  grind

-- In a well-formed instance, if every step from `u` to `v` through the vertices `w` is an edge,
-- then some walk from `u` to `v` has exactly these steps as its edges.
private theorem walk_of_steps (hw : WellFormed i) {u v : Fin i.1} {w : List ℕ}
    (h : ∀ a ∈ steps u v w, IsEdge i a) :
    ∃ p : (Graph i).Walk u v, p.edges.map (Sym2.map Fin.val) = (steps u v w).map link := by
  have adj (u : Fin i.1) (b : ℕ) (h : IsEdge i (u, b)) :
      ∃ hb : b < i.1, (Graph i).Adj u ⟨b, hb⟩ := by
    have hb : u.val ≠ b ∧ b < i.1 := by
      rcases h with h | h <;> obtain ⟨e, he, h⟩ := List.mem_map.mp h <;>
        have := hw.1.2 e he <;> simp only [Prod.mk.injEq] at h <;> omega
    exact ⟨hb.2, Fin.val_ne_iff.mp hb.1, h⟩
  induction w generalizing u with
  | nil => exact ⟨.cons (adj u v (h (u, v) (List.mem_singleton_self _))).2 .nil, rfl⟩
  | cons x w ih =>
    obtain ⟨hx, hs⟩ := adj u x (h (u, x) List.mem_cons_self)
    obtain ⟨p, hp⟩ := ih (u := ⟨x, hx⟩) fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨.cons hs p, by rw [SimpleGraph.Walk.edges_cons, List.map_cons, hp]; rfl⟩

-- A path between distinct vertices `u` and `v` has a list `w` of inner vertices whose steps are the
-- edges of the path. These steps are edges of the edge list, each inner vertex is below the vertex
-- count, and `w` is at most as long as the edge list.
private theorem steps_of_path {u v : Fin i.1} (p : (Graph i).Path u v) (huv : u ≠ v) :
    ∃ w : List ℕ, p.1.edges.map (Sym2.map Fin.val) = (steps u v w).map link ∧
      (∀ a ∈ steps u v w, IsEdge i a) ∧ (∀ x ∈ w, x < i.1) ∧ w.length ≤ i.2.1.length := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨w, hs⟩ : ∃ w, p.support = u :: (w ++ [v]) := by
    cases p with
    | nil => exact absurd rfl huv
    | cons h q =>
      refine ⟨q.support.dropLast, congrArg (u :: ·) ?_⟩
      conv_lhs => rw [← List.dropLast_append_getLast q.support_ne_nil, q.getLast_support]
  have he : p.edges.map (Sym2.map Fin.val) = (steps u v (w.map Fin.val)).map link := by
    have : steps u v (w.map Fin.val) =
        ((u :: (w ++ [v])).zip (w ++ [v])).map (Prod.map Fin.val Fin.val) := by
      simp [steps, ← List.zip_map]
    rw [this, List.map_map, List.map_zip_eq_zipWith, p.edges_eq_zipWith_support, hs,
      List.map_zipWith]
    rfl
  have hsub : p.edges.map (Sym2.map Fin.val) ⊆ (i.2.1.map fun e => (e.1, e.2.1)).map link := by
    intro x hx
    obtain ⟨⟨a, b⟩, hq, rfl⟩ := List.mem_map.mp hx
    exact link_mem_iff.mpr (p.adj_of_mem_edges hq).2
  refine ⟨w.map Fin.val, he, fun a ha => link_mem_iff.mp (hsub (he ▸ List.mem_map_of_mem ha)),
    by simp, ?_⟩
  have hle := (hp.isTrail.edges_nodup.map
    (Sym2.map.injective Fin.val_injective)).length_le_of_subset hsub
  have hlen := congrArg List.length hs
  simp only [List.length_map, SimpleGraph.Walk.length_edges, SimpleGraph.Walk.length_support,
    List.length_cons, List.length_append, List.length_nil] at hle hlen ⊢
  omega

/-! ### Soundness and completeness -/

-- An instance with an accepted certificate is well formed and feasible.
private theorem sound {c : List (List ℕ)} (h : Accept i c) :
    WellFormed i ∧ UnsplittableFlowFeasible i := by
  classical
  obtain ⟨hw, hr, hb⟩ := h
  refine ⟨hw, fun hs ht => ?_⟩
  have hget (k : Fin i.2.2.2.1.length) : i.2.2.2.1.getD k (0, 0) = i.2.2.2.1.get k :=
    List.getD_eq_getElem _ _ k.2
  have reach (k : Fin i.2.2.2.1.length) :
      ∃ p : (Graph i).Path ⟨i.2.2.1, hs⟩ ⟨(i.2.2.2.1.get k).1, ht k⟩,
        p.1.edges.map (Sym2.map Fin.val) ⊆ (route i c k).map link := by
    have h := hr k (List.mem_range.mpr k.2)
    rw [route, hget] at h ⊢
    obtain ⟨p, hp⟩ := walk_of_steps hw (u := ⟨i.2.2.1, hs⟩) (v := ⟨_, ht k⟩) h
    exact ⟨p.toPath, hp ▸ List.map_subset _ p.edges_toPath_subset_edges⟩
  choose paths hpaths using reach
  refine ⟨paths, fun e he => le_trans ?_ (hb e he)⟩
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum fun k _ => ?_).trans_eq (Finset.sum_range _).symm
  rw [hget]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (link_mem_iff (a := (e.1, e.2.1)).mp (hpaths k h₁)) h₂
  all_goals exact Nat.zero_le _

-- A yes-instance with an encoding of length `n` has an accepted certificate with an encoding of
-- length at most `n (2 n (2 n + 1) + 1)`.
private theorem complete (h : WellFormed i ∧ UnsplittableFlowFeasible i) :
    ∃ c, Accept i c ∧ (bitEncode c).length ≤ (Polynomial.X * (2 * (Polynomial.X *
      (2 * Polynomial.X + 1)) + 1)).eval (bitEncode i).length := by
  obtain ⟨hw, hf⟩ := h
  obtain ⟨paths, hcap⟩ := hf hw.2.2.1 fun k => hw.2.2.2.1 _ (List.get_mem _ k)
  choose w he hedge hlt hlen using fun k => steps_of_path (paths k) fun h =>
    hw.2.2.2.2.2.1 (List.mem_map.mpr ⟨_, List.get_mem _ k, (congrArg Fin.val h).symm⟩)
  have hroute (k : ℕ) (hk : k < i.2.2.2.1.length) : route i (List.ofFn w) k =
      steps i.2.2.1 (i.2.2.2.1.get ⟨k, hk⟩).1 (w ⟨k, hk⟩) := by
    simp [route, hk]
  refine ⟨List.ofFn w, ⟨hw, fun k hk => ?_, fun e h => ?_⟩, ?_⟩
  · rw [hroute k (List.mem_range.mp hk)]
    exact hedge _
  · refine Eq.trans_le ?_ (hcap e h)
    rw [Finset.sum_filter]
    refine (Finset.sum_range _).trans (Finset.sum_congr rfl fun k _ => ?_)
    simp only [he, hroute k k.2, Bool.or_eq_true, decide_eq_true_eq]
    exact if_congr (link_mem_iff (a := (e.1, e.2.1))).symm (by simp) rfl
  · have hN := length_le_length_bitEncode i.2.1
    have hT := length_le_length_bitEncode i.2.2.2.1
    have hn : i.1.size ≤ (bitEncode i).length ∧ i.2.1.length ≤ (bitEncode i).length ∧
        i.2.2.2.1.length ≤ (bitEncode i).length := by
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    refine (length_bitEncode_list_le fun r hr => ?_).trans
      (Nat.mul_le_mul_right _ (List.length_ofFn.trans_le hn.2.2))
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    exact (length_bitEncode_list_le fun x hx => (BinaryNatEncoding.length_bitEncode x).trans_le
      ((Nat.size_le_size (hlt k x hx).le).trans hn.1)).trans
        (Nat.mul_le_mul_right _ ((hlen k).trans hn.2.1))

/-- **UNSPLITTABLE FLOW belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem unsplittableFlow_mem_NP :
    unsplittableFlowDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ UnsplittableFlowFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cp))
      (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp) cn))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dp))
      (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) dn))))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (fun x => ?_) polyRaw_accept (fun _ _ h => sound (of_decide_eq_true h)) _
    fun _ h => (complete h).imp fun _ hc => ⟨decide_eq_true hc.1, hc.2⟩
  cases hx : bitDecode (α := UnsplittableFlowInstance) x <;> simp [unsplittableFlowDec, hx]

end MetaMathlibExt.Complexity.NPComplete.UnsplittableFlow
