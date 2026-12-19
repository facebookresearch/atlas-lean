/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartiteDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# INTERVAL EDGE-COLORABILITY OF BIPARTITE GRAPHS belongs to NP

This module proves `intervalEdgeColorabilityBipartite_mem_NP`.

A certificate for an instance `(n, E)` is a triple `(B, L, R)`:

* `B` is a certificate of the GRAPH COLORING verifier `GraphColoring.Verification.gcCheck` for
  the instance `(n, E, 2)`; it shows that the edge list is simple and the graph is bipartite;
* `L` lists, for the `j`-th edge `(u, v)` of `E`, a record `(u, v, c)` with the color `c` of the
  edge;
* `R` lists pairs `(k, s)` whose first entries strictly increase and are below the length `t` of
  `R`, so that they are exactly the colors `0, …, t - 1`.

The verifier asks that the records follow `E`, that `R` is nonempty, that every color is below
`t` and every `k` of `R` is the color of some record, that two records sharing an endpoint with
the same color are the same edge, and that for any two records `l`, `m` sharing an endpoint `w`
and any `k` of `R` strictly between their colors some record at `w` has color `k`.

Each check is a loop over the frames of the raw input and certificate, built from the
polynomial-time loops of `Cslib.Complexity.PolynomialEncoding.FrameLoop`. Every color is used by
an edge, so `t ≤ |E|` and the certificate is short.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartite

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded data -/

/-- A list of naturals that strictly increases. -/
private def Asc : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => a < b ∧ Asc (b :: l)

private theorem asc_pairwise : ∀ l : List ℕ, Asc l → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    have ih := asc_pairwise (b :: l) h.2
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

private theorem pairwise_asc : ∀ l : List ℕ, l.Pairwise (· < ·) → Asc l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: l, h => ⟨List.rel_of_pairwise_cons h (List.mem_cons_self ..),
      pairwise_asc (b :: l) h.of_cons⟩

/-- The record `l = (u, v, c)` has the endpoint `w`. -/
private def incB (l : ℕ × ℕ × ℕ) (w : ℕ) : Bool := decide (l.1 = w) || decide (l.2.1 = w)

/-- Some record of `L` has the endpoint `w` and the color `k`. -/
private def hasB (L : List (ℕ × ℕ × ℕ)) (w k : ℕ) : Bool :=
  L.any fun q => incB q w && decide (q.2.2 = k)

/-- Two records sharing an endpoint with the same color are the same edge. -/
private def propB (l m : ℕ × ℕ × ℕ) : Bool :=
  !((incB m l.1 || incB m l.2.1) && decide (l.2.2 = m.2.2)) ||
    (decide (l.1 = m.1) && decide (l.2.1 = m.2.1))

/-- If `k.1` lies strictly between the colors of `l` and `m`, then at each endpoint of `l` that
`m` shares some record has the color `k.1`. -/
private def intB (L : List (ℕ × ℕ × ℕ)) (l m : ℕ × ℕ × ℕ) (k : ℕ × ℕ) : Bool :=
  !(decide (l.2.2 < k.1) && decide (k.1 < m.2.2)) ||
    ((!incB m l.1 || hasB L l.1 k.1) && (!incB m l.2.1 || hasB L l.2.1 k.1))

private theorem incB_iff (l : ℕ × ℕ × ℕ) (w : ℕ) : incB l w = true ↔ l.1 = w ∨ l.2.1 = w := by
  simp only [incB, Bool.or_eq_true, decide_eq_true_eq]

private theorem hasB_iff (L : List (ℕ × ℕ × ℕ)) (w k : ℕ) :
    hasB L w k = true ↔ ∃ q ∈ L, (q.1 = w ∨ q.2.1 = w) ∧ q.2.2 = k := by
  simp only [hasB, List.any_eq_true, Bool.and_eq_true, incB_iff, decide_eq_true_eq]

private theorem propB_iff (l m : ℕ × ℕ × ℕ) : propB l m = true ↔
    ((m.1 = l.1 ∨ m.2.1 = l.1) ∨ (m.1 = l.2.1 ∨ m.2.1 = l.2.1)) → l.2.2 = m.2.2 →
      l.1 = m.1 ∧ l.2.1 = m.2.1 := by
  simp only [propB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, decide_eq_true_eq, incB_iff]
  tauto

private theorem intB_iff (L : List (ℕ × ℕ × ℕ)) (l m : ℕ × ℕ × ℕ) (k : ℕ × ℕ) :
    intB L l m k = true ↔ l.2.2 < k.1 → k.1 < m.2.2 →
      ((m.1 = l.1 ∨ m.2.1 = l.1) → ∃ q ∈ L, (q.1 = l.1 ∨ q.2.1 = l.1) ∧ q.2.2 = k.1) ∧
      ((m.1 = l.2.1 ∨ m.2.1 = l.2.1) →
        ∃ q ∈ L, (q.1 = l.2.1 ∨ q.2.1 = l.2.1) ∧ q.2.2 = k.1) := by
  simp only [intB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, decide_eq_true_eq, incB_iff, hasB_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩) hlo hhi
    · exact absurd ⟨hlo, hhi⟩ h
    · exact ⟨fun hs => h1.resolve_left (not_not.2 hs), fun hs => h2.resolve_left (not_not.2 hs)⟩
  · intro h
    by_cases hc : l.2.2 < k.1 ∧ k.1 < m.2.2
    · right
      obtain ⟨H1, H2⟩ := h hc.1 hc.2
      exact ⟨(em _).elim (fun hs => Or.inr (H1 hs)) Or.inl,
        (em _).elim (fun hs => Or.inr (H2 hs)) Or.inl⟩
    · exact Or.inl hc

private theorem zip_edges : ∀ (L : List (ℕ × ℕ × ℕ)) (E : List (ℕ × ℕ)),
    (decide (L.length = E.length) &&
      (L.zip E).all fun p => decide (p.1.1 = p.2.1) && decide (p.1.2.1 = p.2.2)) = true ↔
      L.map (fun l => (l.1, l.2.1)) = E
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | l :: L, e :: E => by
    have ih := zip_edges L E
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ih
    simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.cons.injEq, Prod.ext_iff]
    rw [← ih]
    tauto

/-! ### The graph -/

private theorem graph_adj {n : ℕ} {E : List (ℕ × ℕ)} (u v : Fin n) :
    (Graph (n, E)).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ E ∨ ((v : ℕ), (u : ℕ)) ∈ E) := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

/-- An edge as an unordered pair of naturals. -/
private def ends {n : ℕ} {E : List (ℕ × ℕ)} (e : (Graph (n, E)).edgeSet) : Sym2 ℕ :=
  Sym2.map Fin.val e.1

private theorem ends_inj {n : ℕ} {E : List (ℕ × ℕ)} {e f : (Graph (n, E)).edgeSet}
    (h : ends e = ends f) : e = f :=
  Subtype.ext (Sym2.map.injective Fin.val_injective h)

private theorem mem_ends {n : ℕ} {E : List (ℕ × ℕ)} (e : (Graph (n, E)).edgeSet) {a b : ℕ}
    (h : ends e = s(a, b)) (v : Fin n) : v ∈ e.1 ↔ (v.val = a ∨ v.val = b) := by
  have key : v ∈ e.1 ↔ v.val ∈ ends e := by
    unfold ends
    rw [Sym2.mem_map]
    constructor
    · intro hv
      exact ⟨v, hv, rfl⟩
    · rintro ⟨w, hw, hwv⟩
      rwa [← Fin.ext hwv]
  rw [key, h, Sym2.mem_iff]

/-- Every edge comes from an entry of `E`. -/
private theorem edge_entry {n : ℕ} {E : List (ℕ × ℕ)} (e : (Graph (n, E)).edgeSet) :
    ∃ p ∈ E, ends e = s(p.1, p.2) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj : (Graph (n, E)).Adj u v := he
    obtain ⟨-, h | h⟩ := (graph_adj u v).1 hadj
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, Sym2.eq_swap⟩

/-- The edge of an entry of a well-formed edge list. -/
private def edgeOf {n : ℕ} {E : List (ℕ × ℕ)} (hwf : GraphColoring.WellFormed (n, E, 2))
    (p : ℕ × ℕ) (hp : p ∈ E) : (Graph (n, E)).edgeSet :=
  ⟨s(⟨p.1, (hwf.2 p hp).1⟩, ⟨p.2, (hwf.2 p hp).2.1⟩),
    (graph_adj _ _).2 ⟨fun h => (hwf.2 p hp).2.2.1 (congrArg Fin.val h), Or.inl hp⟩⟩

private theorem ends_edgeOf {n : ℕ} {E : List (ℕ × ℕ)} (hwf : GraphColoring.WellFormed (n, E, 2))
    (p : ℕ × ℕ) (hp : p ∈ E) : ends (edgeOf hwf p hp) = s(p.1, p.2) := rfl

/-! ### Soundness of the decoded checks -/

private theorem feasible_of_checks {n : ℕ} {E : List (ℕ × ℕ)} {L : List (ℕ × ℕ × ℕ)}
    {R : List (ℕ × ℕ)} (hwf : GraphColoring.WellFormed (n, E, 2))
    (hmap : L.map (fun l => (l.1, l.2.1)) = E) (hR : R ≠ []) (hasc : Asc (R.map Prod.fst))
    (hRlt : ∀ r ∈ R, r.1 < R.length) (hLlt : ∀ l ∈ L, l.2.2 < R.length)
    (hsur : ∀ r ∈ R, ∃ l ∈ L, l.2.2 = r.1) (hprop : ∀ l ∈ L, ∀ m ∈ L, propB l m = true)
    (hint : ∀ l ∈ L, ∀ m ∈ L, ∀ k ∈ R, intB L l m k = true) :
    IntervalEdgeColorabilityBipartiteFeasible (n, E) := by
  classical
  set t := R.length with ht_def
  have ht : 0 < t := List.length_pos_iff.2 hR
  have hcov : ∀ k < t, ∃ r ∈ R, r.1 = k := by
    have hnd : (R.map Prod.fst).Nodup := (asc_pairwise _ hasc).imp ne_of_lt
    have sub : (R.map Prod.fst).toFinset ⊆ Finset.range t := by
      intro k hk
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk)
      exact Finset.mem_range.2 (hRlt r hr)
    have eq : (R.map Prod.fst).toFinset = Finset.range t :=
      Finset.eq_of_subset_of_card_le sub (by
        rw [Finset.card_range, List.toFinset_card_of_nodup hnd, List.length_map])
    intro k hk
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (eq ▸ Finset.mem_range.2 hk))
    exact ⟨r, hr, rfl⟩
  have hmemE : ∀ l ∈ L, (l.1, l.2.1) ∈ E := fun l hl => hmap ▸ List.mem_map_of_mem hl
  have huniq : ∀ l ∈ L, ∀ l' ∈ L,
      (l'.1 = l.1 ∧ l'.2.1 = l.2.1) ∨ (l'.1 = l.2.1 ∧ l'.2.1 = l.1) → l' = l := by
    intro l hl l' hl' h
    rcases h with h | h
    · have hnd : (L.map fun l => (l.1, l.2.1)).Nodup := hmap ▸ hwf.1
      exact List.inj_on_of_nodup_map hnd hl' hl (Prod.ext h.1 h.2)
    · exfalso
      have h1 := hmemE l' hl'
      rw [h.1, h.2] at h1
      exact (hwf.2 _ (hmemE l hl)).2.2.2 h1
  let P : ℕ → ℕ → (ℕ × ℕ × ℕ) → Bool := fun a b l =>
    (decide (l.1 = a) && decide (l.2.1 = b)) || (decide (l.1 = b) && decide (l.2.1 = a))
  have hP : ∀ a b, P a b = P b a := by
    intro a b
    funext l
    exact Bool.or_comm _ _
  let f : ℕ → ℕ → ℕ := fun a b => ((L.find? (P a b)).map fun l => l.2.2).getD 0
  have hf : ∀ a b, f a b = f b a := fun a b => by simp only [f, hP a b]
  let g : Sym2 ℕ → ℕ := Sym2.lift ⟨f, hf⟩
  have hkey : ∀ l ∈ L, g s(l.1, l.2.1) = l.2.2 := by
    intro l hl
    change f l.1 l.2.1 = l.2.2
    cases hq : L.find? (P l.1 l.2.1) with
    | none =>
      exfalso
      have h := List.find?_eq_none.1 hq l hl
      simp [P] at h
    | some l' =>
      have h1 := List.find?_some hq
      have h2 := List.mem_of_find?_eq_some hq
      have h3 : l' = l := by
        apply huniq l hl l' h2
        simpa [P] using h1
      simp only [f, hq, Option.map_some, Option.getD_some, h3]
  have hcol : ∀ (e : (Graph (n, E)).edgeSet) (l : ℕ × ℕ × ℕ), l ∈ L →
      ends e = s(l.1, l.2.1) → g (ends e) = l.2.2 := by
    intro e l hl he
    rw [he, hkey l hl]
  have hrec : ∀ e : (Graph (n, E)).edgeSet, ∃ l ∈ L, ends e = s(l.1, l.2.1) := by
    intro e
    obtain ⟨p, hp, he⟩ := edge_entry e
    rw [← hmap] at hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hp
    exact ⟨l, hl, he⟩
  have hedge : ∀ l ∈ L, ∃ e : (Graph (n, E)).edgeSet, ends e = s(l.1, l.2.1) := by
    intro l hl
    exact ⟨edgeOf hwf _ (hmemE l hl), rfl⟩
  have hlt : ∀ e : (Graph (n, E)).edgeSet, g (ends e) < t := by
    intro e
    obtain ⟨l, hl, he⟩ := hrec e
    rw [hcol e l hl he]
    exact hLlt l hl
  let c : (Graph (n, E)).lineGraph.Coloring (Fin t) :=
    SimpleGraph.Coloring.mk (fun e => ⟨g (ends e), hlt e⟩) (by
      intro e e' hadj heq
      obtain ⟨hne, v, hv, hv'⟩ := SimpleGraph.lineGraph_adj_iff_exists.1 hadj
      obtain ⟨l, hl, he⟩ := hrec e
      obtain ⟨m, hm, hm'⟩ := hrec e'
      have hc : l.2.2 = m.2.2 := by
        have h := congrArg Fin.val heq
        dsimp only at h
        rwa [hcol e l hl he, hcol e' m hm hm'] at h
      have h1 := (mem_ends e he v).1 hv
      have h2 := (mem_ends e' hm' v).1 hv'
      have hs : (m.1 = l.1 ∨ m.2.1 = l.1) ∨ (m.1 = l.2.1 ∨ m.2.1 = l.2.1) := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
      obtain ⟨e1, e2⟩ := (propB_iff l m).1 (hprop l hl m hm) hs hc
      apply hne
      apply ends_inj
      rw [he, hm', e1, e2])
  have hc_val : ∀ e, (c e).val = g (ends e) := fun _ => rfl
  refine ⟨t, ht, c, ?_, ?_⟩
  · intro k
    obtain ⟨r, hr, hrk⟩ := hcov k.val k.isLt
    obtain ⟨l, hl, hlr⟩ := hsur r hr
    obtain ⟨e, he⟩ := hedge l hl
    refine ⟨e, Fin.ext ?_⟩
    rw [hc_val, hcol e l hl he, hlr, hrk]
  · intro v
    refine ⟨fun a ha b hb k hk => ?_⟩
    obtain ⟨e, hve, hea⟩ := ha
    obtain ⟨e', hve', heb⟩ := hb
    obtain ⟨l, hl, hle⟩ := hrec e
    obtain ⟨m, hm, hme⟩ := hrec e'
    have hla : l.2.2 = a.val := by rw [← hcol e l hl hle, ← hc_val, hea]
    have hmb : m.2.2 = b.val := by rw [← hcol e' m hm hme, ← hc_val, heb]
    rcases eq_or_lt_of_le hk.1 with hak | hak
    · exact ⟨e, hve, hea.trans hak⟩
    rcases eq_or_lt_of_le hk.2 with hkb | hkb
    · exact ⟨e', hve', heb.trans hkb.symm⟩
    obtain ⟨r, hr, hrk⟩ := hcov k.val k.isLt
    have hlo : l.2.2 < r.1 := by rw [hla, hrk]; exact hak
    have hhi : r.1 < m.2.2 := by rw [hmb, hrk]; exact hkb
    obtain ⟨H1, H2⟩ := (intB_iff L l m r).1 (hint l hl m hm r hr) hlo hhi
    have hvl := (mem_ends e hle v).1 hve
    have hvm := (mem_ends e' hme v).1 hve'
    have hq : ∃ q ∈ L, (q.1 = v.val ∨ q.2.1 = v.val) ∧ q.2.2 = r.1 := by
      rcases hvl with hvl | hvl
      · rw [hvl]
        exact H1 (hvm.imp (fun h => h.symm.trans hvl) (fun h => h.symm.trans hvl))
      · rw [hvl]
        exact H2 (hvm.imp (fun h => h.symm.trans hvl) (fun h => h.symm.trans hvl))
    obtain ⟨q, hq, hqv, hqk⟩ := hq
    obtain ⟨e'', he''⟩ := hedge q hq
    refine ⟨e'', (mem_ends e'' he'' v).2 (hqv.imp Eq.symm Eq.symm), Fin.ext ?_⟩
    rw [hc_val, hcol e'' q hq he'', hqk, hrk]

/-! ### Completeness of the decoded checks -/

private theorem checks_of_feasible {n : ℕ} {E : List (ℕ × ℕ)}
    (hwf : GraphColoring.WellFormed (n, E, 2))
    (hf : IntervalEdgeColorabilityBipartiteFeasible (n, E)) :
    ∃ (L : List (ℕ × ℕ × ℕ)) (R : List (ℕ × ℕ)), L.map (fun l => (l.1, l.2.1)) = E ∧ R ≠ [] ∧
      Asc (R.map Prod.fst) ∧ (∀ r ∈ R, r.1 < R.length) ∧ (∀ l ∈ L, l.2.2 < R.length) ∧
      (∀ r ∈ R, ∃ l ∈ L, l.2.2 = r.1) ∧ (∀ l ∈ L, ∀ m ∈ L, propB l m = true) ∧
      (∀ l ∈ L, ∀ m ∈ L, ∀ k ∈ R, intB L l m k = true) ∧
      (∀ l ∈ L, l.1 < n ∧ l.2.1 < n ∧ l.2.2 < E.length) ∧ L.length = E.length ∧
      R.length ≤ E.length ∧ (∀ r ∈ R, r.1 < E.length ∧ r.2 = 0) := by
  classical
  obtain ⟨t, ht, c, hsurj, hord⟩ := hf
  let col : ℕ × ℕ → ℕ := fun p => if hp : p ∈ E then (c (edgeOf hwf p hp)).val else 0
  have hcolE : ∀ p (hp : p ∈ E), col p = (c (edgeOf hwf p hp)).val := fun p hp => by
    simp only [col, hp, ↓reduceDIte]
  have hentry : ∀ e : (Graph (n, E)).edgeSet, ∃ p, ∃ hp : p ∈ E, e = edgeOf hwf p hp := by
    intro e
    obtain ⟨p, hp, he⟩ := edge_entry e
    exact ⟨p, hp, ends_inj (he.trans (ends_edgeOf hwf p hp).symm)⟩
  let L : List (ℕ × ℕ × ℕ) := E.map fun p => (p.1, p.2, col p)
  let R : List (ℕ × ℕ) := (List.range t).map fun k => (k, 0)
  have hmemL : ∀ l ∈ L, ∃ p, ∃ hp : p ∈ E, l = (p.1, p.2, (c (edgeOf hwf p hp)).val) := by
    intro l hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    exact ⟨p, hp, by rw [hcolE p hp]⟩
  have hinL : ∀ p (hp : p ∈ E), (p.1, p.2, (c (edgeOf hwf p hp)).val) ∈ L := by
    intro p hp
    rw [← hcolE p hp]
    exact List.mem_map_of_mem hp
  have hRlen : R.length = t := by simp [R]
  have hmemR : ∀ r ∈ R, r.1 < t ∧ r.2 = 0 := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
    exact ⟨List.mem_range.1 hk, rfl⟩
  have hsur : ∀ r ∈ R, ∃ l ∈ L, l.2.2 = r.1 := by
    intro r hr
    obtain ⟨e, he⟩ := hsurj ⟨r.1, (hmemR r hr).1⟩
    obtain ⟨p, hp, rfl⟩ := hentry e
    exact ⟨_, hinL p hp, by rw [he]⟩
  have hvmem : ∀ p (hp : p ∈ E) (v : Fin n),
      v ∈ (edgeOf hwf p hp).1 ↔ (v.val = p.1 ∨ v.val = p.2) :=
    fun p hp v => mem_ends _ (ends_edgeOf hwf p hp) v
  have hstep : ∀ p (hp : p ∈ E) p' (hp' : p' ∈ E) (w : ℕ), (w = p.1 ∨ w = p.2) →
      (w = p'.1 ∨ w = p'.2) → ∀ k, (c (edgeOf hwf p hp)).val < k →
      k < (c (edgeOf hwf p' hp')).val → ∃ q ∈ L, (q.1 = w ∨ q.2.1 = w) ∧ q.2.2 = k := by
    intro p hp p' hp' w hw hw' k hk1 hk2
    have hwn : w < n := by
      rcases hw with rfl | rfl
      · exact (hwf.2 p hp).1
      · exact (hwf.2 p hp).2.1
    let v : Fin n := ⟨w, hwn⟩
    have hkt : k < t := hk2.trans (c (edgeOf hwf p' hp')).isLt
    have hin : (⟨k, hkt⟩ : Fin t) ∈
        {k : Fin t | ∃ e : (Graph (n, E)).edgeSet, v ∈ (e : Sym2 (Fin n)) ∧ c e = k} := by
      refine (hord v).out ⟨edgeOf hwf p hp, (hvmem p hp v).2 hw, rfl⟩
        ⟨edgeOf hwf p' hp', (hvmem p' hp' v).2 hw', rfl⟩ ⟨?_, ?_⟩
      · exact Fin.le_iff_val_le_val.2 hk1.le
      · exact Fin.le_iff_val_le_val.2 hk2.le
    obtain ⟨e, hve, hek⟩ := hin
    obtain ⟨p'', hp'', rfl⟩ := hentry e
    refine ⟨_, hinL p'' hp'', ?_, by rw [hek]⟩
    have := (hvmem p'' hp'' v).1 hve
    exact this.imp Eq.symm Eq.symm
  have htE : t ≤ E.length := by
    have sub : Finset.range t ⊆ (L.map fun l => l.2.2).toFinset := by
      intro k hk
      obtain ⟨l, hl, hlk⟩ := hsur (k, 0)
        (List.mem_map.2 ⟨k, List.mem_range.2 (Finset.mem_range.1 hk), rfl⟩)
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, hlk⟩)
    have h := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    simpa [L] using h
  refine ⟨L, R, ?_, ?_, ?_, ?_, ?_, hsur, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [L, List.map_map, Function.comp_def]
  · intro h
    have := congrArg List.length h
    rw [hRlen] at this
    simp only [List.length_nil] at this
    omega
  · have h : R.map Prod.fst = List.range t := by simp [R, List.map_map, Function.comp_def]
    rw [h]
    exact pairwise_asc _ List.pairwise_lt_range
  · intro r hr
    rw [hRlen]
    exact (hmemR r hr).1
  · intro l hl
    obtain ⟨p, hp, rfl⟩ := hmemL l hl
    rw [hRlen]
    exact (c _).isLt
  · intro l hl m hm
    obtain ⟨p, hp, rfl⟩ := hmemL l hl
    obtain ⟨p', hp', rfl⟩ := hmemL m hm
    rw [propB_iff]
    dsimp only
    intro hs hc
    by_cases heq : edgeOf hwf p hp = edgeOf hwf p' hp'
    · have h := congrArg ends heq
      rw [ends_edgeOf, ends_edgeOf, Sym2.eq_iff] at h
      rcases h with h | h
      · exact h
      · exfalso
        have h1 : (p.2, p.1) ∈ E := by
          have : p' = (p.2, p.1) := Prod.ext h.2.symm h.1.symm
          rw [← this]
          exact hp'
        exact (hwf.2 p hp).2.2.2 h1
    · exfalso
      obtain ⟨w, hw, hw'⟩ : ∃ w, (w = p.1 ∨ w = p.2) ∧ (w = p'.1 ∨ w = p'.2) := by
        rcases hs with (h | h) | (h | h)
        · exact ⟨p.1, Or.inl rfl, Or.inl h.symm⟩
        · exact ⟨p.1, Or.inl rfl, Or.inr h.symm⟩
        · exact ⟨p.2, Or.inr rfl, Or.inl h.symm⟩
        · exact ⟨p.2, Or.inr rfl, Or.inr h.symm⟩
      have hwn : w < n := by
        rcases hw with rfl | rfl
        · exact (hwf.2 p hp).1
        · exact (hwf.2 p hp).2.1
      let v : Fin n := ⟨w, hwn⟩
      have hadj : (Graph (n, E)).lineGraph.Adj (edgeOf hwf p hp) (edgeOf hwf p' hp') :=
        SimpleGraph.lineGraph_adj_iff_exists.2
          ⟨heq, v, (hvmem p hp v).2 hw, (hvmem p' hp' v).2 hw'⟩
      exact c.valid hadj (Fin.ext hc)
  · intro l hl m hm k hk
    obtain ⟨p, hp, rfl⟩ := hmemL l hl
    obtain ⟨p', hp', rfl⟩ := hmemL m hm
    rw [intB_iff]
    dsimp only
    intro hk1 hk2
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · exact hstep p hp p' hp' p.1 (Or.inl rfl) (hs.imp Eq.symm Eq.symm) k.1 hk1 hk2
    · exact hstep p hp p' hp' p.2 (Or.inr rfl) (hs.imp Eq.symm Eq.symm) k.1 hk1 hk2
  · intro l hl
    obtain ⟨p, hp, rfl⟩ := hmemL l hl
    exact ⟨(hwf.2 p hp).1, (hwf.2 p hp).2.1, lt_of_lt_of_le (c _).isLt htE⟩
  · simp [L]
  · rw [hRlen]
    exact htE
  · intro r hr
    exact ⟨lt_of_lt_of_le (hmemR r hr).1 htE, (hmemR r hr).2⟩

/-! ### The raw check -/

private def natEqR (p q : List Bool) : Bool := decide (decodeNat p = decodeNat q)

private def natLtR (p q : List Bool) : Bool := decide (decodeNat p < decodeNat q)

-- The raw record `l` has the raw endpoint `w`.
private def incR (l w : List Bool) : Bool :=
  natEqR (firstFrame l) w || natEqR (firstFrame (afterFrame l)) w

-- The raw record `q` has the endpoint and color of the context `delimit w ++ k`.
private def atR (c q : List Bool) : Bool :=
  incR q (firstFrame c) && natEqR (afterFrame (afterFrame q)) (afterFrame c)

-- Some raw record of `L` has the endpoint `w` and the color `k`.
private def hasR (L w k : List Bool) : Bool := anyF atR (delimit w ++ k) L

-- The raw record `l` names the raw edge `e`.
private def edgeEqR (_ l e : List Bool) : Bool :=
  natEqR (firstFrame l) (firstFrame e) && natEqR (firstFrame (afterFrame l)) (afterFrame e)

-- The properness check on the raw records `l` and `m`.
private def propR (l m : List Bool) : Bool :=
  !((incR m (firstFrame l) || incR m (firstFrame (afterFrame l))) &&
      natEqR (afterFrame (afterFrame l)) (afterFrame (afterFrame m))) ||
    (natEqR (firstFrame l) (firstFrame m) &&
      natEqR (firstFrame (afterFrame l)) (firstFrame (afterFrame m)))

private def prop1R (L l : List Bool) : Bool := allF propR l L

-- The interval check on the raw pair `k`, in the context `delimit m ++ (delimit l ++ L)`.
private def int3R (ctx k : List Bool) : Bool :=
  !(natLtR (afterFrame (afterFrame (firstFrame (afterFrame ctx)))) (firstFrame k) &&
      natLtR (firstFrame k) (afterFrame (afterFrame (firstFrame ctx)))) ||
    ((!incR (firstFrame ctx) (firstFrame (firstFrame (afterFrame ctx))) ||
        hasR (afterFrame (afterFrame ctx)) (firstFrame (firstFrame (afterFrame ctx)))
          (firstFrame k)) &&
      (!incR (firstFrame ctx) (firstFrame (afterFrame (firstFrame (afterFrame ctx)))) ||
        hasR (afterFrame (afterFrame ctx)) (firstFrame (afterFrame (firstFrame (afterFrame ctx))))
          (firstFrame k)))

-- The interval check on the raw record `m`, in the context `delimit l ++ (delimit L ++ R)`.
private def int2R (ctx m : List Bool) : Bool :=
  allF int3R (delimit m ++ (delimit (firstFrame ctx) ++ firstFrame (afterFrame ctx)))
    (afterFrame (afterFrame ctx))

-- The interval check on the raw record `l`, in the context `delimit L ++ R`.
private def int1R (ctx l : List Bool) : Bool := allF int2R (delimit l ++ ctx) (firstFrame ctx)

-- The raw pair `r` is the color of some raw record of `L`.
private def colR (c l : List Bool) : Bool := natEqR (afterFrame (afterFrame l)) c

private def surR (L r : List Bool) : Bool := anyF colR (firstFrame r) L

private def ltR (R r : List Bool) : Bool := frameLt (firstFrame r) R

private def colLtR (R l : List Bool) : Bool := frameLt (afterFrame (afterFrame l)) R

-- Consecutive raw pairs, with an empty frame before the first and after the last.
private def srtR (_ x y : List Bool) : Bool :=
  x.isEmpty || y.isEmpty || natLtR (firstFrame x) (firstFrame y)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  all2 edgeEqR [] (firstFrame (afterFrame w)) (afterFrame x) &&
    !frameCountEq [] (afterFrame (afterFrame w)) &&
    all2 srtR [] (delimit [] ++ afterFrame (afterFrame w))
      (afterFrame (afterFrame w) ++ delimit []) &&
    allF ltR (afterFrame (afterFrame w)) (afterFrame (afterFrame w)) &&
    allF colLtR (afterFrame (afterFrame w)) (firstFrame (afterFrame w)) &&
    allF surR (firstFrame (afterFrame w)) (afterFrame (afterFrame w)) &&
    allF prop1R (firstFrame (afterFrame w)) (firstFrame (afterFrame w)) &&
    allF int1R (delimit (firstFrame (afterFrame w)) ++ afterFrame (afterFrame w))
      (firstFrame (afterFrame w))

/-- The GRAPH COLORING instance `(n, E, 2)` of an instance `(n, E)`. -/
private def xPrime (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (afterFrame x) ++ encodeNat 2)

/-- **The verifier.** -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := IntervalEdgeColorabilityBipartiteInstance) q.1).isSome &&
    (bitDecode (α := List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) q.2).isSome &&
    GraphColoring.Verification.gcCheck (xPrime q.1) (firstFrame q.2) &&
    checkRaw q.1 q.2

/-! ### The raw check reads the decoded data -/

private theorem decodeNat_of {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem pair_fields {e : List Bool} {a : ℕ × ℕ} (h : bitDecode e = some a) :
    decodeNat (firstFrame e) = a.1 ∧ decodeNat (afterFrame e) = a.2 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨h1, h2⟩ := decode_pair_fields h
  exact ⟨decodeNat_of h1, decodeNat_of h2⟩

private theorem tri_fields {t : List Bool} {a : ℕ × ℕ × ℕ} (h : bitDecode t = some a) :
    decodeNat (firstFrame t) = a.1 ∧ decodeNat (firstFrame (afterFrame t)) = a.2.1 ∧
      decodeNat (afterFrame (afterFrame t)) = a.2.2 := by
  obtain ⟨u, p, c⟩ := a
  obtain ⟨h1, h2⟩ := decode_pair_fields h
  obtain ⟨h3, h4⟩ := pair_fields h2
  exact ⟨decodeNat_of h1, h3, h4⟩

private theorem ne_nil_of_decode {t : List Bool} {a : ℕ × ℕ} (h : bitDecode t = some a) :
    t ≠ [] := by
  rintro rfl
  have h0 : bitDecode (α := ℕ × ℕ) [] = none := rfl
  rw [h0] at h
  cases h

private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem incR_eq {l : List Bool} {a : ℕ × ℕ × ℕ} (hl : bitDecode l = some a)
    (w : List Bool) : incR l w = incB a (decodeNat w) := by
  obtain ⟨a1, a2, -⟩ := tri_fields hl
  simp only [incR, incB, natEqR, a1, a2]

private theorem hasR_eq {L : List Bool} {ls : List (ℕ × ℕ × ℕ)} (hL : bitDecode L = some ls)
    (w k : List Bool) : hasR L w k = hasB ls (decodeNat w) (decodeNat k) := by
  unfold hasR hasB
  apply anyF_decode hL
  intro b a hb
  obtain ⟨-, -, a3⟩ := tri_fields hb
  simp only [atR, natEqR, firstFrame_delimit, afterFrame_delimit, incR_eq hb, a3]

private theorem propR_eq {l m : List Bool} {a b : ℕ × ℕ × ℕ} (hl : bitDecode l = some a)
    (hm : bitDecode m = some b) : propR l m = propB a b := by
  obtain ⟨a1, a2, a3⟩ := tri_fields hl
  obtain ⟨b1, b2, b3⟩ := tri_fields hm
  simp only [propR, propB, natEqR, incR_eq hm, a1, a2, a3, b1, b2, b3]

private theorem int3R_eq {L l m k : List Bool} {ls : List (ℕ × ℕ × ℕ)} {a b : ℕ × ℕ × ℕ}
    {kk : ℕ × ℕ} (hL : bitDecode L = some ls) (hl : bitDecode l = some a)
    (hm : bitDecode m = some b) (hk : bitDecode k = some kk) :
    int3R (delimit m ++ (delimit l ++ L)) k = intB ls a b kk := by
  obtain ⟨a1, a2, a3⟩ := tri_fields hl
  obtain ⟨-, -, b3⟩ := tri_fields hm
  obtain ⟨k1, -⟩ := pair_fields hk
  simp only [int3R, intB, natLtR, firstFrame_delimit, afterFrame_delimit, incR_eq hm,
    hasR_eq hL, a1, a2, a3, b3, k1]

private theorem int1R_eq {L R l : List Bool} {ls : List (ℕ × ℕ × ℕ)} {rs : List (ℕ × ℕ)}
    {a : ℕ × ℕ × ℕ} (hL : bitDecode L = some ls) (hR : bitDecode R = some rs)
    (hl : bitDecode l = some a) :
    int1R (delimit L ++ R) l = ls.all fun m => rs.all (intB ls a m) := by
  unfold int1R
  simp only [firstFrame_delimit]
  apply allF_decode hL
  intro m b hm
  simp only [int2R, firstFrame_delimit, afterFrame_delimit]
  exact allF_decode hR fun k kk hk => int3R_eq hL hl hm hk

private theorem zip_asc (a : List Bool) (ha : a ≠ []) (bs : List (List Bool))
    (hbs : ∀ b ∈ bs, b ≠ []) :
    (((a :: bs).zip (bs ++ [[]])).all fun p => srtR [] p.1 p.2) = true ↔
      Asc ((a :: bs).map fun b => decodeNat (firstFrame b)) := by
  induction bs generalizing a with
  | nil =>
    have h : srtR [] a [] = true := by simp [srtR]
    simp [h, Asc]
  | cons b bs ih =>
    have hb : b ≠ [] := hbs b (by simp)
    have hab : srtR [] a b = decide (decodeNat (firstFrame a) < decodeNat (firstFrame b)) := by
      cases a with
      | nil => exact absurd rfl ha
      | cons _ _ =>
        cases b with
        | nil => exact absurd rfl hb
        | cons _ _ => rfl
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, hab, Bool.and_eq_true,
      decide_eq_true_eq, ih b hb (fun c hc => hbs c (by simp [hc]))]
    simp only [List.map_cons, Asc]

private theorem sorted_frames (bs : List (List Bool)) (hbs : ∀ b ∈ bs, b ≠ []) :
    all2 srtR [] (delimit [] ++ (bs.map delimit).flatten) ((bs.map delimit).flatten ++ delimit [])
      = true ↔ Asc (bs.map fun b => decodeNat (firstFrame b)) := by
  have e1 : delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten := by simp
  have e2 : (bs.map delimit).flatten ++ delimit [] = ((bs ++ [[]]).map delimit).flatten := by
    simp
  rw [e1, e2, all2_frames]
  cases bs with
  | nil => simp [srtR, Asc]
  | cons b bs =>
    have hl : ([] :: b :: bs).length = ((b :: bs) ++ [[]]).length := by simp
    have h0 : srtR [] [] b = true := rfl
    simp only [hl, decide_true, Bool.true_and]
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, h0, Bool.true_and]
    exact zip_asc b (hbs b (by simp)) bs (fun c hc => hbs c (by simp [hc]))

private theorem sorted_eq {w : List Bool} {ls : List (ℕ × ℕ)} (hw : bitDecode w = some ls) :
    all2 srtR [] (delimit [] ++ w) (w ++ delimit []) = true ↔ Asc (ls.map Prod.fst) := by
  obtain ⟨bs, hb, hf⟩ := blocks_of_decode hw
  have hw' : w = (bs.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have key : bs.map (fun b => decodeNat (firstFrame b)) = ls.map Prod.fst ∧
      ∀ b ∈ bs, b ≠ [] := by
    clear hw hb hw'
    induction hf with
    | nil => simp
    | cons hba _ ih =>
      refine ⟨by simp [ih.1, (pair_fields hba).1], fun b hb' => ?_⟩
      rcases List.mem_cons.1 hb' with rfl | hb'
      · exact ne_nil_of_decode hba
      · exact ih.2 b hb'
  rw [hw', ← key.1]
  exact sorted_frames bs key.2

private theorem checkRaw_iff {x w : List Bool} {n : ℕ} {E : List (ℕ × ℕ)}
    {B : List (ℕ × ℕ)} {L : List (ℕ × ℕ × ℕ)} {R : List (ℕ × ℕ)}
    (hx : bitDecode (α := IntervalEdgeColorabilityBipartiteInstance) x = some (n, E))
    (hw : bitDecode (α := List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) w = some (B, L, R)) :
    checkRaw x w = true ↔ L.map (fun l => (l.1, l.2.1)) = E ∧ R ≠ [] ∧
      Asc (R.map Prod.fst) ∧ (∀ r ∈ R, r.1 < R.length) ∧ (∀ l ∈ L, l.2.2 < R.length) ∧
      (∀ r ∈ R, ∃ l ∈ L, l.2.2 = r.1) ∧ (∀ l ∈ L, ∀ m ∈ L, propB l m = true) ∧
      (∀ l ∈ L, ∀ m ∈ L, ∀ k ∈ R, intB L l m k = true) := by
  obtain ⟨-, hE⟩ := decode_pair_fields hx
  obtain ⟨-, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hL, hR⟩ := decode_pair_fields hw₁
  have e1 : all2 edgeEqR [] (firstFrame (afterFrame w)) (afterFrame x) =
      (decide (L.length = E.length) &&
        (L.zip E).all fun p => decide (p.1.1 = p.2.1) && decide (p.1.2.1 = p.2.2)) := by
    apply all2_decode (Q := fun a b => decide (a.1 = b.1) && decide (a.2.1 = b.2)) hL hE
    intro l e a b hl he
    obtain ⟨a1, a2, -⟩ := tri_fields hl
    obtain ⟨b1, b2⟩ := pair_fields he
    simp only [edgeEqR, natEqR, a1, a2, b1, b2]
  have e1' : all2 edgeEqR [] (firstFrame (afterFrame w)) (afterFrame x) = true ↔
      L.map (fun l => (l.1, l.2.1)) = E := by
    rw [e1]
    exact zip_edges L E
  have e2 : (!frameCountEq [] (afterFrame (afterFrame w))) = true ↔ R ≠ [] := by
    rw [frameCountEq_decode hR]
    have h0 : decodeNat [] = 0 := rfl
    rw [h0]
    cases R <;> simp
  have e3 : allF ltR (afterFrame (afterFrame w)) (afterFrame (afterFrame w)) =
      R.all fun r => decide (r.1 < R.length) := by
    apply allF_decode hR
    intro r a hr
    simp only [ltR, frameLt_decode hR, (pair_fields hr).1]
  have e4 : allF colLtR (afterFrame (afterFrame w)) (firstFrame (afterFrame w)) =
      L.all fun l => decide (l.2.2 < R.length) := by
    apply allF_decode hL
    intro l a hl
    simp only [colLtR, frameLt_decode hR, (tri_fields hl).2.2]
  have e5 : allF surR (firstFrame (afterFrame w)) (afterFrame (afterFrame w)) =
      R.all fun r => L.any fun l => decide (l.2.2 = r.1) := by
    apply allF_decode hR
    intro r a hr
    unfold surR
    apply anyF_decode hL
    intro l b hl
    simp only [colR, natEqR, (tri_fields hl).2.2, (pair_fields hr).1]
  have e6 : allF prop1R (firstFrame (afterFrame w)) (firstFrame (afterFrame w)) =
      L.all fun l => L.all (propB l) := by
    apply allF_decode hL
    intro l a hl
    exact allF_decode hL fun m b hm => propR_eq hl hm
  have e7 : allF int1R (delimit (firstFrame (afterFrame w)) ++ afterFrame (afterFrame w))
      (firstFrame (afterFrame w)) = L.all fun l => L.all fun m => R.all (intB L l m) :=
    allF_decode hL fun l a hl => int1R_eq hL hR hl
  unfold checkRaw
  rw [e3, e4, e5, e6, e7]
  simp only [Bool.and_eq_true, e1', e2, sorted_eq hR, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, and_assoc]

/-! ### The GRAPH COLORING part -/

private theorem decode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (x : List Bool) :
    bitDecode (α := α × β) x = (match undelimit x with
      | none => none
      | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
        | some a, some b => some (a, b)
        | _, _ => none) := rfl

private theorem decode_fields (p q r : List Bool) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (delimit p ++ delimit q ++ r) =
      (bitDecode (α := List (ℕ × ℕ)) q).map (fun es => (decodeNat p, es, decodeNat r)) := by
  rw [decode_pair, List.append_assoc, undelimit_delimit]
  dsimp only
  rw [decode_pair, undelimit_delimit]
  dsimp only
  have hp : bitDecode (α := ℕ) p = some (decodeNat p) := rfl
  have hr : bitDecode (α := ℕ) r = some (decodeNat r) := rfl
  rw [hp, hr]
  cases bitDecode (α := List (ℕ × ℕ)) q <;> rfl

private theorem decodeNat_two : decodeNat (encodeNat 2) = 2 := decode_encodeNat 2

private theorem xPrime_decode {x : List Bool} {n : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := IntervalEdgeColorabilityBipartiteInstance) x = some (n, E)) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (xPrime x) = some (n, E, 2) := by
  obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have en : decodeNat p = n := decodeNat_of hp
  simp only [xPrime, firstFrame_delimit, afterFrame_delimit]
  rw [← List.append_assoc, decode_fields, hr, en, decodeNat_two]
  rfl

private theorem gc_of_check {x c : List Bool} {n : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := IntervalEdgeColorabilityBipartiteInstance) x = some (n, E))
    (h : GraphColoring.Verification.gcCheck (xPrime x) c = true) :
    GraphColoring.WellFormed (n, E, 2) ∧ GraphColoring.GraphColoringFeasible (n, E, 2) := by
  unfold GraphColoring.Verification.gcCheck at h
  rw [xPrime_decode hx] at h
  cases hc : bitDecode (α := List (ℕ × ℕ)) c with
  | none => simp [hc] at h
  | some cs =>
    simp only [hc] at h
    exact GraphColoring.Verification.sound h

private theorem gc_true {x : List Bool} {n : ℕ} {E B : List (ℕ × ℕ)} {L : List (ℕ × ℕ × ℕ)}
    {R : List (ℕ × ℕ)}
    (hx : bitDecode (α := IntervalEdgeColorabilityBipartiteInstance) x = some (n, E))
    (hok : GraphColoring.Verification.ok n 2 E B = true) :
    GraphColoring.Verification.gcCheck (xPrime x) (firstFrame (bitEncode (B, L, R))) = true := by
  have h1 : firstFrame (bitEncode (B, L, R)) = bitEncode B := firstFrame_delimit _ _
  rw [h1]
  simp only [GraphColoring.Verification.gcCheck, xPrime_decode hx, bitDecode_bitEncode]
  exact hok

/-! ### The verifier is polynomial-time -/

private theorem pF {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => firstFrame (g s) :=
  hg.comp polyFirstFrame

private theorem pA {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => afterFrame (g s) :=
  hg.comp polyAfterFrame

private theorem polyIncR {l w : List Bool → List Bool} (hl : IsPolyTime l) (hw : IsPolyTime w) :
    IsPolyTime fun s => incR (l s) (w s) :=
  combine Bool.or (polyNatEq (pF hl) hw) (polyNatEq (pF (pA hl)) hw)

private theorem polyAtR : IsPolyTime fun s => atR (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.and (polyIncR hA (pF hF)) (polyNatEq (pA (pA hA)) (pA hF))

private theorem polyHasR {L W K : List Bool → List Bool} (hL : IsPolyTime L)
    (hW : IsPolyTime W) (hK : IsPolyTime K) : IsPolyTime fun s => hasR (L s) (W s) (K s) :=
  polyAnyF polyAtR (polyPack hW hK) hL

private theorem polyEdgeEqR : IsPolyTime fun s =>
    edgeEqR (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hX := pF hA
  have hY := pA hA
  exact combine Bool.and (polyNatEq (pF hX) (pF hY)) (polyNatEq (pF (pA hX)) (pA hY))

private theorem polyPropR : IsPolyTime fun s => propR (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.or (polyNotB (combine Bool.and
    (combine Bool.or (polyIncR hA (pF hF)) (polyIncR hA (pF (pA hF))))
    (polyNatEq (pA (pA hF)) (pA (pA hA)))))
    (combine Bool.and (polyNatEq (pF hF) (pF hA)) (polyNatEq (pF (pA hF)) (pF (pA hA))))

private theorem polyProp1R : IsPolyTime fun s => prop1R (firstFrame s) (afterFrame s) :=
  polyAllF polyPropR polyAfterFrame polyFirstFrame

private theorem polyInt3R : IsPolyTime fun s => int3R (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hm := pF hF
  have hl := pF (pA hF)
  have hL := pA (pA hF)
  have hk := pF hA
  exact combine Bool.or (polyNotB (combine Bool.and
    (polyNatLt (pA (pA hl)) hk) (polyNatLt hk (pA (pA hm)))))
    (combine Bool.and
      (combine Bool.or (polyNotB (polyIncR hm (pF hl))) (polyHasR hL (pF hl) hk))
      (combine Bool.or (polyNotB (polyIncR hm (pF (pA hl)))) (polyHasR hL (pF (pA hl)) hk)))

private theorem polyInt2R : IsPolyTime fun s => int2R (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyAllF polyInt3R (polyPack hA (polyPack (pF hF) (pF (pA hF)))) (pA (pA hF))

private theorem polyInt1R : IsPolyTime fun s => int1R (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyAllF polyInt2R (polyPack hA hF) (pF hF)

private theorem polyColR : IsPolyTime fun s => colR (firstFrame s) (afterFrame s) :=
  polyNatEq (pA (pA polyAfterFrame)) polyFirstFrame

private theorem polySurR : IsPolyTime fun s => surR (firstFrame s) (afterFrame s) :=
  polyAnyF polyColR (pF polyAfterFrame) polyFirstFrame

private theorem polyLtR : IsPolyTime fun s => ltR (firstFrame s) (afterFrame s) :=
  polyFrameLt (pF polyAfterFrame) polyFirstFrame

private theorem polyColLtR : IsPolyTime fun s => colLtR (firstFrame s) (afterFrame s) :=
  polyFrameLt (pA (pA polyAfterFrame)) polyFirstFrame

private theorem polySrt : IsPolyTime fun s =>
    srtR (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hX := pF hA
  have hY := pA hA
  exact combine Bool.or (combine Bool.or (hX.comp polyIsEmpty) (hY.comp polyIsEmpty))
    (polyNatLt (pF hX) (pF hY))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hE := pA hX
  have hL := pF (pA hW)
  have hR := pA (pA hW)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAll2 polyEdgeEqR (polyConst []) hL hE)
    (polyNotB (polyFrameCountEq (polyConst []) hR)))
    (polyAll2 polySrt (polyConst []) (polyPack (polyConst []) hR)
      (polyAppend hR (polyConst (delimit [])))))
    (polyAllF polyLtR hR hR))
    (polyAllF polyColLtR hR hL))
    (polyAllF polySurR hL hR))
    (polyAllF polyProp1R hL hL))
    (polyAllF polyInt1R (polyPack hL hR) hL)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hX := hF.comp hu
  have hW := hA.comp hu
  have hp2 : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hp3 : PolyDecodable (ℕ × ℕ × ℕ) := polyDecodable_prod polyDecodable_nat hp2
  have hinst : PolyDecodable IntervalEdgeColorabilityBipartiteInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list hp2)
  have hcert : PolyDecodable (List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
    polyDecodable_prod (polyDecodable_list hp2)
      (polyDecodable_prod (polyDecodable_list hp3) (polyDecodable_list hp2))
  have hXP : IsPolyTime xPrime := polyPack hF (polyPack hA (polyConst (encodeNat 2)))
  have hgc := (polyPair (hX.comp hXP) (hW.comp hF)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX)
    (hcert _ hW)) hgc) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_list {α : Type} [BitstringEncoding α] (T : List α) (B : ℕ)
    (h : ∀ t ∈ T, (bitEncode t).length ≤ B) : (bitEncode T).length ≤ T.length * (2 * B + 1) := by
  induction T with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons t T ih =>
    have ht := h t (by simp)
    have hT := ih fun s hs => h s (by simp [hs])
    change (delimit (bitEncode t) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem length_encode_tri (t : ℕ × ℕ × ℕ) :
    (bitEncode t).length = 2 * t.1.size + 2 * t.2.1.size + t.2.2.size + 2 := by
  change (delimit (bitEncode t.1) ++ bitEncode t.2).length = _
  rw [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
    BinaryNatEncoding.length_bitEncode]
  omega

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_cert_le {x : List Bool} {n : ℕ} {E : List (ℕ × ℕ)}
    {B : List (ℕ × ℕ)} {L : List (ℕ × ℕ × ℕ)} {R : List (ℕ × ℕ)}
    (hx : bitDecode (α := IntervalEdgeColorabilityBipartiteInstance) x = some (n, E))
    (hBlen : B.length = E.length) (hBb : ∀ c ∈ B, c.1 < 2 * E.length ∧ c.2 < 2 * E.length)
    (hLb : ∀ l ∈ L, l.1 < n ∧ l.2.1 < n ∧ l.2.2 < E.length) (hLlen : L.length = E.length)
    (hRlen : R.length ≤ E.length) (hRb : ∀ r ∈ R, r.1 < E.length ∧ r.2 = 0) :
    (bitEncode (B, L, R)).length ≤ 100 * (x.length + 1) ^ 2 := by
  have hes : E.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx
  obtain ⟨Np, r, rfl, hNp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hsn := size_decodeNat_le Np
  rw [decodeNat_of hNp] at hsn
  set X := (delimit Np ++ r).length with hX
  have hNp' : Np.length ≤ X := by
    simp only [hX, List.length_append, length_delimit]
    omega
  have hEs : ∀ k < E.length, k.size ≤ X := fun k hk =>
    Nat.size_le.2 (lt_of_lt_of_le hk (hes.trans Nat.lt_two_pow_self.le))
  have h1 := GraphColoring.Verification.witness_length_le B (2 * E.length) hBb
  rw [hBlen] at h1
  have hLB : ∀ l ∈ L, (bitEncode l).length ≤ 5 * X + 6 := by
    intro l hl
    obtain ⟨a, b, c⟩ := hLb l hl
    have s1 := Nat.size_le_size a.le
    have s2 := Nat.size_le_size b.le
    have s3 := hEs _ c
    rw [length_encode_tri]
    omega
  have h2 := length_encode_list L _ hLB
  rw [hLlen] at h2
  have hRB : ∀ r ∈ R, (bitEncode r).length ≤ 2 * X + 1 := by
    intro r hr
    obtain ⟨a, b⟩ := hRb r hr
    have s1 := hEs _ a
    rw [BinaryNatEncoding.bitEncode_pair_nat_length, b]
    simp only [Nat.size_zero]
    omega
  have h3 := length_encode_list R _ hRB
  change (delimit (bitEncode B) ++ (delimit (bitEncode L) ++ bitEncode R)).length ≤ _
  simp only [List.length_append, length_delimit]
  have q1 : E.length * (6 * (2 * E.length) + 3) ≤ X * (12 * X + 3) :=
    Nat.mul_le_mul hes (by omega)
  have q2 : E.length * (2 * (5 * X + 6) + 1) ≤ X * (10 * X + 13) :=
    Nat.mul_le_mul hes (by omega)
  have q3 : R.length * (2 * (2 * X + 1) + 1) ≤ X * (4 * X + 3) :=
    Nat.mul_le_mul (hRlen.trans hes) (by omega)
  nlinarith

end Helpers

/-- **INTERVAL EDGE-COLORABILITY OF BIPARTITE GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem intervalEdgeColorabilityBipartite_mem_NP :
    intervalEdgeColorabilityBipartiteDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode
      (α := IntervalEdgeColorabilityBipartiteInstance) x with
  | none => simp [intervalEdgeColorabilityBipartiteDec, hx, verify]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [intervalEdgeColorabilityBipartiteDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hw0, hbip⟩, hf⟩
      obtain ⟨B, hok, hBlen, hBb⟩ := GraphColoring.Verification.complete
        (n := n) (K := 2) (es := E) hw0 hbip
      obtain ⟨L, R, hmap, hR, hasc, hRlt, hLlt, hsur, hprop, hint, hLb, hLlen, hRlen, hRb⟩ :=
        checks_of_feasible hw0 hf
      refine ⟨MetaMathlibExt.BitstringEncoding.bitEncode (B, L, R), ?_, ?_⟩
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        exact length_cert_le hx hBlen hBb hLb hLlen hRlen hRb
      · have hdec := MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode (B, L, R)
        have hgc := gc_true (L := L) (R := R) hx hok
        simp only [verify, hx, Option.isSome_some, hdec, hgc, Bool.true_and]
        exact (checkRaw_iff hx hdec).2 ⟨hmap, hR, hasc, hRlt, hLlt, hsur, hprop, hint⟩
    · rintro ⟨w, -, hv⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hv
      obtain ⟨⟨hd, hgc⟩, hc⟩ := hv
      cases hC : MetaMathlibExt.BitstringEncoding.bitDecode
          (α := List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) w with
      | none => simp [hC] at hd
      | some C =>
        obtain ⟨B, L, R⟩ := C
        obtain ⟨hw0, hbip⟩ := gc_of_check hx hgc
        obtain ⟨hmap, hR, hasc, hRlt, hLlt, hsur, hprop, hint⟩ := (checkRaw_iff hx hC).1 hc
        exact ⟨⟨hw0, hbip⟩,
          feasible_of_checks hw0 hmap hR hasc hRlt hLlt hsur hprop hint⟩

end MetaMathlibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartite
