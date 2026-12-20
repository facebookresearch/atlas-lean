/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MAXIMUM LENGTH-BOUNDED DISJOINT PATHS belongs to NP

MAXIMUM LENGTH-BOUNDED DISJOINT PATHS asks, for a graph $G = (V, E)$ with two distinct vertices $s$
and $t$ and positive integers $J, K \le |V|$, whether $G$ has $J$ different paths from $s$ to $t$
that pairwise share no vertex other than $s$ and $t$, each with at most $K$ edges. This file proves
that the problem belongs to NP.

## Main results

* `maximumLengthBoundedDisjointPaths_mem_NP`: MAXIMUM LENGTH-BOUNDED DISJOINT PATHS is in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPaths

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Inst := MaximumLengthBoundedDisjointPathsInstance

-- A certificate has one row per path, listing the inner vertices of the path in order.

/-- A row lists the inner vertices of a walk from `s` to `t` with at most `K` edges that does not
return to `s` or `t`; consecutive vertices are joined by an entry of the edge list, in either
orientation. -/
private def RowOk (E : List (ℕ × ℕ)) (s t K : ℕ) (r : List ℕ) : Prop :=
  r.length < K ∧ s ∉ r ∧ t ∉ r ∧ (s :: (r ++ [t])).IsChain fun a b => (a, b) ∈ E ∨ (b, a) ∈ E

private instance (E : List (ℕ × ℕ)) (s t K : ℕ) (r : List ℕ) : Decidable (RowOk E s t K r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The certificate conditions: `J` rows, no vertex in two places, only the first row may be
empty, and every row is a valid list of inner vertices. -/
private def Fits (i : Inst) (C : List (List ℕ)) : Prop :=
  C.length = i.2.2.2.2.1 ∧ C.flatten.Nodup ∧ (∀ r ∈ C.tail, r ≠ []) ∧
    ∀ r ∈ C, RowOk i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.2 r

/-! ### Rows and paths -/

section Paths

variable {n : ℕ} {E : List (ℕ × ℕ)}

private theorem joined_adj (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {u : Fin n} {b : ℕ}
    (h : (u.val, b) ∈ E ∨ (b, u.val) ∈ E) :
    ∃ hb : b < n, (Cslib.Complexity.Karp.edgeGraph n E).Adj u ⟨b, hb⟩ := by
  rcases h with h | h
  · obtain ⟨-, hb, hne⟩ := hE _ h
    exact ⟨hb, (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun e => hne (congrArg Fin.val e), Or.inl h⟩⟩
  · obtain ⟨hb, -, hne⟩ := hE _ h
    exact ⟨hb, (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun e => hne (congrArg Fin.val e).symm, Or.inr h⟩⟩

private theorem walk_of_isChain (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (v : Fin n) :
    ∀ (r : List ℕ) (u : Fin n),
      ((u.val :: (r ++ [v.val])).IsChain fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) →
      ∃ w : (Cslib.Complexity.Karp.edgeGraph n E).Walk u v,
        w.support.map Fin.val = u.val :: (r ++ [v.val])
  | [], u, h => by
    obtain ⟨hb, hadj⟩ := joined_adj hE
      ((List.isChain_pair (R := fun a b : ℕ => (a, b) ∈ E ∨ (b, a) ∈ E)).mp h)
    exact ⟨.cons hadj .nil, rfl⟩
  | a :: r, u, h => by
    obtain ⟨hj, hr⟩ := List.isChain_cons_cons.mp h
    obtain ⟨ha, hadj⟩ := joined_adj hE hj
    obtain ⟨w, hw⟩ := walk_of_isChain hE v r ⟨a, ha⟩ hr
    exact ⟨.cons hadj w, by rw [SimpleGraph.Walk.support_cons, List.map_cons, hw]; rfl⟩

end Paths

/-- A certificate that passes the checks yields the required family of paths. -/
private theorem feasible_of_fits {i : Inst} (hw : WellFormed i) {C : List (List ℕ)}
    (hc : Fits i C) : MaximumLengthBoundedDisjointPathsFeasible i := by
  obtain ⟨n, E, s, t, J, K⟩ := i
  obtain ⟨⟨-, hE⟩, hs, ht, hst, -⟩ := hw
  obtain ⟨hlen, hnd, htail, hrows⟩ := hc
  change C.length = J at hlen
  replace hrows : ∀ r ∈ C, RowOk E s t K r := hrows
  subst hlen
  have hE' : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hE e he).1, (hE e he).2.1, (hE e he).2.2.1⟩
  obtain ⟨hnodup, hdisj⟩ := List.nodup_flatten.mp hnd
  have sep {j k : Fin C.length} (hne : j ≠ k) : (C.get j).Disjoint (C.get k) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hdisj.rel_get_of_lt h
    · exact (hdisj.rel_get_of_lt h).symm
  have later {j : Fin C.length} (hj : j.val ≠ 0) : C.get j ∈ C.tail := by
    have hlt : j.val - 1 < C.tail.length := by rw [List.length_tail]; omega
    have heq : C.tail[j.val - 1] = C.get j := by
      rw [List.getElem_tail, List.get_eq_getElem]
      congr 1
      omega
    exact heq ▸ List.getElem_mem hlt
  choose W hW using fun j : Fin C.length =>
    walk_of_isChain hE' ⟨t, ht⟩ (C.get j) ⟨s, hs⟩ (hrows _ (C.get_mem j)).2.2.2
  have hpath (j : Fin C.length) : (W j).IsPath := by
    obtain ⟨-, hsr, htr, -⟩ := hrows _ (C.get_mem j)
    apply SimpleGraph.Walk.IsPath.mk'
    apply List.Nodup.of_map Fin.val
    rw [hW j, List.nodup_cons, List.mem_append, List.mem_singleton, List.nodup_append]
    refine ⟨fun h => h.elim hsr hst, hnodup _ (C.get_mem j), List.nodup_singleton t, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton.mp hb] at hab
    exact htr (by rw [← show a = t from hab]; exact ha)
  have hrow (j : Fin C.length) : C.get j = ((W j).support.map Fin.val).tail.dropLast := by
    rw [hW j, List.tail_cons, List.dropLast_concat]
  have hmem (j : Fin C.length) {y : Fin n} (hy : y ∈ (W j).support) :
      y.val = s ∨ y.val = t ∨ y.val ∈ C.get j := by
    have hy' := List.mem_map_of_mem (f := Fin.val) hy
    rw [hW j] at hy'
    simp only [List.mem_cons, List.mem_append] at hy'
    tauto
  refine ⟨hs, ht, fun j => ⟨W j, hpath j⟩, ?_, ?_, ?_⟩
  · intro j k hjk
    have hr : C.get j = C.get k := by
      rw [hrow j, hrow k, show W j = W k from congrArg Subtype.val hjk]
    by_contra hne
    have hnil : C.get j = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha =>
      sep hne ha (hr ▸ ha)
    by_cases hj : j.val = 0
    · have hk : k.val ≠ 0 := fun hk => hne (Fin.ext (hj.trans hk.symm))
      exact htail _ (later hk) (hr ▸ hnil)
    · exact htail _ (later hj) hnil
  · intro j k hne y hy hy'
    rcases hmem j hy with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
    rcases hmem k hy' with h' | h' | h'
    · exact Or.inl (Fin.ext h')
    · exact Or.inr (Fin.ext h')
    exact (sep hne h h').elim
  · intro j
    have hl := congrArg List.length (hW j)
    simp only [List.length_map, SimpleGraph.Walk.length_support, List.length_cons,
      List.length_append, List.length_nil] at hl
    have hk := (hrows _ (C.get_mem j)).1
    change (W j).length ≤ K
    omega

/-- The inner vertices of the paths of a yes-instance form a certificate, once an empty row (a
path along the edge `{s, t}`) is moved to the front. -/
private theorem fits_of_feasible {i : Inst} (hw : WellFormed i)
    (hf : MaximumLengthBoundedDisjointPathsFeasible i) : ∃ C : List (List ℕ), Fits i C := by
  obtain ⟨n, E, s, t, J, K⟩ := i
  obtain ⟨-, -, -, hst, -⟩ := hw
  obtain ⟨hs, ht, P, hinj, hdisj, hlen⟩ := hf
  let row (j : Fin J) : List ℕ := (P j).val.support.tail.dropLast.map Fin.val
  have hshape (j : Fin J) : (P j).val.support.map Fin.val = s :: (row j ++ [t]) := by
    have hne : (P j).val.support.tail ≠ [] := by
      intro h
      have h2 := congrArg List.length h
      rw [List.length_tail, SimpleGraph.Walk.length_support] at h2
      exact hst (congrArg Fin.val (SimpleGraph.Walk.eq_of_length_eq_zero (by simpa using h2)))
    have h := List.dropLast_append_getLast hne
    rw [List.getLast_tail, SimpleGraph.Walk.getLast_support] at h
    rw [← SimpleGraph.Walk.cons_tail_support, ← h, List.map_cons, List.map_append]
    rfl
  have hnd (j : Fin J) : (s :: (row j ++ [t])).Nodup := by
    rw [← hshape j]
    exact (P j).property.support_nodup.map Fin.val_injective
  have hrowok (j : Fin J) : RowOk E s t K (row j) := by
    have hn := hnd j
    rw [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hn
    refine ⟨?_, hn.1.1, fun h => hn.2.2.2 t h t (List.mem_singleton_self t) rfl, ?_⟩
    · have hl := congrArg List.length (hshape j)
      simp only [List.length_map, SimpleGraph.Walk.length_support, List.length_cons,
        List.length_append, List.length_nil] at hl
      have hk : (P j).val.length ≤ K := hlen j
      omega
    · rw [← hshape j]
      exact List.isChain_map_of_isChain Fin.val (fun _ _ h => h.2) (P j).val.isChain_adj_support
  have hsep {j k : Fin J} (hne : j ≠ k) : (row j).Disjoint (row k) := by
    intro a hj hk
    have has : a ≠ s := (hrowok j).2.1 ∘ (· ▸ hj)
    have hat : a ≠ t := (hrowok j).2.2.1 ∘ (· ▸ hj)
    have hmj : a ∈ (P j).val.support.map Fin.val := by rw [hshape j]; simp [hj]
    have hmk : a ∈ (P k).val.support.map Fin.val := by rw [hshape k]; simp [hk]
    obtain ⟨x, hxj, rfl⟩ := List.mem_map.mp hmj
    obtain ⟨y, hyk, hyx⟩ := List.mem_map.mp hmk
    obtain rfl : y = x := Fin.ext hyx
    rcases hdisj j k hne y hxj hyk with h | h
    · exact has (congrArg Fin.val h)
    · exact hat (congrArg Fin.val h)
  have hone {j k : Fin J} (hj : row j = []) (hk : row k = []) : j = k := by
    apply hinj
    apply Subtype.ext
    apply SimpleGraph.Walk.ext_support
    apply List.map_injective_iff.mpr Fin.val_injective
    rw [hshape j, hshape k, hj, hk]
  let L : List (List ℕ) := List.ofFn row
  have hLnd : L.flatten.Nodup := by
    refine List.nodup_flatten.mpr ⟨fun r hr => ?_, List.pairwise_ofFn.mpr fun j k h => hsep h.ne⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact (List.nodup_append.mp (List.nodup_cons.mp (hnd j)).2).1
  have hpair : L.Pairwise fun a b => ¬(a = [] ∧ b = []) :=
    List.pairwise_ofFn.mpr fun j k h hjk => h.ne (hone hjk.1 hjk.2)
  obtain ⟨F, hF⟩ : ∃ F, F = L.filter (·.isEmpty) := ⟨_, rfl⟩
  have hperm : (F ++ L.filter fun r => !r.isEmpty).Perm L := hF ▸ List.filter_append_perm _ L
  have hFpw : F.Pairwise fun a b => ¬(a = [] ∧ b = []) := hF ▸ hpair.sublist List.filter_sublist
  have hFnil : ∀ r ∈ F, r = [] := fun r hr => by
    rw [hF] at hr
    exact List.isEmpty_iff.mp (List.of_mem_filter hr)
  have hG : ∀ r ∈ L.filter (fun r => !r.isEmpty), r ≠ [] := fun r hr hnil => by
    have h := List.of_mem_filter hr
    simp [hnil] at h
  refine ⟨F ++ L.filter fun r => !r.isEmpty, ?_, ?_, ?_, ?_⟩
  · change _ = J
    rw [hperm.length_eq, List.length_ofFn]
  · exact hperm.flatten.nodup_iff.mpr hLnd
  · intro r hr
    rcases F with _ | ⟨a, _ | ⟨b, F'⟩⟩
    · exact hG r (List.mem_of_mem_tail hr)
    · exact hG r hr
    · exact absurd ⟨hFnil a (by simp), hFnil b (by simp)⟩
        (List.rel_of_pairwise_cons hFpw (List.mem_cons_self ..))
  · intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (hperm.subset hr)
    exact hrowok j

/-! ### Certificate size -/

-- Each inner vertex is reached from its predecessor along an input edge.
private theorem endpoint_of_isChain {E : List (ℕ × ℕ)} {t : ℕ} :
    ∀ (r : List ℕ) (s : ℕ), ((s :: (r ++ [t])).IsChain fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) →
      ∀ a ∈ r, ∃ e ∈ E, a = e.1 ∨ a = e.2
  | [], _, _ => fun _ h => absurd h List.not_mem_nil
  | b :: r, s, h => fun a ha => by
    obtain ⟨hj, hr⟩ := List.isChain_cons_cons.mp h
    obtain rfl | ha := List.mem_cons.mp ha
    · exact hj.elim (fun he => ⟨_, he, Or.inr rfl⟩) fun he => ⟨_, he, Or.inl rfl⟩
    · exact endpoint_of_isChain r b hr a ha

private theorem size_le {x : List Bool} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    {C : List (List ℕ)} (hc : Fits i C) :
    (bitEncode C).length ≤
      (2 * x.length + 1) * (2 * (2 * x.length * (2 * (x.length + 1) + 1)) + 1) := by
  obtain ⟨n, E, s, t, J, K⟩ := i
  obtain ⟨⟨-, hE⟩, -⟩ := hw
  obtain ⟨-, hnd, htail, hrows⟩ := hc
  replace hrows : ∀ r ∈ C, RowOk E s t K r := hrows
  have hsub : C.flatten ⊆ E.map Prod.fst ++ E.map Prod.snd := by
    intro a ha
    obtain ⟨r, hr, ha⟩ := List.mem_flatten.mp ha
    obtain ⟨e, he, rfl | rfl⟩ := endpoint_of_isChain r s (hrows r hr).2.2.2 a ha
    · exact List.mem_append_left _ (List.mem_map_of_mem he)
    · exact List.mem_append_right _ (List.mem_map_of_mem he)
  have hEx : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hflat : C.flatten.length ≤ 2 * x.length := by
    have := hnd.length_le_of_subset hsub
    simp only [List.length_append, List.length_map] at this
    omega
  have hC : C.length ≤ 2 * x.length + 1 := by
    -- Only the first row may be empty, so the rows are at most one more than their entries.
    have h1 := List.length_le_sum_of_one_le (C.tail.map List.length) fun m hm => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      exact List.length_pos_iff.mpr (htail r hr)
    have h2 := ((List.tail_sublist C).map List.length).sum_le_sum fun _ _ => Nat.zero_le _
    have h3 : C.flatten.length = (C.map List.length).sum := List.length_flatten
    rw [List.length_map, List.length_tail] at h1
    omega
  have hn : n.size ≤ x.length + 1 := by
    have h := MinimumEquivalentDigraph.size_decodeNat_le (firstFrame x)
    rw [Option.some.inj (decode_pair_fields hx).1] at h
    have := length_frames x
    omega
  refine le_trans (MinimumEquivalentDigraph.length_encode_list_le C _ fun r hr => ?_)
    (Nat.mul_le_mul_right _ hC)
  refine le_trans (list_nat_encode_length_le r (x.length + 1) fun a ha => ?_)
    (Nat.mul_le_mul_right _ ?_)
  · have hm := hsub (List.mem_flatten.mpr ⟨r, hr, ha⟩)
    have han : a < n := by
      rcases List.mem_append.mp hm with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      · exact (hE e he).1
      · exact (hE e he).2.1
    exact (Nat.size_le_size han.le).trans hn
  · have : r.length ≤ C.flatten.length := by
      rw [List.length_flatten]
      exact List.le_sum_of_mem (List.mem_map_of_mem hr)
    omega

/-! ### Decoding framed lists -/

private theorem decode_frames {α : Type} [BitstringEncoding α] {ps : List (List Bool)} {as : List α}
    (h : List.Forall₂ (fun p a => bitDecode p = some a) ps as) :
    bitDecode (α := List α) (ps.map delimit).flatten = some as := by
  induction h with
  | nil => rfl
  | cons hp _ ih => rw [List.map_cons, List.flatten_cons, decode_list_delimit, hp, ih]; rfl

-- Unframing keeps the payload bits of each frame and drops the frame markers.
private theorem unframe_frames :
    ∀ ps : List (List Bool), unframeBits (ps.map delimit).flatten = ps.flatten
  | [] => blocks_nil ..
  | p :: ps => by
    have ih : blocks [] (fun b => [b]) (fun _ => []) (ps.map delimit).flatten = ps.flatten :=
      unframe_frames ps
    change blocks [] (fun b => [b]) (fun _ => []) (delimit p ++ (ps.map delimit).flatten) =
      p ++ ps.flatten
    rw [blocks_frame, ih, List.flatMap_singleton']
    simp

private theorem decode_unframe {w : List Bool} {C : List (List ℕ)} (h : bitDecode w = some C) :
    bitDecode (α := List ℕ) (unframeBits w) = some C.flatten := by
  obtain ⟨ps, rfl, hps⟩ := MinimumEquivalentDigraph.list_frames h
  rw [unframe_frames]
  clear h
  induction hps with
  | nil => rfl
  | cons hp _ ih =>
    rw [List.flatten_cons, List.flatten_cons]
    obtain ⟨as, rfl, has⟩ := MinimumEquivalentDigraph.list_frames hp
    obtain ⟨bs, hbs, hbs'⟩ := MinimumEquivalentDigraph.list_frames ih
    rw [hbs, ← List.flatten_append, ← List.map_append]
    exact decode_frames (List.rel_append has hbs')


/-! ### The verifier on bit strings -/

-- The context `c` packs the edge list, `s`, `t` and `K`; the frame `b` is one row. The row is
-- bounded through one extra frame, and its steps are read from two shifted copies.
private def rowRaw (c b : List Bool) : Bool :=
  let D := firstFrame c
  let S := firstFrame (afterFrame c)
  let T := firstFrame (afterFrame (afterFrame c))
  let k := afterFrame (afterFrame (afterFrame c))
  -- The packed pair `p` of a step and an edge record `e` name the same two vertices.
  let hit (p e : List Bool) : Bool :=
    decide ((decodeNat (firstFrame p), decodeNat (afterFrame p)) =
      (decodeNat (firstFrame e), decodeNat (afterFrame e))) ||
    decide ((decodeNat (afterFrame p), decodeNat (firstFrame p)) =
      (decodeNat (firstFrame e), decodeNat (afterFrame e)))
  !frameLt k (delimit [] ++ b) &&
    !anyF (fun v a => decide (decodeNat a = decodeNat v)) S b &&
    !anyF (fun v a => decide (decodeNat a = decodeNat v)) T b &&
    all2 (fun D a b => anyF hit (delimit a ++ b) D) D (delimit S ++ b) (b ++ delimit T)

-- The certificate is read first: it decodes with no vertex in two places, has `J` rows, only
-- its first row may be empty, and every row is valid. Then the instance: the edge list is checked
-- by the GRAPH COLORING verifier, with each vertex coloured by its own name.
private def checkRaw (x w : List Bool) : Bool :=
  let N := firstFrame x
  let D := firstFrame (afterFrame x)
  let y := afterFrame (afterFrame x)
  let S := firstFrame y
  let T := firstFrame (afterFrame y)
  let J := firstFrame (afterFrame (afterFrame y))
  let k := afterFrame (afterFrame (afterFrame y))
  (bitDecode (α := Inst) x).isSome &&
    (bitDecode (α := List (List ℕ)) w).any (fun C => decide C.flatten.Nodup) &&
    frameCountEq J w && allF (fun _ b => frameLt [] b) [] (afterFrame w) &&
    allF rowRaw (delimit D ++ (delimit S ++ (delimit T ++ k))) w &&
    GraphColoring.Verification.gcCheck (delimit N ++ (delimit D ++ N)) D &&
    (!decide (decodeNat S = decodeNat T) && decide (decodeNat S < decodeNat N) &&
      decide (decodeNat T < decodeNat N)) &&
    (decide (decodeNat [] < decodeNat J) && decide (decodeNat [] < decodeNat k) &&
      !decide (decodeNat N < decodeNat J) && !decide (decodeNat N < decodeNat k))

private def verify (q : List Bool × List Bool) : Bool := checkRaw q.1 q.2

/-! ### What the verifier checks -/

private theorem rowRaw_eq {D S T k b : List Bool} {E : List (ℕ × ℕ)} {r : List ℕ}
    (hE : bitDecode D = some E) (hr : bitDecode b = some r) :
    rowRaw (delimit D ++ (delimit S ++ (delimit T ++ k))) b =
      decide (RowOk E (decodeNat S) (decodeNat T) (decodeNat k) r) := by
  have h0 : bitDecode (delimit [] ++ b) = some (0 :: r) := by
    rw [decode_list_delimit, hr]
    rfl
  have hs : bitDecode (delimit S ++ b) = some (decodeNat S :: r) := by
    rw [decode_list_delimit, hr]
    rfl
  have ht : bitDecode (b ++ delimit T) = some (r ++ [decodeNat T]) := by
    obtain ⟨qs, hq, hqs⟩ := MinimumEquivalentDigraph.list_frames hr
    rw [hq, show delimit T = ([T].map delimit).flatten by simp, ← List.flatten_append,
      ← List.map_append]
    exact decode_frames (List.rel_append hqs
      (List.Forall₂.cons (show bitDecode (α := ℕ) T = some (decodeNat T) from rfl) .nil))
  have hmem (V : List Bool) : anyF (fun v a => decide (decodeNat a = decodeNat v)) V b =
      r.any fun a => decide (a = decodeNat V) :=
    anyF_decode hr fun q a hq => by rw [Option.some.inj hq]
  -- A step uses an edge record exactly when the decoded pair is listed in either orientation.
  have hlink (A B : List Bool) :
      anyF (fun p e => decide ((decodeNat (firstFrame p), decodeNat (afterFrame p)) =
          (decodeNat (firstFrame e), decodeNat (afterFrame e))) ||
        decide ((decodeNat (afterFrame p), decodeNat (firstFrame p)) =
          (decodeNat (firstFrame e), decodeNat (afterFrame e)))) (delimit A ++ B) D =
        decide ((decodeNat A, decodeNat B) ∈ E ∨ (decodeNat B, decodeNat A) ∈ E) := by
    rw [anyF_decode (Q := fun e => decide ((decodeNat A, decodeNat B) = e) ||
      decide ((decodeNat B, decodeNat A) = e)) hE]
    · rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨e, he, rfl | rfl⟩
        · exact Or.inl he
        · exact Or.inr he
      · rintro (h | h)
        · exact ⟨_, h, Or.inl rfl⟩
        · exact ⟨_, h, Or.inr rfl⟩
    · rintro q ⟨u, v⟩ hq
      obtain ⟨hu, hv⟩ := decode_pair_fields hq
      simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj hu, Option.some.inj hv]
  have hall := all2_decode (c := D) (Q := fun a b => decide ((a, b) ∈ E ∨ (b, a) ∈ E))
    (P := fun D a b => anyF
      (fun p e => decide ((decodeNat (firstFrame p), decodeNat (afterFrame p)) =
          (decodeNat (firstFrame e), decodeNat (afterFrame e))) ||
        decide ((decodeNat (afterFrame p), decodeNat (firstFrame p)) =
          (decodeNat (firstFrame e), decodeNat (afterFrame e)))) (delimit a ++ b) D) hs ht
    (fun _ _ _ _ ha hb => by rw [hlink, Option.some.inj ha, Option.some.inj hb])
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode h0, hmem, hall]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, RowOk, ← List.cons_append,
    List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_false,
    decide_eq_true_eq, List.all_eq_true, List.length_cons, List.length_append, List.length_nil,
    not_lt]
  constructor
  · rintro ⟨⟨⟨hk, hs'⟩, ht'⟩, -, hz⟩
    exact ⟨by omega, fun h => hs' _ h rfl, fun h => ht' _ h rfl, trivial, fun h => hz _ h⟩
  · rintro ⟨hk, hs', ht', -, hz⟩
    exact ⟨⟨⟨by omega, fun x hx h => hs' (h ▸ hx)⟩, fun x hx h => ht' (h ▸ hx)⟩, trivial,
      fun p hp => hz hp⟩

private theorem checkRaw_iff {x w : List Bool} {i : Inst} {C : List (List ℕ)}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = true ↔ WellFormed i ∧ Fits i C := by
  obtain ⟨n, E, s, t, J, K⟩ := i
  obtain ⟨hN, h₁⟩ := decode_pair_fields hx
  obtain ⟨hD, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hS, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hT, h₄⟩ := decode_pair_fields h₃
  obtain ⟨hJ, hK⟩ := decode_pair_fields h₄
  have hgc : GraphColoring.Verification.gcCheck
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x))
      (firstFrame (afterFrame x)) = true ↔ GraphColoring.WellFormed (n, E, n) := by
    have hdec : bitDecode (α := GraphColoring.GraphColoringInstance)
        (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
        some (n, E, n) := by
      rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
      simp only [Option.bind_some]
      rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
      simp [hN, hD]
    rw [GraphColoring.Verification.gcCheck, hdec, hD]
    refine ⟨fun h => (GraphColoring.Verification.sound h).1, fun hw => ?_⟩
    have hrec : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
      simpa using GraphColoring.Verification.recs_map E id
    simp only [GraphColoring.Verification.ok, hrec, GraphColoring.Verification.allPairs_iff,
      List.pairwise_map, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
      List.mem_map]
    obtain ⟨hnd, hall⟩ := hw
    refine ⟨⟨by simpa using eq_or_ne n 0, ?_⟩, hnd.imp_of_mem ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      obtain ⟨h₁, h₂, h₃, -⟩ := hall e he
      exact (GraphColoring.Verification.single_iff ..).mpr ⟨h₁, h₂, h₁, h₂, h₃, h₃⟩
    · intro a b ha hb hab
      rw [GraphColoring.Verification.pairOk_iff]
      refine ⟨fun h => hab (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
      apply (hall a ha).2.2.2
      have hba : b = (a.2, a.1) := Prod.ext h.2.symm h.1.symm
      exact hba ▸ hb
  have hnodup : ((bitDecode (α := List (List ℕ)) w).any fun C => decide C.flatten.Nodup) =
      decide C.flatten.Nodup := by
    rw [hw]
    rfl
  have hafter : bitDecode (α := List (List ℕ)) (afterFrame w) = some C.tail := by
    obtain ⟨ps, hps, hfr⟩ := MinimumEquivalentDigraph.list_frames hw
    rw [hps]
    cases hfr with
    | nil => rfl
    | cons _ hrest =>
      rw [List.map_cons, List.flatten_cons, afterFrame_delimit, List.tail_cons]
      exact decode_frames hrest
  have htail : allF (fun _ b => frameLt [] b) [] (afterFrame w) =
      C.tail.all fun r => decide (decodeNat [] < r.length) :=
    allF_decode hafter fun b r hb => frameLt_decode hb []
  have hrows := allF_decode (P := rowRaw)
    (Q := fun r => decide (RowOk E s t K r)) (x := w) (as := C)
    (c := delimit (firstFrame (afterFrame x)) ++
      (delimit (firstFrame (afterFrame (afterFrame x))) ++
        (delimit (firstFrame (afterFrame (afterFrame (afterFrame x)))) ++
          afterFrame (afterFrame (afterFrame (afterFrame (afterFrame x))))))) hw
    (fun b r hb => by
      rw [rowRaw_eq hD hb, Option.some.inj hS, Option.some.inj hT, Option.some.inj hK])
  simp only [checkRaw, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true, hgc,
    decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, frameCountEq_decode hw, hnodup, htail, hrows, List.all_eq_true,
    Option.some.inj hN, Option.some.inj hS, Option.some.inj hT, Option.some.inj hJ,
    Option.some.inj hK]
  have h0 : decodeNat [] = 0 := rfl
  simp only [h0, WellFormed, Fits, GraphColoring.WellFormed, not_lt, List.length_pos_iff]
  tauto

/-! ### The verifier runs in polynomial time -/

private theorem polyRow : IsPolyTime fun z => rowRaw (firstFrame z) (afterFrame z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hS := (f.comp a).comp f
  have hT := ((f.comp a).comp a).comp f
  have hin : IsPolyTime fun z => decide (decodeNat (afterFrame z) = decodeNat (firstFrame z)) :=
    polyNatEq a f
  -- The two orientations of an edge record, compared field by field.
  have hpair := combine Bool.or
    (combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a)))
    (combine Bool.and (polyNatEq (f.comp a) (a.comp f)) (polyNatEq (f.comp f) (a.comp a)))
  refine combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (polyFrameLt (((f.comp a).comp a).comp a) (polyAppend (polyConst (delimit [])) a)))
    (polyNotB (polyAnyF hin hS a))) (polyNotB (polyAnyF hin hT a)))
    (polyAll2 (polyAnyF ?_ (polyPack (a.comp f) (a.comp a)) f) (f.comp f) (polyPack hS a)
      (polyAppend a (hT.comp polyDelimit)))
  convert hpair using 2 with z
  simp only [Function.comp_apply, Prod.mk.injEq, Bool.decide_and]

private theorem polyCheck {X W : List Bool → List Bool} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun z => checkRaw (X z) (W z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hN := hX.comp f
  have hD := (hX.comp a).comp f
  have hy := (hX.comp a).comp a
  have hS := hy.comp f
  have hT := (hy.comp a).comp f
  have hJ := ((hy.comp a).comp a).comp f
  have hk := ((hy.comp a).comp a).comp a
  have h0 := polyConst ([] : List Bool)
  have hgc := (polyPair (polyPack hN (polyPack hD hN)) hD).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  -- Repetitions across the rows are found on the flattened list `unframeBits w`.
  have hnd : IsPolyTime fun z =>
      (bitDecode (α := List (List ℕ)) (W z)).any fun C => decide C.flatten.Nodup := by
    have hdec : PolyDecodable (List (List ℕ)) :=
      polyDecodable_list (polyDecodable_list polyDecodable_nat)
    have h := combine Bool.and (hdec _ hW)
      (BanksWinner.polyNodupNat (hW.comp (show IsPolyTime unframeBits from polyBlocks _ _ _)))
    convert h using 1 with z
    funext z
    cases hz : bitDecode (α := List (List ℕ)) (W z) with
    | none => rfl
    | some C => simp [decode_unframe hz]
  have htail := polyAllF (P := fun _ b => frameLt [] b) (polyFrameLt h0 a) h0 (hW.comp a)
  have hrows := polyAllF polyRow (polyPack hD (polyPack hS (polyPack hT hk))) hW
  have hn := polyDecodable_nat
  have hinst : PolyDecodable Inst := polyDecodable_prod hn (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod hn hn))
    (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn))))
  have hends := combine Bool.and (combine Bool.and (polyNotB (polyNatEq hS hT)) (polyNatLt hS hN))
    (polyNatLt hT hN)
  have hsizes := combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt h0 hJ)
    (polyNatLt h0 hk)) (polyNotB (polyNatLt hN hJ))) (polyNotB (polyNatLt hN hk))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (hinst _ hX) hnd) (polyFrameCountEq hJ hW)) htail) hrows)
    hgc) hends) hsizes

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  refine polyFromRaw (polyCheck (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### Membership in NP -/

/-- **MAXIMUM LENGTH-BOUNDED DISJOINT PATHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maximumLengthBoundedDisjointPaths_mem_NP :
    maximumLengthBoundedDisjointPathsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨(2 * Polynomial.X + 1) *
      (2 * (2 * Polynomial.X * (2 * (Polynomial.X + 1) + 1)) + 1), verify, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [maximumLengthBoundedDisjointPathsDec, hx, verify, checkRaw]
  | some i =>
    simp only [maximumLengthBoundedDisjointPathsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, hC⟩ := fits_of_feasible hw hf
      refine ⟨bitEncode C, by simpa using size_le hx hw hC, ?_⟩
      exact (checkRaw_iff hx (bitDecode_bitEncode C)).mpr ⟨hw, hC⟩
    · rintro ⟨w, -, hv⟩
      rcases hC : bitDecode (α := List (List ℕ)) w with _ | C
      · revert hv
        simp [verify, checkRaw, hC]
      · obtain ⟨hw, hfit⟩ := (checkRaw_iff hx hC).mp hv
        exact ⟨hw, feasible_of_fits hw hfit⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPaths
