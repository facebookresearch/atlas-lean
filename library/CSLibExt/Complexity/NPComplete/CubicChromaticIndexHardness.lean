/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicChromaticIndexMemNP
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

/-!
# CHROMATIC INDEX of cubic graphs (edge 3-colorability) is NP-hard

SAT has a polynomial-time many-one reduction to the problem whether the edges of a cubic graph can
be colored with three colors so that edges sharing an endpoint get different colors. It preserves
the answer on every bit string, including those that encode no formula.

The hardness result is due to I. Holyer, *The NP-completeness of edge-coloring*, SIAM Journal on
Computing 10(4) (1981), 718-720 (not read; unverified). It is the case `K = 3` of cubic graphs of
CHROMATIC INDEX, which M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), treat in a comment on problem [GT4]
(not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.CubicChromaticIndex

/-! ### A cubic graph from a relation on a list -/

section Listed

variable {V : Type} (L : List V) (A : V → V → Bool)

/-- The pairs of positions `i < j` whose entries are related. -/
private def pairs : List (ℕ × ℕ) :=
  L.zipIdx.flatMap fun v => L.zipIdx.flatMap fun w =>
    if decide (v.2 < w.2) && A v.1 w.1 then [(v.2, w.2)] else []

/-- The graph on the positions of `L` in which related entries are adjacent. -/
private def listed : CubicChromaticIndexInstance := (L.length, pairs L A)

variable {L A}

private theorem mem_pairs {i j : ℕ} : (i, j) ∈ pairs L A ↔
    i < j ∧ ∃ v w, L[i]? = some v ∧ L[j]? = some w ∧ A v w = true := by
  simp only [pairs, List.mem_flatMap, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨v, i', hv, w, j', hw, h⟩
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hc.1, v, w, hv, hw, hc.2⟩
    · simp at h
  · rintro ⟨hij, v, w, hv, hw, h⟩
    exact ⟨v, i, hv, w, j, hw, by simp [hij, h]⟩

private theorem nodup_pairs : (pairs L A).Nodup := by
  have hp : L.zipIdx.Pairwise fun a b => a.2 ≠ b.2 := by
    have h : (L.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]; exact List.nodup_range'
    exact List.pairwise_map.mp h
  have hi (v w : V × ℕ) (p : ℕ × ℕ)
      (h : p ∈ if decide (v.2 < w.2) && A v.1 w.1 then [(v.2, w.2)] else []) :
      p = (v.2, w.2) := by
    split at h <;> simp_all
  refine List.nodup_flatMap.mpr ⟨fun v _ => List.nodup_flatMap.mpr ⟨fun w _ => ?_, ?_⟩, ?_⟩
  · split <;> simp
  · refine hp.imp fun {w w'} hne => List.disjoint_left.mpr fun p h h' => hne ?_
    exact (Prod.mk.inj ((hi _ _ _ h).symm.trans (hi _ _ _ h'))).2
  · refine hp.imp fun {v v'} hne => List.disjoint_left.mpr fun p h h' => hne ?_
    obtain ⟨w, -, hw⟩ := List.mem_flatMap.mp h
    obtain ⟨w', -, hw'⟩ := List.mem_flatMap.mp h'
    exact (Prod.mk.inj ((hi _ _ _ hw).symm.trans (hi _ _ _ hw'))).1

variable (hs : ∀ v ∈ L, ∀ w ∈ L, A v w = true → A w v = true) (hi : ∀ v ∈ L, A v v = false)

include hs hi in
private theorem listed_adj (i j : Fin L.length) :
    (Graph (listed L A)).Adj i j ↔ A L[i] L[j] = true := by
  have key (a b : Fin L.length) : ((a : ℕ), (b : ℕ)) ∈ pairs L A ↔
      a < b ∧ A L[a] L[b] = true := by
    rw [mem_pairs]
    refine and_congr Iff.rfl ⟨fun ⟨v, w, hv, hw, h⟩ => ?_, fun h =>
      ⟨_, _, List.getElem?_eq_getElem a.isLt, List.getElem?_eq_getElem b.isLt, h⟩⟩
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hv
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hw
    exact h
  change (SimpleGraph.fromRel fun a b : Fin L.length => ((a : ℕ), (b : ℕ)) ∈ pairs L A).Adj i j ↔ _
  rw [SimpleGraph.fromRel_adj, key, key]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h.2
    · exact hs _ (List.getElem_mem _) _ (List.getElem_mem _) h.2
  · intro h
    have hne : i ≠ j := by
      rintro rfl
      simp [hi _ (List.getElem_mem i.isLt)] at h
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact .inl ⟨hl, h⟩
    · exact .inr ⟨hl, hs _ (List.getElem_mem _) _ (List.getElem_mem _) h⟩

/-- Every entry has exactly three related entries. -/
private def Cubic (L : List V) (A : V → V → Bool) : Prop :=
  ∀ v ∈ L, ∃ a ∈ L, ∃ b ∈ L, ∃ c ∈ L, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∀ w ∈ L, A v w = true ↔ w = a ∨ w = b ∨ w = c

include hs hi in
private theorem listed_wellFormed (hL : L.Nodup) (hc : Cubic L A) : WellFormed (listed L A) := by
  classical
  have hdeg (v : Fin L.length) [Fintype ((Graph (listed L A)).neighborSet v)] :
      (Graph (listed L A)).degree (V := Fin L.length) v = 3 := by
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hA'⟩ := hc L[v] (List.getElem_mem _)
    let f : Fin 3 → V := ![a, b, c]
    have hf : Function.Injective f := by
      intro p q h
      fin_cases p <;> fin_cases q <;> first
        | rfl
        | exact absurd h (by assumption)
        | exact absurd h.symm (by assumption)
    have hm (p : Fin 3) : f p ∈ L := by fin_cases p <;> assumption
    have hA (w : V) (hw : w ∈ L) : A L[v] w = true ↔ ∃ p, f p = w := by
      rw [hA' w hw]
      simp [f, Fin.exists_fin_succ, eq_comm]
    choose g hg hgf using fun p => List.getElem_of_mem (hm p)
    let e : Fin 3 → (Graph (listed L A)).neighborSet (V := Fin L.length) v := fun p =>
      ⟨⟨g p, hg p⟩, (listed_adj hs hi v ⟨g p, hg p⟩).mpr
        ((hA _ (List.getElem_mem _)).mpr ⟨p, (hgf p).symm⟩)⟩
    have he : Function.Bijective e := by
      constructor
      · intro p q h
        have h' : g p = g q := congrArg (fun z => (z.val : Fin L.length).val) h
        exact hf (by rw [← hgf p, ← hgf q]; simp only [h'])
      · rintro ⟨w, hw⟩
        obtain ⟨p, hp⟩ := (hA _ (List.getElem_mem w.isLt)).mp ((listed_adj hs hi v w).mp hw)
        exact ⟨p, Subtype.ext (Fin.ext ((hL.getElem_inj_iff).mp ((hgf p).trans hp)))⟩
    exact (SimpleGraph.card_neighborSet_eq_degree (V := Fin L.length) _ v).symm.trans
      ((Fintype.card_congr (Equiv.ofBijective e he)).symm.trans (Fintype.card_fin 3))
  refine ⟨⟨nodup_pairs, fun ⟨i, j⟩ he => ?_⟩, fun v => hdeg v⟩
  obtain ⟨hij, v, w, hv, hw, -⟩ := mem_pairs.mp he
  exact ⟨(List.getElem?_eq_some_iff.mp hv).1, (List.getElem?_eq_some_iff.mp hw).1, hij.ne,
    fun h => absurd (mem_pairs.mp h).1 (Nat.lt_asymm hij)⟩

include hs hi in
private theorem listed_feasible (hL : L.Nodup) :
    CubicChromaticIndexFeasible (listed L A) ↔ ∃ c : V → V → Fin 3,
      (∀ v ∈ L, ∀ w ∈ L, A v w = true → c v w = c w v) ∧
        ∀ v ∈ L, ∀ w ∈ L, ∀ w' ∈ L, A v w = true → A v w' = true → w ≠ w' → c v w ≠ c v w' := by
  classical
  let G : SimpleGraph (Fin L.length) := Graph (listed L A)
  have hadj (i j : Fin L.length) : G.Adj i j ↔ A L[i] L[j] = true := listed_adj hs hi i j
  constructor
  · rintro ⟨C⟩
    change G.lineGraph.Coloring (Fin 3) at C
    let c (v w : V) : Fin 3 := if h : ∃ i j : Fin L.length, L[i] = v ∧ L[j] = w ∧ G.Adj i j then
      C ⟨s(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.2.2⟩ else 0
    have hc (i j : Fin L.length) (h : G.Adj i j) : c L[i] L[j] = C ⟨s(i, j), h⟩ := by
      have hx : ∃ i' j' : Fin L.length, L[i'] = L[i] ∧ L[j'] = L[j] ∧ G.Adj i' j' :=
        ⟨i, j, rfl, rfl, h⟩
      have h₁ : hx.choose = i :=
        Fin.ext ((hL.getElem_inj_iff).mp hx.choose_spec.choose_spec.1)
      have h₂ : hx.choose_spec.choose = j :=
        Fin.ext ((hL.getElem_inj_iff).mp hx.choose_spec.choose_spec.2.1)
      simp only [c, hx, dite_true]
      exact congrArg C (Subtype.ext (congrArg₂ (fun a b => s(a, b)) h₁ h₂))
    refine ⟨c, fun v hv w hw h => ?_, fun v hv w hw w' hw' h h' hne => ?_⟩
    · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have ha := (hadj ⟨i, hi'⟩ ⟨j, hj⟩).mpr h
      rw [show c L[i] L[j] = _ from hc ⟨i, hi'⟩ ⟨j, hj⟩ ha,
        show c L[j] L[i] = _ from hc ⟨j, hj⟩ ⟨i, hi'⟩ ha.symm]
      exact congrArg C (Subtype.ext Sym2.eq_swap)
    · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw'
      have ha := (hadj ⟨i, hi'⟩ ⟨j, hj⟩).mpr h
      have hb := (hadj ⟨i, hi'⟩ ⟨k, hk⟩).mpr h'
      rw [show c L[i] L[j] = _ from hc ⟨i, hi'⟩ ⟨j, hj⟩ ha,
        show c L[i] L[k] = _ from hc ⟨i, hi'⟩ ⟨k, hk⟩ hb]
      refine C.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨fun he => hne ?_, ⟨i, hi'⟩, ?_, ?_⟩)
      · have := Sym2.congr_right.mp (congrArg Subtype.val he)
        simp only [Fin.mk.injEq] at this
        simp only [this]
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_left _ _
  · rintro ⟨c, hsym, hpr⟩
    let c' (i j : Fin L.length) : Fin 3 := if i < j then c L[i] L[j] else c L[j] L[i]
    have hc' (i j : Fin L.length) (h : G.Adj i j) : c' i j = c L[i] L[j] := by
      simp only [c']
      split
      · rfl
      · exact hsym _ (List.getElem_mem _) _ (List.getElem_mem _) ((hadj j i).mp h.symm)
    have hsw (i j : Fin L.length) : c' i j = c' j i := by
      rcases lt_trichotomy i j with h | rfl | h
      · simp [c', h, not_lt.mpr h.le]
      · rfl
      · simp [c', h, not_lt.mpr h.le]
    refine ⟨SimpleGraph.Coloring.mk (G := G.lineGraph) (fun e => Sym2.lift ⟨c', hsw⟩ e.val) ?_⟩
    rintro ⟨e, he⟩ ⟨f, hf⟩ h
    obtain ⟨hne, v, hv, hw⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hv
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hw
    have ha : G.Adj v a := he
    have hb : G.Adj v b := hf
    simp only [Sym2.lift_mk]
    rw [hc' _ _ ha, hc' _ _ hb]
    refine hpr _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _)
      ((hadj _ _).mp ha) ((hadj _ _).mp hb) fun hab => hne ?_
    have : a = b := Fin.ext ((hL.getElem_inj_iff).mp hab)
    simp only [this]

end Listed

/-! ### Inverters, clause cycles and their attachments -/

-- An inverter is the Petersen graph without a path on three vertices. One edge leaves it at each
-- of its vertices `0, …, 4`. In every coloring either the edges leaving at `0` and `1` or those
-- leaving at `2` and `3` have the same color, but not both; compare the inverting component of
-- Holyer (1981) (not read; unverified). Each variable gets a chain of inverters, the edges leaving
-- one at `2` and `3` entering the next at `0` and `1`, so "same color" alternates along the chain.
-- For a false literal this makes the edges leaving two consecutive inverters at `4` have the same
-- color; for a true one they need not. Each clause gets a cycle with seven vertices, attached to
-- the chains by two edges for each of its three literals. If the two edges of every literal had the
-- same color, two edges of the cycle meeting at its last vertex would have the same color.

/-- A literal: a variable and its sign. -/
private abbrev Lit := ℕ × Bool

/-- A site `(x, i, r)`: vertex `r < 7` of inverter `i` of variable `x`, or, for `7 ≤ r < 14` and
`i = 0`, vertex `r - 7` of the cycle of clause `x`. -/
private abbrev Site := ℕ × ℕ × ℕ

/-- The edges inside an inverter (vertices `0, …, 6`) and inside a clause cycle (`7, …, 13`). -/
private def edges : List (ℕ × ℕ) :=
  [(0, 6), (0, 3), (1, 5), (1, 2), (2, 6), (3, 5), (4, 5), (4, 6),
    (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 7)]

private def joined (r s : ℕ) : Bool := decide ((r, s) ∈ edges) || decide ((s, r) ∈ edges)

private def lit (ls : List Lit) (t : ℕ) : Lit := ls.getD t (0, false)

/-- The inverter to which vertex `a < 6` of the cycle of clause `j` is attached. Literal number `t`
of the formula, literal `t % 3` of clause `t / 3`, uses the inverters `4 * t, …, 4 * t + 3`. -/
private def hook (ls : List Lit) (j a : ℕ) : ℕ :=
  4 * (3 * j + a / 2) + (a % 2 + if (lit ls (3 * j + a / 2)).2 then 0 else 1)

/-- The other end of the edge leaving a gadget at a site which starts such an edge. -/
private def mate (ls : List Lit) (u : Site) : Site :=
  if decide (u.2.2 < 7) then (u.1, u.2.1 + 1, u.2.2 - 2)
  else ((lit ls (3 * u.1 + (u.2.2 - 7) / 2)).1, hook ls u.1 (u.2.2 - 7), 4)

/-- An edge leaves the gadget of `u` at `u` and enters the gadget of `w` at `w`. -/
private def link (ls : List Lit) (u w : Site) : Bool :=
  decide (u.2.2 ∈ [2, 3, 7, 8, 9, 10, 11, 12]) && decide (mate ls u = w)

private def linked (ls : List Lit) (u w : Site) : Bool := link ls u w || link ls w u

/-- The sites of the variables in `vs` and of `J` clauses. -/
private def sites (vs : List ℕ) (J : ℕ) : List Site :=
  (vs.flatMap fun x => (List.range (12 * J)).flatMap fun i => (List.range 7).map fun r => (x, i, r))
    ++ (List.range J).flatMap fun j => (List.range 7).map fun a => (j, 0, 7 + a)

/-- Two copies of the sites. -/
private def names (U : List Site) : List (Bool × Site) :=
  [false, true].flatMap fun b => U.map fun u => (b, u)

/-- Adjacency of the two copies: inside a gadget, between gadgets, and between the copies of a site
whose outgoing edge has no other end. -/
private def near (ls : List Lit) (U : List Site) (v w : Bool × Site) : Bool :=
  if v.1 == w.1 then
    (decide (v.2.1 = w.2.1) && decide (v.2.2.1 = w.2.2.1) && joined v.2.2.2 w.2.2.2) ||
      linked ls v.2 w.2
  else decide (v.2 = w.2) && !decide (v.2.2.2 ∈ [5, 6]) && !U.any (linked ls v.2)

variable {vs : List ℕ} {J : ℕ} {ls : List Lit} {x i r s : ℕ}

private theorem mem_sites : (x, i, r) ∈ sites vs J ↔
    (x ∈ vs ∧ i < 12 * J ∧ r < 7) ∨ (x < J ∧ i = 0 ∧ 7 ≤ r ∧ r < 14) := by
  simp only [sites, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro (⟨x', hx, i', hi, r', hr, rfl, rfl, rfl⟩ | ⟨j, hj, a, ha, rfl, rfl, rfl⟩)
    · exact .inl ⟨hx, hi, hr⟩
    · exact .inr ⟨hj, rfl, by omega, by omega⟩
  · rintro (⟨hx, hi, hr⟩ | ⟨hj, rfl, h₁, h₂⟩)
    · exact .inl ⟨x, hx, i, hi, r, hr, rfl, rfl, rfl⟩
    · exact .inr ⟨x, hj, r - 7, by omega, rfl, rfl, by omega⟩

private theorem site_lt (hu : (x, i, r) ∈ sites vs J) : r < 14 := by
  have := mem_sites.mp hu
  omega

private theorem nodup_sites (hv : vs.Nodup) : (sites vs J).Nodup := by
  have hr (x i c : ℕ) : ((List.range 7).map fun r => ((x, i, c + r) : Site)).Nodup :=
    List.nodup_range.map fun a b h => by simpa using h
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun x _ => List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩, ?_⟩
    · simpa using hr x i 0
    · refine List.nodup_range.imp fun {i i'} hne => List.disjoint_left.mpr fun p h h' => hne ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      obtain ⟨_, _, h'⟩ := List.mem_map.mp h'
      exact (congrArg (fun p : Site => p.2.1) h').symm
    · refine hv.imp fun {x x'} hne => List.disjoint_left.mpr fun p h h' => hne ?_
      obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨_, _, h'⟩ := List.mem_flatMap.mp h'
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      obtain ⟨_, _, h'⟩ := List.mem_map.mp h'
      exact (congrArg (fun p : Site => p.1) h').symm
  · refine List.nodup_flatMap.mpr ⟨fun j _ => hr j 0 7, ?_⟩
    refine List.nodup_range.imp fun {j j'} hne => List.disjoint_left.mpr fun p h h' => hne ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨_, _, h'⟩ := List.mem_map.mp h'
    exact (congrArg (fun p : Site => p.1) h').symm
  · rintro p hp q hq rfl
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hp
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hq
    obtain ⟨a, _, h⟩ := List.mem_map.mp h
    have := congrArg (fun p : Site => p.2.2) h
    have := List.mem_range.mp hr
    dsimp only at *
    omega

private theorem mem_names {U : List Site} {b : Bool} {u : Site} : (b, u) ∈ names U ↔ u ∈ U := by
  cases b <;> simp [names]

private theorem nodup_names {U : List Site} (hU : U.Nodup) : (names U).Nodup := by
  have h (b : Bool) : (U.map fun u => (b, u)).Nodup := hU.map fun a c h => by simpa using h
  simp only [names, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine List.nodup_append.mpr ⟨h _, h _, ?_⟩
  rintro p hp q hq rfl
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨_, _, h⟩ := List.mem_map.mp hq
  exact absurd (congrArg Prod.fst h) (by simp)

private theorem joined_symm : joined r s = joined s r := Bool.or_comm _ _

/-- The neighbors of a vertex inside its gadget: three at the vertices `5` and `6` of an inverter,
two at the others. -/
private def inner : ℕ → List ℕ
  | 0 => [6, 3] | 1 => [5, 2] | 2 => [6, 1] | 3 => [5, 0] | 4 => [5, 6] | 5 => [1, 3, 4]
  | 6 => [0, 2, 4] | 7 => [8, 13] | 8 => [7, 9] | 9 => [8, 10] | 10 => [9, 11] | 11 => [10, 12]
  | 12 => [11, 13] | 13 => [12, 7] | _ => []

private theorem joined_iff (hr : r < 14) : joined r s = true ↔ s ∈ inner r := by
  interval_cases r <;> simp [joined, edges, inner] <;> omega

private theorem hook_inj {j j' a a' : ℕ} (ha : a < 6) (ha' : a' < 6)
    (h : hook ls j a = hook ls j' a') : j = j' ∧ a = a' := by
  unfold hook at h
  have ht : 3 * j + a / 2 = 3 * j' + a' / 2 := by split_ifs at h <;> omega
  rw [ht] at h
  omega

private theorem mem_starts :
    r ∈ [2, 3, 7, 8, 9, 10, 11, 12] ↔ r = 2 ∨ r = 3 ∨ (7 ≤ r ∧ r < 13) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem link_iff {u w : Site} : link ls u w = true ↔
    (u.2.2 = 2 ∧ w = (u.1, u.2.1 + 1, 0)) ∨ (u.2.2 = 3 ∧ w = (u.1, u.2.1 + 1, 1)) ∨
      (∃ a < 6, u.2.2 = 7 + a ∧ w = ((lit ls (3 * u.1 + a / 2)).1, hook ls u.1 a, 4)) := by
  obtain ⟨x, i, r⟩ := u
  simp only [link, Bool.and_eq_true, decide_eq_true_eq, mem_starts, mate]
  constructor
  · rintro ⟨rfl | rfl | h, rfl⟩
    · simp
    · simp
    · have h7 : ¬ r < 7 := by omega
      exact .inr (.inr ⟨r - 7, by omega, by omega, by simp [h7]⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩)
    · simp
    · simp
    · exact ⟨by omega, by simp⟩

private theorem linked_symm {u w : Site} : linked ls u w = linked ls w u := Bool.or_comm _ _

/-- A site has at most one partner among the sites. -/
private theorem linked_unique {u w w' : Site} (hw : w ∈ sites vs J) (hw' : w' ∈ sites vs J)
    (h : linked ls u w = true) (h' : linked ls u w' = true) : w = w' := by
  obtain ⟨y, k, s⟩ := w
  obtain ⟨y', k', s'⟩ := w'
  rw [mem_sites] at hw hw'
  simp only [linked, Bool.or_eq_true, link_iff] at h h'
  rcases h with (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨a, ha, h₁, h₂⟩) | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨a, ha, h₁, h₂⟩ <;>
    rcases h' with (⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ | ⟨b, hb, h₃, h₄⟩) | ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ | ⟨b, hb, h₃, h₄⟩
  all_goals try (exfalso; subst_vars; simp at *; done)
  all_goals try (exfalso; subst_vars; simp at *; omega)
  · rw [h₂, h₄]
  · rw [h₂, h₄]
  · obtain rfl : a = b := by omega
    rw [h₂, h₄]
  · have h := h₂.symm.trans h₄
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · have h := h₂.symm.trans h₄
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · have h := h₂.symm.trans h₄
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := hook_inj ha hb h.2.1
    omega

private theorem linked_outer {u w : Site} (h : linked ls u w = true) : u.2.2 ∉ [5, 6] := by
  simp only [linked, Bool.or_eq_true, link_iff] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases h with (⟨h, -⟩ | ⟨h, -⟩ | ⟨a, _, h, -⟩) | (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨a, _, -, rfl⟩) <;>
    first | omega | simp

/-- Partners lie in different gadgets. -/
private theorem not_linked (h : r < 7 ↔ s < 7) : linked ls (x, i, r) (x, i, s) = false := by
  rw [Bool.eq_false_iff]
  simp only [ne_eq, linked, Bool.or_eq_true, link_iff, Prod.mk.injEq]
  rintro ((h' | h' | ⟨a, ha, h'⟩) | (h' | h' | ⟨a, ha, h'⟩)) <;> omega

private theorem inner_spec (hr : r < 14) (hs : s ∈ inner r) : s < 14 ∧ (r < 7 ↔ s < 7) := by
  interval_cases r <;> simp only [inner, List.mem_cons, List.not_mem_nil, or_false] at hs <;> omega

private theorem inner_mem (hu : (x, i, r) ∈ sites vs J) (hs : s ∈ inner r) :
    (x, i, s) ∈ sites vs J := by
  have := inner_spec (site_lt hu) hs
  refine mem_sites.mpr ?_
  rcases mem_sites.mp hu with h | h
  · exact .inl ⟨h.1, h.2.1, by omega⟩
  · exact .inr ⟨h.1, h.2.1, by omega⟩

private theorem inner_eq (hr : r < 14) (h : r ∉ [5, 6]) :
    ∃ a b, a ≠ b ∧ inner r = [a, b] := by
  interval_cases r <;> first | (simp at h; done) | exact ⟨_, _, by decide, rfl⟩

private theorem near_same {U : List Site} {b : Bool} {w : Site} (hr : r < 14) :
    near ls U (b, x, i, r) (b, w) = true ↔
      (∃ s ∈ inner r, w = (x, i, s)) ∨ linked ls (x, i, r) w = true := by
  obtain ⟨y, k, s⟩ := w
  simp only [near, beq_self_eq_true, ite_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, joined_iff hr, Prod.mk.injEq]
  refine or_congr_left ⟨fun ⟨⟨h₁, h₂⟩, h⟩ => ⟨s, h, h₁.symm, h₂.symm, rfl⟩, ?_⟩
  rintro ⟨s, h, rfl, rfl, rfl⟩
  exact ⟨⟨rfl, rfl⟩, h⟩

private theorem near_twin {U : List Site} {b : Bool} {u w : Site} :
    near ls U (b, u) (!b, w) = true ↔
      w = u ∧ u.2.2 ∉ [5, 6] ∧ ∀ w' ∈ U, linked ls u w' = false := by
  have hb : (b == !b) = false := by cases b <;> rfl
  simp only [near, hb, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_false, Bool.not_eq_true, and_assoc]
  exact and_congr_left fun _ => eq_comm

private theorem near_symm {U : List Site} {v w : Bool × Site} (h : near ls U v w = true) :
    near ls U w v = true := by
  obtain ⟨b, u⟩ := v
  obtain ⟨b', w⟩ := w
  by_cases hb : b = b'
  · subst hb
    simp only [near, beq_self_eq_true, ite_true, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h ⊢
    rw [joined_symm, linked_symm]
    exact h.imp_left fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨⟨h₁.symm, h₂.symm⟩, h₃⟩
  · have hb' : b' ≠ b := Ne.symm hb
    simp only [near, beq_iff_eq, hb, hb', ite_false, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h
    exact ⟨⟨rfl, h₁⟩, h₂⟩

private theorem near_irrefl {v : Bool × Site} (hv : v ∈ names (sites vs J)) :
    near ls (sites vs J) v v = false := by
  obtain ⟨b, x, i, r⟩ := v
  have hr := site_lt (mem_names.mp hv)
  rw [Bool.eq_false_iff, ne_eq, near_same hr, not_linked Iff.rfl]
  rintro (⟨s, hs, h⟩ | h)
  · obtain rfl : r = s := by simpa using h
    interval_cases r <;> simp [inner] at hs
  · simp at h

private theorem cubic_names : Cubic (names (sites vs J)) (near ls (sites vs J)) := by
  rintro ⟨b, x, i, r⟩ hv
  have hu := mem_names.mp hv
  have hr := site_lt hu
  have hin (s : ℕ) (hs : s ∈ inner r) : (b, x, i, s) ∈ names (sites vs J) :=
    mem_names.mpr (inner_mem hu hs)
  by_cases h56 : r ∈ [5, 6]
  · have hl (w : Site) : linked ls (x, i, r) w = false :=
      Bool.eq_false_iff.mpr fun h => linked_outer h h56
    obtain ⟨m, n, p, hmn, hmp, hnp, he⟩ : ∃ m n p, m ≠ n ∧ m ≠ p ∧ n ≠ p ∧ inner r = [m, n, p] := by
      have h : r = 5 ∨ r = 6 := by simpa using h56
      rcases h with rfl | rfl <;> exact ⟨_, _, _, by decide, by decide, by decide, rfl⟩
    refine ⟨_, hin m (by simp [he]), _, hin n (by simp [he]), _, hin p (by simp [he]),
      by simpa, by simpa, by simpa, ?_⟩
    rintro ⟨b', w⟩ -
    by_cases hb : b' = b
    · subst hb
      rw [near_same hr, hl, he]
      simp
    · obtain rfl : b' = !b := Bool.eq_not.mpr hb
      rw [near_twin]
      simp [h56]
  · obtain ⟨m, n, hmn, he⟩ := inner_eq hr h56
    have hm : m ∈ inner r := by simp [he]
    have hn : n ∈ inner r := by simp [he]
    by_cases hp : ∃ w ∈ sites vs J, linked ls (x, i, r) w = true
    · obtain ⟨w, hw, hl⟩ := hp
      have hne (s : ℕ) (hs : s ∈ inner r) : (b, x, i, s) ≠ (b, w) := by
        rintro h
        obtain rfl := (Prod.mk.inj h).2
        rw [not_linked (inner_spec hr hs).2] at hl
        simp at hl
      refine ⟨_, hin m hm, _, hin n hn, (b, w), mem_names.mpr hw, by simpa, hne m hm, hne n hn, ?_⟩
      rintro ⟨b', w'⟩ hw'
      by_cases hb : b' = b
      · subst hb
        have hl' : linked ls (x, i, r) w' = true ↔ w' = w :=
          ⟨fun h => linked_unique (mem_names.mp hw') hw h hl, fun h => h ▸ hl⟩
        rw [near_same hr, hl', he]
        simp [or_assoc]
      · obtain rfl : b' = !b := Bool.eq_not.mpr hb
        rw [near_twin]
        simp only [Prod.mk.injEq, Bool.not_eq_self, false_and, or_false, iff_false]
        rintro ⟨-, -, h⟩
        rw [h w hw] at hl
        simp at hl
    · have hp' : ∀ w ∈ sites vs J, linked ls (x, i, r) w = false := fun w hw => by
        simpa using fun h => hp ⟨w, hw, h⟩
      refine ⟨_, hin m hm, _, hin n hn, (!b, x, i, r), mem_names.mpr hu, by simpa, by simp,
        by simp, ?_⟩
      rintro ⟨b', w'⟩ hw'
      by_cases hb : b' = b
      · subst hb
        rw [near_same hr, hp' _ (mem_names.mp hw'), he]
        simp
      · obtain rfl : b' = !b := Bool.eq_not.mpr hb
        rw [near_twin]
        simp only [Prod.mk.injEq, Bool.not_eq_self, false_and, false_or, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, h56, hp'⟩⟩

/-! ### Colorings of the gadgets -/

/-- Colors `g` of the edges inside the gadgets and colors `y` of the edges leaving them. -/
private structure Coloring (ls : List Lit) (U : List Site) (g : ℕ → ℕ → ℕ → ℕ → Fin 3)
    (y : Site → Fin 3) : Prop where
  symm : ∀ x i r, (x, i, r) ∈ U → ∀ s ∈ inner r, g x i r s = g x i s r
  inside : ∀ x i r, (x, i, r) ∈ U → ∀ s ∈ inner r, ∀ t ∈ inner r, s ≠ t → g x i r s ≠ g x i r t
  outside : ∀ x i r, (x, i, r) ∈ U → r ∉ [5, 6] → ∀ s ∈ inner r, g x i r s ≠ y (x, i, r)
  partner : ∀ u ∈ U, ∀ w ∈ U, link ls u w = true → y u = y w

private theorem inner_symm (hr : r < 14) (hs : s ∈ inner r) : r ∈ inner s := by
  rwa [← joined_iff (inner_spec hr hs).1, joined_symm, joined_iff hr]

private theorem feasible_names (hv : vs.Nodup) :
    CubicChromaticIndexFeasible (listed (names (sites vs J)) (near ls (sites vs J))) ↔
      ∃ g y, Coloring ls (sites vs J) g y := by
  rw [listed_feasible (L := names (sites vs J)) (A := near ls (sites vs J))
    (fun _ _ _ _ => near_symm) (fun _ => near_irrefl) (nodup_names (nodup_sites hv))]
  constructor
  · rintro ⟨c, hsym, hpr⟩
    let U := sites vs J
    -- The third edge at a site leads to its partner or to its twin.
    have hout (u : Site) : ∃ w : Bool × Site, u ∈ U → u.2.2 ∉ [5, 6] →
        w ∈ names U ∧ near ls U (false, u) w = true ∧
          (∀ s ∈ inner u.2.2, w ≠ (false, u.1, u.2.1, s)) ∧
          ∀ w' ∈ U, linked ls u w' = true → w = (false, w') := by
      by_cases hp : ∃ w ∈ U, linked ls u w = true
      · obtain ⟨w, hw, hl⟩ := hp
        refine ⟨(false, w), fun hu h56 => ⟨mem_names.mpr hw, ?_, ?_, fun w' hw' hl' => ?_⟩⟩
        · obtain ⟨x, i, r⟩ := u
          exact (near_same (site_lt hu)).mpr (.inr hl)
        · rintro s hs h
          obtain ⟨x, i, r⟩ := u
          obtain rfl := (Prod.mk.inj h).2
          rw [not_linked (inner_spec (site_lt hu) hs).2] at hl
          simp at hl
        · rw [linked_unique hw hw' hl hl']
      · have hp' : ∀ w ∈ U, linked ls u w = false := fun w hw => by
          simpa using fun h => hp ⟨w, hw, h⟩
        refine ⟨(true, u), fun hu h56 => ⟨mem_names.mpr hu, ?_, ?_, fun w' hw' hl' => ?_⟩⟩
        · exact near_twin (b := false).mpr ⟨rfl, h56, hp'⟩
        · simp
        · rw [hp' w' hw'] at hl'
          simp at hl'
    choose o ho using hout
    refine ⟨fun x i r s => c (false, x, i, r) (false, x, i, s), fun u => c (false, u) (o u),
      ⟨?_, ?_, ?_, ?_⟩⟩
    · intro x i r hu s hs
      exact hsym _ (mem_names.mpr hu) _ (mem_names.mpr (inner_mem hu hs))
        ((near_same (site_lt hu)).mpr (.inl ⟨s, hs, rfl⟩))
    · intro x i r hu s hs t ht hst
      exact hpr _ (mem_names.mpr hu) _ (mem_names.mpr (inner_mem hu hs)) _
        (mem_names.mpr (inner_mem hu ht)) ((near_same (site_lt hu)).mpr (.inl ⟨s, hs, rfl⟩))
        ((near_same (site_lt hu)).mpr (.inl ⟨t, ht, rfl⟩)) (by simpa using hst)
    · intro x i r hu h56 s hs
      obtain ⟨h₁, h₂, h₃, -⟩ := ho (x, i, r) hu h56
      exact hpr _ (mem_names.mpr hu) _ (mem_names.mpr (inner_mem hu hs)) _ h₁
        ((near_same (site_lt hu)).mpr (.inl ⟨s, hs, rfl⟩)) h₂ (h₃ s hs).symm
    · intro u hu w hw h
      have hl : linked ls u w = true := by simp [linked, h]
      have hl' : linked ls w u = true := linked_symm.trans hl
      rw [(ho u hu (linked_outer hl)).2.2.2 w hw hl, (ho w hw (linked_outer hl')).2.2.2 u hu hl']
      refine hsym _ (mem_names.mpr hu) _ (mem_names.mpr hw) ?_
      obtain ⟨x, i, r⟩ := u
      exact (near_same (site_lt hu)).mpr (.inr hl)
  · rintro ⟨g, y, hc⟩
    have hy {u w : Site} (hu : u ∈ sites vs J) (hw : w ∈ sites vs J)
        (h : linked ls u w = true) : y u = y w := by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact hc.partner u hu w hw h
      · exact (hc.partner w hw u hu h).symm
    let c (v w : Bool × Site) : Fin 3 :=
      if v.1 = w.1 ∧ v.2.1 = w.2.1 ∧ v.2.2.1 = w.2.2.1 ∧ w.2.2.2 ∈ inner v.2.2.2 then
        g v.2.1 v.2.2.1 v.2.2.2 w.2.2.2 else y v.2
    have hcin {b : Bool} {x i r s : ℕ} (hs : s ∈ inner r) :
        c (b, x, i, r) (b, x, i, s) = g x i r s := by simp [c, hs]
    -- A related name is a neighbor in the gadget, or is reached by the edge leaving the gadget.
    have hcase {v w : Bool × Site} (hv : v ∈ names (sites vs J)) (hw : w ∈ names (sites vs J))
        (h : near ls (sites vs J) v w = true) :
        (∃ s ∈ inner v.2.2.2, w = (v.1, v.2.1, v.2.2.1, s)) ∨
          (v.2.2.2 ∉ [5, 6] ∧ c v w = y v.2 ∧ y v.2 = y w.2 ∧ c w v = y w.2 ∧
            ∀ w' ∈ names (sites vs J), near ls (sites vs J) v w' = true →
              (∃ s ∈ inner v.2.2.2, w' = (v.1, v.2.1, v.2.2.1, s)) ∨ w' = w) := by
      obtain ⟨b, x, i, r⟩ := v
      obtain ⟨b', w⟩ := w
      have hu := mem_names.mp hv
      have hw' := mem_names.mp hw
      by_cases hb : b' = b
      · subst hb
        rcases (near_same (site_lt hu)).mp h with ⟨s, hs, rfl⟩ | hl
        · exact .inl ⟨s, hs, rfl⟩
        · refine .inr ⟨linked_outer hl, ?_, hy hu hw' hl, ?_, ?_⟩
          · refine ite_eq_right_iff.mpr fun ⟨_, h₁, h₂, h₃⟩ => ?_
            obtain ⟨y, k, s⟩ := w
            obtain rfl : x = y := h₁
            obtain rfl : i = k := h₂
            rw [not_linked (inner_spec (site_lt hu) h₃).2] at hl
            simp at hl
          · refine ite_eq_right_iff.mpr fun ⟨_, h₁, h₂, h₃⟩ => ?_
            obtain ⟨y, k, s⟩ := w
            obtain rfl : y = x := h₁
            obtain rfl : k = i := h₂
            rw [linked_symm, not_linked (inner_spec (site_lt hw') h₃).2] at hl
            simp at hl
          · rintro ⟨b'', w'⟩ hw'' h'
            by_cases hb : b'' = b'
            · subst hb
              rcases (near_same (site_lt hu)).mp h' with ⟨s, hs, rfl⟩ | hl'
              · exact .inl ⟨s, hs, rfl⟩
              · exact .inr (by rw [linked_unique (mem_names.mp hw'') hw' hl' hl])
            · obtain rfl : b'' = !b' := Bool.eq_not.mpr hb
              rw [(near_twin.mp h').2.2 w hw'] at hl
              simp at hl
      · obtain rfl : b' = !b := Bool.eq_not.mpr hb
        obtain ⟨rfl, h56, hn⟩ := near_twin.mp h
        refine .inr ⟨h56, by simp [c], rfl, by simp [c], ?_⟩
        rintro ⟨b'', w'⟩ hw'' h'
        by_cases hb : b'' = b
        · subst hb
          rcases (near_same (site_lt hu)).mp h' with ⟨s, hs, rfl⟩ | hl'
          · exact .inl ⟨s, hs, rfl⟩
          · rw [hn w' (mem_names.mp hw'')] at hl'
            simp at hl'
        · obtain rfl : b'' = !b := Bool.eq_not.mpr hb
          exact .inr (by rw [(near_twin.mp h').1])
    refine ⟨c, fun v hv w hw h => ?_, fun v hv w hw w' hw' h h' hne => ?_⟩
    · obtain ⟨b, x, i, r⟩ := v
      have hu := mem_names.mp hv
      rcases hcase hv hw h with ⟨s, hs, rfl⟩ | ⟨-, h₁, h₂, h₃, -⟩
      · rw [hcin hs, hcin (inner_symm (site_lt hu) hs)]
        exact hc.symm x i r hu s hs
      · rw [h₁, h₂, h₃]
    · obtain ⟨b, x, i, r⟩ := v
      have hu := mem_names.mp hv
      rcases hcase hv hw h with ⟨s, hs, rfl⟩ | ⟨h56, h₁, -, -, hq⟩
      · rcases hcase hv hw' h' with ⟨t, ht, rfl⟩ | ⟨h56', h₁', -⟩
        · rw [hcin hs, hcin ht]
          exact hc.inside x i r hu s hs t ht fun h => hne (by rw [h])
        · rw [hcin hs, h₁']
          exact hc.outside x i r hu h56' s hs
      · rcases hq w' hw' h' with ⟨t, ht, rfl⟩ | rfl
        · rw [hcin ht, h₁]
          exact (hc.outside x i r hu h56 t ht).symm
        · exact absurd rfl hne

/-! ### Colorings and satisfying assignments -/

/-- The third color at a vertex. -/
private theorem third : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → c = -(a + b) := by decide

/-- In every coloring exactly one of the pairs `a, b` and `c, d` of edges leaving an inverter has a
single color, and the fifth edge `e` has the color missing from the other pair. -/
private theorem inverter : ∀ ag ad bf bc cg df : Fin 3, ag ≠ ad → bf ≠ bc → cg ≠ bc → df ≠ ad →
    bf ≠ df → ag ≠ cg → -(bf + df) ≠ -(ag + cg) →
      let a := -(ag + ad); let b := -(bf + bc); let c := -(cg + bc); let d := -(df + ad)
      let e := -(-(bf + df) + -(ag + cg))
      (c = d ↔ a ≠ b) ∧ (a ≠ b → e = -(a + b)) ∧ (c ≠ d → e = -(c + d)) := by
  decide

/-- The assignment `τ` satisfies the clauses, given by three consecutive literals each. -/
private def Satisfies (ls : List Lit) (J : ℕ) (τ : ℕ → Bool) : Prop :=
  ∀ j < J, ∃ k < 3, τ (lit ls (3 * j + k)).1 = (lit ls (3 * j + k)).2

private theorem satisfiable_of_coloring {g y} (hc : Coloring ls (sites vs J) g y)
    (hl : ∀ t < 3 * J, (lit ls t).1 ∈ vs) : ∃ τ, Satisfies ls J τ := by
  have hy (x i r s t : ℕ) (hu : (x, i, r) ∈ sites vs J) (h : r ∉ [5, 6]) (he : inner r = [s, t])
      (hst : s ≠ t) : y (x, i, r) = -(g x i r s + g x i r t) :=
    third _ _ _ (hc.inside x i r hu s (by simp [he]) t (by simp [he]) hst)
      (hc.outside x i r hu h s (by simp [he])) (hc.outside x i r hu h t (by simp [he]))
  have hinv (x i : ℕ) (hx : x ∈ vs) (hi : i < 12 * J) :
      (y (x, i, 2) = y (x, i, 3) ↔ y (x, i, 0) ≠ y (x, i, 1)) ∧
        (y (x, i, 0) ≠ y (x, i, 1) → y (x, i, 4) = -(y (x, i, 0) + y (x, i, 1))) ∧
          (y (x, i, 2) ≠ y (x, i, 3) → y (x, i, 4) = -(y (x, i, 2) + y (x, i, 3))) := by
    have hu (r : ℕ) (hr : r < 7) : (x, i, r) ∈ sites vs J := mem_sites.mpr (.inl ⟨hx, hi, hr⟩)
    have hin (r s t : ℕ) (hr : r < 7) (hs : s ∈ inner r) (ht : t ∈ inner r) (h : s ≠ t) :
        g x i r s ≠ g x i r t := hc.inside x i r (hu r hr) s hs t ht h
    have hsy (r s : ℕ) (hr : r < 7) (hs : s ∈ inner r) : g x i r s = g x i s r :=
      hc.symm x i r (hu r hr) s hs
    have h₄₅ : g x i 4 5 = -(g x i 1 5 + g x i 3 5) := by
      rw [hsy 4 5 (by decide) (by decide), hsy 1 5 (by decide) (by decide),
        hsy 3 5 (by decide) (by decide)]
      exact third _ _ _ (hin 5 1 3 (by decide) (by decide) (by decide) (by decide))
        (hin 5 1 4 (by decide) (by decide) (by decide) (by decide))
        (hin 5 3 4 (by decide) (by decide) (by decide) (by decide))
    have h₄₆ : g x i 4 6 = -(g x i 0 6 + g x i 2 6) := by
      rw [hsy 4 6 (by decide) (by decide), hsy 0 6 (by decide) (by decide),
        hsy 2 6 (by decide) (by decide)]
      exact third _ _ _ (hin 6 0 2 (by decide) (by decide) (by decide) (by decide))
        (hin 6 0 4 (by decide) (by decide) (by decide) (by decide))
        (hin 6 2 4 (by decide) (by decide) (by decide) (by decide))
    rw [hy x i 0 6 3 (hu 0 (by decide)) (by decide) rfl (by decide),
      hy x i 1 5 2 (hu 1 (by decide)) (by decide) rfl (by decide),
      hy x i 2 6 1 (hu 2 (by decide)) (by decide) rfl (by decide),
      hy x i 3 5 0 (hu 3 (by decide)) (by decide) rfl (by decide),
      hy x i 4 5 6 (hu 4 (by decide)) (by decide) rfl (by decide),
      hsy 2 1 (by decide) (by decide), hsy 3 0 (by decide) (by decide), h₄₅, h₄₆]
    refine inverter _ _ _ _ _ _ (hin 0 6 3 (by decide) (by decide) (by decide) (by decide))
      (hin 1 5 2 (by decide) (by decide) (by decide) (by decide)) ?_ ?_ ?_ ?_ ?_
    · rw [← hsy 2 1 (by decide) (by decide)]
      exact hin 2 6 1 (by decide) (by decide) (by decide) (by decide)
    · rw [← hsy 3 0 (by decide) (by decide)]
      exact hin 3 5 0 (by decide) (by decide) (by decide) (by decide)
    · rw [hsy 1 5 (by decide) (by decide), hsy 3 5 (by decide) (by decide)]
      exact hin 5 1 3 (by decide) (by decide) (by decide) (by decide)
    · rw [hsy 0 6 (by decide) (by decide), hsy 2 6 (by decide) (by decide)]
      exact hin 6 0 2 (by decide) (by decide) (by decide) (by decide)
    · rw [← h₄₅, ← h₄₆]
      exact hin 4 5 6 (by decide) (by decide) (by decide) (by decide)
  have hnext (x i : ℕ) (hx : x ∈ vs) (hi : i + 1 < 12 * J) :
      y (x, i, 2) = y (x, i + 1, 0) ∧ y (x, i, 3) = y (x, i + 1, 1) := by
    have hu (i r : ℕ) (hi : i < 12 * J) (hr : r < 7) : (x, i, r) ∈ sites vs J :=
      mem_sites.mpr (.inl ⟨hx, hi, hr⟩)
    exact ⟨hc.partner _ (hu i 2 (by omega) (by omega)) _ (hu (i + 1) 0 hi (by omega))
        (link_iff.mpr (by simp)),
      hc.partner _ (hu i 3 (by omega) (by omega)) _ (hu (i + 1) 1 hi (by omega))
        (link_iff.mpr (by simp))⟩
  -- The pairs between consecutive inverters alternate between one color and two colors.
  let τ (x : ℕ) : Bool := decide (y (x, 0, 0) ≠ y (x, 0, 1))
  have halt (x : ℕ) (hx : x ∈ vs) (i : ℕ) (hi : i < 12 * J) :
      y (x, i, 0) ≠ y (x, i, 1) ↔ (τ x = true ↔ i % 2 = 0) := by
    induction i with
    | zero => simp [τ]
    | succ i ih =>
      have h₁ := (hinv x i hx (by omega)).1
      have h₂ := ih (by omega)
      rw [(hnext x i hx hi).1, (hnext x i hx hi).2] at h₁
      rw [ne_eq, h₁, h₂]
      have : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
      rw [this]
      tauto
  refine ⟨τ, fun j hj => ?_⟩
  by_contra hne
  push Not at hne
  -- Without a true literal the two edges of each literal have the same color.
  have hsame (k : ℕ) (hk : k < 3) : y (j, 0, 7 + 2 * k) = y (j, 0, 7 + (2 * k + 1)) := by
    have hx := hl (3 * j + k) (by omega)
    have hτ := hne k hk
    have hu (a : ℕ) (ha : a < 6) : (j, 0, 7 + a) ∈ sites vs J :=
      mem_sites.mpr (.inr ⟨hj, rfl, by omega, by omega⟩)
    have h₁ : (2 * k) / 2 = k := by omega
    have h₂ : (2 * k + 1) / 2 = k := by omega
    have h₃ : (2 * k) % 2 = 0 := by omega
    have h₄ : (2 * k + 1) % 2 = 1 := by omega
    have hw (a : ℕ) (ha : a < 6) (hak : a / 2 = k) :
        ((lit ls (3 * j + k)).1, hook ls j a, 4) ∈ sites vs J := by
      refine mem_sites.mpr (.inl ⟨hx, ?_, by omega⟩)
      unfold hook
      split_ifs <;> omega
    have l₁ := hc.partner _ (hu (2 * k) (by omega)) _ (hw (2 * k) (by omega) h₁)
      (link_iff.mpr (.inr (.inr ⟨2 * k, by omega, rfl, by simp only [h₁]⟩)))
    have l₂ := hc.partner _ (hu (2 * k + 1) (by omega)) _ (hw (2 * k + 1) (by omega) h₂)
      (link_iff.mpr (.inr (.inr ⟨2 * k + 1, by omega, rfl, by simp only [h₂]⟩)))
    rw [l₁, l₂]
    set x := (lit ls (3 * j + k)).1
    set i := hook ls j (2 * k) with hi
    have hi' : hook ls j (2 * k + 1) = i + 1 := by
      simp only [hi, hook, h₁, h₂, h₃, h₄]
      omega
    have hlt : i + 1 < 12 * J := by
      rw [← hi']
      unfold hook
      split_ifs <;> omega
    rw [hi']
    have hd : y (x, i + 1, 0) ≠ y (x, i + 1, 1) := by
      rw [halt x hx (i + 1) hlt]
      simp only [hi, hook, h₁, h₃]
      cases hb : (lit ls (3 * j + k)).2 <;> rw [hb] at hτ <;> simp_all <;> omega
    obtain ⟨n₁, n₂⟩ := hnext x i hx hlt
    have p₁ := (hinv x i hx (by omega)).2.2
    rw [n₁, n₂] at p₁
    exact (p₁ hd).trans ((hinv x (i + 1) hx hlt).2.1 hd).symm
  -- So the colors along the cycle agree on both sides of its last vertex.
  have hu (r : ℕ) (hr : 7 ≤ r) (hr' : r < 14) : (j, 0, r) ∈ sites vs J :=
    mem_sites.mpr (.inr ⟨hj, rfl, hr, hr'⟩)
  have hsy (r s : ℕ) (hr : 7 ≤ r) (hr' : r < 14) (hs : s ∈ inner r) : g j 0 r s = g j 0 s r :=
    hc.symm j 0 r (hu r hr hr') s hs
  have cancel : ∀ p q r s : Fin 3, p = r → -(p + q) = -(r + s) → q = s := by decide
  have s₀ := hsame 0 (by decide)
  have s₁ := hsame 1 (by decide)
  have s₂ := hsame 2 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul,
    Nat.reduceAdd] at s₀ s₁ s₂
  rw [hy j 0 7 8 13 (hu 7 (by decide) (by decide)) (by decide) rfl (by decide),
    hy j 0 8 7 9 (hu 8 (by decide) (by decide)) (by decide) rfl (by decide)] at s₀
  rw [hy j 0 9 8 10 (hu 9 (by decide) (by decide)) (by decide) rfl (by decide),
    hy j 0 10 9 11 (hu 10 (by decide) (by decide)) (by decide) rfl (by decide),
    add_comm (g j 0 9 8)] at s₁
  rw [hy j 0 11 10 12 (hu 11 (by decide) (by decide)) (by decide) rfl (by decide),
    hy j 0 12 11 13 (hu 12 (by decide) (by decide)) (by decide) rfl (by decide),
    add_comm (g j 0 11 10)] at s₂
  have t₀ := cancel _ _ _ _ (hsy 7 8 (by decide) (by decide) (by decide)) s₀
  have t₁ := cancel _ _ _ _ (hsy 9 10 (by decide) (by decide) (by decide)) s₁
  have t₂ := cancel _ _ _ _ (hsy 11 12 (by decide) (by decide) (by decide)) s₂
  refine hc.inside j 0 13 (hu 13 (by decide) (by decide)) 12 (by decide) 7 (by decide)
    (by decide) ?_
  rw [hsy 13 12 (by decide) (by decide) (by decide), ← t₂,
    hsy 11 10 (by decide) (by decide) (by decide), ← t₁,
    hsy 9 8 (by decide) (by decide) (by decide), ← t₀,
    hsy 7 13 (by decide) (by decide) (by decide)]

/-- Colors of the edges inside the gadgets, in the order of `edges`: of an inverter whose fifth
outgoing edge has color `e` and whose first pair, if `d`, or else second pair has two colors, and of
a clause cycle in which the two edges of literal `e` have different colors. -/
private def edgeColors (d : Bool) (e : Fin 3) : List (Fin 3) :=
  (match d, e with
    | true, 0 => [2, 0, 0, 1, 0, 1, 2, 1] | true, 1 => [1, 0, 2, 1, 0, 1, 0, 2]
    | true, 2 => [2, 1, 2, 0, 1, 0, 1, 0] | false, 0 => [0, 1, 1, 0, 2, 0, 2, 1]
    | false, 1 => [0, 1, 1, 0, 1, 2, 0, 2] | false, 2 => [1, 0, 0, 1, 2, 2, 1, 0]) ++
  match e with
    | 0 => [2, 0, 1, 0, 1, 0, 1] | 1 => [0, 1, 2, 0, 1, 0, 1] | 2 => [0, 1, 0, 1, 2, 0, 1]

private def edgeColor (d : Bool) (e : Fin 3) (r s : ℕ) : Fin 3 :=
  (edgeColors d e).getD (min (edges.idxOf (r, s)) (edges.idxOf (s, r))) 0

/-- The matching colors of the edges leaving a gadget. -/
private def outerColor (d : Bool) (e : Fin 3) : ℕ → Fin 3
  | 0 => if d then e + 1 else 2
  | 1 => if d then e + 2 else 2
  | 2 => if d then 2 else e + 1
  | 3 => if d then 2 else e + 2
  | 4 => e
  | r => if r = 7 + 2 * e.val then 0 else if r = 8 + 2 * e.val then 1 else 2

private theorem edgeColor_proper : ∀ d e, ∀ r < 14,
    (∀ s ∈ inner r, ∀ t ∈ inner r, s ≠ t → edgeColor d e r s ≠ edgeColor d e r t) ∧
      (r ∉ [5, 6] → ∀ s ∈ inner r, edgeColor d e r s ≠ outerColor d e r) := by
  decide

private theorem outerColor_clause : ∀ d (k : Fin 3), ∀ a < 6, outerColor d k (7 + a) =
    if k.val = a / 2 then (if a % 2 = 0 then 0 else 1) else 2 := by
  decide

private theorem coloring_of_satisfies {τ : ℕ → Bool} (h : Satisfies ls J τ) :
    ∃ g y, Coloring ls (sites vs J) g y := by
  have hk (j : ℕ) : ∃ k : Fin 3, j < J → τ (lit ls (3 * j + k)).1 = (lit ls (3 * j + k)).2 := by
    by_cases hj : j < J
    · obtain ⟨k, hk, h⟩ := h j hj
      exact ⟨⟨k, hk⟩, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hj⟩
  -- One true literal in each clause.
  choose δ hδ using hk
  let D (x i : ℕ) : Bool := τ x == decide (i % 2 = 0)
  -- The missing color of the pair on the left of inverter `i` of `x`, if that pair has two colors.
  let m (x i : ℕ) : Fin 3 := if (lit ls (i / 4)).1 = x ∧ (δ (i / 4 / 3)).val = i / 4 % 3 then
    (if i % 4 < 2 then 0 else 1) else 2
  let e (x i r : ℕ) : Fin 3 := if r < 7 then (if D x i then m x i else m x (i + 1)) else δ x
  have hD (x i : ℕ) : D x (i + 1) = !D x i := by
    have : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
    simp only [D, this]
    cases τ x <;> by_cases hi : i % 2 = 0 <;> simp [hi]
  have he {x i r s : ℕ} (hr : r < 14) (hs : s ∈ inner r) : e x i s = e x i r := by
    have := (inner_spec hr hs).2
    simp only [e, this]
  refine ⟨fun x i r s => edgeColor (D x i) (e x i r) r s,
    fun u => outerColor (D u.1 u.2.1) (e u.1 u.2.1 u.2.2) u.2.2, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x i r hu s hs
    simp only [he (site_lt hu) hs, edgeColor, Nat.min_comm]
  · intro x i r hu
    exact (edgeColor_proper _ _ r (site_lt hu)).1
  · intro x i r hu
    exact (edgeColor_proper _ _ r (site_lt hu)).2
  · rintro ⟨x, i, r⟩ hu w - hl
    rcases link_iff.mp hl with ⟨hr, rfl⟩ | ⟨hr, rfl⟩ | ⟨a, ha, hr, rfl⟩ <;> dsimp only at hr <;>
      subst hr
    · simp only [outerColor, e, hD]
      cases D x i <;> simp
    · simp only [outerColor, e, hD]
      cases D x i <;> simp
    · have hj : x < J := by have := mem_sites.mp hu; omega
      have hlit := hδ x hj
      set t := 3 * x + a / 2 with ht
      have hm (c : ℕ) (hc : c < 4) : m (lit ls t).1 (4 * t + c) =
          if (δ x).val = a / 2 then (if c < 2 then 0 else 1) else 2 := by
        simp only [m, show (4 * t + c) / 4 = t by omega, show t / 3 = x by omega,
          show t % 3 = a / 2 by omega, show (4 * t + c) % 4 = c by omega, true_and]
      obtain ⟨c, hc, hc3⟩ : ∃ c, c = a % 2 + (if (lit ls t).2 then 0 else 1) ∧ c < 3 :=
        ⟨_, rfl, by split <;> omega⟩
      have hi : hook ls x a = 4 * t + c := by rw [hc]; rfl
      have h7 : ¬ 7 + a < 7 := by omega
      change outerColor _ (e x i (7 + a)) (7 + a) = e (lit ls t).1 (hook ls x a) 4
      simp only [e, h7, ite_false, outerColor_clause _ _ a ha, show (4 : ℕ) < 7 by decide,
        ite_true, hi]
      rw [hm c (by omega), Nat.add_assoc, hm (c + 1) (by omega)]
      by_cases hs : (δ x).val = a / 2
      · have hτ : τ (lit ls t).1 = (lit ls t).2 := by rw [hs] at hlit; exact hlit
        have hd : D (lit ls t).1 (4 * t + c) = ((lit ls t).2 == decide (c % 2 = 0)) := by
          simp only [D, hτ, show (4 * t + c) % 2 = c % 2 by omega]
        have h2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rw [hd, hc]
        rcases h2 with h2 | h2 <;> cases (lit ls t).2 <;> simp [hs, h2]
      · simp [hs]

/-! ### The formula of a graph to be colored with three colors -/

private abbrev Clause := Lit × Lit × Lit

/-- Variable `3 * v + c` says that vertex `v` has color `c`: each vertex has a color, and the ends
of an edge do not share one. -/
private def clauses (vs : List ℕ) (es : List (ℕ × ℕ)) : List Clause :=
  (vs.map fun v => ((3 * v, true), (3 * v + 1, true), (3 * v + 2, true))) ++
    es.flatMap fun e => (List.range 3).map fun c =>
      ((3 * e.1 + c, false), (3 * e.2 + c, false), (3 * e.2 + c, false))

private def flat (cs : List Clause) : List Lit := cs.flatMap fun c => [c.1, c.2.1, c.2.2]

private theorem lit_flat : ∀ (cs : List Clause) (j : ℕ) (hj : j < cs.length),
    lit (flat cs) (3 * j) = cs[j].1 ∧ lit (flat cs) (3 * j + 1) = cs[j].2.1 ∧
      lit (flat cs) (3 * j + 2) = cs[j].2.2
  | _ :: _, 0, _ => ⟨rfl, rfl, rfl⟩
  | _ :: cs, j + 1, hj => lit_flat cs j (Nat.lt_of_succ_lt_succ hj)

private theorem satisfies_flat {cs : List Clause} {τ : ℕ → Bool} :
    Satisfies (flat cs) cs.length τ ↔
      ∀ c ∈ cs, τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2 := by
  rw [List.forall_mem_iff_forall_getElem]
  refine forall₂_congr fun j hj => ?_
  obtain ⟨h₀, h₁, h₂⟩ := lit_flat cs j hj
  constructor
  · rintro ⟨k, hk, h⟩
    interval_cases k
    · exact .inl (h₀ ▸ h)
    · exact .inr (.inl (h₁ ▸ h))
    · exact .inr (.inr (h₂ ▸ h))
  · rintro (h | h | h)
    · exact ⟨0, by decide, by rwa [Nat.add_zero, h₀]⟩
    · exact ⟨1, by decide, by rwa [h₁]⟩
    · exact ⟨2, by decide, by rwa [h₂]⟩

private theorem lit_flat_mem {cs : List Clause} {p : ℕ → Prop}
    (h : ∀ c ∈ cs, p c.1.1 ∧ p c.2.1.1 ∧ p c.2.2.1) (t : ℕ) (ht : t < 3 * cs.length) :
    p (lit (flat cs) t).1 := by
  have hj : t / 3 < cs.length := by omega
  obtain ⟨h₀, h₁, h₂⟩ := lit_flat cs (t / 3) hj
  have hc := h _ (List.getElem_mem hj)
  have hr : t = 3 * (t / 3) ∨ t = 3 * (t / 3) + 1 ∨ t = 3 * (t / 3) + 2 := by omega
  rcases hr with hr | hr | hr <;> rw [hr]
  · rw [h₀]; exact hc.1
  · rw [h₁]; exact hc.2.1
  · rw [h₂]; exact hc.2.2

open Cslib.Complexity.Karp in
private theorem satisfies_clauses {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∃ τ, Satisfies (flat (clauses (List.range n) es)) (clauses (List.range n) es).length τ) ↔
      ∃ c, ColProper c es := by
  simp only [satisfies_flat, clauses, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨τ, hv, he⟩
    have hc (v : ℕ) : ∃ c : Fin 3, v < n → τ (3 * v + c) = true := by
      by_cases h : v < n
      · rcases hv v h with h | h | h
        · exact ⟨0, fun _ => h⟩
        · exact ⟨1, fun _ => h⟩
        · exact ⟨2, fun _ => h⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose c hc using hc
    refine ⟨c, fun e hm h => ?_⟩
    have h₁ := hc e.1 (hb e hm).1
    have h₂ := hc e.2 (hb e hm).2
    have := he e hm (c e.1) (c e.1).isLt
    rw [← h] at h₂
    simp [h₁, h₂] at this
  · rintro ⟨c, hc⟩
    refine ⟨fun x => decide ((c (x / 3)).val = x % 3), fun v _ => ?_, fun e hm k hk => ?_⟩
    · have := (c v).isLt
      simp only [show 3 * v / 3 = v by omega, show (3 * v + 1) / 3 = v by omega,
        show (3 * v + 2) / 3 = v by omega, decide_eq_true_eq]
      omega
    · have := hc e hm
      simp only [show (3 * e.1 + k) / 3 = e.1 by omega, show (3 * e.2 + k) / 3 = e.2 by omega,
        show (3 * e.1 + k) % 3 = k by omega, show (3 * e.2 + k) % 3 = k by omega,
        decide_eq_false_iff_not]
      by_contra h
      push Not at h
      exact this (Fin.ext (h.1.trans h.2.1.symm))

/-- The cubic graph of a graph with vertices `vs = [0, …, n - 1]` and edges `es`. -/
private def network (d : List Lit × List Site) : CubicChromaticIndexInstance :=
  listed (names d.2) (near d.1 d.2)

private def fromGraph (g : List ℕ × List (ℕ × ℕ)) : CubicChromaticIndexInstance :=
  let cs := clauses g.1 g.2
  network (flat cs, sites (List.range (3 * g.1.length)) cs.length)

open Cslib.Complexity.Karp in
private theorem fromGraph_correct {n : ℕ} {es : List (ℕ × ℕ)} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (fromGraph (List.range n, es)) ∧
      (CubicChromaticIndexFeasible (fromGraph (List.range n, es)) ↔ ∃ c, ColProper c es) := by
  let cs := clauses (List.range n) es
  let U := sites (List.range (3 * (List.range n).length)) cs.length
  refine ⟨listed_wellFormed (L := names U) (A := near (flat cs) U) (fun _ _ _ _ => near_symm)
    (fun _ => near_irrefl) (nodup_names (nodup_sites List.nodup_range)) cubic_names, ?_⟩
  rw [← satisfies_clauses hb]
  refine (feasible_names List.nodup_range).trans
    ⟨fun ⟨_, _, h⟩ => satisfiable_of_coloring h (lit_flat_mem ?_), fun ⟨_, h⟩ =>
      coloring_of_satisfies h⟩
  simp only [clauses, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
    List.mem_range, List.length_range]
  exact ⟨fun v hv => by omega, fun e he c hc => by have := hb e he; omega⟩

/-! ### The construction takes polynomial time -/

section Poly

open BitstringEncoding Computability Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyFirstFrame polyIsEmpty polyIte polyBit
  polyNotB)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul natDiv natSub natEq const singleton
  listMap listFlatMap boolOp ite)

variable {α β δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding δ]

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (pair hf hg).comp natEq

private theorem polyMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % g a := (pair hf hg).comp BinaryNatArith.natMod_raw

private theorem polyNot {f : α → Bool} (hf : PolyRaw f) : PolyRaw fun a => !f a :=
  boolOp (fun a _ => !a) hf hf

private theorem polyMem (l : List ℕ) {f : α → ℕ} (hf : PolyRaw f) :
    PolyRaw fun a => decide (f a ∈ l) := by
  induction l with
  | nil => simpa using const (α := α) false
  | cons b l ih =>
    simpa only [List.mem_cons, Bool.decide_or] using boolOp (· || ·) (polyEq hf (const b)) ih

private theorem polyMemPair (l : List (ℕ × ℕ)) {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide ((f a, g a) ∈ l) := by
  induction l with
  | nil => simpa using const (α := α) false
  | cons b l ih =>
    simpa only [List.mem_cons, Bool.decide_or, Prod.ext_iff, Bool.decide_and] using
      boolOp (· || ·) (boolOp (· && ·) (polyEq hf (const b.1)) (polyEq hg (const b.2))) ih

private theorem polyAny {h : α → List δ} {f : α → δ → Bool} (hh : PolyRaw h)
    (hf : PolyRaw fun p : α × δ => f p.1 p.2) : PolyRaw fun a => (h a).any (f a) := by
  have hn : PolyRaw fun l : List Bool => !l.isEmpty := by
    refine ⟨fun x => [!x.isEmpty], polyBit (polyNotB polyIsEmpty), fun l => ?_⟩
    cases l <;> rfl
  have hl := listFlatMap (f := fun a d => if f a d then [true] else []) hh
    (ite hf (const [true]) (const []))
  refine (hl.comp hn).congr fun a => ?_
  induction h a with
  | nil => rfl
  | cons d l ih => cases hd : f a d <;> simp_all

private theorem polyGetD (d : β) {l : α → List β} {i : α → ℕ} (hl : PolyRaw l) (hi : PolyRaw i) :
    PolyRaw fun a => (l a).getD (i a) d := by
  have hh : PolyRaw fun l : List β => l.headD d := by
    refine ⟨fun x => if x.isEmpty then bitEncode d else FrameLoop.firstFrame x,
      polyIte polyIsEmpty (polyConst _) polyFirstFrame, fun l => ?_⟩
    cases l with
    | nil => rfl
    | cons b l =>
      have hne (p r : List Bool) : (delimit p ++ r).isEmpty = false := by cases p <;> rfl
      simp only [PolyRaw.encode_cons, hne, Bool.false_eq_true, ite_false,
        FrameLoop.firstFrame_delimit, List.headD_cons]
  refine (((pair hl hi).comp PolyRaw.dropTakeOne).comp hh).congr fun a => ?_
  simp [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_take, List.head?_drop]

variable {ls : α → List Lit} {u w : α → Site}

private theorem polyLit {t : α → ℕ} (hl : PolyRaw ls) (ht : PolyRaw t) :
    PolyRaw fun a => lit (ls a) (t a) := polyGetD (0, false) hl ht

private theorem polyLink (hl : PolyRaw ls) (hu : PolyRaw u) (hw : PolyRaw w) :
    PolyRaw fun a => link (ls a) (u a) (w a) := by
  have hx := hu.comp fst
  have hi := hu.comp snd_fst
  have hr := hu.comp snd_snd
  have ha : PolyRaw fun a => (u a).2.2 - 7 := natSub hr (const 7)
  have ht : PolyRaw fun a => 3 * (u a).1 + ((u a).2.2 - 7) / 2 :=
    natAdd (natMul (const 3) hx) (natDiv ha (const 2))
  have hh : PolyRaw fun a => hook (ls a) (u a).1 ((u a).2.2 - 7) :=
    natAdd (natMul (const 4) ht) (natAdd (polyMod ha (const 2))
      (ite ((polyLit hl ht).comp snd) (const 0) (const 1)))
  have h7 : PolyRaw fun a => decide ((u a).2.2 < 7) := (pair hr (const 7)).comp PolyRaw.natLt
  have hz : PolyRaw fun a => mate (ls a) (u a) :=
    ite h7 (pair hx (pair (natAdd hi (const 1)) (natSub hr (const 2))))
      (pair ((polyLit hl ht).comp fst) (pair hh (const 4)))
  have he := boolOp (· && ·) (polyEq (hz.comp fst) (hw.comp fst)) (boolOp (· && ·)
    (polyEq (hz.comp snd_fst) (hw.comp snd_fst)) (polyEq (hz.comp snd_snd) (hw.comp snd_snd)))
  refine (boolOp (· && ·) (polyMem [2, 3, 7, 8, 9, 10, 11, 12] hr) he).congr fun a => ?_
  simp only [link, Prod.ext_iff, Bool.decide_and]

private theorem polyLinked (hl : PolyRaw ls) (hu : PolyRaw u) (hw : PolyRaw w) :
    PolyRaw fun a => linked (ls a) (u a) (w a) :=
  boolOp (· || ·) (polyLink hl hu hw) (polyLink hl hw hu)

private theorem polyNear {U : α → List Site} {v w : α → Bool × Site} (hl : PolyRaw ls)
    (hU : PolyRaw U) (hv : PolyRaw v) (hw : PolyRaw w) :
    PolyRaw fun a => near (ls a) (U a) (v a) (w a) := by
  have hu := hv.comp snd
  have hu' := hw.comp snd
  have h₁ := polyEq (hu.comp fst) (hu'.comp fst)
  have h₂ := polyEq (hu.comp snd_fst) (hu'.comp snd_fst)
  have h₃ := polyEq (hu.comp snd_snd) (hu'.comp snd_snd)
  have hj := boolOp (· || ·) (polyMemPair edges (hu.comp snd_snd) (hu'.comp snd_snd))
    (polyMemPair edges (hu'.comp snd_snd) (hu.comp snd_snd))
  have hany : PolyRaw fun a => (U a).any (linked (ls a) (v a).2) :=
    polyAny (f := fun a => linked (ls a) (v a).2) hU
      (polyLinked (fst.comp hl) (fst.comp hu) snd)
  refine (ite (boolOp (· == ·) (hv.comp fst) (hw.comp fst))
    (boolOp (· || ·) (boolOp (· && ·) (boolOp (· && ·) h₁ h₂) hj) (polyLinked hl hu hu'))
    (boolOp (· && ·) (boolOp (· && ·) (boolOp (· && ·) h₁ (boolOp (· && ·) h₂ h₃))
      (polyNot (polyMem [5, 6] (hu.comp snd_snd)))) (polyNot hany))).congr fun a => ?_
  simp only [near, joined, Prod.ext_iff, Bool.decide_and]

private theorem polyNetwork : PolyRaw network := by
  have hn : PolyRaw fun d : List Lit × List Site => names d.2 := by
    refine listFlatMap (h := fun _ => [false, true]) (f := fun (d : List Lit × List Site) b =>
      d.2.map fun u => (b, u)) (const _) ?_
    exact listMap (f := fun (p : (List Lit × List Site) × Bool) u => (p.2, u)) (fst.comp snd)
      (pair (fst.comp snd) snd)
  have hz := hn.comp PolyRaw.zipIdx
  refine pair (hn.comp PolyRaw.length) ?_
  refine listFlatMap (f := fun (d : List Lit × List Site) (v : (Bool × Site) × ℕ) =>
    (names d.2).zipIdx.flatMap fun w =>
      if decide (v.2 < w.2) && near d.1 d.2 v.1 w.1 then [(v.2, w.2)] else []) hz ?_
  refine listFlatMap (f := fun (p : (List Lit × List Site) × ((Bool × Site) × ℕ)) w =>
    if decide (p.2.2 < w.2) && near p.1.1 p.1.2 p.2.1 w.1 then [(p.2.2, w.2)] else [])
      (fst.comp hz) ?_
  have hd := fst.comp (fst (α := List Lit × List Site) (β := (Bool × Site) × ℕ))
    (α := ((List Lit × List Site) × ((Bool × Site) × ℕ)) × ((Bool × Site) × ℕ))
  have hv := fst.comp (snd (α := List Lit × List Site) (β := (Bool × Site) × ℕ))
    (α := ((List Lit × List Site) × ((Bool × Site) × ℕ)) × ((Bool × Site) × ℕ))
  exact ite (boolOp (· && ·) ((pair (hv.comp snd) (snd.comp snd)).comp PolyRaw.natLt)
    (polyNear (hd.comp fst) (hd.comp snd) (hv.comp fst) (snd.comp fst)))
      (singleton (pair (hv.comp snd) (snd.comp snd))) (const [])

private theorem polyRange (c : ℕ) {l : α → List δ} (hl : PolyRaw l) :
    PolyRaw fun a => List.range (c * (l a).length) := by
  refine hl.comp (PolyRaw.range (natMul (const c) PolyRaw.length) (.C c * .X) fun l => ?_)
  simpa using Nat.mul_le_mul_left c (PolyRaw.length_le_encode_list l)

private theorem polySites {vs : α → List ℕ} {cs : α → List Clause} (hv : PolyRaw vs)
    (hc : PolyRaw cs) : PolyRaw fun a => sites (vs a) (cs a).length := by
  have h₁ := polyRange 12 hc
  have h₂ : PolyRaw fun a => List.range (cs a).length := by simpa using polyRange 1 hc
  refine PolyRaw.append (listFlatMap (f := fun a x => (List.range (12 * (cs a).length)).flatMap
    fun i => (List.range 7).map fun r => (x, i, r)) hv (listFlatMap (f := fun (p : α × ℕ) i =>
      (List.range 7).map fun r => (p.2, i, r)) (fst.comp h₁) ?_))
    (listFlatMap (f := fun _ j => (List.range 7).map fun a => (j, 0, 7 + a)) h₂ ?_)
  · exact listMap (f := fun (p : (α × ℕ) × ℕ) r => (p.1.2, p.2, r)) (const _)
      (pair ((fst.comp fst).comp snd) (pair (fst.comp snd) snd))
  · exact listMap (f := fun (p : α × ℕ) a => (p.2, 0, 7 + a)) (const _)
      (pair (fst.comp snd) (pair (const 0) (natAdd (const 7) snd)))

private theorem polyClauses : PolyRaw fun g : List ℕ × List (ℕ × ℕ) => clauses g.1 g.2 := by
  have pos (c : ℕ) : PolyRaw fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => (3 * p.2 + c, true) :=
    pair (natAdd (natMul (const 3) snd) (const c)) (const true)
  refine PolyRaw.append (listMap (f := fun _ v => ((3 * v, true), (3 * v + 1, true),
    (3 * v + 2, true))) fst (pair (pos 0) (pair (pos 1) (pos 2))))
    (listFlatMap (f := fun _ (e : ℕ × ℕ) => (List.range 3).map fun c => ((3 * e.1 + c, false),
      (3 * e.2 + c, false), (3 * e.2 + c, false))) snd (listMap (f :=
        fun (p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ)) c => ((3 * p.2.1 + c, false),
          (3 * p.2.2 + c, false), (3 * p.2.2 + c, false))) (const _) ?_))
  have he := fst.comp (snd (α := List ℕ × List (ℕ × ℕ)) (β := ℕ × ℕ))
    (α := ((List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ)
  have h₁ := pair (natAdd (natMul (const 3) (he.comp fst)) snd) (const false)
  have h₂ := pair (natAdd (natMul (const 3) (he.comp snd)) snd) (const false)
  exact pair h₁ (pair h₂ h₂)

private theorem polyFlat : PolyRaw flat :=
  listFlatMap (f := fun _ (c : Clause) => [c.1, c.2.1, c.2.2]) PolyRaw.id
    ((snd.comp fst).cons ((snd.comp snd_fst).cons (singleton (snd.comp snd_snd))))

private theorem polyFromGraph : PolyRaw fromGraph :=
  (pair (polyClauses.comp polyFlat) (polySites (polyRange 3 fst) polyClauses)).comp polyNetwork

/-! ### The reduction -/

open Cslib.Complexity Cslib.Complexity.Karp Cslib.CookLevin MetaMathlibExt.ComplexityTheory
open GraphColoring.Hardness GraphColoring.Transducer

/-- The reduction from SAT to coloring a graph with three colors, with the vertices listed. -/
private theorem exists_source : ∃ F : List Bool → List ℕ × List (ℕ × ℕ), PolyRaw F ∧
    ∀ x, ∃ n es, F x = (List.range n, es) ∧ (∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧
      (satDec x = true ↔ ∃ c, ColProper c es) := by
  choose n es hx hb using reduceCol_range
  have hb' (x : List Bool) (e) (he : e ∈ es x) := And.intro (hb x e he).1 (hb x e he).2.1
  have hT : PolyRaw fun x => target (n x) (es x) := by
    refine PolyRaw.of_bits (polyDecode ?_)
    convert isPolyTime_reduceCol.comp isPolyTime_convF using 2 with x
    rw [Function.comp_apply, hx, convF_encodeE]
  obtain ⟨p, hp⟩ := IsPolyTime.length_bound isPolyTime_reduceCol
  have hr : PolyRaw fun x => List.range (target (n x) (es x)).1 := by
    refine PolyRaw.range (hT.comp fst) (.C 3 * p) fun x => ?_
    have h₁ := (hp x).trans (MetaMathlibExt.TM2Composition.eval_mono p
      (show x.length ≤ (bitEncode x).length by rw [FrameLoop.length_bitEncode_bits]; omega))
    have h₂ (l : List (ℕ × ℕ)) : l.length ≤ (edgeBits l).length := by
      induction l with
      | nil => simp
      | cons e l ih =>
        simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
        omega
    have h₃ := h₂ (es x)
    rw [hx, encodeE_eq] at h₁
    simp only [List.length_append, List.length_replicate, List.length_cons] at h₁
    simp only [target, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  refine ⟨_, pair hr (hT.comp snd_fst), fun x => ?_⟩
  have hw := wellFormed_target (hb' x)
  refine ⟨_, _, rfl, fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1⟩, ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, hx, ← graphColoringDec_target (hb x)]
  simp only [GraphColoring.graphColoringDec, bitDecode_bitEncode, decide_eq_true_eq, hw,
    true_and]
  exact colorable_iff_exists_colProper fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩

end Poly

/-- **SAT reduces to CHROMATIC INDEX of cubic graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Holyer (1981). -/
public theorem satDec_polyManyOneRed_cubicChromaticIndex :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cubicChromaticIndexDec := by
  obtain ⟨F, hF, h⟩ := exists_source
  refine ⟨fun x => BitstringEncoding.bitEncode (fromGraph (F x)),
    (hF.comp polyFromGraph).isPolyTime.comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  obtain ⟨n, es, hx, hb, hs⟩ := h x
  obtain ⟨hw, hf⟩ := fromGraph_correct hb
  dsimp only
  rw [Bool.eq_iff_iff, hs, hx]
  simp only [cubicChromaticIndexDec, BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun h => ⟨hw, hf.mpr h⟩, fun h => hf.mp h.2⟩

end MetaMathlibExt.Complexity.NPComplete.CubicChromaticIndex
