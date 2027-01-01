/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MonopolarityTriangleFreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to MONOPOLARITY OF TRIANGLE-FREE GRAPHS

This module proves `satDec_polyManyOneRed_monopolarityTriangleFree`: SAT reduces in polynomial time
to MONOPOLARITY OF TRIANGLE-FREE GRAPHS.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFree

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Logic.LegacyPL
open MonotoneThreeSat (MonotoneThreeSatInstance)

/-! ### The graph -/

-- The reduction runs from MONOTONE 3-SAT. In a triangle-free graph a vertex set induces a cluster
-- graph exactly when each of its vertices has at most one neighbour in it, so the graph is
-- monopolar exactly when some stable set leaves every other vertex with at most one neighbour
-- outside it.
-- Each literal occurrence gets two copies of its variable and two of its negation, and every copy
-- of a variable is joined to every copy of its negation, so the copies of a variable all lie on
-- one side. Each clause `ℓ₁ ∨ ℓ₂ ∨ ℓ₃` gets a centre `x`, joined through the buffer
-- `x – a – w – b – x` to the copy `w` of `ℓ₁` and through the legs `y – d – x – c – z` to the
-- copies `y` of `¬ℓ₂` and `z` of `¬ℓ₃`: exactly the partitions with `w` outside the stable set
-- and `y`, `z` in it (three false literals) do not extend to the gadget.

-- Clause `j` owns the vertices `17 j, …, 17 j + 16`. For a position `k < 3` and `t < 4`,
-- `17 j + 4 k + t` is the copy `t` of the literal at position `k`: copies `0` and `1` stand for
-- the literal's variable, copies `2` and `3` for its negation. `17 j + 12` is the centre of the
-- clause's gadget, `17 j + 13` and `17 j + 14` its buffer, `17 j + 15` and `17 j + 16` its legs.
private def vtx (j k t : ℕ) : ℕ := 17 * j + 4 * k + t

-- A literal occurrence: the literal, its clause and its position in the clause.
private abbrev Occ := (ℕ × Bool) × ℕ × ℕ

-- The literal occurrences of a formula.
private def occs (φ : CNF) : List Occ :=
  φ.zipIdx.flatMap fun c => c.1.zipIdx.map fun l => (l.1, c.2, l.2)

-- Each copy of a variable is joined to each copy of its negation, over all occurrences.
private def copyEdges (φ : CNF) : List (ℕ × ℕ) :=
  (occs φ).flatMap fun p => (occs φ).flatMap fun q =>
    if p.1.1 = q.1.1 then
      [(vtx p.2.1 p.2.2 0, vtx q.2.1 q.2.2 2), (vtx p.2.1 p.2.2 0, vtx q.2.1 q.2.2 3),
        (vtx p.2.1 p.2.2 1, vtx q.2.1 q.2.2 2), (vtx p.2.1 p.2.2 1, vtx q.2.1 q.2.2 3)]
    else []

-- The copy of an occurrence that meets the gadget: the literal itself at position `0`, its
-- negation at positions `1` and `2`.
private def anchor (p : Occ) : ℕ :=
  vtx p.2.1 p.2.2 (if decide (p.2.2 = 0) = p.1.2 then 0 else 2)

-- The anchor at position `0` meets the buffer, the anchors at positions `1` and `2` the legs.
private def anchorEdges (p : Occ) : List (ℕ × ℕ) :=
  if p.2.2 = 0 then [(anchor p, 17 * p.2.1 + 13), (anchor p, 17 * p.2.1 + 14)]
  else if p.2.2 = 1 then [(anchor p, 17 * p.2.1 + 16)]
  else if p.2.2 = 2 then [(anchor p, 17 * p.2.1 + 15)]
  else []

-- The centre of each gadget meets its buffer and its legs.
private def centreEdges (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun j =>
    [(17 * j + 12, 17 * j + 13), (17 * j + 12, 17 * j + 14), (17 * j + 12, 17 * j + 15),
      (17 * j + 12, 17 * j + 16)]

private def rawEdges (φ : CNF) : List (ℕ × ℕ) :=
  copyEdges φ ++ ((occs φ).flatMap anchorEdges ++ centreEdges φ.length)

-- The number of entries of `L` equal to `e`.
private def hits (L : List (ℕ × ℕ)) (e : ℕ × ℕ) : ℕ :=
  (L.flatMap fun f => if decide (f.1 = e.1) && decide (f.2 = e.2) then [0] else []).length

-- The pairs `u < v` below `17 m` joined in either order by `rawEdges`.
private def edges (φ : CNF) : List (ℕ × ℕ) :=
  (List.range (17 * φ.length)).flatMap fun u => (List.range (17 * φ.length)).flatMap fun v =>
    if decide (u < v) && (!decide (hits (rawEdges φ) (u, v) = 0) ||
      !decide (hits (rawEdges φ) (v, u) = 0)) then [(u, v)] else []

private abbrev target (φ : CNF) : MonopolarityTriangleFreeInstance :=
  (17 * φ.length, edges φ)

/-! ### Edges -/

private theorem mem_occs {φ : CNF} {p : Occ} :
    p ∈ occs φ ↔ ∃ C, φ[p.2.1]? = some C ∧ C[p.2.2]? = some p.1 := by
  obtain ⟨l, j, k⟩ := p
  simp only [occs, List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨c, hc, q, hq, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨c.1, hc, hq⟩
  · rintro ⟨C, hC, hl⟩
    exact ⟨(C, j), hC, (l, k), hl, rfl⟩

private theorem hits_ne_zero {L : List (ℕ × ℕ)} {e : ℕ × ℕ} : hits L e ≠ 0 ↔ e ∈ L := by
  simp only [hits, ne_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff, not_forall]
  constructor
  · rintro ⟨f, hf, h⟩
    split_ifs at h with hfe
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfe
      rwa [show e = f from Prod.ext hfe.1.symm hfe.2.symm]
    · exact absurd rfl h
  · intro he
    exact ⟨e, he, by simp⟩

private theorem mem_edges {φ : CNF} {u v : ℕ} :
    (u, v) ∈ edges φ ↔ u < v ∧ v < 17 * φ.length ∧
      ((u, v) ∈ rawEdges φ ∨ (v, u) ∈ rawEdges φ) := by
  simp only [edges, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨u', hu', v', hv', h⟩
    split_ifs at h with hc
    · rw [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hc
      exact ⟨hc.1, hv', hc.2.imp hits_ne_zero.mp hits_ne_zero.mp⟩
    · simp at h
  · rintro ⟨huv, hv, h⟩
    refine ⟨u, by omega, v, hv, ?_⟩
    rw [ite_eq_left (by simpa [huv] using h.imp hits_ne_zero.mpr hits_ne_zero.mpr)]
    exact List.mem_singleton_self _

-- The forms of the raw edges.
private theorem mem_rawEdges {φ : CNF} {u v : ℕ} : (u, v) ∈ rawEdges φ ↔
    (∃ p ∈ occs φ, ∃ q ∈ occs φ, p.1.1 = q.1.1 ∧ ∃ t < 2, ∃ t', 2 ≤ t' ∧ t' < 4 ∧
      u = vtx p.2.1 p.2.2 t ∧ v = vtx q.2.1 q.2.2 t') ∨
    (∃ p ∈ occs φ, (u, v) ∈ anchorEdges p) ∨
    (∃ j < φ.length, ∃ e, 13 ≤ e ∧ e ≤ 16 ∧ u = 17 * j + 12 ∧ v = 17 * j + e) := by
  simp only [rawEdges, List.mem_append, copyEdges, centreEdges, List.mem_flatMap, List.mem_range]
  apply or_congr
  · constructor
    · rintro ⟨p, hp, q, hq, h⟩
      split_ifs at h with hpq
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
        refine ⟨p, hp, q, hq, hpq, ?_⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, by norm_num, 2, le_rfl, by norm_num, rfl, rfl⟩
        · exact ⟨0, by norm_num, 3, by norm_num, by norm_num, rfl, rfl⟩
        · exact ⟨1, by norm_num, 2, le_rfl, by norm_num, rfl, rfl⟩
        · exact ⟨1, by norm_num, 3, by norm_num, by norm_num, rfl, rfl⟩
      · simp at h
    · rintro ⟨p, hp, q, hq, hpq, t, ht, t', ht', ht'', rfl, rfl⟩
      refine ⟨p, hp, q, hq, ?_⟩
      rw [ite_eq_left hpq]
      interval_cases t <;> interval_cases t' <;> simp
  · apply or_congr Iff.rfl
    constructor
    · rintro ⟨j, hj, h⟩
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨j, hj, 13, le_rfl, by norm_num, rfl, rfl⟩
      · exact ⟨j, hj, 14, by norm_num, by norm_num, rfl, rfl⟩
      · exact ⟨j, hj, 15, by norm_num, by norm_num, rfl, rfl⟩
      · exact ⟨j, hj, 16, by norm_num, le_rfl, rfl, rfl⟩
    · rintro ⟨j, hj, e, he, he', rfl, rfl⟩
      refine ⟨j, hj, ?_⟩
      interval_cases e <;> simp

-- The two vertices of an anchor edge.
private theorem mem_anchorEdges {p : Occ} {u v : ℕ} :
    (u, v) ∈ anchorEdges p ↔ u = anchor p ∧
      ((p.2.2 = 0 ∧ (v = 17 * p.2.1 + 13 ∨ v = 17 * p.2.1 + 14)) ∨
        (p.2.2 = 1 ∧ v = 17 * p.2.1 + 16) ∨ (p.2.2 = 2 ∧ v = 17 * p.2.1 + 15)) := by
  unfold anchorEdges
  by_cases h0 : p.2.2 = 0
  · simp [h0, ← and_or_left]
  · by_cases h1 : p.2.2 = 1
    · simp [h1]
    · by_cases h2 : p.2.2 = 2
      · simp [h2]
      · simp [h0, h1, h2]

/-! ### No triangle -/

-- Positions of occurrences in a formula whose clauses have three literals.
private theorem occ_lt {φ : CNF} (h3 : ∀ C ∈ φ, C.length = 3) {p : Occ}
    (hp : p ∈ occs φ) : p.2.1 < φ.length ∧ p.2.2 < 3 := by
  obtain ⟨C, hC, hl⟩ := mem_occs.mp hp
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hC
  obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp hl
  exact ⟨hj, (h3 _ (List.getElem_mem hj)) ▸ hk⟩

private theorem vtx_mod {j k t : ℕ} (h : 4 * k + t < 17) : vtx j k t % 17 = 4 * k + t := by
  rw [vtx, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

private theorem vtx_div {j k t : ℕ} (h : 4 * k + t < 17) : vtx j k t / 17 = j := by
  rw [vtx, Nat.add_assoc, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt h, Nat.add_zero]

-- The role `u % 17` of the ends of a raw edge: a copy of a positive literal and a copy of a
-- negative one, a copy and a buffer vertex or a leg of the same clause, or the centre and a
-- buffer vertex or a leg of the same clause.
private theorem raw_role {φ : CNF} (h3 : ∀ C ∈ φ, C.length = 3) {u v : ℕ}
    (h : (u, v) ∈ rawEdges φ) :
    (u % 17 < 12 ∧ v % 17 < 12 ∧ u % 17 % 4 < 2 ∧ 2 ≤ v % 17 % 4) ∨
    (u % 17 < 12 ∧ 13 ≤ v % 17 ∧ u / 17 = v / 17) ∨
    (u % 17 = 12 ∧ 13 ≤ v % 17 ∧ u / 17 = v / 17) := by
  rcases mem_rawEdges.mp h with
    ⟨⟨l, j, k⟩, hp, ⟨l', j', k'⟩, hq, -, t, ht, t', ht', ht'', rfl, rfl⟩ |
    ⟨⟨l, j, k⟩, hp, he⟩ | ⟨j, -, e, he, he', rfl, rfl⟩
  · have := (occ_lt h3 hp).2
    have := (occ_lt h3 hq).2
    simp only at *
    left
    rw [vtx_mod (by omega), vtx_mod (by omega)]
    omega
  · have := (occ_lt h3 hp).2
    obtain ⟨rfl, h⟩ := mem_anchorEdges.mp he
    simp only at *
    right; left
    simp only [anchor]
    split_ifs <;> rw [vtx_mod (by omega), vtx_div (by omega)] <;> omega
  · right; right
    omega

-- A buffer vertex or a leg has one copy among its raw neighbours.
private theorem raw_copy_unique {φ : CNF} (h3 : ∀ C ∈ φ, C.length = 3) {u u' g : ℕ}
    (h : (u, g) ∈ rawEdges φ) (h' : (u', g) ∈ rawEdges φ) (hu : u % 17 < 12) (hu' : u' % 17 < 12)
    (hg : 13 ≤ g % 17) : u = u' := by
  have key : ∀ {w}, (w, g) ∈ rawEdges φ → w % 17 < 12 → ∃ p ∈ occs φ, p.2.1 = g / 17 ∧
      (p.2.2 = 0 ∧ (g % 17 = 13 ∨ g % 17 = 14) ∨ p.2.2 = 1 ∧ g % 17 = 16 ∨
        p.2.2 = 2 ∧ g % 17 = 15) ∧ w = anchor p := by
    intro w hw hw'
    rcases mem_rawEdges.mp hw with ⟨p, hp, ⟨l', j', k'⟩, hq, -, t, ht, t', ht', ht'', rfl, hgq⟩ |
      ⟨⟨l, j, k⟩, hp, he⟩ | ⟨j, -, e, he, he', rfl, rfl⟩
    · have := (occ_lt h3 hq).2
      simp only at hgq this
      rw [hgq, vtx_mod (by omega)] at hg
      omega
    · have := (occ_lt h3 hp).2
      obtain ⟨rfl, hpg⟩ := mem_anchorEdges.mp he
      simp only at hpg this
      refine ⟨(l, j, k), hp, ?_, ?_, rfl⟩ <;> dsimp only <;> omega
    · omega
  obtain ⟨⟨l, j, k⟩, hp, hpj, hpk, rfl⟩ := key h hu
  obtain ⟨⟨l', j', k'⟩, hp', hpj', hpk', rfl⟩ := key h' hu'
  simp only at hpj hpk hpj' hpk'
  obtain rfl : j' = j := by omega
  obtain rfl : k' = k := by omega
  obtain ⟨C, hC, hl⟩ := mem_occs.mp hp
  obtain ⟨C', hC', hl'⟩ := mem_occs.mp hp'
  simp only at hC hl hC' hl'
  rw [hC'] at hC
  cases hC
  rw [hl'] at hl
  cases hl
  rfl

-- Adjacency in the graph, on vertex numbers.
private def near (φ : CNF) (u v : ℕ) : Prop := (u, v) ∈ rawEdges φ ∨ (v, u) ∈ rawEdges φ

private theorem near_symm {φ : CNF} {u v : ℕ} (h : near φ u v) : near φ v u := h.symm

private theorem near_ne {φ : CNF} (h3 : ∀ C ∈ φ, C.length = 3) {u v : ℕ} (h : near φ u v) :
    u ≠ v := by
  rintro rfl
  rcases h with h | h <;> rcases raw_role h3 h with h | h | h <;> omega

-- The roles of the ends of an edge, in either order.
private theorem near_role {φ : CNF} (h3 : ∀ C ∈ φ, C.length = 3) {u v : ℕ} (h : near φ u v) :
    (u % 17 < 12 ∧ v % 17 < 12 ∧ (u % 17 % 4 < 2 ↔ 2 ≤ v % 17 % 4)) ∨
    (u % 17 ≤ 12 ∧ 13 ≤ v % 17 ∧ u / 17 = v / 17) ∨
    (13 ≤ u % 17 ∧ v % 17 ≤ 12 ∧ u / 17 = v / 17) := by
  rcases h with h | h <;> rcases raw_role h3 h with h | h | h <;> omega

private theorem no_triangle {φ : CNF} (h3 : ∀ C ∈ φ, C.length = 3) {a b c : ℕ}
    (hab : near φ a b) (hac : near φ a c) (hbc : near φ b c) : False := by
  -- two vertices of role at least `13` are never joined; the centre meets only such vertices
  have hc12 : ∀ {u v : ℕ}, near φ u v → u % 17 = 12 → 13 ≤ v % 17 := by
    intro u v h hu
    rcases h with h | h <;> rcases raw_role h3 h with h | h | h <;> omega
  -- the copy neighbour of a vertex of role at least `13` is unique
  have huniq : ∀ {g u u' : ℕ}, near φ g u → near φ g u' → 13 ≤ g % 17 → u % 17 < 12 →
      u' % 17 < 12 → u = u' := by
    intro g u u' h h' hg hu hu'
    have ho : ∀ {w}, near φ g w → w % 17 < 12 → (w, g) ∈ rawEdges φ := fun hw hw' => by
      rcases hw with hw | hw
      · rcases raw_role h3 hw with h | h | h <;> omega
      · exact hw
    exact raw_copy_unique h3 (ho h hu) (ho h' hu') hu hu' hg
  have ra := near_role h3 hab
  have rb := near_role h3 hac
  have rc := near_role h3 hbc
  by_cases ha12 : a % 17 = 12
  · have := hc12 hab ha12
    have := hc12 hac ha12
    omega
  by_cases hb12 : b % 17 = 12
  · have := hc12 (near_symm hab) hb12
    have := hc12 hbc hb12
    omega
  by_cases hc12' : c % 17 = 12
  · have := hc12 (near_symm hac) hc12'
    have := hc12 (near_symm hbc) hc12'
    omega
  by_cases ha : 13 ≤ a % 17
  · have hb : b % 17 < 12 := by omega
    have hc : c % 17 < 12 := by omega
    exact near_ne h3 hbc (huniq hab hac ha hb hc)
  by_cases hb : 13 ≤ b % 17
  · have ha' : a % 17 < 12 := by omega
    have hc : c % 17 < 12 := by omega
    exact near_ne h3 hac (huniq (near_symm hab) hbc hb ha' hc)
  by_cases hc : 13 ≤ c % 17
  · have ha' : a % 17 < 12 := by omega
    have hb' : b % 17 < 12 := by omega
    exact near_ne h3 hab (huniq (near_symm hac) (near_symm hbc) hc ha' hb')
  omega

/-! ### The instance is well formed -/

private theorem adj_iff {φ : CNF} (h3 : ∀ C ∈ φ, C.length = 3) {a b : Fin (17 * φ.length)} :
    (Graph (target φ)).Adj a b ↔ near φ a b := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, mem_edges]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h.2.2
    · exact near_symm h.2.2
  · intro h
    refine ⟨fun he => near_ne h3 h (congrArg Fin.val he), ?_⟩
    rcases lt_trichotomy a.val b.val with hab | hab | hab
    · exact Or.inl ⟨hab, b.2, h⟩
    · exact absurd hab (near_ne h3 h)
    · exact Or.inr ⟨hab, a.2, near_symm h⟩

-- The pairs `(u, v)` passing a test, for `u` and `v` running over lists without repetition.
private theorem nodup_pairs {L M : List ℕ} (hL : L.Nodup) (hM : M.Nodup) (c : ℕ → ℕ → Bool) :
    (L.flatMap fun u => M.flatMap fun v => if c u v then [(u, v)] else []).Nodup := by
  have hfst : ∀ {u : ℕ} {e : ℕ × ℕ},
      e ∈ (M.flatMap fun v => if c u v then [(u, v)] else []) → e.1 = u := by
    intro u e he
    obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp he
    split_ifs at hv
    · rw [List.mem_singleton.mp hv]
    · simp at hv
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, hL.imp fun {u u'} huu' e he he' => huu' ((hfst he).symm.trans (hfst he'))⟩
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => by split <;> simp, hM.imp fun {v v'} hvv' e he he' => hvv' ?_⟩
  have hsnd : ∀ {w : ℕ}, e ∈ (if c u w = true then [(u, w)] else []) → e.2 = w := by
    intro w hw
    split_ifs at hw
    · rw [List.mem_singleton.mp hw]
    · simp at hw
  exact (hsnd he).symm.trans (hsnd he')

private theorem wellFormed_target {φ : CNF} (h3 : ∀ C ∈ φ, C.length = 3) :
    WellFormed (target φ) := by
  refine ⟨⟨nodup_pairs List.nodup_range List.nodup_range _, fun e he => ?_⟩, ?_⟩
  · obtain ⟨u, v⟩ := e
    obtain ⟨huv, hv, -⟩ := mem_edges.mp he
    exact ⟨by simp only; omega, hv, by simp only; omega, fun h => by
      have := (mem_edges.mp h).1
      simp only at this
      omega⟩
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact no_triangle h3 ((adj_iff h3).mp hab) ((adj_iff h3).mp hac) ((adj_iff h3).mp hbc)

/-! ### A satisfying assignment gives a monopolar partition -/

-- The literal at position `k` of clause `j`.
private def litAt (φ : CNF) (j k : ℕ) : ℕ × Bool := (φ.getD j []).getD k (0, false)

private theorem litAt_of_mem {φ : CNF} {l : ℕ × Bool} {j k : ℕ} (h : (l, j, k) ∈ occs φ) :
    litAt φ j k = l := by
  obtain ⟨C, hC, hl⟩ := mem_occs.mp h
  simp only at hC hl
  simp [litAt, List.getD_eq_getElem?_getD, hC, hl]

-- The literal at position `k` of clause `j` is true under `σ`.
private abbrev tr (σ : ℕ → Bool) (φ : CNF) (j k : ℕ) : Prop := σ (litAt φ j k).1 = (litAt φ j k).2

-- The stable side: the copies of true literals, and in the gadget of a clause whose first
-- literal is true its centre, otherwise its buffer and the legs facing a true literal.
private def inA (σ : ℕ → Bool) (φ : CNF) (u : ℕ) : Prop :=
  if u % 17 < 12 then (u % 17 % 4 < 2 ↔ σ (litAt φ (u / 17) (u % 17 / 4)).1 = true)
  else if u % 17 = 12 then tr σ φ (u / 17) 0
  else if u % 17 ≤ 14 then ¬ tr σ φ (u / 17) 0
  else if u % 17 = 15 then ¬ tr σ φ (u / 17) 0 ∧ tr σ φ (u / 17) 2
  else ¬ tr σ φ (u / 17) 0 ∧ tr σ φ (u / 17) 1

private theorem inA_vtx {σ : ℕ → Bool} {φ : CNF} {j k t : ℕ} (hk : k < 3) (ht : t < 4) :
    inA σ φ (vtx j k t) ↔ (t < 2 ↔ σ (litAt φ j k).1 = true) := by
  have h1 : (4 * k + t) % 4 = t := by omega
  have h2 : (4 * k + t) / 4 = k := by omega
  rw [inA, vtx_mod (by omega), vtx_div (by omega), ite_eq_left (by omega), h1, h2]

private theorem inA_blk {σ : ℕ → Bool} {φ : CNF} {j e : ℕ} (he : 12 ≤ e) (he' : e ≤ 16) :
    inA σ φ (17 * j + e) ↔
      (e = 12 ∧ tr σ φ j 0) ∨ ((e = 13 ∨ e = 14) ∧ ¬ tr σ φ j 0) ∨
      (e = 15 ∧ ¬ tr σ φ j 0 ∧ tr σ φ j 2) ∨ (e = 16 ∧ ¬ tr σ φ j 0 ∧ tr σ φ j 1) := by
  have hm : (17 * j + e) % 17 = e := by omega
  have hd : (17 * j + e) / 17 = j := by omega
  rw [inA, hm, hd, ite_eq_right (by omega)]
  interval_cases e <;> simp

-- The anchor of an occurrence is in the stable side exactly when the literal is true (position
-- `0`) or false (positions `1` and `2`).
private theorem inA_anchor {σ : ℕ → Bool} {φ : CNF} {l : ℕ × Bool} {j k : ℕ}
    (h : (l, j, k) ∈ occs φ) (hk : k < 3) :
    inA σ φ (anchor (l, j, k)) ↔ (tr σ φ j k ↔ k = 0) := by
  rw [anchor, inA_vtx hk (by split_ifs <;> omega), tr, litAt_of_mem h]
  simp only
  by_cases hk0 : k = 0
  · subst hk0
    cases l.2 <;> cases σ l.1 <;> simp
  · cases l.2 <;> cases σ l.1 <;> simp [hk0]

-- No raw edge has both ends in the stable side.
private theorem indep_raw {φ : CNF} (h3 : ∀ C ∈ φ, C.length = 3) (σ : ℕ → Bool) {u v : ℕ}
    (h : (u, v) ∈ rawEdges φ) : ¬ (inA σ φ u ∧ inA σ φ v) := by
  rintro ⟨hu, hv⟩
  rcases mem_rawEdges.mp h with
    ⟨⟨l, j, k⟩, hp, ⟨l', j', k'⟩, hq, hll, t, ht, t', ht', ht'', rfl, rfl⟩ |
    ⟨⟨l, j, k⟩, hp, he⟩ | ⟨j, -, e, he, he', rfl, rfl⟩
  · have hk := (occ_lt h3 hp).2
    have hk' := (occ_lt h3 hq).2
    simp only at hll hk hk'
    rw [inA_vtx hk (by omega), litAt_of_mem hp] at hu
    rw [inA_vtx hk' (by omega), litAt_of_mem hq, ← hll] at hv
    exact absurd (hv.mpr (hu.mp ht)) (by omega)
  · have hk := (occ_lt h3 hp).2
    obtain ⟨rfl, hpg⟩ := mem_anchorEdges.mp he
    simp only at hpg hk
    rw [inA_anchor hp hk] at hu
    rcases hpg with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [inA_blk (by norm_num)
      (by norm_num)] at hv <;> simp at hu hv <;> tauto
  · rw [inA_blk le_rfl (by norm_num)] at hu
    rw [inA_blk (by omega) he'] at hv
    have h0 : tr σ φ j 0 := by
      rcases hu with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | exact h | omega
    rcases hv with ⟨rfl, -⟩ | ⟨-, hv⟩ | ⟨-, hv, -⟩ | ⟨-, hv, -⟩ <;> first | omega | exact hv h0

-- The one vertex that can be a neighbour outside the stable side of a vertex outside it: the
-- leg facing a copy, the leg facing a false literal for the centre, and for a leg the centre or,
-- when the first literal is true, the copy it faces.
private def partner (σ : ℕ → Bool) (φ : CNF) (u : ℕ) : ℕ :=
  if u % 17 < 12 then (if u % 17 / 4 = 1 then 17 * (u / 17) + 16 else 17 * (u / 17) + 15)
  else if u % 17 = 12 then
    (if tr σ φ (u / 17) 2 then 17 * (u / 17) + 16 else 17 * (u / 17) + 15)
  else if tr σ φ (u / 17) 0 then
    anchor (litAt φ (u / 17) (17 - u % 17), u / 17, 17 - u % 17)
  else 17 * (u / 17) + 12

private theorem partner_vtx {σ : ℕ → Bool} {φ : CNF} {j k t : ℕ} (hk : k < 3) (ht : t < 4) :
    partner σ φ (vtx j k t) = if k = 1 then 17 * j + 16 else 17 * j + 15 := by
  have h2 : (4 * k + t) / 4 = k := by omega
  rw [partner, vtx_mod (by omega), vtx_div (by omega), ite_eq_left (by omega), h2]

private theorem partner_centre {σ : ℕ → Bool} {φ : CNF} {j : ℕ} :
    partner σ φ (17 * j + 12) = if tr σ φ j 2 then 17 * j + 16 else 17 * j + 15 := by
  have hm : (17 * j + 12) % 17 = 12 := by omega
  have hd : (17 * j + 12) / 17 = j := by omega
  rw [partner, hm, hd, ite_eq_right (by omega), ite_eq_left rfl]

private theorem partner_leg {σ : ℕ → Bool} {φ : CNF} {j e k : ℕ}
    (he : e = 15 ∧ k = 2 ∨ e = 16 ∧ k = 1) :
    partner σ φ (17 * j + e) =
      if tr σ φ j 0 then anchor (litAt φ j k, j, k) else 17 * j + 12 := by
  have hm : (17 * j + e) % 17 = e := by omega
  have hd : (17 * j + e) / 17 = j := by omega
  have hk : 17 - e = k := by omega
  rw [partner, hm, hd, ite_eq_right (by omega), ite_eq_right (by omega), hk]

-- A vertex outside the stable side has its partner as its only neighbour outside it.
private theorem raw_partner {φ : CNF} (h3 : ∀ C ∈ φ, C.length = 3) {σ : ℕ → Bool}
    (hsat : ∀ j < φ.length, tr σ φ j 0 ∨ tr σ φ j 1 ∨ tr σ φ j 2) {a b : ℕ}
    (h : (a, b) ∈ rawEdges φ) :
    (¬ inA σ φ a → ¬ inA σ φ b → b = partner σ φ a) ∧
      (¬ inA σ φ b → ¬ inA σ φ a → a = partner σ φ b) := by
  rcases mem_rawEdges.mp h with
    ⟨⟨l, j, k⟩, hp, ⟨l', j', k'⟩, hq, hll, t, ht, t', ht', ht'', rfl, rfl⟩ |
    ⟨⟨l, j, k⟩, hp, he⟩ | ⟨j, hj, e, he, he', rfl, rfl⟩
  · have hk := (occ_lt h3 hp).2
    have hk' := (occ_lt h3 hq).2
    simp only at hll hk hk'
    rw [inA_vtx hk (by omega), litAt_of_mem hp, inA_vtx hk' (by omega), litAt_of_mem hq, ← hll]
    have : ¬ t' < 2 := by omega
    constructor <;> intro h1 h2 <;> exact absurd (by tauto) h1
  · have hk := (occ_lt h3 hp).2
    obtain ⟨rfl, hpg⟩ := mem_anchorEdges.mp he
    simp only at hpg hk
    rw [inA_anchor hp hk]
    rcases hpg with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [inA_blk (by norm_num) (by norm_num)]
      constructor <;> intro h1 h2 <;> exfalso <;> simp at h1 h2 <;> tauto
    · rw [inA_blk (by norm_num) (by norm_num)]
      constructor <;> intro h1 h2 <;> exfalso <;> simp at h1 h2 <;> tauto
    · rw [inA_blk (by norm_num) (by norm_num), partner_leg (k := 1) (by norm_num)]
      refine ⟨fun _ _ => ?_, fun h1 h2 => ?_⟩
      · rw [anchor, partner_vtx (by norm_num) (by split_ifs <;> omega), ite_eq_left rfl]
      · have ht1 : tr σ φ j 1 := by simpa using h2
        have ht0 : tr σ φ j 0 := by
          by_contra h
          exact h1 (Or.inr (Or.inr (Or.inr ⟨rfl, h, ht1⟩)))
        rw [ite_eq_left ht0, litAt_of_mem hp]
    · rw [inA_blk (by norm_num) (by norm_num), partner_leg (k := 2) (by norm_num)]
      refine ⟨fun _ _ => ?_, fun h1 h2 => ?_⟩
      · rw [anchor, partner_vtx (by norm_num) (by split_ifs <;> omega), ite_eq_right (by norm_num)]
      · have ht2 : tr σ φ j 2 := by simpa using h2
        have ht0 : tr σ φ j 0 := by
          by_contra h
          exact h1 (Or.inr (Or.inr (Or.inl ⟨rfl, h, ht2⟩)))
        rw [ite_eq_left ht0, litAt_of_mem hp]
  · rw [inA_blk le_rfl (by norm_num), inA_blk (by omega) he']
    have h12 : (12 = 12 ∧ tr σ φ j 0) ∨ ((12 = 13 ∨ 12 = 14) ∧ ¬ tr σ φ j 0) ∨
        (12 = 15 ∧ ¬ tr σ φ j 0 ∧ tr σ φ j 2) ∨ (12 = 16 ∧ ¬ tr σ φ j 0 ∧ tr σ φ j 1) ↔
        tr σ φ j 0 := by simp
    rw [h12]
    interval_cases e
    · constructor <;> intro h1 h2 <;> exfalso <;> simp at h1 h2 <;> tauto
    · constructor <;> intro h1 h2 <;> exfalso <;> simp at h1 h2 <;> tauto
    · rw [partner_centre, partner_leg (k := 2) (by norm_num)]
      refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
      · have ht2 : ¬ tr σ φ j 2 := fun h => h2 (Or.inr (Or.inr (Or.inl ⟨rfl, h1, h⟩)))
        rw [ite_eq_right ht2]
      · rw [ite_eq_right h2]
    · rw [partner_centre, partner_leg (k := 1) (by norm_num)]
      refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
      · have ht1 : ¬ tr σ φ j 1 := fun h => h2 (Or.inr (Or.inr (Or.inr ⟨rfl, h1, h⟩)))
        have ht2 : tr σ φ j 2 := by have := hsat j hj; tauto
        rw [ite_eq_left ht2]
      · rw [ite_eq_right h2]

-- In a graph where each vertex has at most one neighbour, joined vertices are adjacent.
private theorem adj_of_reachable {V : Type*} {H : SimpleGraph V}
    (h1 : ∀ w p q, H.Adj w p → H.Adj w q → p = q) {u v : V} (huv : u ≠ v)
    (h : H.Reachable u v) : H.Adj u v := by
  obtain ⟨W⟩ := h
  have key : ∀ {a b : V} (W : H.Walk a b), b = a ∨ H.Adj a b := by
    intro a b W
    induction W with
    | nil => exact Or.inl rfl
    | cons hab W ih =>
      rcases ih with rfl | h
      · exact Or.inr hab
      · exact Or.inl (h1 _ _ _ h hab.symm)
  rcases key W with rfl | h
  · exact absurd rfl huv
  · exact h

private theorem monopolar_of_sat {φ : CNF} (h3 : ∀ C ∈ φ, C.length = 3) {σ : ℕ → Bool}
    (hsat : ∀ j < φ.length, tr σ φ j 0 ∨ tr σ φ j 1 ∨ tr σ φ j 2) :
    ThreeColorabilityMonopolar.IsMonopolar (Graph (target φ)) := by
  refine ⟨{a | inA σ φ a.val}, fun a ha b hb _ hadj => ?_, fun u v huv h => ?_⟩
  · rcases (adj_iff h3).mp hadj with h | h
    · exact indep_raw h3 σ h ⟨ha, hb⟩
    · exact indep_raw h3 σ h ⟨hb, ha⟩
  · refine adj_of_reachable (fun w p q hwp hwq => ?_) huv h
    have hpart : ∀ {x y : ℕ}, near φ x y → ¬ inA σ φ x → ¬ inA σ φ y → y = partner σ φ x := by
      intro x y hxy hx hy
      rcases hxy with hxy | hxy
      · exact (raw_partner h3 hsat hxy).1 hx hy
      · exact (raw_partner h3 hsat hxy).2 hx hy
    have e1 := hpart ((adj_iff h3).mp hwp) w.2 p.2
    have e2 := hpart ((adj_iff h3).mp hwq) w.2 q.2
    exact Subtype.ext (Fin.ext (e1.trans e2.symm))

/-! ### A monopolar partition gives a satisfying assignment -/

private theorem near_copy {φ : CNF} {p q : Occ} (hp : p ∈ occs φ) (hq : q ∈ occs φ)
    (hpq : p.1.1 = q.1.1) {t t' : ℕ} (ht : t < 2) (ht' : 2 ≤ t') (ht'' : t' < 4) :
    near φ (vtx p.2.1 p.2.2 t) (vtx q.2.1 q.2.2 t') :=
  Or.inl (mem_rawEdges.mpr (Or.inl ⟨p, hp, q, hq, hpq, t, ht, t', ht', ht'', rfl, rfl⟩))

private theorem near_anchor {φ : CNF} {p : Occ} (hp : p ∈ occs φ) {v : ℕ}
    (hv : (p.2.2 = 0 ∧ (v = 17 * p.2.1 + 13 ∨ v = 17 * p.2.1 + 14)) ∨
      (p.2.2 = 1 ∧ v = 17 * p.2.1 + 16) ∨ (p.2.2 = 2 ∧ v = 17 * p.2.1 + 15)) :
    near φ (anchor p) v :=
  Or.inl (mem_rawEdges.mpr (Or.inr (Or.inl ⟨p, hp, mem_anchorEdges.mpr ⟨rfl, hv⟩⟩)))

private theorem near_centre {φ : CNF} {j e : ℕ} (hj : j < φ.length) (he : 13 ≤ e) (he' : e ≤ 16) :
    near φ (17 * j + 12) (17 * j + e) :=
  Or.inl (mem_rawEdges.mpr (Or.inr (Or.inr ⟨j, hj, e, he, he', rfl, rfl⟩)))

private theorem mem_occs_litAt {φ : CNF} (h3 : ∀ C ∈ φ, C.length = 3) {j k : ℕ}
    (hj : j < φ.length) (hk : k < 3) : (litAt φ j k, j, k) ∈ occs φ := by
  have hC := h3 _ (List.getElem_mem hj)
  refine mem_occs.mpr ⟨φ[j], List.getElem?_eq_getElem hj, ?_⟩
  simp only [litAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

private theorem sat_of_monopolar {φ : CNF} (h3 : ∀ C ∈ φ, C.length = 3)
    (hmono : ThreeColorabilityMonopolar.IsMonopolar (Graph (target φ))) :
    ∃ σ : ℕ → Bool, ∀ j < φ.length, tr σ φ j 0 ∨ tr σ φ j 1 ∨ tr σ φ j 2 := by
  obtain ⟨A, hind, hclu⟩ := hmono
  -- the stable side, on vertex numbers
  let S : ℕ → Prop := fun u => ∃ h : u < 17 * φ.length, (⟨u, h⟩ : Fin _) ∈ A
  have hS : ∀ {u} (h : u < 17 * φ.length), S u ↔ (⟨u, h⟩ : Fin _) ∈ A :=
    fun h => ⟨fun ⟨_, hu⟩ => hu, fun hu => ⟨h, hu⟩⟩
  have hind' : ∀ {u v}, u < 17 * φ.length → v < 17 * φ.length → near φ u v → S u → S v →
      False := by
    intro u v hu hv huv hsu hsv
    exact hind ((hS hu).mp hsu) ((hS hv).mp hsv)
      (fun h => near_ne h3 huv (congrArg Fin.val h)) ((adj_iff h3).mpr huv)
  -- a vertex outside the stable side has at most one neighbour outside it
  have hdeg : ∀ {w p q}, w < 17 * φ.length → p < 17 * φ.length → q < 17 * φ.length →
      near φ w p → near φ w q → ¬ S w → ¬ S p → ¬ S q → p = q := by
    intro w p q hw hp hq hwp hwq hsw hsp hsq
    by_contra hpq
    let w' : ↥(Aᶜ) := ⟨⟨w, hw⟩, fun h => hsw ⟨hw, h⟩⟩
    let p' : ↥(Aᶜ) := ⟨⟨p, hp⟩, fun h => hsp ⟨hp, h⟩⟩
    let q' : ↥(Aᶜ) := ⟨⟨q, hq⟩, fun h => hsq ⟨hq, h⟩⟩
    have a1 : ((Graph (target φ)).induce Aᶜ).Adj p' w' := (adj_iff h3).mpr (near_symm hwp)
    have a2 : ((Graph (target φ)).induce Aᶜ).Adj w' q' := (adj_iff h3).mpr hwq
    have hne : p' ≠ q' := fun h => hpq (congrArg (fun x : ↥(Aᶜ) => x.1.val) h)
    have a3 := hclu p' q' hne (a1.reachable.trans a2.reachable)
    exact no_triangle h3 hwp hwq ((adj_iff h3).mp a3)
  -- bounds on vertex numbers
  have hlt : ∀ {p : Occ} {t}, p ∈ occs φ → t < 4 →
      vtx p.2.1 p.2.2 t < 17 * φ.length := by
    intro p t hp ht
    have := occ_lt h3 hp
    simp only [vtx]
    nlinarith
  have hblk : ∀ {j e}, j < φ.length → e < 17 → 17 * j + e < 17 * φ.length := by
    intro j e hj he
    nlinarith
  -- the copies of a variable agree
  have hcons : ∀ {p q : Occ}, p ∈ occs φ → q ∈ occs φ → p.1.1 = q.1.1 →
      ∀ {t t'}, t < 2 → t' < 2 → S (vtx p.2.1 p.2.2 t) → S (vtx q.2.1 q.2.2 t') := by
    intro p q hp hq hpq t t' ht ht' hs
    by_contra hs'
    have hneg : ∀ {t''}, 2 ≤ t'' → t'' < 4 → ¬ S (vtx q.2.1 q.2.2 t'') := fun h2 h4 hsn =>
      hind' (hlt hp (by omega)) (hlt hq h4) (near_copy hp hq hpq ht h2 h4) hs hsn
    have := hdeg (hlt hq (t := t') (by omega)) (hlt hq (t := 2) (by norm_num))
      (hlt hq (t := 3) (by norm_num)) (near_copy hq hq rfl ht' le_rfl (by norm_num))
      (near_copy hq hq rfl ht' (by norm_num) (by norm_num)) hs' (hneg le_rfl (by norm_num))
      (hneg (by norm_num) (by norm_num))
    simp only [vtx] at this
    omega
  have hneg : ∀ {q : Occ}, q ∈ occs φ → ∀ {t'}, 2 ≤ t' → t' < 4 →
      (S (vtx q.2.1 q.2.2 t') ↔ ¬ S (vtx q.2.1 q.2.2 0)) := by
    intro q hq t' h2 h4
    refine ⟨fun hs hs0 => hind' (hlt hq (by norm_num)) (hlt hq h4)
      (near_copy hq hq rfl (by norm_num) h2 h4) hs0 hs, fun hs0 => ?_⟩
    by_contra hs
    have hs1 : ¬ S (vtx q.2.1 q.2.2 1) := fun h => hs0 (hcons hq hq rfl (by norm_num)
      (by norm_num) h)
    have := hdeg (hlt hq (t := t') h4) (hlt hq (t := 0) (by norm_num))
      (hlt hq (t := 1) (by norm_num)) (near_symm (near_copy hq hq rfl (by norm_num) h2 h4))
      (near_symm (near_copy hq hq rfl (by norm_num) h2 h4)) hs hs0 hs1
    simp only [vtx] at this
    omega
  -- the assignment read off the copies
  classical
  let σ : ℕ → Bool := fun v => decide (∃ p ∈ occs φ, p.1.1 = v ∧ S (vtx p.2.1 p.2.2 0))
  have hσ : ∀ {q : Occ}, q ∈ occs φ →
      (σ q.1.1 = true ↔ S (vtx q.2.1 q.2.2 0)) := by
    intro q hq
    simp only [σ, decide_eq_true_eq]
    exact ⟨fun ⟨p, hp, hpq, hs⟩ => hcons hp hq hpq (by norm_num) (by norm_num) hs,
      fun hs => ⟨q, hq, rfl, hs⟩⟩
  have hSanchor : ∀ {l j k}, (l, j, k) ∈ occs φ → k < 3 →
      (S (anchor (l, j, k)) ↔ (tr σ φ j k ↔ k = 0)) := by
    intro l j k hq hk
    rw [tr, litAt_of_mem hq]
    have h0 := hσ hq
    have h2 := hneg hq (t' := 2) le_rfl (by norm_num)
    simp only at h0 h2
    simp only [anchor]
    by_cases hk0 : k = 0
    · subst hk0
      cases hl : l.2 <;> simp [h2, ← h0]
    · cases hl : l.2 <;> simp [hk0, h2, ← h0]
  refine ⟨σ, fun j hj => ?_⟩
  have q0 := mem_occs_litAt h3 hj (k := 0) (by norm_num)
  have q1 := mem_occs_litAt h3 hj (k := 1) (by norm_num)
  have q2 := mem_occs_litAt h3 hj (k := 2) (by norm_num)
  have e0 := hSanchor q0 (by norm_num)
  have e1 := hSanchor q1 (by norm_num)
  have e2 := hSanchor q2 (by norm_num)
  simp only [iff_true, one_ne_zero, OfNat.ofNat_ne_zero, iff_false] at e0 e1 e2
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨n0, n1, n2⟩ := hno
  have sW : ¬ S (anchor (litAt φ j 0, j, 0)) := fun h => n0 (e0.mp h)
  have sy : S (anchor (litAt φ j 1, j, 1)) := e1.mpr n1
  have sz : S (anchor (litAt φ j 2, j, 2)) := e2.mpr n2
  have hW := hlt q0 (t := if decide (0 = 0) = (litAt φ j 0).2 then 0 else 2)
    (by split_ifs <;> omega)
  have hy := hlt q1 (t := if decide (1 = 0) = (litAt φ j 1).2 then 0 else 2)
    (by split_ifs <;> omega)
  have hz := hlt q2 (t := if decide (2 = 0) = (litAt φ j 2).2 then 0 else 2)
    (by split_ifs <;> omega)
  have nd : ¬ S (17 * j + 16) := fun h => hind' hy (hblk hj (by norm_num))
    (near_anchor q1 (Or.inr (Or.inl ⟨rfl, rfl⟩))) sy h
  have nc : ¬ S (17 * j + 15) := fun h => hind' hz (hblk hj (by norm_num))
    (near_anchor q2 (Or.inr (Or.inr ⟨rfl, rfl⟩))) sz h
  by_cases sx : S (17 * j + 12)
  · have na : ¬ S (17 * j + 13) := fun h => hind' (hblk hj (by norm_num)) (hblk hj (by norm_num))
      (near_centre hj le_rfl (by norm_num)) sx h
    have nb : ¬ S (17 * j + 14) := fun h => hind' (hblk hj (by norm_num)) (hblk hj (by norm_num))
      (near_centre hj (by norm_num) (by norm_num)) sx h
    have := hdeg hW (hblk hj (by norm_num)) (hblk hj (by norm_num))
      (near_anchor q0 (Or.inl ⟨rfl, Or.inl rfl⟩)) (near_anchor q0 (Or.inl ⟨rfl, Or.inr rfl⟩))
      sW na nb
    omega
  · have := hdeg (hblk hj (by norm_num)) (hblk hj (by norm_num)) (hblk hj (by norm_num))
      (near_centre hj (by norm_num) (by norm_num)) (near_centre hj (by norm_num) le_rfl) sx nc nd
    omega

/-! ### The reduction -/

-- The entries of `L` failing the test `p`, counted.
private def misses {α : Type} (L : List α) (p : α → Bool) : ℕ :=
  (L.flatMap fun a => if p a then [] else [a]).length

private theorem misses_eq_zero {α : Type} {L : List α} {p : α → Bool} :
    misses L p = 0 ↔ ∀ a ∈ L, p a = true := by
  simp only [misses, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  refine forall₂_congr fun a _ => ?_
  cases p a <;> simp

-- Zero exactly when the clause has no positive or no negative literal.
private def mixed (C : CNFClause) : ℕ := misses C (fun l => l.2) * misses C (fun l => !l.2)

-- A clause over `n` variables passes when it has three literals, each variable is below `n`, and
-- its literals all have one sign.
private def goodClause (n : ℕ) (C : CNFClause) : Bool :=
  decide (C.length = 3) && decide (misses C (fun l => decide (l.1 < n)) + mixed C = 0)

-- A formula of MONOTONE 3-SAT: no clause fails `goodClause`.
private def goodB (i : MonotoneThreeSatInstance) : Bool := decide (misses i.2 (goodClause i.1) = 0)

private theorem goodB_iff (i : MonotoneThreeSatInstance) :
    goodB i = true ↔ MonotoneThreeSat.WellFormed i := by
  simp only [goodB, goodClause, mixed, decide_eq_true_eq, misses_eq_zero, Bool.and_eq_true,
    Nat.add_eq_zero_iff, Nat.mul_eq_zero, MonotoneThreeSat.WellFormed, Bool.not_eq_true']

-- Malformed formulas go to an edge list with a loop.
private def toInstance (i : MonotoneThreeSatInstance) : MonopolarityTriangleFreeInstance :=
  if goodB i then target i.2 else (1, [(0, 0)])

private theorem toInstance_correct (i : MonotoneThreeSatInstance) :
    (MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSat.MonotoneThreeSatFeasible i) ↔
      (WellFormed (toInstance i) ∧ MonopolarityTriangleFreeFeasible (toInstance i)) := by
  by_cases hg : goodB i = true
  · have hw := (goodB_iff i).mp hg
    have h3 : ∀ C ∈ i.2, C.length = 3 := fun C hC => (hw C hC).1
    rw [toInstance, ite_eq_left hg]
    refine ⟨fun ⟨_, assign, _, hsat⟩ => ⟨wellFormed_target h3,
      monopolar_of_sat h3 (σ := fun x => assign.getD x false) ?_⟩, fun ⟨_, hm⟩ => ⟨hw, ?_⟩⟩
    · intro j hj
      obtain ⟨l, hl, hls⟩ := hsat _ (List.getElem_mem hj)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
      have hk3 : k < 3 := (h3 _ (List.getElem_mem hj)) ▸ hk
      have hlit : litAt i.2 j k = i.2[j][k] := by
        simp [litAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
          List.getElem?_eq_getElem hk]
      have ht : tr (fun x => assign.getD x false) i.2 j k := by rw [tr, hlit]; exact hls
      interval_cases k
      · exact Or.inl ht
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr ht)
    · obtain ⟨σ, hσ⟩ := sat_of_monopolar h3 hm
      refine ⟨List.ofFn fun v : Fin i.1 => σ v, List.length_ofFn, fun C hC => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
      have hk3 := h3 _ hC
      have hget : ∀ k (hk : k < 3), ∃ l ∈ i.2[j], l = litAt i.2 j k := fun k hk =>
        ⟨i.2[j][k]'(by omega), List.getElem_mem _, by
          simp [litAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
            List.getElem?_eq_getElem (show k < i.2[j].length by omega)]⟩
      have hval : ∀ l ∈ i.2[j], (List.ofFn fun v : Fin i.1 => σ v).getD l.1 false = σ l.1 :=
        fun l hl => by
          have := (hw _ hC).2.1 l hl
          simp [List.getD_eq_getElem?_getD, this]
      rcases hσ j hj with h | h | h
      · obtain ⟨l, hl, rfl⟩ := hget 0 (by norm_num)
        exact ⟨_, hl, (hval _ hl).trans h⟩
      · obtain ⟨l, hl, rfl⟩ := hget 1 (by norm_num)
        exact ⟨_, hl, (hval _ hl).trans h⟩
      · obtain ⟨l, hl, rfl⟩ := hget 2 (by norm_num)
        exact ⟨_, hl, (hval _ hl).trans h⟩
  · rw [toInstance, ite_eq_right hg]
    refine iff_of_false (fun h => hg ((goodB_iff i).mpr h.1)) fun h => ?_
    exact (h.1.1.2 (0, 0) (List.mem_singleton_self _)).2.2.1 rfl

/-! ### The reduction is polynomial-time -/

private theorem polyRaw_vtx {α : Type} [BitstringEncoding α] {j k t : α → ℕ} (hj : PolyRaw j)
    (hk : PolyRaw k) (ht : PolyRaw t) : PolyRaw fun a => vtx (j a) (k a) (t a) := by
  have h17 : PolyRaw fun a => 17 * j a := (PolyRaw.const 17).natMul hj
  have h4 : PolyRaw fun a => 4 * k a := (PolyRaw.const 4).natMul hk
  exact ((h17.natAdd h4).natAdd ht).congr fun _ => rfl

private theorem polyRaw_occs : PolyRaw occs := by
  have hc : PolyRaw fun p : CNF × (CNFClause × ℕ) => p.2.1.zipIdx :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.zipIdx
  have hl : PolyRaw fun q : (CNF × (CNFClause × ℕ)) × ((ℕ × Bool) × ℕ) =>
      (q.2.1, q.1.2.2, q.2.2) :=
    PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst)
      (PolyRaw.pair (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd))
        (PolyRaw.snd.comp PolyRaw.snd))
  exact PolyRaw.listFlatMap (h := fun φ : CNF => φ.zipIdx)
    (f := fun _ c => c.1.zipIdx.map fun l => (l.1, c.2, l.2)) PolyRaw.zipIdx
    (PolyRaw.listMap (h := fun p : CNF × (CNFClause × ℕ) => p.2.1.zipIdx)
      (f := fun p l => (l.1, p.2.2, l.2)) hc hl)

private theorem polyRaw_copyEdges : PolyRaw copyEdges := by
  have hp : PolyRaw fun r : (CNF × Occ) × Occ => r.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have pv : PolyRaw fun r : (CNF × Occ) × Occ => r.1.2.1.1 :=
    hp.comp (PolyRaw.fst.comp PolyRaw.fst)
  have pj : PolyRaw fun r : (CNF × Occ) × Occ => r.1.2.2.1 :=
    hp.comp (PolyRaw.snd.comp PolyRaw.fst)
  have pk : PolyRaw fun r : (CNF × Occ) × Occ => r.1.2.2.2 :=
    hp.comp (PolyRaw.snd.comp PolyRaw.snd)
  have qv : PolyRaw fun r : (CNF × Occ) × Occ => r.2.1.1 :=
    PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)
  have qj : PolyRaw fun r : (CNF × Occ) × Occ => r.2.2.1 :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have qk : PolyRaw fun r : (CNF × Occ) × Occ => r.2.2.2 :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd)
  have e : ∀ a b : ℕ, PolyRaw fun r : (CNF × Occ) × Occ =>
      (vtx r.1.2.2.1 r.1.2.2.2 a, vtx r.2.2.1 r.2.2.2 b) := fun a b =>
    PolyRaw.pair (polyRaw_vtx pj pk (PolyRaw.const a)) (polyRaw_vtx qj qk (PolyRaw.const b))
  have hf : PolyRaw fun r : (CNF × Occ) × Occ =>
      if r.1.2.1.1 = r.2.1.1 then
        [(vtx r.1.2.2.1 r.1.2.2.2 0, vtx r.2.2.1 r.2.2.2 2),
          (vtx r.1.2.2.1 r.1.2.2.2 0, vtx r.2.2.1 r.2.2.2 3),
          (vtx r.1.2.2.1 r.1.2.2.2 1, vtx r.2.2.1 r.2.2.2 2),
          (vtx r.1.2.2.1 r.1.2.2.2 1, vtx r.2.2.1 r.2.2.2 3)]
      else [] :=
    (PolyRaw.ite ((PolyRaw.pair pv qv).comp PolyRaw.natEq)
      (PolyRaw.cons (e 0 2) (PolyRaw.cons (e 0 3) (PolyRaw.cons (e 1 2)
        (PolyRaw.singleton (e 1 3))))) PolyRaw.nil).congr fun r => by
      simp only [decide_eq_true_eq]
  have hin := PolyRaw.listFlatMap (h := fun s : CNF × Occ => occs s.1)
    (f := fun s q => if s.2.1.1 = q.1.1 then
        [(vtx s.2.2.1 s.2.2.2 0, vtx q.2.1 q.2.2 2), (vtx s.2.2.1 s.2.2.2 0, vtx q.2.1 q.2.2 3),
          (vtx s.2.2.1 s.2.2.2 1, vtx q.2.1 q.2.2 2), (vtx s.2.2.1 s.2.2.2 1, vtx q.2.1 q.2.2 3)]
      else []) (PolyRaw.fst.comp polyRaw_occs) hf
  exact PolyRaw.listFlatMap (h := occs) (f := fun φ p => (occs φ).flatMap fun q =>
      if p.1.1 = q.1.1 then
        [(vtx p.2.1 p.2.2 0, vtx q.2.1 q.2.2 2), (vtx p.2.1 p.2.2 0, vtx q.2.1 q.2.2 3),
          (vtx p.2.1 p.2.2 1, vtx q.2.1 q.2.2 2), (vtx p.2.1 p.2.2 1, vtx q.2.1 q.2.2 3)]
      else []) polyRaw_occs hin

private theorem polyRaw_anchorEdges : PolyRaw anchorEdges := by
  have hk' : PolyRaw fun p : Occ => p.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have hs : PolyRaw fun p : Occ => p.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have at_ : ∀ c : ℕ, PolyRaw fun p : Occ => decide (p.2.2 = c) := fun c =>
    (hk'.pair (PolyRaw.const c)).comp PolyRaw.natEq
  have ha : PolyRaw anchor :=
    (polyRaw_vtx (PolyRaw.snd.comp PolyRaw.fst) hk'
      (PolyRaw.ite (PolyRaw.boolOp (fun a b => decide (a = b)) (at_ 0) hs)
        (PolyRaw.const 0) (PolyRaw.const 2))).congr fun p => by
      simp only [anchor, decide_eq_true_eq]
  have e : ∀ c : ℕ, PolyRaw fun p : Occ => (anchor p, 17 * p.2.1 + c) := fun c =>
    PolyRaw.pair ha (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 17)
      (PolyRaw.snd.comp PolyRaw.fst)) (PolyRaw.const c))
  exact (PolyRaw.ite (at_ 0) (PolyRaw.cons (e 13) (PolyRaw.singleton (e 14)))
    (PolyRaw.ite (at_ 1) (PolyRaw.singleton (e 16))
      (PolyRaw.ite (at_ 2) (PolyRaw.singleton (e 15)) PolyRaw.nil))).congr
    fun p => by simp only [anchorEdges, decide_eq_true_eq]

private theorem polyRaw_rawEdges : PolyRaw rawEdges := by
  have hj : PolyRaw fun q : CNF × ℕ => q.2 := PolyRaw.snd
  have blk : ∀ c, PolyRaw fun q : CNF × ℕ => 17 * q.2 + c := fun c =>
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 17) hj) (PolyRaw.const c)
  have e : ∀ c, PolyRaw fun q : CNF × ℕ => (17 * q.2 + 12, 17 * q.2 + c) := fun c =>
    PolyRaw.pair (blk 12) (blk c)
  have hc : PolyRaw fun φ : CNF => centreEdges φ.length :=
    PolyRaw.listFlatMap (h := fun φ : CNF => List.range φ.length)
      (f := fun _ j => [(17 * j + 12, 17 * j + 13), (17 * j + 12, 17 * j + 14),
        (17 * j + 12, 17 * j + 15), (17 * j + 12, 17 * j + 16)]) PolyRaw.rangeLength
      (PolyRaw.cons (e 13) (PolyRaw.cons (e 14) (PolyRaw.cons (e 15) (PolyRaw.singleton (e 16)))))
  exact PolyRaw.append polyRaw_copyEdges (PolyRaw.append
    (PolyRaw.listFlatMap (h := occs) (f := fun _ p => anchorEdges p) polyRaw_occs
      (PolyRaw.snd.comp polyRaw_anchorEdges)) hc)

private theorem polyRaw_hits : PolyRaw fun s : List (ℕ × ℕ) × (ℕ × ℕ) => hits s.1 s.2 := by
  have ht : PolyRaw fun r : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      decide (r.2.1 = r.1.2.1) && decide (r.2.2 = r.1.2.2) :=
    PolyRaw.boolOp (· && ·)
      ((PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst)
        (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst))).comp PolyRaw.natEq)
      ((PolyRaw.pair (PolyRaw.snd.comp PolyRaw.snd)
        (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd))).comp PolyRaw.natEq)
  exact (PolyRaw.listFlatMap (h := fun s : List (ℕ × ℕ) × (ℕ × ℕ) => s.1)
    (f := fun s f => if decide (f.1 = s.2.1) && decide (f.2 = s.2.2) then [0] else [])
    PolyRaw.fst (PolyRaw.ite ht (PolyRaw.const [0]) PolyRaw.nil)).comp PolyRaw.length

private theorem polyRaw_target : PolyRaw target := by
  have hN : PolyRaw fun φ : CNF => 17 * φ.length := PolyRaw.natMul (PolyRaw.const 17) PolyRaw.length
  have hr1 := PolyRaw.range hN (Polynomial.C 17 * Polynomial.X) fun φ => by
    have := PolyRaw.length_le_encode_list φ
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hr2 : PolyRaw fun s : CNF × ℕ => List.range (17 * s.1.length) :=
    PolyRaw.range (PolyRaw.fst.comp hN) (Polynomial.C 17 * Polynomial.X) fun s => by
      have := PolyRaw.length_le_encode_list s.1
      rw [PolyRaw.encode_prod s, List.length_append, length_delimit]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  -- the test on a pair `(u, v)`, under the input `((φ, u), v)`
  have hraw : PolyRaw fun r : (CNF × ℕ) × ℕ => rawEdges r.1.1 :=
    (PolyRaw.fst.comp PolyRaw.fst).comp polyRaw_rawEdges
  have hu : PolyRaw fun r : (CNF × ℕ) × ℕ => r.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have hv : PolyRaw fun r : (CNF × ℕ) × ℕ => r.2 := PolyRaw.snd
  have hz1 : PolyRaw fun r : (CNF × ℕ) × ℕ => decide (hits (rawEdges r.1.1) (r.1.2, r.2) = 0) :=
    (((PolyRaw.pair hraw (PolyRaw.pair hu hv)).comp polyRaw_hits).pair (PolyRaw.const 0)).comp
      PolyRaw.natEq
  have hz2 : PolyRaw fun r : (CNF × ℕ) × ℕ => decide (hits (rawEdges r.1.1) (r.2, r.1.2) = 0) :=
    (((PolyRaw.pair hraw (PolyRaw.pair hv hu)).comp polyRaw_hits).pair (PolyRaw.const 0)).comp
      PolyRaw.natEq
  have htest : PolyRaw fun r : (CNF × ℕ) × ℕ => decide (r.1.2 < r.2) &&
      (!decide (hits (rawEdges r.1.1) (r.1.2, r.2) = 0) ||
        !decide (hits (rawEdges r.1.1) (r.2, r.1.2) = 0)) :=
    PolyRaw.boolOp (· && ·) ((PolyRaw.pair hu hv).comp PolyRaw.natLt)
      (PolyRaw.boolOp (fun a b => !a || !b) hz1 hz2)
  have hin := PolyRaw.listFlatMap (h := fun s : CNF × ℕ => List.range (17 * s.1.length))
    (f := fun s v => if decide (s.2 < v) && (!decide (hits (rawEdges s.1) (s.2, v) = 0) ||
      !decide (hits (rawEdges s.1) (v, s.2) = 0)) then [(s.2, v)] else []) hr2
    (PolyRaw.ite htest (PolyRaw.singleton (PolyRaw.pair hu hv)) PolyRaw.nil)
  exact PolyRaw.pair hN (PolyRaw.listFlatMap (h := fun φ : CNF => List.range (17 * φ.length))
    (f := fun φ u => (List.range (17 * φ.length)).flatMap fun v =>
      if decide (u < v) && (!decide (hits (rawEdges φ) (u, v) = 0) ||
        !decide (hits (rawEdges φ) (v, u) = 0)) then [(u, v)] else []) hr1 hin)

private theorem polyRaw_misses {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {h : α → List β} {p : α → β → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => misses (h a) (p a) := by
  have hkeep : PolyRaw fun q : α × β => if p q.1 q.2 then ([] : List β) else [q.2] :=
    PolyRaw.ite hp PolyRaw.nil (PolyRaw.singleton PolyRaw.snd)
  exact (PolyRaw.listFlatMap (h := h) (f := fun a b => if p a b then [] else [b]) hh
    hkeep).comp PolyRaw.length

private theorem polyRaw_toInstance : PolyRaw toInstance := by
  have hC : PolyRaw fun q : MonotoneThreeSatInstance × CNFClause => q.2 := PolyRaw.snd
  have hl1 : PolyRaw fun r : (MonotoneThreeSatInstance × CNFClause) × (ℕ × Bool) => r.2.1 :=
    PolyRaw.snd.comp PolyRaw.fst
  have hl2 : PolyRaw fun r : (MonotoneThreeSatInstance × CNFClause) × (ℕ × Bool) => r.2.2 :=
    PolyRaw.snd.comp PolyRaw.snd
  have hn : PolyRaw fun r : (MonotoneThreeSatInstance × CNFClause) × (ℕ × Bool) => r.1.1.1 :=
    PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)
  have hvar := polyRaw_misses (h := fun q : MonotoneThreeSatInstance × CNFClause => q.2)
    (p := fun q l => decide (l.1 < q.1.1)) hC ((PolyRaw.pair hl1 hn).comp PolyRaw.natLt)
  have hpos := polyRaw_misses (h := fun q : MonotoneThreeSatInstance × CNFClause => q.2)
    (p := fun _ l => l.2) hC hl2
  have hneg := polyRaw_misses (h := fun q : MonotoneThreeSatInstance × CNFClause => q.2)
    (p := fun _ l => !l.2) hC (PolyRaw.boolOp (fun a _ => !a) hl2 hl2)
  have hgood : PolyRaw fun q : MonotoneThreeSatInstance × CNFClause =>
      decide (q.2.length = 3) && decide (misses q.2 (fun l => decide (l.1 < q.1.1)) +
        misses q.2 (fun l => l.2) * misses q.2 (fun l => !l.2) = 0) :=
    (PolyRaw.boolOp (· && ·) (((hC.comp PolyRaw.length).pair (PolyRaw.const 3)).comp PolyRaw.natEq)
      (((PolyRaw.natAdd hvar (PolyRaw.natMul hpos hneg)).pair (PolyRaw.const 0)).comp
        PolyRaw.natEq)).congr fun q => rfl
  have hB : PolyRaw goodB :=
    (((polyRaw_misses (h := fun i : MonotoneThreeSatInstance => i.2)
      (p := fun i C => decide (C.length = 3) && decide (misses C (fun l => decide (l.1 < i.1)) +
        misses C (fun l => l.2) * misses C (fun l => !l.2) = 0)) PolyRaw.snd hgood).pair
          (PolyRaw.const 0)).comp
        PolyRaw.natEq).congr fun i => rfl
  exact (PolyRaw.ite hB (PolyRaw.snd.comp polyRaw_target) (PolyRaw.const (1, [(0, 0)]))).congr
    fun i => rfl

/-- **SAT reduces to MONOPOLARITY OF TRIANGLE-FREE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Churchley and Huang (2014). -/
public theorem satDec_polyManyOneRed_monopolarityTriangleFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec monopolarityTriangleFreeDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.1)
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim (1, [(0, 0)])
      toInstance), (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
            FrameLoop.polyDecodable_bool))))
        polyRaw_toInstance (1, [(0, 0)])).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none =>
    simp [MonotoneThreeSat.monotoneThreeSatDec, monopolarityTriangleFreeDec, hx,
      bitDecode_bitEncode, WellFormed]
  | some i =>
    simp only [MonotoneThreeSat.monotoneThreeSatDec, monopolarityTriangleFreeDec, hx,
      Option.elim_some, bitDecode_bitEncode]
    exact decide_eq_decide.mpr (toInstance_correct i)

end MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFree
