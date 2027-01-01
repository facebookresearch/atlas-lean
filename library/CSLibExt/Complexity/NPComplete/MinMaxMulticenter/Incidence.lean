/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinMaxMulticenterDefs
import CSLibExt.Complexity.NPComplete.DominatingSetDefs
import Mathlib.Data.List.Enum
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Vertex covers as absolute centers

For `k ≤ n` and edges `(u, v)` with `u < v < n`, `coverInstance_iff` characterizes the
existence of a size-`k` vertex cover by acceptance of a network with unit edge lengths,
weights and radius. Centers may be vertices or points at any real offset along an edge.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenter

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open DominatingSet (DominatingSetFeasible)

private abbrev unitNet (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) : MinMaxMulticenterInstance :=
  (n, es.map (fun e => (e.1, e.2, 1)), List.replicate n 1, k, 1, 1)

variable {n k : ℕ} {es : List (ℕ × ℕ)}

private theorem unitGraph (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    Graph (unitNet n es k) = edgeGraph n es := by
  simp [Graph, unitNet, List.map_map, Function.comp_def]

private theorem unitWeight (v : Fin n) : weight (unitNet n es k) v = 1 := by
  simp [weight, unitNet, List.getD_eq_getElem?_getD, v.isLt]

private theorem unitEdge {a b : Fin n} (h : (Graph (unitNet n es k)).Adj a b) :
    edgeLength (unitNet n es k) s(a, b) = 1 := by
  let i := unitNet n es k
  have hx : ∃ e ∈ i.2.1, (s(a, b)).map Fin.val = s(e.1, e.2.1) := by
    change a ≠ b ∧ (_ ∈ _ ∨ _ ∈ _) at h
    rcases h.2 with h | h <;> obtain ⟨e, he, heq⟩ := List.mem_map.mp h <;>
      refine ⟨e, he, ?_⟩ <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq <;>
      simp [h₁, h₂, Sym2.eq_swap]
  unfold edgeLength
  cases hf : List.find? _ _ with
  | none =>
    obtain ⟨e, he, heq⟩ := hx
    exact (List.find?_eq_none.mp hf e he (decide_eq_true heq)).elim
  | some e =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    rfl

private theorem unitWalk {a b : Fin n} (W : (Graph (unitNet n es k)).Walk a b) :
    walkLength (unitNet n es k) W = W.length := by
  induction W with
  | nil => rfl
  | cons h W ih =>
    unfold walkLength at *
    simp [unitEdge h, ih, Nat.add_comm]

private theorem near {a b : Fin n} (W : (Graph (unitNet n es k)).Walk a b) {t : ℝ}
    (ht : 0 ≤ t) (hw : (walkLength (unitNet n es k) W : ℝ) + t ≤ 1) :
    a = b ∨ (t = 0 ∧ (Graph (unitNet n es k)).Adj a b) := by
  rw [unitWalk] at hw
  have h : W.length ≤ 1 := by exact_mod_cast (show (W.length : ℝ) ≤ 1 by linarith)
  rcases Nat.eq_zero_or_pos W.length with hz | hp
  · exact Or.inl (W.eq_of_length_eq_zero hz)
  · have ho : W.length = 1 := by omega
    rw [ho, Nat.cast_one] at hw
    exact Or.inr ⟨by linarith, W.adj_of_length_eq_one ho⟩

open Classical in
private noncomputable def snap (p : Fin n × Fin n × ℝ) : Fin n :=
  if p.2.2 = 0 then p.1 else p.2.1

-- At radius one an interior center can only serve its edge's endpoints: any nonempty
-- walk already costs at least one. Moving the center to either endpoint preserves service.
private theorem snap_covers {p : Fin n × Fin n × ℝ} {v : Fin n} {r : ℝ}
    (hp : OnGraph (unitNet n es k) p) (hd : DistLE (unitNet n es k) v p r) (hr : r ≤ 1) :
    v = snap p ∨ (Graph (unitNet n es k)).Adj v (snap p) := by
  rcases p with ⟨a, b, t⟩
  simp only [snap, OnGraph, DistLE] at *
  rcases hp with ⟨rfl, rfl⟩ | ⟨hab, ht, hle⟩
  · simp only [ite_self]
    rcases hd with ⟨W, hw⟩ | ⟨W, hw⟩
    · exact (near W le_rfl (hw.trans hr)).imp_right And.right
    · exact (near W (by simp) (hw.trans hr)).imp_right And.right
  · rw [unitEdge hab, Nat.cast_one] at hle hd
    rcases hd with ⟨W, hw⟩ | ⟨W, hw⟩
    · rcases near W ht (hw.trans hr) with rfl | ⟨rfl, ha⟩
      · split
        · exact Or.inl rfl
        · exact Or.inr hab
      · exact Or.inr (by simpa using ha)
    · rcases near W (sub_nonneg.mpr hle) (hw.trans hr) with rfl | ⟨he, hb⟩
      · split
        · exact Or.inr hab.symm
        · exact Or.inl rfl
      · simpa [show t ≠ 0 by linarith] using Or.inr (a := v = b) hb

private theorem unit_iff : MinMaxMulticenterFeasible (unitNet n es k) ↔
    DominatingSetFeasible (n, es, k) := by
  classical
  constructor
  · rintro ⟨P, hP, hon, hcov⟩
    refine ⟨P.image snap, Finset.card_image_le.trans hP, fun v => ?_⟩
    obtain ⟨p, hp, r, hd, hr⟩ := hcov v
    rw [unitWeight] at hr
    have h := snap_covers (hon p hp) hd (by simpa [unitNet] using hr)
    rw [unitGraph] at h
    rcases h with h | h
    · exact Or.inl (Finset.mem_image.mpr ⟨p, hp, h.symm⟩)
    · exact Or.inr ⟨_, Finset.mem_image_of_mem snap hp, h.symm⟩
  · rintro ⟨S, hs, hc⟩
    let f (u : Fin n) := (u, u, (0 : ℝ))
    refine ⟨S.image f, Finset.card_image_le.trans hs, ?_, fun v => ?_⟩
    · intro p hp
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
      exact Or.inl ⟨rfl, rfl⟩
    have choose (u : Fin n) (hu : u ∈ S) (W : (Graph (unitNet n es k)).Walk v u)
        (hw : W.length ≤ 1) : ∃ p ∈ S.image f, ∃ r : ℝ, DistLE (unitNet n es k) v p r ∧
          (weight (unitNet n es k) v : ℝ) * r ≤ 1 := by
      refine ⟨f u, Finset.mem_image_of_mem _ hu, 1, Or.inl ⟨W, ?_⟩, by simp [unitWeight]⟩
      simpa [unitWalk, f] using hw
    have h : ∃ p ∈ S.image f, ∃ r : ℝ, DistLE (unitNet n es k) v p r ∧
        (weight (unitNet n es k) v : ℝ) * r ≤ 1 := by
      rcases hc v with hv | ⟨u, hu, huv⟩
      · exact choose _ hv .nil (by simp)
      · have hadj : (Graph (unitNet n es k)).Adj v u := by rw [unitGraph]; exact huv.symm
        exact choose _ hu (.cons hadj .nil) (by simp)
    simpa only [show (unitNet n es k).2.2.2.2 = (1, 1) from rfl, Nat.cast_one, div_one] using h

/-! ### The incidence graph with a hub and a leaf -/

private abbrev spokes (n r : ℕ) := (List.range n).map fun u => (u, r)

private abbrev links (n : ℕ) (es : List (ℕ × ℕ)) :=
  (es.zipIdx n).flatMap fun p => [(p.1.1, p.2), (p.1.2, p.2)]

private abbrev network (n : ℕ) (es : List (ℕ × ℕ)) :=
  let leaf := n + es.length
  (leaf, leaf + 1) :: (spokes n (leaf + 1) ++ links n es)

/-- Given naturals `n`, `k` and a list `es` of `m` pairs of naturals, form a network on
`n + m + 2` vertices with unit weights, unit edge lengths, radius `1 / 1` and budget `k + 1`.
List the edge from the leaf `n + m` to the hub `n + m + 1`, then edges from vertices `0` through
`n - 1` to the hub in order. For each pair `(u, v)` at zero-based index `i` in `es`, append
edges from `u` and `v` to `n + i`, in that order. The construction does not check the input. -/
public def coverInstance (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) : MinMaxMulticenterInstance :=
  unitNet (n + es.length + 2) (network n es) (k + 1)

public theorem coverInstance_eq (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    coverInstance n es k =
      let leaf := n + es.length
      let edges := (leaf, leaf + 1) :: (((List.range n).map fun u => (u, leaf + 1)) ++
        (es.zipIdx n).flatMap fun p => [(p.1.1, p.2), (p.1.2, p.2)])
      (leaf + 2, edges.map (fun e => (e.1, e.2, 1)), List.replicate (leaf + 2) 1, k + 1, 1, 1) := by
  rfl

private theorem mem_links {a b : ℕ} : (a, b) ∈ links n es ↔
    ∃ i, ∃ _ : i < es.length, b = n + i ∧ (a = es[i].1 ∨ a = es[i].2) := by
  rw [links, List.mem_flatMap, List.exists_mem_zipIdx]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  grind

private theorem mem_network {a b : ℕ} : (a, b) ∈ network n es ↔
    (b = n + es.length + 1 ∧ (a = n + es.length ∨ a < n)) ∨
      ∃ i, ∃ _ : i < es.length, b = n + i ∧ (a = es[i].1 ∨ a = es[i].2) := by
  simp only [network, List.mem_cons, Prod.mk.injEq, List.mem_append, spokes, List.mem_map,
    List.mem_range, mem_links]
  grind

private theorem links_nodup (h : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : (links n es).Nodup := by
  rw [links, List.nodup_flatMap, List.forall_mem_zipIdx, List.pairwise_iff_getElem]
  constructor
  · intro i hi
    simp [(h _ (List.getElem_mem hi)).1.ne]
  · intro i j hi hj hij
    simp only [Function.onFun, List.getElem_zipIdx]
    intro a ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    grind

private theorem network_good (h : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    (network n es).Nodup ∧ ∀ e ∈ network n es, e.1 < e.2 ∧ e.2 < n + es.length + 2 := by
  constructor
  · rw [network, List.nodup_cons, List.nodup_append]
    refine ⟨?_, List.Nodup.map (fun _ _ he => (Prod.mk.inj he).1) List.nodup_range,
      links_nodup h, ?_⟩
    · simp only [List.mem_append, spokes, List.mem_map, List.mem_range, Prod.mk.injEq,
        mem_links]
      grind
    · rintro ⟨a, b⟩ ha _ hb rfl
      obtain ⟨u, _, he⟩ := List.mem_map.mp ha
      obtain ⟨i, hi, hi', _⟩ := mem_links.mp hb
      have := (Prod.mk.inj he).2
      omega
  · rintro ⟨a, b⟩ he
    rcases mem_network.mp he with ⟨rfl, _⟩ | ⟨i, hi, rfl, ha⟩
    · simp only; omega
    · have := h _ (List.getElem_mem hi)
      simp only; omega

private theorem wellFormed_cover (hk : k ≤ n) (h : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    WellFormed (coverInstance n es k) := by
  obtain ⟨hn, he⟩ := network_good h
  change WellFormed (unitNet (n + es.length + 2) (network n es) (k + 1))
  simp only [WellFormed, List.map_map, Function.comp_def, Prod.mk.eta, List.map_id',
    List.length_replicate, List.forall_mem_map]
  refine ⟨⟨hn, fun e hm => ?_⟩, trivial, by omega, by omega, by decide, by decide⟩
  obtain ⟨hl, hb⟩ := he e hm
  exact ⟨hl.trans hb, hb, hl.ne, fun hr => hl.not_gt (he _ hr).1⟩

-- The leaf forces the dominating set to contain it or the hub. Remove that vertex and
-- replace each selected subdivision vertex by an endpoint of its original edge. The
-- resulting set still meets every original edge and has at most k vertices.
private theorem cover_of_domination (hk : k ≤ n) (h : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (hd : DominatingSetFeasible (n + es.length + 2, network n es, k + 1)) :
    ∃ S : Finset (Fin n), S.card = k ∧ ∀ e ∈ es, e.1 ∈ S.image Fin.val ∨ e.2 ∈ S.image Fin.val := by
  classical
  let V := Fin (n + es.length + 2)
  obtain ⟨D, hD, hd⟩ := hd
  change D.card ≤ k + 1 at hD
  have hit (x : V) : ∃ y ∈ D, y.val = x.val ∨ (y.val, x.val) ∈ network n es ∨
      (x.val, y.val) ∈ network n es := by
    rcases hd x with hx | ⟨y, hy, hyx⟩
    · exact ⟨x, hx, Or.inl rfl⟩
    · exact ⟨y, hy, Or.inr hyx.2⟩
  obtain ⟨z, hz, hz'⟩ := hit ⟨n + es.length, by omega⟩
  have hbig : n + es.length ≤ z.val := by
    simp only [mem_network] at hz'
    rcases hz' with _ | (_ | ⟨i, hi, he, _⟩) | (_ | ⟨i, hi, _, ha⟩) <;> try omega
    have := h _ (List.getElem_mem hi)
    omega
  let pick (u : V) := if u.val < n then u.val else (es[u.val - n]?.getD (0, 0)).1
  let A := (D.erase z).image pick
  let T := A.preimage (Fin.val : Fin n → ℕ) Fin.val_injective.injOn
  have hc : T.card ≤ k := by
    have ha : A.card ≤ (D.erase z).card := Finset.card_image_le
    rw [Finset.card_erase_of_mem hz] at ha
    unfold T
    rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans (by omega)
  obtain ⟨S, hTS, hS⟩ := Finset.exists_superset_card_eq hc (by simpa using hk)
  refine ⟨S, hS, fun e he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  obtain ⟨u, hu, hu'⟩ := hit ⟨n + i, by omega⟩
  have hi' := h _ (List.getElem_mem hi)
  have aux : u.val = n + i ∨ u.val = es[i].1 ∨ u.val = es[i].2 := by
    simp only [mem_network] at hu'
    rcases hu' with he | (he | ⟨j, hj, he, ha⟩) | (he | ⟨j, hj, he, ha⟩)
    · exact Or.inl he
    · omega
    · have : j = i := by omega
      subst j
      exact Or.inr ha
    · omega
    · have := h _ (List.getElem_mem hj)
      omega
  have hneq : u ≠ z := by intro he; subst u; omega
  have hp : pick u = es[i].1 ∨ pick u = es[i].2 := by
    rcases aux with he | he | he <;> simp [pick, he, hi, hi'.2, hi'.1.trans hi'.2]
  have hm : pick u ∈ S.image Fin.val := by
    let v : Fin n := ⟨pick u, by omega⟩
    exact Finset.mem_image.mpr ⟨v, hTS (Finset.mem_preimage.mpr
      (Finset.mem_image_of_mem pick (Finset.mem_erase.mpr ⟨hneq, hu⟩))), rfl⟩
  rcases hp with he | he
  · exact Or.inl (he ▸ hm)
  · exact Or.inr (he ▸ hm)

private theorem domination_of_cover
    (S : Finset (Fin n)) (hs : S.card = k)
    (hc : ∀ e ∈ es, e.1 ∈ S.image Fin.val ∨ e.2 ∈ S.image Fin.val) :
    DominatingSetFeasible (n + es.length + 2, network n es, k + 1) := by
  let V := Fin (n + es.length + 2)
  let r : V := ⟨n + es.length + 1, by omega⟩
  let f (u : Fin n) : V := ⟨u, by omega⟩
  let D := insert r (S.image f)
  have hD : D.card ≤ k + 1 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans hs.le) 1)
  refine ⟨D, hD, fun v => ?_⟩
  change V at v
  have hr : r ∈ D := Finset.mem_insert_self _ _
  by_cases he : v = r
  · exact Or.inl (he.symm ▸ hr)
  right
  by_cases hv : v.val = n + es.length ∨ v.val < n
  · exact ⟨r, hr, Ne.symm he, Or.inr (mem_network.mpr (Or.inl ⟨rfl, hv⟩))⟩
  have hne : v.val ≠ n + es.length + 1 := fun h => he (Fin.ext h)
  let i := v.val - n
  have hi : i < es.length := by dsimp [i]; omega
  have hm := List.getElem_mem (l := es) hi
  have hp : ∃ u ∈ S, u.val = es[i].1 ∨ u.val = es[i].2 := by
    rcases hc _ hm with hu | hu <;> obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hu
    · exact ⟨u, hu, Or.inl heq⟩
    · exact ⟨u, hu, Or.inr heq⟩
  obtain ⟨u, hu, heq⟩ := hp
  refine ⟨f u, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu), ?_,
    Or.inl (mem_network.mpr (Or.inr ⟨i, hi, by dsimp [i]; omega, heq⟩))⟩
  intro he'
  have hu' : u.val = v.val := congrArg Fin.val he'
  omega

/-- Let `n` and `k` be naturals with `k ≤ n` and let `es` be a list of pairs `(u, v)` with
`u < v < n`. MIN-MAX MULTICENTER accepts the canonical encoding of `coverInstance n es k`
exactly when a set of exactly `k` vertices below `n` meets every pair in `es`. Repeated pairs,
the empty list and `k = 0` are allowed. -/
public theorem coverInstance_iff (hk : k ≤ n) (h : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    minMaxMulticenterDec (bitEncode (coverInstance n es k)) = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧
        ∀ e ∈ es, e.1 ∈ S.image Fin.val ∨ e.2 ∈ S.image Fin.val := by
  simp only [minMaxMulticenterDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_cover hk h, true_and]
  change MinMaxMulticenterFeasible (unitNet (n + es.length + 2) (network n es) (k + 1)) ↔ _
  rw [unit_iff]
  exact ⟨cover_of_domination hk h, fun ⟨S, hs, hc⟩ => domination_of_cover S hs hc⟩

end MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenter
