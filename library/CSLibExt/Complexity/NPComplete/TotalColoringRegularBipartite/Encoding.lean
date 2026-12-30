/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FixedKColorabilityDefs
public import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Cycles
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Enum
import Mathlib.Data.List.Sigma
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Encoding the network

The output uses one constant-size group per edge. All scans are over these groups or the
edge list, not over the input vertex labels, which can be exponentially large. Only the
links at row one can leave a group. The output lists adjacent pairs in increasing order.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite

open TotalColoring GraphColoring FixedKColorability Network Network.Slot
open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding Function
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private abbrev Edges := List (ℕ × ℕ)

private theorem raw_valid (k : ℕ) : Scan (FixedKColorability.WellFormed k) := by
  have l : PolyRaw (fun i : GraphColoringInstance => i.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have e : PolyRaw (fun z : GraphColoringInstance × ℕ × ℕ => z.2) := PolyRaw.snd
  have i : PolyRaw (fun z : GraphColoringInstance × ℕ × ℕ => z.1) := PolyRaw.fst
  have x := e.comp PolyRaw.fst
  have y := e.comp PolyRaw.snd
  have n := i.comp PolyRaw.fst
  have hc : PolyRaw (fun z : GraphColoringInstance × ℕ × ℕ => z.1.2.1.count z.2) := by
    have h := Scan.filter (r := fun z a => a = z.2) (i.comp l)
      (Scan.edgeEq PolyRaw.snd (PolyRaw.fst.comp e))
    refine (h.comp PolyRaw.length).congr fun z => ?_
    rw [List.count_eq_length_filter]
    congr 2
    funext a
    rw [Bool.eq_iff_iff]
    simp
  unfold FixedKColorability.WellFormed GraphColoring.WellFormed
  simp only [List.nodup_iff_count_eq_one]
  exact ((Scan.all l (Scan.eq hc (PolyRaw.const 1))).and
    (Scan.all l ((Scan.lt x n).and ((Scan.lt y n).and
      ((Scan.eq x y).neg.and (Scan.contains (y.pair x) (i.comp l)).neg))))).and
        (Scan.eq (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.const k))

variable {n : ℕ}

-- For each pair of fixed slots the template is a test of edge equality or a cycle step.
private def link (es : Edges) (e f : ℕ × ℕ) (s : Bool) (t u : Ix n) : Prop :=
  if s then Next n es (f, u.val) (e, t.val) else Next n es (e, t.val) (f, u.val)

private def patternAt (es : Edges) (e f : ℕ × ℕ) (b : Slot n) (l : Ix n) : Slot n → Prop
  | test s => e = f ∧ row s l 0 = b
  | col s t _ => e = f ∧ row s t l = b
  | row s t i =>
    if h : l = 0 then
      if i = 0 then e = f ∧ test s = b
      else if i = 1 then ∃ u, link es e f s t u ∧ row (!s) u i = b
      else e = f ∧ row (!s) t i = b
    else e = f ∧ col s t (l.pred h) = b

private theorem scan_pattern {A : Type} [BitstringEncoding A] {es : A → Edges}
    {e f : A → ℕ × ℕ} (he : PolyRaw es) (hx : PolyRaw e) (hy : PolyRaw f)
    (a b : Slot n) (l : Ix n) : Scan (fun z => patternAt (es z) (e z) (f z) b l a) := by
  have same := Scan.edgeEq hx hy
  cases a with
  | test | col => exact same.and (PolyRaw.const _)
  | row s t i =>
    simp only [patternAt]
    split_ifs
    · exact same.and (PolyRaw.const _)
    · apply Scan.finite
      intro u
      cases s
      · exact (scan_next n he (hx.pair (PolyRaw.const t.val))
          (hy.pair (PolyRaw.const u.val))).and (PolyRaw.const _)
      · exact (scan_next n he (hy.pair (PolyRaw.const u.val))
          (hx.pair (PolyRaw.const t.val))).and (PolyRaw.const _)
    · exact same.and (PolyRaw.const _)
    · exact same.and (PolyRaw.const _)

private theorem pattern_iff (es : Edges) (hd : es.Nodup)
    (p : Equiv.Perm (Fin es.length × Ix n))
    (hp : ∀ x y, Next n es (es.get x.1, x.2.val) (es.get y.1, y.2.val) ↔ p x = y)
    (e f : Fin es.length) (a b : Slot n) (l : Ix n) :
    patternAt es (es.get e) (es.get f) b l a ↔ nbr p (e, a) l = (f, b) := by
  have hl (s : Bool) (t u : Ix n) : link es (es.get e) (es.get f) s t u ↔
      turn p s (e, t) = (f, u) := by
    cases s
    · exact hp (e, t) (f, u)
    · exact (hp (f, u) (e, t)).trans (eq_comm.trans p.symm_apply_eq.symm)
  cases a with
  | test | col => simp [patternAt, nbr, hd.getElem_inj_iff, Fin.val_inj]
  | row s t i =>
    cases l using Fin.cases with
    | succ j => simp [patternAt, nbr, hd.getElem_inj_iff, Fin.val_inj]
    | zero =>
      by_cases h0 : i = 0
      · simp [patternAt, nbr, far, h0, hd.getElem_inj_iff, Fin.val_inj]
      by_cases h1 : i = 1
      · simp only [patternAt, ↓reduceDIte, h1, one_ne_zero, ↓reduceIte, nbr,
          Fin.cons_zero, far, hl]
        generalize turn p s (e, t) = w
        rcases w with ⟨g, u⟩
        simp
      · simp [patternAt, nbr, far, h0, h1, hd.getElem_inj_iff, Fin.val_inj]

private noncomputable def number (a : Slot n) : ℕ := (Fintype.equivFin _ a).val

private noncomputable def joined (n : ℕ) (es : Edges) (x y : Tag) : Prop :=
  ∃ a b : Slot n, number a = x.2 ∧ number b = y.2 ∧ ∃ l, patternAt es x.1 y.1 b l a

private theorem scan_joined (n : ℕ) {A : Type} [BitstringEncoding A] {es : A → Edges}
    {x y : A → Tag} (he : PolyRaw es) (hx : PolyRaw x) (hy : PolyRaw y) :
    Scan (fun z => joined n (es z) (x z) (y z)) := by
  unfold joined
  apply Scan.finite
  intro a
  apply Scan.finite
  intro b
  refine (Scan.eq (PolyRaw.const _) (hx.comp PolyRaw.snd)).and
    ((Scan.eq (PolyRaw.const _) (hy.comp PolyRaw.snd)).and ?_)
  exact Scan.finite fun l => scan_pattern he (hx.comp PolyRaw.fst) (hy.comp PolyRaw.fst) a b l

private noncomputable def pool (n : ℕ) (es : Edges) :=
  es.product (List.range (Fintype.card (Slot n)))

private abbrev Pair := (Tag × ℕ) × Tag × ℕ

private noncomputable def keep (n : ℕ) (es : Edges) (z : Pair) : Prop :=
  z.1.2 < z.2.2 ∧ joined n es z.1.1 z.2.1

private noncomputable def output (n : ℕ) (es : Edges) : Edges :=
  let vs := (pool n es).zipIdx
  ((vs.product vs).filter (fun z => flag (keep n es z))).map (fun z => (z.1.2, z.2.2))

private noncomputable def generate (n : ℕ) (es : Edges) : TotalColoringInstance :=
  ((pool n es).length, output n es, n + 4)

private theorem raw_generate (n : ℕ) : PolyRaw (generate n) := by
  have hv : PolyRaw (pool n) := Scan.product PolyRaw.id (PolyRaw.const _)
  have hz := hv.comp PolyRaw.zipIdx
  have hk : Scan (fun p : Edges × Pair => keep n p.1 p.2) := by
    have a : PolyRaw (fun p : Edges × Pair => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
    have b : PolyRaw (fun p : Edges × Pair => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
    exact (Scan.lt (a.comp PolyRaw.snd) (b.comp PolyRaw.snd)).and
      (scan_joined n PolyRaw.fst (a.comp PolyRaw.fst) (b.comp PolyRaw.fst))
  have ho : PolyRaw (output n) := PolyRaw.listMap (f := fun _ (z : Pair) => (z.1.2, z.2.2))
    (Scan.filter (r := keep n) (Scan.product hz hz) hk)
    ((PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd)).pair
      (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd)))
  exact (hv.comp PolyRaw.length).pair (ho.pair (PolyRaw.const _))

private theorem output_mem (n : ℕ) (es : Edges) (i j : ℕ) :
    (i, j) ∈ output n es ↔ ∃ (hi : i < (pool n es).length) (hj : j < (pool n es).length),
      i < j ∧ joined n es (pool n es)[i] (pool n es)[j] := by
  simp only [output, List.mem_map, List.mem_filter, flag_true, keep, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨x, z⟩, y, w⟩, ⟨hm, h⟩, rfl, rfl⟩
    obtain ⟨hx, hy⟩ := List.mem_product.mp hm
    obtain ⟨_, hi, he⟩ := List.mem_zipIdx hx
    obtain ⟨_, hj, hf⟩ := List.mem_zipIdx hy
    simp only [zero_add, Nat.sub_zero] at hi hj he hf
    exact ⟨hi, hj, he ▸ hf ▸ h⟩
  · rintro ⟨hi, hj, h⟩
    have mem (a : ℕ) (ha : a < (pool n es).length) :
        ((pool n es)[a], a) ∈ (pool n es).zipIdx := by
      refine List.mem_iff_getElem.mpr ⟨a, by simpa, ?_⟩
      rw [List.getElem_zipIdx, zero_add]
    exact ⟨((_, i), _, j), ⟨List.mem_product.mpr ⟨mem i hi, mem j hj⟩, h⟩, rfl, rfl⟩

private theorem output_wf (n : ℕ) (es : Edges) : TotalColoring.WellFormed (generate n es) := by
  refine ⟨⟨?_, ?_⟩, Nat.succ_pos _⟩
  · have hn := List.nodup_zipIdx_map_snd (pool n es)
    have h := List.Nodup.of_map Prod.snd hn
    have hi := List.inj_on_of_nodup_map hn
    apply List.Nodup.map_on _ ((h.product h).filter _)
    intro x hx y hy he
    obtain ⟨hx₁, hx₂⟩ := List.mem_product.mp (List.mem_filter.mp hx).1
    obtain ⟨hy₁, hy₂⟩ := List.mem_product.mp (List.mem_filter.mp hy).1
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    exact Prod.ext (hi hx₁ hy₁ h₁) (hi hx₂ hy₂ h₂)
  · rintro ⟨i, j⟩ h
    obtain ⟨hi, hj, hlt, _⟩ := (output_mem n es i j).mp h
    refine ⟨hi, hj, hlt.ne, fun h' => ?_⟩
    obtain ⟨_, _, hgt, _⟩ := (output_mem n es j i).mp h'
    exact hlt.not_ge hgt.le

private theorem compile (n : ℕ) :
    ∃ f : Edges → TotalColoringInstance, PolyRaw f ∧ ∀ es, es.Nodup → es ≠ [] →
      WellFormed (n + 3) (f es) ∧ (TotalColoringFeasible (f es) ↔
        ∃ c : ℕ → Hue n, ∀ e ∈ es, c e.1 ≠ c e.2) := by
  refine ⟨generate n, raw_generate n, fun es hd hne => ?_⟩
  obtain ⟨p, hp, hpaint⟩ := cycles n es hd
  let V := Fin es.length × Slot n
  let vs := pool n es
  have hv : vs.Nodup := hd.product List.nodup_range
  let tag (v : V) : Tag := (es.get v.1, number v.2)
  have htag : Injective tag := by
    intro v w he
    exact Prod.ext (hd.injective_get (congrArg Prod.fst he))
      ((Fintype.equivFin _).injective (Fin.ext (congrArg Prod.snd he)))
  have mem (v : V) : tag v ∈ vs := List.mem_product.mpr
    ⟨es.get_mem _, List.mem_range.mpr (Fintype.equivFin _ v.2).isLt⟩
  let g (v : V) : {z // z ∈ vs} := ⟨tag v, mem v⟩
  have bij : Bijective g := by
    refine ⟨fun _ _ h => htag (congrArg Subtype.val h), ?_⟩
    rintro ⟨⟨e, i⟩, h⟩
    obtain ⟨he, hi⟩ := List.mem_product.mp h
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
    obtain ⟨s, hs⟩ := (Fintype.equivFin (Slot n)).surjective ⟨i, List.mem_range.mp hi⟩
    exact ⟨(j, s), Subtype.ext (Prod.ext rfl (congrArg Fin.val hs))⟩
  let f := (Equiv.ofBijective g bij).trans (hv.getEquiv vs).symm
  have code (v : V) : vs[(f v).val] = tag v :=
    congrArg Subtype.val ((hv.getEquiv vs).apply_symm_apply (g v))
  have directed (v w : V) : ((f v).val, (f w).val) ∈ output n es ↔
      (f v).val < (f w).val ∧ ∃ l, nbr p v l = w := by
    rw [output_mem]
    have h : joined n es (tag v) (tag w) ↔ ∃ l, nbr p v l = w := by
      have hin : Injective (number (n := n)) :=
        Fin.val_injective.comp (Fintype.equivFin _).injective
      simp only [joined, tag, hin.eq_iff, pattern_iff es hd p hp]
      constructor
      · rintro ⟨_, _, rfl, rfl, h⟩
        exact h
      · exact fun h => ⟨_, _, rfl, rfl, h⟩
    constructor
    · rintro ⟨_, _, hlt, hj⟩
      exact ⟨hlt, h.mp (by rw [← code, ← code]; exact hj)⟩
    · rintro ⟨hlt, hj⟩
      exact ⟨(f v).isLt, (f w).isLt, hlt, by
        change joined n es vs[(f v).val] vs[(f w).val]
        rw [code, code, h]
        exact hj⟩
  have adj (v w : V) : (TotalColoring.Graph (generate n es)).Adj (f v) (f w) ↔
      ∃ l, nbr p v l = w := by
    change (Cslib.Complexity.Karp.edgeGraph vs.length (output n es)).Adj (f v) (f w) ↔ _
    rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    change f v ≠ f w ∧ (((f v).val, (f w).val) ∈ output n es ∨
      ((f w).val, (f v).val) ∈ output n es) ↔ _
    rw [directed, directed]
    constructor
    · rintro ⟨_, ⟨_, h⟩ | ⟨_, l, rfl⟩⟩
      · exact h
      · exact nbr_symm p w l
    · rintro ⟨l, rfl⟩
      have hne := f.injective.ne (ne_of_apply_ne (fun x => side x.2) (nbr_side p v l).symm)
      refine ⟨hne, ?_⟩
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with h | h
      · exact Or.inl ⟨h, l, rfl⟩
      · exact Or.inr ⟨h, nbr_symm p v l⟩
  obtain ⟨hr, hb, hc⟩ := realization p (N := vs.length) (es := output n es) f adj
  have pos : 0 < vs.length := Nat.zero_le _ |>.trans_lt
    (f (⟨0, List.length_pos_iff.mpr hne⟩, test false)).isLt
  exact ⟨⟨output_wf n es, rfl, pos, hr, hb⟩, hc.trans hpaint⟩

private theorem fresh_iff (n : ℕ) (i : GraphColoringInstance)
    (h : FixedKColorability.WellFormed (n + 4) i) :
    ((i.1, i.1 + 1) :: i.2.1).Nodup ∧ (GraphColoringFeasible i ↔
      ∃ c : ℕ → Hue n, ∀ e ∈ (i.1, i.1 + 1) :: i.2.1, c e.1 ≠ c e.2) := by
  rcases i with ⟨m, es, K⟩
  obtain ⟨⟨hd, hw⟩, rfl : K = n + 4⟩ := h
  change ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es at hw
  refine ⟨List.nodup_cons.mpr ⟨fun hm => (lt_irrefl m) (hw _ hm).1, hd⟩, ?_⟩
  constructor
  · rintro ⟨c⟩
    let d (x : ℕ) : Hue n := if hx : x < m then c ⟨x, hx⟩ else if x = m then 0 else 1
    refine ⟨d, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · simp [d]
    · obtain ⟨hx, hy, hne, _⟩ := hw e he
      simp only [d, hx, hy, ↓reduceDIte]
      exact c.valid ((SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨ne_of_apply_ne Fin.val hne, Or.inl he⟩)
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => c v.val) ?_⟩
    intro u v huv
    rcases (SimpleGraph.fromRel_adj _ _ _).mp huv with ⟨_, he | he⟩
    · exact hc (u.val, v.val) (List.mem_cons_of_mem _ he)
    · exact (hc (v.val, u.val) (List.mem_cons_of_mem _ he)).symm

/-- Reduce fixed `(k + 1)`-colorability to total coloring on nonempty `k`-regular bipartite
instances for every `k ≥ 3`, including rejection of malformed encodings. -/
public theorem fixedColor_reduction (k : ℕ) (hk : 3 ≤ k) :
    Cslib.Complexity.PolyManyOneRed (fixedKColorabilityDec (k + 1))
      (totalColoringRegularBipartiteDec k) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  obtain ⟨f, hf, hspec⟩ := compile n
  let bad : TotalColoringInstance := (0, [], 0)
  let g (i : GraphColoringInstance) := if flag (FixedKColorability.WellFormed (n + 4) i)
    then f ((i.1, i.1 + 1) :: i.2.1) else bad
  have hraw : PolyRaw g := by
    have u : PolyRaw (fun i : GraphColoringInstance => i.1) := PolyRaw.fst
    exact PolyRaw.ite (raw_valid (n + 4))
      (((u.pair (u.comp PolyRaw.succ)).cons (PolyRaw.snd.comp PolyRaw.fst)).comp hf)
      (PolyRaw.const bad)
  refine ⟨_, (decode_graph hraw bad).comp polyEncode, fun x => ?_⟩
  have reject : totalColoringRegularBipartiteDec (n + 3) (bitEncode bad) = false := by
    simp [totalColoringRegularBipartiteDec, bitDecode_bitEncode, bad, WellFormed]
  simp only [fixedKColorabilityDec, Function.comp_apply]
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => exact reject.symm
  | some i =>
    simp only [Option.elim_some, g, flag_true]
    by_cases hw : FixedKColorability.WellFormed (n + 4) i
    · obtain ⟨hd, hc⟩ := fresh_iff n i hw
      obtain ⟨hvalid, he⟩ := hspec _ hd (List.cons_ne_nil _ _)
      simp only [hw, ↓reduceIte, totalColoringRegularBipartiteDec, bitDecode_bitEncode]
      rw [decide_eq_decide, true_and]
      exact hc.trans (he.symm.trans (and_iff_right hvalid).symm)
    · simp [hw, reject]

end MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite
