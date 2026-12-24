/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HarmoniousColoringTreesDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Combinatorics.SimpleGraph.Metric
import MathlibExt.Computability.TuringMachine.Composition

/-!
# HARMONIOUS COLORING OF TREES belongs to NP

`harmoniousColoringTrees_mem_NP` uses a table of distances and colors indexed by vertex.
Descending distances certify connectivity. With exactly one fewer listed edge than vertices,
connectivity forces the absence of duplicate edges and cycles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HarmoniousColoringTrees

open HarmoniousColoring (HarmoniousColoringInstance Graph HarmoniousColoringFeasible)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section Helpers

private abbrev Inst := HarmoniousColoringInstance
private abbrev Edge := ℕ × ℕ
private abbrev Bits := List Bool
private abbrev Index := ℕ × List ℕ

private def valid (i : Inst) : Prop :=
  ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1

private theorem edgeCard {i : Inst} (h : valid i) :
    Nat.card (Graph i).edgeSet = i.2.1.toFinset.card := by
  classical
  let f : ↥i.2.1.toFinset → (Graph i).edgeSet := fun e =>
    let he := List.mem_toFinset.mp e.property
    let hv := h _ he
    ⟨s(⟨e.val.1, hv.1⟩, ⟨e.val.2, hv.2.1⟩),
      ⟨fun eq => hv.2.2.1 (congrArg Fin.val eq), Or.inl he⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have he := List.mem_toFinset.mp a.property
      have hb := List.mem_toFinset.mp b.property
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hab) with ⟨p, q⟩ | ⟨p, q⟩
      · exact Subtype.ext (Prod.ext (congrArg Fin.val p) (congrArg Fin.val q))
      · have eq : (a.val.2, a.val.1) = b.val :=
          Prod.ext (congrArg Fin.val q) (congrArg Fin.val p)
        exact absurd (eq.symm ▸ hb : (a.val.2, a.val.1) ∈ i.2.1) (h _ he).2.2.2
    · rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        change (Graph i).Adj u v at he
        rcases he.2 with huv | hvu
        · exact ⟨⟨_, List.mem_toFinset.mpr huv⟩, Subtype.ext rfl⟩
        · exact ⟨⟨_, List.mem_toFinset.mpr hvu⟩, Subtype.ext (Sym2.eq_swap)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Fintype.card_coe]

private def lower (d : ℕ → ℕ) (v : ℕ) (e : Edge) : Bool :=
  (decide (v = e.1) && decide (d e.2 < d v)) ||
    (decide (v = e.2) && decide (d e.1 < d v))

private def separate (c : ℕ → ℕ) (e f : Edge) : Bool :=
  !((decide (c e.1 = c f.1) && decide (c e.2 = c f.2)) ||
    (decide (c e.1 = c f.2) && decide (c e.2 = c f.1))) ||
    (decide (e.1 = f.1) && decide (e.2 = f.2))

private theorem separate_iff (c : ℕ → ℕ) (e f : Edge) :
    separate c e f ↔ (s(c e.1, c e.2) = s(c f.1, c f.2) → e = f) := by
  simp [separate, Prod.ext_iff, imp_iff_not_or]

-- Each index carries a list whose length gives the index in unary. Counting its frames
-- before and after prepending one empty frame checks a successor relation. Starting at
-- the vertex count and requiring predecessors down to zero forces full coverage.
private def predIn (l : List Index) (v : ℕ) : Bool :=
  l.any fun p => decide (p.2.length = p.1) && decide (p.2.length + 1 = v)

private def check (i : Inst) (l : List Index) (d c : ℕ → ℕ) : Bool :=
  decide (i.2.1.length + 1 = i.1) && predIn l i.1 &&
    (l.all fun p => decide (c p.1 < i.2.2) &&
      (decide (p.1 = 0) || (predIn l p.1 && i.2.1.any (lower d p.1)))) &&
    (i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
      !decide (e.1 = e.2) && !decide (c e.1 = c e.2) &&
      i.2.1.all fun f => !(decide (e.2 = f.1) && decide (e.1 = f.2)) && separate c e f)

private theorem check_iff (i : Inst) (l : List Index) (d c : ℕ → ℕ) :
    check i l d c ↔ i.2.1.length + 1 = i.1 ∧ predIn l i.1 ∧
      (∀ p ∈ l, c p.1 < i.2.2 ∧
        (p.1 = 0 ∨ (predIn l p.1 ∧ ∃ e ∈ i.2.1, lower d p.1 e))) ∧
      (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ c e.1 ≠ c e.2 ∧
        ∀ f ∈ i.2.1, (e.2, e.1) ≠ f ∧
          (s(c e.1, c e.2) = s(c f.1, c f.2) → e = f)) := by
  have neg (b : Bool) : (!b) = true ↔ ¬b = true := by cases b <;> decide
  simp only [check, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    neg, decide_eq_true_eq, and_assoc, separate_iff, ne_eq, Prod.ext_iff]

private theorem covered {i : Inst} {l : List Index} {d c : ℕ → ℕ}
    (h : check i l d c) (v : ℕ) (hv : v < i.1) : ∃ p ∈ l, p.1 = v := by
  obtain ⟨-, hn, hl, -⟩ := (check_iff ..).mp h
  have step (j : ℕ) (hj : predIn l (j + 1)) : ∃ p ∈ l, p.1 = j := by
    simp only [predIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨p, hp, ha, hb⟩ := hj
    exact ⟨p, hp, by omega⟩
  have hh : v + 1 = 0 ∨ predIn l (v + 1) :=
    Nat.decreasingInduction (motive := fun j _ => j = 0 ∨ predIn l j)
      (fun j _ ih => by
        obtain ⟨p, hp, he⟩ := step j (ih.resolve_left (by omega))
        rw [← he]
        exact (hl p hp).2.imp_right And.left) (Or.inr hn) hv
  exact step v (hh.resolve_left (by omega))

private theorem sound {i : Inst} {l : List Index} {d c : ℕ → ℕ}
    (h : check i l d c) : WellFormed i ∧ HarmoniousColoringFeasible i := by
  obtain ⟨hc, -, hl, he⟩ := (check_iff ..).mp h
  have hv : valid i := by
    intro e hem
    obtain ⟨hu, hw, hn, -, hf⟩ := he e hem
    exact ⟨hu, hw, hn, fun hm => (hf _ hm).1 rfl⟩
  let r : Fin i.1 := ⟨0, by omega⟩
  have row (v : Fin i.1) : c v < i.2.2 ∧
      (v.val = 0 ∨ (predIn l v ∧ ∃ e ∈ i.2.1, lower d v e)) := by
    obtain ⟨p, hp, eq⟩ := covered h v v.isLt
    simpa only [eq] using hl p hp
  have reach (v : Fin i.1) : (Graph i).Reachable v r := by
    induction v using (measure fun x : Fin i.1 => d x).wf.induction with
    | h v ih =>
      rcases (row v).2 with hz | ⟨-, e, hem, hd⟩
      · exact (Fin.ext hz : v = r) ▸ SimpleGraph.Reachable.rfl
      obtain ⟨hu, hw, hn, -⟩ := hv e hem
      simp only [lower, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
      rcases hd with ⟨eq, lt⟩ | ⟨eq, lt⟩
      · have ha : (Graph i).Adj v ⟨e.2, hw⟩ :=
          ⟨fun h' => hn (eq.symm.trans (congrArg Fin.val h')),
            Or.inl (by dsimp; rw [eq]; exact hem)⟩
        exact ha.reachable.trans (ih _ lt)
      · have ha : (Graph i).Adj v ⟨e.1, hu⟩ :=
          ⟨fun h' => hn ((congrArg Fin.val h').symm.trans eq),
            Or.inr (by dsimp; rw [eq]; exact hem)⟩
        exact ha.reachable.trans (ih _ lt)
  have : Nonempty (Fin i.1) := ⟨r⟩
  have conn : (Graph i).Connected := ⟨fun u v => (reach u).trans (reach v).symm⟩
  have bound := conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin, edgeCard hv] at bound
  have eq : i.2.1.toFinset.card = i.2.1.length := by
    have := List.toFinset_card_le i.2.1
    omega
  have nd : i.2.1.Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup (m := ⟦i.2.1⟧)).mp eq
  have tree : (Graph i).IsTree :=
    SimpleGraph.isTree_iff_connected_and_card.mpr ⟨conn, by rw [edgeCard hv, eq, hc, Nat.card_fin]⟩
  let col : (Graph i).Coloring (Fin i.2.2) := SimpleGraph.Coloring.mk
    (fun v => ⟨c v, (row v).1⟩) (by
      intro u v ha hij
      rcases ha.2 with h₁ | h₂
      · exact (he _ h₁).2.2.2.1 (congrArg Fin.val hij)
      · exact (he _ h₂).2.2.2.1 (congrArg Fin.val hij.symm))
  refine ⟨⟨⟨⟨nd, hv⟩, Nat.zero_lt_of_lt (row r).1⟩, tree⟩, col, ?_⟩
  intro u v x y huv hxy heq
  have hcol : s(c u, c v) = s(c x, c y) := congrArg (Sym2.map Fin.val) heq
  apply Sym2.map.injective Fin.val_injective
  change s(u.val, v.val) = s(x.val, y.val)
  have aux (a b z w : ℕ) (hab : (a, b) ∈ i.2.1) (hzw : (z, w) ∈ i.2.1)
      (hh : s(c a, c b) = s(c z, c w)) : s(a,b) = s(z,w) :=
    congrArg (fun p : Edge => s(p.1, p.2)) (((he _ hab).2.2.2.2 _ hzw).2 hh)
  rcases huv.2 with h₁ | h₁ <;> rcases hxy.2 with h₂ | h₂
  · exact aux _ _ _ _ h₁ h₂ hcol
  · exact (aux _ _ _ _ h₁ h₂ (hcol.trans Sym2.eq_swap)).trans Sym2.eq_swap
  · exact Sym2.eq_swap.trans (aux _ _ _ _ h₁ h₂ (Sym2.eq_swap.trans hcol))
  · exact Sym2.eq_swap.trans ((aux _ _ _ _ h₁ h₂
      (Sym2.eq_swap.trans (hcol.trans Sym2.eq_swap))).trans Sym2.eq_swap)

private def indices (n : ℕ) : List Index :=
  (List.range n).map fun v => (v, List.replicate v 0)

private def extend {n : ℕ} (f : Fin n → ℕ) (v : ℕ) : ℕ :=
  if h : v < n then f ⟨v, h⟩ else 0

private theorem extend_fin {n : ℕ} (f : Fin n → ℕ) (v : Fin n) : extend f v = f v := by
  simp [extend]

private theorem complete {i : Inst} (hw : WellFormed i)
    (col : (Graph i).Coloring (Fin i.2.2)) (hh : HarmoniousColoring.IsHarmonious col) :
    i.2.1.length + 1 = i.1 ∧ ∃ d c : ℕ → ℕ, (∀ v < i.1, d v < i.1 ∧ c v < i.2.2) ∧
      (∀ v, i.1 ≤ v → d v = 0 ∧ c v = 0) ∧ check i (indices i.1) d c := by
  have hv : valid i := hw.1.1.2
  have hc := hw.2.ncard_edgeSet_add_one
  change Nat.card (Graph i).edgeSet + 1 = _ at hc
  rw [edgeCard hv, List.toFinset_card_of_nodup hw.1.1.1, Nat.card_fin] at hc
  let r : Fin i.1 := ⟨0, by omega⟩
  let d := extend fun v => (Graph i).dist v r
  let c := extend fun v => (col v).val
  have hd (v : Fin i.1) : d v = (Graph i).dist v r := extend_fin _ _
  have hcol (v : Fin i.1) : c v = (col v).val := extend_fin _ _
  have bounds (v : ℕ) (h : v < i.1) : d v < i.1 ∧ c v < i.2.2 := by
    let a : Fin i.1 := ⟨v, h⟩
    obtain ⟨p, hp, eq⟩ := hw.2.connected.exists_path_of_dist a r
    change d a < _ ∧ c a < _
    rw [hd, hcol, ← eq]
    exact ⟨by simpa using hp.length_lt, (col a).isLt⟩
  have pred (v : ℕ) (h : v ≤ i.1) (hz : v ≠ 0) : predIn (indices i.1) v := by
    simp only [predIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨(v - 1, List.replicate (v - 1) 0), List.mem_map.mpr
      ⟨v - 1, List.mem_range.mpr (by omega), rfl⟩, by simp, by simp; omega⟩
  refine ⟨hc, d, c, bounds, fun v h => by simp [d, c, extend, Nat.not_lt.mpr h],
    (check_iff ..).mpr ⟨hc, pred _ le_rfl (by omega), ?_, ?_⟩⟩
  · intro p hp
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hp
    have h := List.mem_range.mp hv'
    refine ⟨(bounds v h).2, ?_⟩
    by_cases hz : v = 0
    · exact Or.inl hz
    refine Or.inr ⟨pred v h.le hz, ?_⟩
    let a : Fin i.1 := ⟨v, h⟩
    have hne : a ≠ r := fun he => hz (congrArg Fin.val he)
    have step (u : Fin i.1) (hne' : u ≠ r) :
        ∃ b, (Graph i).Adj u b ∧ d b < d u := by
      obtain ⟨p, he⟩ := hw.2.connected.exists_walk_length_eq_dist u r
      cases p with
      | nil => exact absurd rfl hne'
      | cons ha q =>
        refine ⟨_, ha, ?_⟩
        rw [hd, hd, ← he, SimpleGraph.Walk.length_cons]
        exact Nat.lt_succ_of_le (SimpleGraph.dist_le q)
    obtain ⟨b, ha, lt⟩ := step a hne
    rcases ha.2 with hm | hm
    · refine ⟨_, hm, ?_⟩
      simp only [lower, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inl ⟨rfl, lt⟩
    · refine ⟨_, hm, ?_⟩
      simp only [lower, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨rfl, lt⟩
  · intro e he
    obtain ⟨hu, hv', hn, hr⟩ := hv e he
    let u : Fin i.1 := ⟨e.1, hu⟩
    let v : Fin i.1 := ⟨e.2, hv'⟩
    have ha : (Graph i).Adj u v := ⟨fun h => hn (congrArg Fin.val h), Or.inl he⟩
    refine ⟨hu, hv', hn, ?_, ?_⟩
    · change c u ≠ c v
      rw [hcol, hcol]
      exact fun h => col.valid ha (Fin.ext h)
    intro f hf
    obtain ⟨hx, hy, hn', -⟩ := hv f hf
    let x : Fin i.1 := ⟨f.1, hx⟩
    let y : Fin i.1 := ⟨f.2, hy⟩
    have hb : (Graph i).Adj x y := ⟨fun h => hn' (congrArg Fin.val h), Or.inl hf⟩
    have hrev : (e.2, e.1) ≠ f := fun eq => hr (eq.symm ▸ hf)
    refine ⟨hrev, ?_⟩
    change s(c u, c v) = s(c x, c y) → _
    rw [hcol, hcol, hcol, hcol]
    intro eq
    have hs := hh u v x y ha hb (Sym2.map.injective Fin.val_injective eq)
    rcases Sym2.eq_iff.mp hs with ⟨p, q⟩ | ⟨p, q⟩
    · exact Prod.ext (congrArg Fin.val p) (congrArg Fin.val q)
    · exact absurd (Prod.ext (congrArg Fin.val q) (congrArg Fin.val p)) hrev

/-! ### Checking the input and certificate as bit strings -/

-- Even an arbitrary table determines two total functions, since frame lookup defaults
-- to the empty string. Soundness uses only the checks on these functions.
private def distAt (t v : Bits) := firstFrame (frameAt v t)

private def colorAt (t v : Bits) := afterFrame (frameAt v t)

private def predRaw (v p : Bits) : Bool :=
  frameCountEq (firstFrame p) (afterFrame p) && frameCountEq v (false :: afterFrame p)

private def lowerRaw (z e : Bits) : Bool :=
  let t := firstFrame z
  let v := afterFrame z
  (decide (decodeNat v = decodeNat (firstFrame e)) &&
    decide (decodeNat (distAt t (afterFrame e)) < decodeNat (distAt t v))) ||
    (decide (decodeNat v = decodeNat (afterFrame e)) &&
      decide (decodeNat (distAt t (firstFrame e)) < decodeNat (distAt t v)))

private def vertexRaw (z p : Bits) : Bool :=
  let x := firstFrame z
  let w := afterFrame z
  let v := firstFrame p
  decide (decodeNat (colorAt (afterFrame w) v) < decodeNat (afterFrame (afterFrame x))) &&
    (decide (decodeNat v = decodeNat []) ||
      (anyF predRaw v (firstFrame w) &&
        anyF lowerRaw (delimit (afterFrame w) ++ v) (firstFrame (afterFrame x))))

private def pairRaw (z f : Bits) : Bool :=
  let t := firstFrame z
  let e := afterFrame z
  let a := firstFrame e
  let b := afterFrame e
  let u := firstFrame f
  let v := afterFrame f
  !(decide (decodeNat b = decodeNat u) && decide (decodeNat a = decodeNat v)) &&
    (!((decide (decodeNat (colorAt t a) = decodeNat (colorAt t u)) &&
        decide (decodeNat (colorAt t b) = decodeNat (colorAt t v))) ||
      (decide (decodeNat (colorAt t a) = decodeNat (colorAt t v)) &&
        decide (decodeNat (colorAt t b) = decodeNat (colorAt t u)))) ||
      (decide (decodeNat a = decodeNat u) && decide (decodeNat b = decodeNat v)))

private def edgeRaw (z e : Bits) : Bool :=
  let x := firstFrame z
  let t := afterFrame z
  let a := firstFrame e
  let b := afterFrame e
  decide (decodeNat a < decodeNat (firstFrame x)) &&
    decide (decodeNat b < decodeNat (firstFrame x)) &&
    !decide (decodeNat a = decodeNat b) &&
    !decide (decodeNat (colorAt t a) = decodeNat (colorAt t b)) &&
    allF pairRaw (delimit t ++ e) (firstFrame (afterFrame x))

private def raw (x w : Bits) : Bool :=
  frameCountEq (firstFrame x) (false :: firstFrame (afterFrame x)) &&
    anyF predRaw (firstFrame x) (firstFrame w) &&
    allF vertexRaw (delimit x ++ w) (firstFrame w) &&
    allF edgeRaw (delimit x ++ afterFrame w) (firstFrame (afterFrame x))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome &&
    (bitDecode (α := List Index) (firstFrame q.2)).isSome && raw q.1 q.2

private theorem countSucc {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (h : bitDecode x = some l) (v : Bits) :
    frameCountEq v (false :: x) = decide (l.length + 1 = decodeNat v) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have he : undelimitBlocks (false :: x) = some ([] :: bs) := by
    change (undelimitBlocks x).map ([] :: ·) = _
    rw [hb]
    rfl
  simp [frameCountEq, he, (List.mapM_eq_some_iff_forall₂.mp hm).length_eq]

private theorem natField {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    decodeNat x = n := Option.some.inj h

private theorem predRaw_eq {w : Bits} {l : List Index} (h : bitDecode w = some l)
    (v : Bits) : anyF predRaw v w = predIn l (decodeNat v) := by
  apply anyF_decode h
  rintro p ⟨j, xs⟩ hp
  obtain ⟨hj, hs⟩ := decode_pair_fields hp
  simp only [predRaw, frameCountEq_decode hs, countSucc hs, natField hj]

private def distance (t : Bits) (v : ℕ) := decodeNat (distAt t (encodeNat v))
private def color (t : Bits) (v : ℕ) := decodeNat (colorAt t (encodeNat v))

private theorem entry_eq {x : Bits} {n : ℕ} (h : bitDecode x = some n) (t : Bits) :
    frameAt x t = frameAt (encodeNat n) t := by
  simp [frameAt, natField h]

private theorem raw_eq {x w : Bits} {i : Inst} {l : List Index}
    (hx : bitDecode x = some i) (hw : bitDecode (firstFrame w) = some l) :
    raw x w = check i l (distance (afterFrame w)) (color (afterFrame w)) := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨hs, hk⟩ := decode_pair_fields hr
  unfold raw check
  rw [countSucc hs, predRaw_eq hw, natField hn]
  congr 1
  · congr 1
    apply allF_decode hw
    rintro p ⟨j, xs⟩ hp
    obtain ⟨hj, -⟩ := decode_pair_fields hp
    simp only [vertexRaw, firstFrame_delimit, afterFrame_delimit, predRaw_eq hw, natField hj,
      natField hk, colorAt, entry_eq hj, color]
    congr 3
    apply anyF_decode hs
    rintro e ⟨u, v⟩ he
    obtain ⟨hu, hv⟩ := decode_pair_fields he
    simp only [lowerRaw, firstFrame_delimit, afterFrame_delimit, lower, distance, distAt,
      natField hj, natField hu, natField hv, entry_eq hj, entry_eq hu, entry_eq hv]
    rfl
  · apply allF_decode hs
    rintro e ⟨u, v⟩ he
    obtain ⟨hu, hv⟩ := decode_pair_fields he
    simp only [edgeRaw, firstFrame_delimit, afterFrame_delimit, color, colorAt, entry_eq hu,
      entry_eq hv, natField hu, natField hv, natField hn]
    congr 1
    apply allF_decode hs
    rintro f ⟨a, b⟩ hf
    obtain ⟨ha, hb⟩ := decode_pair_fields hf
    simp only [pairRaw, firstFrame_delimit, afterFrame_delimit, separate, colorAt, entry_eq hu,
      entry_eq hv, entry_eq ha, entry_eq hb, natField hu, natField hv, natField ha, natField hb]
    rfl

/-! ### Polynomial time for the frame loops -/

private theorem polySucc {f : Bits → Bits} (h : IsPolyTime f) :
    IsPolyTime (fun s => false :: f s) :=
  polyPack (polyConst []) h

private theorem polyRaw {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => raw (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hp : IsPolyTime fun s => predRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameCountEq (A.comp F) (A.comp A))
      (polyFrameCountEq F (polySucc (A.comp A)))
  have ht := F.comp F
  have hv := F.comp A
  have hu := A.comp F
  have hb := A.comp A
  have hl : IsPolyTime fun s => lowerRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq hv hu)
        (polyNatLt ((polyFrameAt hb ht).comp F) ((polyFrameAt hv ht).comp F)))
      (combine Bool.and (polyNatEq hv hb)
        (polyNatLt ((polyFrameAt hu ht).comp F) ((polyFrameAt hv ht).comp F)))
  have hver : IsPolyTime fun s => vertexRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt ((polyFrameAt hu (hv.comp A)).comp A) ((ht.comp A).comp A))
      (combine Bool.or (polyNatEq hu (polyConst []))
        (combine Bool.and (polyAnyF hp hu (hv.comp F))
          (polyAnyF hl (polyPack (hv.comp A) hu) ((ht.comp A).comp F))))
  have ha := hv.comp F
  have hc := hv.comp A
  have ca := (polyFrameAt ha ht).comp A
  have cc := (polyFrameAt hc ht).comp A
  have cu := (polyFrameAt hu ht).comp A
  have cb := (polyFrameAt hb ht).comp A
  have hpair : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (combine Bool.and (polyNatEq hc hu) (polyNatEq ha hb)))
      (combine Bool.or
        (polyNotB (combine Bool.or
          (combine Bool.and (polyNatEq ca cu) (polyNatEq cc cb))
          (combine Bool.and (polyNatEq ca cb) (polyNatEq cc cu))))
        (combine Bool.and (polyNatEq ha hu) (polyNatEq hc hb)))
  have hedge : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (polyNatLt hu (ht.comp F)) (polyNatLt hb (ht.comp F)))
      (polyNotB (polyNatEq hu hb)))
      (polyNotB (polyNatEq ((polyFrameAt hu hv).comp A) ((polyFrameAt hb hv).comp A))))
      (polyAllF hpair (polyPack hv A) ((ht.comp A).comp F))
  have hs := (hx.comp A).comp F
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameCountEq (hx.comp F) (polySucc hs))
    (polyAnyF hp (hx.comp F) (hw.comp F)))
    (polyAllF hver (polyPack hx hw) (hw.comp F)))
    (polyAllF hedge (polyPack hx (hw.comp A)) hs)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hi : PolyDecodable Inst :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hl : PolyDecodable (List Index) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hl _ (hw.comp polyFirstFrame)))
    (polyRaw hx hw)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Constructing and bounding a certificate -/

open Cslib.Complexity.PolynomialEncoding

private def table (n : ℕ) (d c : ℕ → ℕ) : List Edge :=
  (List.range n).map fun v => (d v, c v)

private theorem table_eq {n : ℕ} {d c : ℕ → ℕ} (hz : ∀ v, n ≤ v → d v = 0 ∧ c v = 0) :
    distance (bitEncode (table n d c)) = d ∧ color (bitEncode (table n d c)) = c := by
  let t := table n d c
  have ht : t.length = n := by simp [t, table]
  have entry (v : ℕ) :
      distance (bitEncode t) v = d v ∧ color (bitEncode t) v = c v := by
    by_cases h : v < n
    · have hv : decodeNat (encodeNat v) < t.length := by simpa [ht] using h
      have he := frameAt_decode (bitDecode_bitEncode t) hv
      have hp : bitDecode (α := Edge) (frameAt (encodeNat v) (bitEncode t)) =
          some (d v, c v) := by
        simpa [t, table] using he
      obtain ⟨hd, hc⟩ := decode_pair_fields hp
      exact ⟨natField hd, natField hc⟩
    · have he : frameAt (encodeNat v) (bitEncode t) = [] := by
        change frameAt (encodeNat v) (((t.map bitEncode).map delimit).flatten) = []
        rw [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
        exact List.getD_eq_default _ _ (by simp [ht, Nat.le_of_not_lt h])
      obtain ⟨hd, hc⟩ := hz v (Nat.le_of_not_lt h)
      simp only [distance, color, distAt, colorAt, he, hd, hc, firstFrame_nil, afterFrame_nil]
      exact ⟨rfl, rfl⟩
  exact ⟨funext fun v => (entry v).1, funext fun v => (entry v).2⟩

private theorem lengthPairs {α : Type} [BitstringEncoding α] (l : List (ℕ × α)) (m : ℕ)
    (h : ∀ p ∈ l, p.1.size ≤ m ∧ (bitEncode p.2).length ≤ m) :
    (bitEncode l).length ≤ l.length * (6 * m + 3) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons p l ih =>
    obtain ⟨ha, hb⟩ := h p (by simp)
    have ht := ih fun q hq => h q (by simp [hq])
    change (delimit (delimit (bitEncode p.1) ++ bitEncode p.2) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul]
    omega

private theorem boundK {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    i.2.2.size ≤ x.length + 1 := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨q, b, rfl, -, hb⟩ := decoded_pair_parts hr
  change k.size ≤ _
  rw [← natField hb, ← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  have := Cslib.Complexity.FramedCNF.length_normalizeNat_le b
  simp only [List.length_append]
  omega

private def witness (n : ℕ) (d c : ℕ → ℕ) : Bits :=
  delimit (bitEncode (indices n)) ++ bitEncode (table n d c)

private theorem short {x : Bits} {i : Inst} {d c : ℕ → ℕ} (hx : bitDecode x = some i)
    (hc : i.2.1.length + 1 = i.1) (hb : ∀ v < i.1, d v < i.1 ∧ c v < i.2.2) :
    (witness i.1 d c).length ≤ 3 * ((x.length + 1) * (6 * (x.length + 1) + 3)) + 1 := by
  have hn : i.1 ≤ x.length + 1 := by
    rw [← hc]
    exact Nat.succ_le_succ (decoded_middle_list_length_le hx)
  have hs (j : ℕ) (hj : j < i.1) : j.size ≤ x.length + 1 :=
    Nat.size_le.mpr ((hj.trans_le hn).trans (Nat.lt_two_pow_self))
  have hi := lengthPairs (indices i.1) (x.length + 1) (by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    have h := List.mem_range.mp hv
    refine ⟨hs _ h, ?_⟩
    have hzero := list_nat_encode_length_le (List.replicate v 0) 0 (by
      intro a ha
      simp only [List.mem_replicate] at ha
      simp [ha.2])
    simpa using hzero.trans (by simp; omega : _ ≤ x.length + 1))
  have ht := lengthPairs (table i.1 d c) (x.length + 1) (by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hd, hk⟩ := hb v (List.mem_range.mp hv)
    refine ⟨hs _ hd, ?_⟩
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size hk.le).trans (boundK hx))
  simp only [indices, table, List.length_map, List.length_range] at hi ht
  have hm := Nat.mul_le_mul_right (6 * (x.length + 1) + 3) hn
  simp only [witness, indices, table, List.length_append, length_delimit]
  omega

end Helpers

/-- **HARMONIOUS COLORING OF TREES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem harmoniousColoringTrees_mem_NP :
    harmoniousColoringTreesDec ∈ Cslib.Complexity.NP
    := by
  classical
  let m : Polynomial ℕ := Polynomial.X + 1
  refine ⟨3 * (m * (6 * m + 3)) + 1, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [harmoniousColoringTreesDec, hx, verify]
  | some i =>
    simp only [harmoniousColoringTreesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, col, hh⟩
      obtain ⟨hc, d, c, hb, hz, h⟩ := complete hw col hh
      let w := witness i.1 d c
      have hl : bitDecode (firstFrame w) = some (indices i.1) := by simp [w, witness]
      obtain ⟨hd, he⟩ := table_eq hz
      refine ⟨w, ?_, ?_⟩
      · simpa [m] using short hx hc hb
      · simp only [verify, hx, hl, Option.isSome_some, Bool.true_and, raw_eq hx hl]
        simpa only [w, witness, afterFrame_delimit, hd, he] using h
    · rintro ⟨w, -, hv⟩
      cases hl : bitDecode (α := List Index) (firstFrame w) with
      | none => simp [verify, hl] at hv
      | some l =>
        apply sound (l := l) (d := distance (afterFrame w)) (c := color (afterFrame w))
        simpa [verify, hx, hl, raw_eq hx hl] using hv

end MetaMathlibExt.Complexity.NPComplete.HarmoniousColoringTrees
