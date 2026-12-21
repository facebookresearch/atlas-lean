/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CreekDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Data.Fintype.Prod

/-!
# CREEK belongs to NP

A certificate gives the lattice dimensions, a root and a list of lattice points. Each point
labels the square below and to its right: zero on the bottom and right boundaries, one for
blue, and at least two for white.

The verifier uses `FrameLoop` to check the raw input and certificate, including the row lengths
and the clues at the boundary. A yes-instance of bit length `n` has a certificate of length at
most `40 * (n + 1) ^ 4`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Creek

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumWeightConnectedSubgraph (polyNatAdd length_encode_list_le)

-- Each mark pairs a lattice coordinate with its label in the certificate.
local notation "Mark" => (ℕ × ℕ) × ℕ
private abbrev Board (i : CreekInstance) := Fin (rows i) × Fin (cols i)

private def pos {i : CreekInstance} (x : Board i) : ℕ × ℕ := (x.1.val, x.2.val)

private def down (p q : ℕ × ℕ) : Bool := decide (p.1 + 1 = q.1) && decide (p.2 = q.2)
private def right (p q : ℕ × ℕ) : Bool := decide (p.2 + 1 = q.2) && decide (p.1 = q.1)
private def near (p q : ℕ × ℕ) : Bool := down p q || down q p || right p q || right q p

private theorem near_iff {i : CreekInstance} (x y : Board i) :
    near (pos x) (pos y) = true ↔ (Grid i).Adj x y := by
  simp only [near, down, right, pos, Bool.or_eq_true, Bool.and_eq_true,
    Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]
  grind

private def offset (b : Bool) (x a : ℕ) : Bool :=
  if b then decide (x + 1 = a) else decide (x = a)

private def corner (t : Bool × Bool) (p q : ℕ × ℕ) : Bool :=
  offset t.1 p.1 q.1 && offset t.2 p.2 q.2

private def blueAt (L : List Mark) (q : ℕ × ℕ) (t : Bool × Bool) : Bool :=
  L.any fun e => decide (e.2 = 1) && corner t e.1 q

private def tally (f : Bool × Bool → Bool) : ℕ :=
  (Finset.univ.filter fun t => f t = true).card

private def Represents {i : CreekInstance} (L : List Mark) (B : Finset (Board i)) : Prop :=
  ∀ p, ((p, 1) ∈ L ↔ ∃ x ∈ B, pos x = p)

private theorem tally_eq {i : CreekInstance} {L : List Mark} {B : Finset (Board i)}
    (h : Represents L B) (a b : ℕ) :
    (B.filter (Touches a b)).card = tally (blueAt L (a, b)) := by
  let tag (x : Board i) := (decide (x.1.val + 1 = a), decide (x.2.val + 1 = b))
  have hc (x : Board i) (t : Bool × Bool) :
      corner t (pos x) (a, b) = true ↔ Touches a b x ∧ tag x = t := by
    obtain ⟨u, v⟩ := t
    cases u <;> cases v <;> simp [tag, corner, offset, pos, Touches] <;> grind
  apply Finset.card_bij (fun x _ => tag x)
  · intro x hx
    obtain ⟨hx, ht⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.any_eq_true.mpr
      ⟨(pos x, 1), (h _).mpr ⟨x, hx, rfl⟩, Bool.and_eq_true_iff.mpr
        ⟨rfl, (hc _ _).mpr ⟨ht, rfl⟩⟩⟩⟩
  · intro x hx y hy he
    have h₁ := (Finset.mem_filter.mp hx).2
    have h₂ := (Finset.mem_filter.mp hy).2
    simp only [Touches, tag, Prod.mk.injEq, decide_eq_decide] at h₁ h₂ he
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro t ht
    obtain ⟨⟨p, d⟩, he, hd⟩ := List.any_eq_true.mp (Finset.mem_filter.mp ht).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨rfl, hd⟩ := hd
    obtain ⟨x, hx, rfl⟩ := (h p).mp he
    obtain ⟨ht, heq⟩ := (hc x t).mp hd
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, ht⟩, heq⟩

private def edge (s p : ℕ × ℕ) : Bool := decide (p.1 + 1 = s.1) || decide (p.2 + 1 = s.2)

private def parent (e f : Mark) : Bool :=
  decide (1 < f.2) && decide (f.2 < e.2) && near e.1 f.1

private def Shape (i : CreekInstance) (s : ℕ × ℕ) : Prop :=
  i.length = s.1 ∧ 1 < s.1 ∧ 1 < s.2 ∧
    ∀ row ∈ i, row.length = s.2 ∧ ∀ k ∈ row, k < 6

private theorem shape_iff (i : CreekInstance) (s : ℕ × ℕ) :
    Shape i s ↔ WellFormed i ∧ s = (i.length, (i.headD []).length) := by
  cases i with
  | nil => simp [Shape, WellFormed]; omega
  | cons r rs =>
    simp only [Shape, WellFormed, List.headD_cons, List.forall_mem_cons, Prod.ext_iff]
    grind

private structure Valid (i : CreekInstance) (s root : ℕ × ℕ) (L : List Mark) : Prop where
  shape : Shape i s
  start : ∃ e ∈ L, e.1 = (0, 0)
  white : ∃ e ∈ L, e.1 = root ∧ 1 < e.2
  bounds : ∀ e ∈ L, e.1.1 < s.1 ∧ e.1.2 < s.2
  border : ∀ e ∈ L, edge s e.1 = true ↔ e.2 = 0
  south : ∀ e ∈ L, e.1.1 + 1 = s.1 ∨ ∃ f ∈ L, down e.1 f.1 = true
  east : ∀ e ∈ L, e.1.2 + 1 = s.2 ∨ ∃ f ∈ L, right e.1 f.1 = true
  clear : ∀ e ∈ L, 1 < e.2 → (e.1, 1) ∉ L
  step : ∀ e ∈ L, 1 < e.2 → e.1 = root ∨ ∃ f ∈ L, parent e f = true
  clue : ∀ e ∈ L, entry i e.1.1 e.1.2 = 0 ∨
    entry i e.1.1 e.1.2 = tally (blueAt L e.1) + 1

private theorem Valid.cover {i s root L} (h : Valid i s root L) (a b : ℕ)
    (ha : a < s.1) (hb : b < s.2) : ∃ e ∈ L, e.1 = (a, b) := by
  induction b with
  | zero =>
    induction a with
    | zero => exact h.start
    | succ a ih =>
      obtain ⟨e, he, hp⟩ := ih (by omega)
      have := h.south e he
      simp only [hp, down, Bool.and_eq_true, decide_eq_true_eq] at this
      rcases this with h' | ⟨f, hf, hr, hc⟩
      · omega
      exact ⟨f, hf, Prod.ext hr.symm hc.symm⟩
  | succ b ih =>
    obtain ⟨e, he, hp⟩ := ih (by omega)
    have := h.east e he
    simp only [hp, right, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with h' | ⟨f, hf, hc, hr⟩
    · omega
    exact ⟨f, hf, Prod.ext hr.symm hc.symm⟩

private theorem sound {i s root L} (h : Valid i s root L) : WellFormed i ∧ CreekFeasible i := by
  classical
  obtain ⟨hw, rfl⟩ := (shape_iff _ _).mp h.shape
  let B := (Finset.univ : Finset (Board i)).filter fun x => (pos x, 1) ∈ L
  let U := {x : Board i | x ∉ B}
  let G := (Grid i).induce U
  have inside (e : Mark) (he : e ∈ L) (hd : e.2 ≠ 0) :
      e.1.1 < rows i ∧ e.1.2 < cols i := by
    have hb := h.bounds e he
    have hn := mt (h.border e he).mp hd
    simp only [edge, Bool.or_eq_true, decide_eq_true_eq, rows, cols] at hb hn ⊢
    omega
  have repr : Represents L B := by
    intro p
    constructor
    · intro he
      obtain ⟨hr, hc⟩ := inside (p, 1) he Nat.one_ne_zero
      exact ⟨(⟨p.1, hr⟩, ⟨p.2, hc⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
  refine ⟨hw, B, ?_, ?_⟩
  · intro a ha b hb hn
    obtain ⟨e, he, hp⟩ := h.cover a b ha hb
    have hc := h.clue e he
    rw [hp] at hc
    rw [tally_eq repr]
    exact Nat.eq_sub_of_add_eq (hc.resolve_left hn).symm
  have liftWhite (e : Mark) (he : e ∈ L) (hd : 1 < e.2) : ∃ x : U, pos x.val = e.1 := by
    obtain ⟨hr, hc⟩ := inside e he (by omega)
    exact ⟨⟨(⟨_, hr⟩, ⟨_, hc⟩), fun hx => h.clear e he hd (Finset.mem_filter.mp hx).2⟩, rfl⟩
  obtain ⟨e₀, h₀, hr, hd⟩ := h.white
  obtain ⟨r, hr'⟩ := liftWhite e₀ h₀ hd
  have reach (e : Mark) (he : e ∈ L) (hd : 1 < e.2) (x : U) (hx : pos x.val = e.1) :
      G.Reachable r x := by
    induction n : e.2 using Nat.strong_induction_on generalizing e x with
    | _ n ih =>
      rcases h.step e he hd with heq | ⟨f, hf, hp⟩
      · have hp := hx.trans (heq.trans (hr'.trans hr).symm)
        have : x = r := Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst hp))
          (Fin.ext (congrArg Prod.snd hp)))
        rw [this]
      · simp only [parent, Bool.and_eq_true, decide_eq_true_eq] at hp
        obtain ⟨y, hy⟩ := liftWhite f hf hp.1.1
        have ha : G.Adj x y := (near_iff x.val y.val).mp (by rw [hx, hy]; exact hp.2)
        exact (ih f.2 (n ▸ hp.1.2) f hf hp.1.1 y hy rfl).trans ha.symm.reachable
  have allReach (x : U) : G.Reachable r x := by
    have hx := x.val.1.isLt
    have hy := x.val.2.isLt
    unfold rows at hx
    unfold cols at hy
    obtain ⟨⟨p, d⟩, he, hp⟩ := h.cover x.val.1 x.val.2 (by dsimp; omega) (by dsimp; omega)
    change p = pos x.val at hp
    subst p
    have h0 : d ≠ 0 := by
      intro hz
      have hb := (h.border _ he).mpr hz
      rcases Bool.or_eq_true_iff.mp hb with h | h <;>
        have hh := of_decide_eq_true h <;> simp only [pos] at hh <;> omega
    have h1 : d ≠ 1 := fun h1 => x.property (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h1 ▸ he⟩)
    exact reach _ he (by dsimp; omega) x rfl
  rw [SimpleGraph.connected_iff]
  exact ⟨fun x y => (allReach x).symm.trans (allReach y), ⟨r⟩⟩

private theorem complete {i : CreekInstance} (hw : WellFormed i) (hf : CreekFeasible i) :
    ∃ root L, Valid i (i.length, (i.headD []).length) root L ∧
      root.1 < i.length ∧ root.2 < (i.headD []).length ∧
      L.length ≤ i.length * (i.headD []).length ∧
      ∀ e ∈ L, e.2 ≤ i.length * (i.headD []).length + 2 := by
  classical
  obtain ⟨B, hc, hg⟩ := hf
  let U := {x : Board i | x ∉ B}
  let G := (Grid i).induce U
  obtain ⟨r⟩ := hg.nonempty
  let s : ℕ × ℕ := (i.length, (i.headD []).length)
  let lab (p : ℕ × ℕ) :=
    if h : p.1 < rows i ∧ p.2 < cols i then
      let x : Board i := (⟨p.1, h.1⟩, ⟨p.2, h.2⟩)
      if hx : x ∈ B then 1 else G.dist r ⟨x, hx⟩ + 2
    else 0
  let ps := Finset.range s.1 ×ˢ Finset.range s.2
  let L := ps.toList.map fun p => (p, lab p)
  have mem (p : ℕ × ℕ) (d : ℕ) : (p, d) ∈ L ↔ (p.1 < s.1 ∧ p.2 < s.2) ∧ lab p = d := by
    simp only [L, List.mem_map, Prod.mk.injEq, Finset.mem_toList, ps, Finset.mem_product,
      Finset.mem_range]
    grind
  have bd (x : Board i) : (pos x).1 < s.1 ∧ (pos x).2 < s.2 := by
    have hx := x.1.isLt
    have hy := x.2.isLt
    simp only [rows, cols, s, pos] at hx hy ⊢
    omega
  have blue (x : Board i) (hx : x ∈ B) : lab (pos x) = 1 := by
    simp [lab, pos, hx]
  have white (x : U) : lab (pos x.val) = G.dist r x + 2 := by
    simp [lab, pos, show x.val ∉ B from x.property]
  have white_inv (p : ℕ × ℕ) (hd : 1 < lab p) : ∃ x : U, pos x.val = p := by
    unfold lab at hd
    split at hd
    · rename_i h
      dsimp only at hd
      split at hd
      · omega
      · rename_i hx
        exact ⟨⟨(⟨_, h.1⟩, ⟨_, h.2⟩), hx⟩, rfl⟩
    · omega
  have repr : Represents L B := by
    intro p
    rw [mem]
    constructor
    · rintro ⟨-, hp⟩
      unfold lab at hp
      split at hp
      · rename_i h
        dsimp only at hp
        split at hp
        · rename_i hx
          exact ⟨(⟨_, h.1⟩, ⟨_, h.2⟩), hx, rfl⟩
        · omega
      · omega
    · rintro ⟨x, hx, rfl⟩
      exact ⟨bd x, blue x hx⟩
  have hl (p : ℕ × ℕ) (hp : p.1 < s.1 ∧ p.2 < s.2) := (mem p (lab p)).mpr ⟨hp, rfl⟩
  have hshape := (shape_iff i s).mpr ⟨hw, rfl⟩
  refine ⟨pos r.val, L, ?_, (bd r.val).1, (bd r.val).2, ?_, ?_⟩
  · refine ⟨hshape, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨_, hl (0, 0) ⟨lt_trans Nat.zero_lt_one hshape.2.1,
        lt_trans Nat.zero_lt_one hshape.2.2.1⟩, rfl⟩
    · exact ⟨_, hl _ (bd r.val), rfl, by dsimp only; rw [white]; omega⟩
    · rintro ⟨p, d⟩ he
      exact ((mem _ _).mp he).1
    · rintro ⟨p, d⟩ he
      obtain ⟨⟨ha, hb⟩, rfl⟩ := (mem _ _).mp he
      simp only [s] at ha hb
      change edge (i.length, (i.headD []).length) p = true ↔ lab p = 0
      simp only [edge, Bool.or_eq_true, decide_eq_true_eq, lab]
      split_ifs <;> unfold rows cols at * <;> grind
    · rintro ⟨p, d⟩ he
      obtain ⟨⟨ha, hb⟩, -⟩ := (mem _ _).mp he
      by_cases h : p.1 + 1 = s.1
      · exact .inl h
      exact .inr ⟨_, hl (p.1 + 1, p.2) ⟨by dsimp; omega, hb⟩, by simp [down]⟩
    · rintro ⟨p, d⟩ he
      obtain ⟨⟨ha, hb⟩, -⟩ := (mem _ _).mp he
      by_cases h : p.2 + 1 = s.2
      · exact .inl h
      exact .inr ⟨_, hl (p.1, p.2 + 1) ⟨ha, by dsimp; omega⟩, by simp [right]⟩
    · rintro ⟨p, d⟩ he hd h1
      have := ((mem _ _).mp he).2
      have := ((mem p 1).mp h1).2
      dsimp at hd
      omega
    · rintro ⟨p, d⟩ he hd
      obtain ⟨-, rfl⟩ := (mem _ _).mp he
      obtain ⟨x, rfl⟩ := white_inv p hd
      by_cases hx : x = r
      · exact .inl (by rw [hx])
      obtain ⟨y, ha, hy⟩ := SimpleGraph.exists_parent (G := G) hg hx
      refine .inr ⟨_, hl _ (bd y.val), ?_⟩
      simp only [parent, white, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, (near_iff _ _).mpr ha⟩
    · rintro ⟨p, d⟩ he
      obtain ⟨⟨ha, hb⟩, -⟩ := (mem _ _).mp he
      by_cases h : entry i p.1 p.2 = 0
      · exact .inl h
      have ht := hc _ ha _ hb h
      rw [tally_eq repr] at ht
      change tally (blueAt L p) = entry i p.1 p.2 - 1 at ht
      exact .inr (by dsimp only; omega)
  · simp [L, ps, s]
  · rintro ⟨p, d⟩ he
    obtain ⟨-, rfl⟩ := (mem _ _).mp he
    dsimp only
    by_cases hd : 1 < lab p
    · obtain ⟨x, rfl⟩ := white_inv p hd
      rw [white]
      obtain ⟨w, hp, hl⟩ := (hg.preconnected r x).exists_path_of_dist
      have hcard := Fintype.card_le_of_injective (fun y : U => y.val) Subtype.val_injective
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
      have hdist : G.dist r x < Fintype.card U := hl ▸ hp.length_lt
      have hm : rows i * cols i ≤ i.length * (i.headD []).length :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      omega
    · omega

/-! ### The verifier on raw bit strings -/

-- The first frame of a mark or of either header field holds a pair of coordinates.
private def readCoords (e : Bits) : ℕ × ℕ :=
  (decodeNat (firstFrame (firstFrame e)), decodeNat (afterFrame (firstFrame e)))

private def mark (e : Bits) : Mark := (readCoords e, decodeNat (afterFrame e))
private def base (w : Bits) := readCoords (afterFrame w)

private theorem mark_decode {b : Bits} {e : Mark} (h : bitDecode b = some e) : mark b = e := by
  obtain ⟨⟨a, c⟩, d⟩ := e
  obtain ⟨hp, hd⟩ := decode_pair_fields h
  obtain ⟨ha, hc⟩ := decode_pair_fields hp
  simp only [mark, readCoords, Option.some.inj ha, Option.some.inj hc, Option.some.inj hd]

private def someMark (P : Bits → Mark → Bool) (c l : Bits) :=
  anyF (fun z b => P z (mark b)) c l

private theorem someMark_eq {l : Bits} {L : List Mark} (hl : bitDecode l = some L)
    (P : Bits → Mark → Bool) (c : Bits) : someMark P c l = L.any (P c) :=
  anyF_decode hl fun _ _ h => by rw [mark_decode h]

private def same (p q : ℕ × ℕ) := decide (p.1 = q.1) && decide (p.2 = q.2)

private theorem same_iff (p q : ℕ × ℕ) : same p q = true ↔ p = q := by simp [same, Prod.ext_iff]

private def shapeRaw (x w : Bits) : Bool :=
  frameCountEq (firstFrame (firstFrame w)) x && decide (1 < (readCoords w).1) &&
    decide (1 < (readCoords w).2) && allF (fun n r => frameCountEq n r &&
      allF (fun _ a => decide (decodeNat a < 6)) [] r) (afterFrame (firstFrame w)) x

private theorem shapeRaw_iff {x : Bits} {i : CreekInstance} (hx : bitDecode x = some i) (w : Bits) :
    shapeRaw x w = true ↔ Shape i (readCoords w) := by
  let Q (r : List ℕ) := decide (r.length = (readCoords w).2) && r.all fun a => decide (a < 6)
  unfold shapeRaw
  rw [frameCountEq_decode hx, allF_decode (Q := Q) hx]
  · simp only [Q, Shape, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]
    rfl
  · intro b r hb
    rw [frameCountEq_decode hb, allF_decode (Q := fun a => decide (a < 6)) hb]
    · rfl
    · intro p a hp
      rw [Option.some.inj hp]

private def blueRaw (e l : Bits) (t : Bool × Bool) : Bool :=
  someMark (fun z f => decide (f.2 = 1) && corner t f.1 (mark z).1) e l

private def value (x e : Bits) :=
  frameAt (afterFrame (firstFrame e)) (frameAt (firstFrame (firstFrame e)) x)

private def clueRaw (x e l : Bits) : Bool :=
  decide (decodeNat (value x e) = 0) ||
    decide (decodeNat (value x e) = tally (blueRaw e l) + 1)

private def pointRaw (z e : Bits) : Bool :=
  let w := afterFrame z
  let l := afterFrame (afterFrame w)
  let p := (mark e).1
  let d := (mark e).2
  decide (p.1 < (readCoords w).1) && decide (p.2 < (readCoords w).2) &&
    (edge (readCoords w) p == decide (d = 0)) &&
    (decide (p.1 + 1 = (readCoords w).1) || someMark (fun b f => down (mark b).1 f.1) e l) &&
    (decide (p.2 + 1 = (readCoords w).2) || someMark (fun b f => right (mark b).1 f.1) e l) &&
    (!decide (1 < d) ||
      (!someMark (fun b f => same f.1 (mark b).1 && decide (f.2 = 1)) e l &&
        (same p (base w) || someMark (fun b f => parent (mark b) f) e l))) &&
    clueRaw (firstFrame z) e l

private def PointOk (i : CreekInstance) (s root : ℕ × ℕ) (L : List Mark) (e : Mark) : Prop :=
  (e.1.1 < s.1 ∧ e.1.2 < s.2) ∧ (edge s e.1 = true ↔ e.2 = 0) ∧
  (e.1.1 + 1 = s.1 ∨ ∃ f ∈ L, down e.1 f.1 = true) ∧
  (e.1.2 + 1 = s.2 ∨ ∃ f ∈ L, right e.1 f.1 = true) ∧
  (1 < e.2 → (e.1, 1) ∉ L ∧ (e.1 = root ∨ ∃ f ∈ L, parent e f = true)) ∧
  (entry i e.1.1 e.1.2 = 0 ∨ entry i e.1.1 e.1.2 = tally (blueAt L e.1) + 1)

private theorem pointRaw_iff {x w b : Bits} {i : CreekInstance} {L : List Mark} {e : Mark}
    (hx : bitDecode x = some i) (hl : bitDecode (afterFrame (afterFrame w)) = some L)
    (he : bitDecode b = some e) (hs : Shape i (readCoords w)) :
    pointRaw (delimit x ++ w) b = true ↔ PointOk i (readCoords w) (base w) L e := by
  have hm := mark_decode he
  have hb : blueRaw b (afterFrame (afterFrame w)) = blueAt L e.1 := by
    funext t
    simp only [blueRaw, blueAt, someMark_eq hl, hm]
  have hclear : (L.any fun f => same f.1 e.1 && decide (f.2 = 1)) = true ↔ (e.1, 1) ∈ L := by
    simp only [List.any_eq_true, Bool.and_eq_true, same_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨f, hf, h₁, h₂⟩
      exact (show f = (e.1, 1) from Prod.ext h₁ h₂) ▸ hf
    · exact fun h => ⟨_, h, rfl, rfl⟩
  simp only [pointRaw, firstFrame_delimit, afterFrame_delimit, someMark_eq hl, hm,
    Bool.and_eq_true, decide_eq_true_eq, PointOk]
  by_cases h : e.1.1 < (readCoords w).1 ∧ e.1.2 < (readCoords w).2
  · have hv : decodeNat (value x b) = entry i e.1.1 e.1.2 := by
      rw [← hm] at h ⊢
      have ha : (mark b).1.1 < i.length := hs.1.symm ▸ h.1
      have hr := frameAt_decode hx (j := firstFrame (firstFrame b)) ha
      have hc : (mark b).1.2 < i[(mark b).1.1].length := by
        rw [(hs.2.2.2 _ (List.getElem_mem ha)).1]; exact h.2
      have hk := frameAt_decode hr (j := afterFrame (firstFrame b)) hc
      rw [entry, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hc]
      exact Option.some.inj hk
    rw [clueRaw, hb, hv]
    have hborder : (edge (readCoords w) e.1 == decide (e.2 = 0)) = true ↔
        (edge (readCoords w) e.1 = true ↔ e.2 = 0) := by
      rw [beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [hborder, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      Ne, hclear, decide_eq_true_eq]
    simp only [same_iff, List.any_eq_true, and_assoc, ← imp_iff_not_or]
  · exact iff_of_false (fun h' => h h'.1.1.1.1.1) (fun h' => h h'.1)

private def checkLattice (x w : Bits) : Bool :=
  let marks := afterFrame (afterFrame w)
  shapeRaw x w && someMark (fun _ e => same e.1 (0, 0)) [] marks &&
    someMark (fun c e => same e.1 (base c) && decide (1 < e.2)) w marks &&
    allF pointRaw (delimit x ++ w) marks

private theorem checkLattice_iff {x w : Bits} {i : CreekInstance} {L : List Mark}
    (hx : bitDecode x = some i) (hl : bitDecode (afterFrame (afterFrame w)) = some L) :
    checkLattice x w = true ↔ Valid i (readCoords w) (base w) L := by
  classical
  by_cases hs : Shape i (readCoords w)
  · have hall : allF pointRaw (delimit x ++ w) (afterFrame (afterFrame w)) =
        L.all (fun e => decide (PointOk i (readCoords w) (base w) L e)) := by
      refine allF_decode hl fun b e he => ?_
      rw [Bool.eq_iff_iff, decide_eq_true_iff, pointRaw_iff hx hl he hs]
    simp only [checkLattice, hall, Bool.and_eq_true, shapeRaw_iff hx, someMark_eq hl,
      List.any_eq_true, same_iff, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨-, h₀⟩, hw⟩, hp⟩
      exact ⟨hs, h₀, hw, fun e he => (hp e he).1, fun e he => (hp e he).2.1,
        fun e he => (hp e he).2.2.1, fun e he => (hp e he).2.2.2.1,
        fun e he hd => ((hp e he).2.2.2.2.1 hd).1, fun e he hd => ((hp e he).2.2.2.2.1 hd).2,
        fun e he => (hp e he).2.2.2.2.2⟩
    · intro h
      exact ⟨⟨⟨hs, h.start⟩, h.white⟩, fun e he => ⟨h.bounds e he, h.border e he,
        h.south e he, h.east e he, fun hd => ⟨h.clear e he hd, h.step e he hd⟩, h.clue e he⟩⟩
  · have hn : ¬ Valid i (readCoords w) (base w) L := fun h => hs h.shape
    simp [checkLattice, shapeRaw_iff hx, hs, hn]

private def verifyCreek (q : Bits × Bits) : Bool :=
  (bitDecode (α := CreekInstance) q.1).isSome &&
    (bitDecode (α := List Mark) (afterFrame (afterFrame q.2))).isSome && checkLattice q.1 q.2

/-! ### Running time -/

-- The code need not be canonical, in particular when it comes from the input.
private def Code (n : Bits → ℕ) : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ n = fun z => decodeNat (f z)

private theorem codeConst (k : ℕ) : Code (fun _ => k) := by
  refine ⟨_, polyConst (bitEncode k), funext fun _ => ?_⟩
  exact (Option.some.inj (bitDecode_bitEncode k)).symm

private theorem Code.eq {n m : Bits → ℕ} (hn : Code n) (hm : Code m) :
    IsPolyTime fun z => decide (n z = m z) := by
  obtain ⟨_, hn, rfl⟩ := hn
  obtain ⟨_, hm, rfl⟩ := hm
  exact polyNatEq hn hm

private theorem Code.lt {n m : Bits → ℕ} (hn : Code n) (hm : Code m) :
    IsPolyTime fun z => decide (n z < m z) := by
  obtain ⟨_, hn, rfl⟩ := hn
  obtain ⟨_, hm, rfl⟩ := hm
  exact polyNatLt hn hm

private theorem Code.succEq {n m : Bits → ℕ} (hn : Code n) (hm : Code m) :
    IsPolyTime fun z => decide (n z + 1 = m z) := by
  obtain ⟨_, hn, rfl⟩ := hn
  obtain ⟨_, hm, rfl⟩ := hm
  exact polyNatAdd hn (polyConst (bitEncode (1 : ℕ))) hm

private def Coords (p : Bits → ℕ × ℕ) : Prop := Code (fun z => (p z).1) ∧ Code (fun z => (p z).2)

private theorem coords {f : Bits → Bits} (hf : IsPolyTime f) : Coords (fun z => readCoords (f z)) :=
  ⟨⟨_, (hf.comp polyFirstFrame).comp polyFirstFrame, rfl⟩,
    ⟨_, (hf.comp polyFirstFrame).comp polyAfterFrame, rfl⟩⟩

private theorem labelCode {f : Bits → Bits} (hf : IsPolyTime f) : Code (fun z => (mark (f z)).2) :=
  ⟨_, hf.comp polyAfterFrame, rfl⟩

private theorem Coords.same {p q : Bits → ℕ × ℕ} (hp : Coords p) (hq : Coords q) :
    IsPolyTime fun z => Creek.same (p z) (q z) :=
  combine Bool.and (hp.1.eq hq.1) (hp.2.eq hq.2)

private theorem Coords.down {p q : Bits → ℕ × ℕ} (hp : Coords p) (hq : Coords q) :
    IsPolyTime fun z => Creek.down (p z) (q z) :=
  combine Bool.and (hp.1.succEq hq.1) (hp.2.eq hq.2)

private theorem Coords.right {p q : Bits → ℕ × ℕ} (hp : Coords p) (hq : Coords q) :
    IsPolyTime fun z => Creek.right (p z) (q z) :=
  combine Bool.and (hp.2.succEq hq.2) (hp.1.eq hq.1)

private theorem Code.offset {n m : Bits → ℕ} (hn : Code n) (hm : Code m) (t : Bool) :
    IsPolyTime fun z => Creek.offset t (n z) (m z) := by
  cases t
  · exact hn.eq hm
  · exact hn.succEq hm

private theorem polySomeMark {P : Bits → Mark → Bool}
    (h : IsPolyTime fun z => P (firstFrame z) (mark (afterFrame z)))
    {c l : Bits → Bits} (hc : IsPolyTime c) (hl : IsPolyTime l) :
    IsPolyTime fun z => someMark P (c z) (l z) :=
  polyAnyF (P := fun b e => P b (mark e)) h hc hl

private theorem polyBlue {e l : Bits → Bits} (he : IsPolyTime e) (hl : IsPolyTime l)
    (t : Bool × Bool) : IsPolyTime fun z => blueRaw (e z) (l z) t := by
  unfold blueRaw
  refine polySomeMark ?_ he hl
  have hp := coords polyAfterFrame
  have hq := coords polyFirstFrame
  exact combine Bool.and ((labelCode polyAfterFrame).eq (codeConst 1))
    (combine Bool.and (hp.1.offset hq.1 t.1) (hp.2.offset hq.2 t.2))

-- A fixed truth table on four bits, with binary output.
private theorem polyBranch {F : Bits → Bool → Bits} {g : Bits → Bool}
    (hg : IsPolyTime g) (hF : ∀ b, IsPolyTime fun z => F z b) :
    IsPolyTime fun z => F z (g z) := by
  convert polyIte hg (hF true) (hF false) using 1
  funext z
  cases g z <;> rfl

private theorem tallyCode {g : Bits → Bool × Bool → Bool}
    (hg : ∀ t, IsPolyTime fun z => g z t) : Code (fun z => tally (g z) + 1) := by
  let table (a b c d : Bool) : Bool × Bool → Bool
    | (false, false) => a
    | (false, true) => b
    | (true, false) => c
    | (true, true) => d
  let out (a b c d : Bool) := bitEncode (tally (table a b c d) + 1)
  refine ⟨fun z => out (g z (false, false)) (g z (false, true)) (g z (true, false))
    (g z (true, true)), ?_, ?_⟩
  · refine polyBranch (F := fun z a => out a (g z (false, true)) (g z (true, false))
      (g z (true, true))) (hg _) fun a => ?_
    refine polyBranch (F := fun z b => out a b (g z (true, false)) (g z (true, true)))
      (hg _) fun b => ?_
    refine polyBranch (F := fun z c => out a b c (g z (true, true))) (hg _) fun c => ?_
    exact polyBranch (F := fun _ d => out a b c d) (hg _) fun d => polyConst _
  · funext z
    have ht : table (g z (false, false)) (g z (false, true)) (g z (true, false))
        (g z (true, true)) = g z := by
      funext ⟨a, b⟩
      cases a <;> cases b <;> rfl
    dsimp only [out]
    rw [ht]
    exact (Option.some.inj (bitDecode_bitEncode (tally (g z) + 1))).symm

private theorem polyClue {x e l : Bits → Bits} (hx : IsPolyTime x) (he : IsPolyTime e)
    (hl : IsPolyTime l) : IsPolyTime fun z => clueRaw (x z) (e z) (l z) := by
  have hp := he.comp polyFirstFrame
  have hv : Code (fun z => decodeNat (value (x z) (e z))) :=
    ⟨_, polyFrameAt (hp.comp polyAfterFrame) (polyFrameAt (hp.comp polyFirstFrame) hx), rfl⟩
  exact combine Bool.or (hv.eq (codeConst 0))
    (hv.eq (tallyCode (g := fun z => blueRaw (e z) (l z)) (polyBlue he hl)))

private theorem polyPoint : IsPolyTime fun z => pointRaw (firstFrame z) (afterFrame z) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hw := hF.comp hA
  have hl := (hw.comp hA).comp hA
  have hp := coords hA
  have hq := coords hF
  have hd := labelCode hA
  have hs := coords hw
  have hr := coords (hw.comp hA)
  have h₁ := hp.1.succEq hs.1
  have h₂ := hp.2.succEq hs.2
  have hnear := combine Bool.or (combine Bool.or (combine Bool.or (hq.down hp) (hp.down hq))
    (hq.right hp)) (hp.right hq)
  have hpar : IsPolyTime fun z => parent (mark (firstFrame z)) (mark (afterFrame z)) :=
    combine Bool.and (combine Bool.and ((codeConst 1).lt hd) (hd.lt (labelCode hF))) hnear
  unfold pointRaw
  refine combine Bool.and ?_ (polyClue (hF.comp hF) hA hl)
  refine combine Bool.and ?_ (combine Bool.or (polyNotB ((codeConst 1).lt hd)) ?_)
  · refine combine Bool.and ?_ (combine Bool.or h₂ (polySomeMark (hq.right hp) hA hl))
    refine combine Bool.and ?_ (combine Bool.or h₁ (polySomeMark (hq.down hp) hA hl))
    exact combine Bool.and (combine Bool.and (hp.1.lt hs.1) (hp.2.lt hs.2))
      (combine (· == ·) (combine Bool.or h₁ h₂) (hd.eq (codeConst 0)))
  · exact combine Bool.and (polyNotB (polySomeMark
      (combine Bool.and (hp.same hq) (hd.eq (codeConst 1))) hA hl))
      (combine Bool.or (hp.same hr) (polySomeMark hpar hA hl))

private theorem polyShape {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun z => shapeRaw (x z) (w z) := by
  have hs := coords hw
  have hval : Code (fun z => decodeNat (afterFrame z)) := ⟨_, polyAfterFrame, rfl⟩
  unfold shapeRaw
  refine combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameCountEq ((hw.comp polyFirstFrame).comp polyFirstFrame) hx)
    ((codeConst 1).lt hs.1)) ((codeConst 1).lt hs.2)) ?_
  refine polyAllF ?_ ((hw.comp polyFirstFrame).comp polyAfterFrame) hx
  exact combine Bool.and (polyFrameCountEq polyFirstFrame polyAfterFrame)
    (polyAllF (hval.lt (codeConst 6)) (polyConst []) polyAfterFrame)

private theorem polyCheckLattice {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun z => checkLattice (x z) (w z) := by
  have hl := (hw.comp polyAfterFrame).comp polyAfterFrame
  have hp := coords polyAfterFrame
  have hr := coords (polyFirstFrame.comp polyAfterFrame)
  have hz : Coords (fun _ => (0, 0)) := ⟨codeConst 0, codeConst 0⟩
  unfold checkLattice
  refine combine Bool.and ?_ (polyAllF polyPoint (polyPack hx hw) hl)
  exact combine Bool.and (combine Bool.and (polyShape hx hw)
    (polySomeMark (hp.same hz) (polyConst []) hl)) (polySomeMark
    (combine Bool.and (hp.same hr) ((codeConst 1).lt (labelCode polyAfterFrame))) hw hl)

private theorem polyVerifyCreek : IsPolyTime verifyCreek := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hi := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hm := polyDecodable_list (polyDecodable_prod
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat) polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hi _ hx)
    (hm _ ((hw.comp polyAfterFrame).comp polyAfterFrame))) (polyCheckLattice hx hw)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verifyCreek]

/-! ### Certificate size and NP membership -/

private def certificate (s root : ℕ × ℕ) (L : List Mark) : Bits :=
  delimit (bitEncode s) ++ (delimit (bitEncode root) ++ bitEncode L)

private theorem readCoords_encode (p : ℕ × ℕ) (tail : Bits) :
    readCoords (delimit (bitEncode p) ++ tail) = p := by
  obtain ⟨a, b⟩ := p
  have hp : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [readCoords, hp, firstFrame_delimit, afterFrame_delimit,
    Option.some.inj (bitDecode_bitEncode a), Option.some.inj (bitDecode_bitEncode b)]

private theorem certificate_passes {x : Bits} {i : CreekInstance} {s root : ℕ × ℕ} {L : List Mark}
    (hx : bitDecode x = some i) (h : Valid i s root L) :
    verifyCreek (x, certificate s root L) = true := by
  have hl : bitDecode (afterFrame (afterFrame (certificate s root L))) = some L := by
    simp [certificate, bitDecode_bitEncode]
  simp only [verifyCreek, hx, hl, Option.isSome_some, Bool.true_and, checkLattice_iff hx hl]
  simpa only [base, certificate, afterFrame_delimit, readCoords_encode] using h

private theorem certificate_length {x : Bits} {i : CreekInstance} {root : ℕ × ℕ} {L : List Mark}
    (hx : bitDecode x = some i) (h : Valid i (i.length, (i.headD []).length) root L)
    (hr : root.1 < i.length) (hc : root.2 < (i.headD []).length)
    (hlen : L.length ≤ i.length * (i.headD []).length)
    (hd : ∀ e ∈ L, e.2 ≤ i.length * (i.headD []).length + 2) :
    (certificate (i.length, (i.headD []).length) root L).length ≤ 40 * (x.length + 1) ^ 4 := by
  have hm := decoded_list_length_le hx
  have hn : (i.headD []).length ≤ x.length := by
    have hs := sum_le_of_decode (fun r : List ℕ => r.length)
      (fun _ _ h => decoded_list_length_le h) hx
    cases i with
    | nil => simp
    | cons r rs =>
      rw [List.headD_cons]
      exact (List.le_sum_of_mem (List.mem_map_of_mem List.mem_cons_self)).trans hs
  have ha := Nat.mul_le_mul hm hn
  have sz (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hp (p : ℕ × ℕ) (hp₁ : p.1 ≤ x.length) (hp₂ : p.2 ≤ x.length) :
      (bitEncode p).length ≤ 3 * x.length + 1 := by
    change (delimit (bitEncode p.1) ++ bitEncode p.2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode]
    have := sz p.1
    have := sz p.2
    omega
  have he (e : Mark) (he : e ∈ L) : (bitEncode e).length ≤
      6 * x.length + x.length * x.length + 5 := by
    obtain ⟨h₁, h₂⟩ := h.bounds e he
    have := hp e.1 (h₁.le.trans hm) (h₂.le.trans hn)
    have := hd e he
    have := sz e.2
    change (delimit (bitEncode e.1) ++ bitEncode e.2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hl := (length_encode_list_le _ L he).trans (Nat.mul_le_mul_right _ (hlen.trans ha))
  have := hp root (hr.le.trans hm) (hc.le.trans hn)
  have := hp (i.length, (i.headD []).length) hm hn
  simp only [certificate, List.length_append, length_delimit]
  nlinarith [Nat.zero_le (x.length ^ 3), Nat.zero_le (x.length ^ 4)]

/-- **CREEK belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem creek_mem_NP :
    creekDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 4, verifyCreek, polyVerifyCreek, fun x => ?_⟩
  cases hx : bitDecode (α := CreekInstance) x with
  | none => simp [creekDec, hx, verifyCreek]
  | some i =>
    simp only [creekDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨root, L, hv, hr, hc, hl, hd⟩ := complete hw hf
      refine ⟨_, ?_, certificate_passes hx hv⟩
      simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one] using certificate_length hx hv hr hc hl hd
    · rintro ⟨w, -, hp⟩
      simp only [verifyCreek, Bool.and_eq_true] at hp
      obtain ⟨L, hl⟩ := Option.isSome_iff_exists.mp hp.1.2
      exact sound ((checkLattice_iff hx hl).mp hp.2)

end MetaMathlibExt.Complexity.NPComplete.Creek
