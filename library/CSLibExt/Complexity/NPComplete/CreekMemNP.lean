/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CreekDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.BigOperators.Ring.Finset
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
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le size_le_self)
open DecodedInputTests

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

/-! ### Checking the decoded lattice -/

private abbrev Cert := (ℕ × ℕ) × (ℕ × ℕ) × List Mark

private def PointOk (i : CreekInstance) (s root : ℕ × ℕ) (L : List Mark) (e : Mark) : Prop :=
  (e.1.1 < s.1 ∧ e.1.2 < s.2) ∧ (edge s e.1 = true ↔ e.2 = 0) ∧
  (e.1.1 + 1 = s.1 ∨ ∃ f ∈ L, down e.1 f.1 = true) ∧
  (e.1.2 + 1 = s.2 ∨ ∃ f ∈ L, right e.1 f.1 = true) ∧
  (1 < e.2 → (e.1, 1) ∉ L ∧ (e.1 = root ∨ ∃ f ∈ L, parent e f = true)) ∧
  (entry i e.1.1 e.1.2 = 0 ∨ entry i e.1.1 e.1.2 = tally (blueAt L e.1) + 1)

private theorem valid_iff (i : CreekInstance) (s root : ℕ × ℕ) (L : List Mark) :
    Valid i s root L ↔ Shape i s ∧ (∃ e ∈ L, e.1 = (0, 0)) ∧
      (∃ e ∈ L, e.1 = root ∧ 1 < e.2) ∧ ∀ e ∈ L, PointOk i s root L e := by
  constructor
  · intro h
    exact ⟨h.shape, h.start, h.white, fun e he => ⟨h.bounds e he, h.border e he,
      h.south e he, h.east e he, fun hd => ⟨h.clear e he hd, h.step e he hd⟩, h.clue e he⟩⟩
  · rintro ⟨hs, h₀, hw, hp⟩
    exact ⟨hs, h₀, hw, fun e he => (hp e he).1, fun e he => (hp e he).2.1,
      fun e he => (hp e he).2.2.1, fun e he => (hp e he).2.2.2.1,
      fun e he hd => ((hp e he).2.2.2.2.1 hd).1, fun e he hd => ((hp e he).2.2.2.2.1 hd).2,
      fun e he => (hp e he).2.2.2.2.2⟩

section Tests

variable {A : Type} [BitstringEncoding A]

private theorem checksCoords {p q : A → ℕ × ℕ} (hp : Reads p) (hq : Reads q) :
    Checks (fun z => p z = q z) := by
  simp only [Prod.ext_iff]
  exact (Checks.eq hp.fst hq.fst).and (Checks.eq hp.snd hq.snd)

private theorem checksOffset {x a : A → ℕ} (hx : Reads x) (ha : Reads a) (b : Bool) :
    Checks (fun z => offset b (x z) (a z) = true) := by
  cases b <;> simp only [offset, Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq]
  · exact Checks.eq hx ha
  · exact Checks.eq (Decoded.Reads.add hx (Reads.const 1)) ha

-- Sum the four indicators for blue squares touching the lattice point.
private theorem readsTally {L : A → List Mark} {p : A → ℕ × ℕ} (hl : Reads L) (hp : Reads p) :
    Reads (fun z => tally (blueAt (L z) (p z))) := by
  have blue (t : Bool × Bool) : Checks (fun z => blueAt (L z) (p z) t = true) := by
    simp only [blueAt, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, corner]
    apply Checks.any hl
    have e : Reads (fun z : A × Mark => z.2) := Reads.self.snd
    exact (Checks.eq e.snd (Reads.const 1)).and
      ((checksOffset e.fst.fst hp.fst.lift t.1).and (checksOffset e.fst.snd hp.snd.lift t.2))
  have count (s : Finset (Bool × Bool)) :
      Reads (fun z => ∑ t ∈ s, if blueAt (L z) (p z) t then 1 else (0 : ℕ)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Reads.const (α := A) 0)
    | @insert t s ht ih =>
      simp only [Finset.sum_insert ht]
      apply Decoded.Reads.add _ ih
      obtain ⟨f, hf, he⟩ := blue t
      refine ⟨_, polyIte hf (polyConst (bitEncode 1)) (polyConst (bitEncode 0)), ?_⟩
      intro w z hw
      simp only [he hw]
      split <;> exact bitDecode_bitEncode _
  simpa only [tally, Finset.sum_boole, Nat.cast_id] using count Finset.univ

end Tests

private theorem checksPoint : Checks (fun z : (CreekInstance × Cert) × Mark =>
    PointOk z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2) := by
  have h : Reads (fun z : (CreekInstance × Cert) × Mark => z) := Reads.self
  have e := h.snd
  have s := h.fst.snd.fst
  have hl := h.fst.snd.snd.snd
  have south := Checks.eq (Decoded.Reads.add e.fst.fst (Reads.const 1)) s.fst
  have east := Checks.eq (Decoded.Reads.add e.fst.snd (Reads.const 1)) s.snd
  have f : Reads (fun z : ((CreekInstance × Cert) × Mark) × Mark => z.2) := Reads.self.snd
  have a := e.lift (γ := Mark)
  have downEF := (Checks.eq (Decoded.Reads.add a.fst.fst (Reads.const 1)) f.fst.fst).and
    (Checks.eq a.fst.snd f.fst.snd)
  have rightEF := (Checks.eq (Decoded.Reads.add a.fst.snd (Reads.const 1)) f.fst.snd).and
    (Checks.eq a.fst.fst f.fst.fst)
  simp only [PointOk, edge, down, right, parent, near, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  apply Checks.and ((Checks.lt e.fst.fst s.fst).and (Checks.lt e.fst.snd s.snd))
  apply Checks.and
  · have hz := Checks.eq e.snd (Reads.const 0)
    have hb := south.or east
    simpa only [iff_iff_implies_and_implies] using (hb.imp hz).and (hz.imp hb)
  apply Checks.and
  · apply Checks.or south
    apply Checks.any hl
    exact downEF
  apply Checks.and
  · apply Checks.or east
    apply Checks.any hl
    exact rightEF
  apply Checks.and
  · apply Checks.imp (Checks.lt (Reads.const 1) e.snd)
    apply Checks.and
    · have clear := Checks.any (p := fun z d => d.1 = z.2.1 ∧ d.2 = 1) hl
        ((checksCoords f.fst a.fst).and (Checks.eq f.snd (Reads.const 1)))
      simpa [← Prod.ext_iff] using clear.not
    apply Checks.or (checksCoords e.fst h.fst.snd.snd.fst)
    apply Checks.any hl
    apply Checks.and ((Checks.lt (Reads.const 1) f.snd).and (Checks.lt f.snd a.snd))
    have downFE := (Checks.eq (Decoded.Reads.add f.fst.fst (Reads.const 1)) a.fst.fst).and
      (Checks.eq f.fst.snd a.fst.snd)
    have rightFE := (Checks.eq (Decoded.Reads.add f.fst.snd (Reads.const 1)) a.fst.snd).and
      (Checks.eq f.fst.fst a.fst.fst)
    exact ((downEF.or downFE).or rightEF).or rightFE
  · have hv := Decoded.Reads.getD (Decoded.Reads.getD h.fst.fst e.fst.fst []) e.fst.snd 0
    exact (Checks.eq hv (Reads.const 0)).or
      (Checks.eq hv (Decoded.Reads.add (readsTally hl e.fst) (Reads.const 1)))

private theorem checksValid : Checks (fun z : CreekInstance × Cert =>
    Valid z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have h : Reads (fun z : CreekInstance × Cert => z) := Reads.self
  have s := h.snd.fst
  have hl := h.snd.snd.snd
  simp only [valid_iff, Shape]
  apply Checks.and
  · apply Checks.and (Checks.lengthEq h.fst s.fst)
    apply Checks.and (Checks.lt (Reads.const 1) s.fst)
    apply Checks.and (Checks.lt (Reads.const 1) s.snd)
    apply Checks.all h.fst
    apply Checks.and (Checks.lengthEq Reads.self.snd s.snd.lift)
    apply Checks.all Reads.self.snd
    exact Checks.lt Reads.self.snd (Reads.const 6)
  apply Checks.and
  · apply Checks.any hl
    exact checksCoords Reads.self.snd.fst (Reads.const (0, 0))
  apply Checks.and
  · apply Checks.any hl
    exact (checksCoords Reads.self.snd.fst h.snd.snd.fst.lift).and
      (Checks.lt (Reads.const 1) Reads.self.snd.snd)
  apply Checks.all hl
  exact checksPoint

/-! ### Certificate size and NP membership -/

private theorem shortCertificate {x : Bits} {i : CreekInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : CreekFeasible i) :
    ∃ c : Cert, Valid i c.1 c.2.1 c.2.2 ∧ (bitEncode c).length ≤ 40 * (x.length + 1) ^ 4 := by
  obtain ⟨root, L, h, hr, hc, hlen, hd⟩ := complete hw hf
  refine ⟨((i.length, (i.headD []).length), root, L), h, ?_⟩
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
  have hp (p : ℕ × ℕ) (hp₁ : p.1 ≤ x.length) (hp₂ : p.2 ≤ x.length) :
      (bitEncode p).length ≤ 3 * x.length + 1 := by
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := size_le_self p.1
    have := size_le_self p.2
    omega
  have he (e : Mark) (he : e ∈ L) : (bitEncode e).length ≤
      6 * x.length + x.length * x.length + 5 := by
    obtain ⟨h₁, h₂⟩ := h.bounds e he
    have := hp e.1 (h₁.le.trans hm) (h₂.le.trans hn)
    have := hd e he
    have := size_le_self e.2
    rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hl := (length_bitEncode_list_le he).trans (Nat.mul_le_mul_right _ (hlen.trans ha))
  have hr' := hp root (hr.le.trans hm) (hc.le.trans hn)
  have hs := hp (i.length, (i.headD []).length) hm hn
  simp only [length_bitEncode_prod] at hr' hs ⊢
  nlinarith [Nat.zero_le (x.length ^ 3), Nat.zero_le (x.length ^ 4)]

/-- **CREEK belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem creek_mem_NP :
    creekDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hi : PolyDecodable CreekInstance := polyDecodable_list (polyDecodable_list hn)
  have hc : PolyDecodable Cert :=
    polyDecodable_prod hp (polyDecodable_prod hp (polyDecodable_list (polyDecodable_prod hp hn)))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ CreekFeasible i)
    (check := fun i c => Valid i c.1 c.2.1 c.2.2) hi hc (Polynomial.C 40 * (Polynomial.X + 1) ^ 4)
    (fun x => ?_) checksValid (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := CreekInstance) x <;> simp [creekDec, hx]
  · simpa using shortCertificate hx hg.1 hg.2

end MetaMathlibExt.Complexity.NPComplete.Creek
