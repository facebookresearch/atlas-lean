/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartialOrderDimensionFixedDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# SAT reduces to PARTIAL ORDER DIMENSION for fixed K ≥ 3
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionFixed

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.Karp MetaMathlibExt.ComplexityTheory
open GraphColoring.Hardness GraphColoring.Transducer MetaMathlibExt.BitstringEncoding

/-! ### Three cyclic directions and the additional axes -/

private abbrev Dir := Fin 3
private abbrev Axis (m : ℕ) := Dir ⊕ Fin m
private abbrev Slot := ℕ ×ₗ ℕ
private abbrev Site := Bool × ℕ
private abbrev Pin := Site ⊕ (Dir × ℕ)
private abbrev Edges := List (ℕ × ℕ)

private def nextD (i : Dir) := i + 1
private def prevD (i : Dir) := i + 2
private def step (b : Bool) (i : Dir) := if b then prevD i else nextD i

@[simp] private theorem pn (i : Dir) : prevD (nextD i) = i := by revert i; decide
@[simp] private theorem np (i : Dir) : nextD (prevD i) = i := by revert i; decide
@[simp] private theorem nn (i : Dir) : nextD (nextD i) = prevD i := by revert i; decide
@[simp] private theorem pp (i : Dir) : prevD (prevD i) = nextD i := by revert i; decide
@[simp] private theorem ne_n (i : Dir) : nextD i ≠ i := by revert i; decide
@[simp] private theorem ne_p (i : Dir) : prevD i ≠ i := by revert i; decide
@[simp] private theorem ne_np (i : Dir) : nextD i ≠ prevD i := by revert i; decide

private theorem dirs (i j : Dir) : j = i ∨ j = nextD i ∨ j = prevD i := by revert i j; decide

private def addr : Pin → Slot
  | .inl (b, v) => toLex (if b then 8 else 7, v)
  | .inr (c, v) => toLex (4 + c.val, v)

private def slot (n : ℕ) : Slot := toLex (n, 0)

private theorem addr_bounds (u : Pin) : slot 3 < addr u ∧ addr u < slot 9 := by
  rcases u with ⟨b,v⟩ | ⟨c,v⟩
  · cases b <;> simp [slot, addr, Prod.Lex.lt_iff]
  · simp only [slot, addr, Prod.Lex.lt_iff, ofLex_toLex]; omega

private theorem addr_inj : Function.Injective addr := by
  rintro (⟨b,v⟩ | ⟨c,v⟩) (⟨e,w⟩ | ⟨d,w⟩) h
  · cases b <;> cases e <;> simp_all [addr]
  · cases b <;> simp [addr] at h <;> omega
  · cases e <;> simp [addr] at h <;> omega
  · simpa [addr, Fin.ext_iff] using h

private theorem relay_lt (r : Dir × ℕ) (s : Site) : addr (.inr r) < addr (.inl s) := by
  obtain ⟨c,v⟩ := r
  obtain ⟨b,w⟩ := s
  cases b <;> simp only [addr, Prod.Lex.lt_iff, ofLex_toLex] <;> simp <;> omega

/-! ### Site points, wires and palette markers -/

private inductive Role where
  | arm (i : Dir)
  | cap
  | probe
  deriving DecidableEq, Fintype

private inductive Point (m : ℕ) where
  | core (s : Site) (r : Role)
  | wire (d : Dir) (u v : Pin) (hi : Bool)
  | mark (a : Axis m) (t hi : Bool)
  deriving DecidableEq

open Point Role
variable {m : ℕ}

private def base (s : Site) (r : Role) (d : Dir) : Slot :=
  if r = arm d then slot 2 else addr (.inl s)

private def beam (i : Dir) (u v : Pin) (h : Bool) (d : Dir) : Slot :=
  if d = i then addr u else if d = nextD i then addr v else slot (if h then 9 else 1)

private def level : Role → ℕ
  | .arm _ => 2
  | .probe => 4
  | .cap => 6

private def cut : Axis m → Bool → ℕ
  | .inl _, _ => 3
  | .inr _, h => if h then 5 else 3

private def coord (a : Axis m) : Point m → Slot
  | .core s r => Sum.elim (base s r) (fun _ => slot (level r)) a
  | .wire i u v hi => Sum.elim (beam i u v hi) (fun _ => slot (if hi then 9 else 1)) a
  | .mark b t hi => if a = b then toLex (cut b t, if hi then 0 else 1)
      else slot (if hi then 10 else 0)

private def gap : Point m → Point m → Prop
  | .core s r, .core t q => s = t ∧ r ≠ q ∧ (r = probe ∨ q = probe)
  | .wire i u v false, .wire j p q true => i = j ∧ u = p ∧ v = q
  | _, _ => False

private def dom (p q : Point m) : Prop := (∀ a, coord a p ≤ coord a q) ∧ ¬gap p q

private def link (d : Dir) (u v : Pin) : List (Point m) :=
  [wire d u v false, wire d u v true]

private def relay (v : ℕ) (c : Dir) : Pin := .inr (c,v)
private def port (b : Bool) (v : ℕ) : Pin := .inl (b,v)

private def tones : List Dir := [0, 1, 2]
private theorem tones_all (c : Dir) : c ∈ tones := by revert c; decide

private def sites (v : ℕ) : List (Point m) :=
  [false,true].flatMap fun b =>
    core (b,v) cap :: core (b,v) probe :: tones.map fun c => core (b,v) (arm c)

private def localLinks (v : ℕ) : List (Point m) :=
  tones.flatMap fun c =>
    link c (port false v) (relay v c) ++
    tones.flatMap fun d => link (prevD d) (relay v c) (relay v c) ++
      if c = d then [] else link (prevD d) (relay v c) (port true v)

private def edgeBlock (e : ℕ × ℕ) : List (Point m) :=
  sites e.1 ++ sites e.2 ++ localLinks e.1 ++ localLinks e.2 ++
    tones.flatMap fun c => link (prevD c) (relay e.1 c) (port true e.2)

noncomputable section

private def palette (m : ℕ) : List (Point m) :=
  (Finset.univ : Finset (Axis m)).toList.flatMap fun a =>
    [mark a false false, mark a false true, mark a true false, mark a true true]

private def points (m : ℕ) (es : Edges) : List (Point m) := palette m ++ es.flatMap edgeBlock

private def Proper (es : Edges) (f : ℕ → Dir) := ∀ e ∈ es, f e.1 ≠ f e.2

/-! ### Coordinate refinements for a proper colouring -/

private def leftTurn (f : ℕ → Dir) (d : Dir) : Pin → Bool
  | .inl (false,v) => decide (f v ≠ d)
  | .inl (true,v) => decide (f v = d)
  | .inr (c,v) => decide (f v ≠ c)

private def Valid (f : ℕ → Dir) : Point m → Prop
  | .wire i u v _ => (∀ s, u = .inl s → s.1 = false ∧ ∃ r, v = .inr r) ∧
      (∀ s, v = .inl s → s.1 = true ∧ ∃ r, u = .inr r) ∧
      (leftTurn f i u = true ∨ leftTurn f (nextD i) v = false)
  | _ => True

private theorem valid_local (v : ℕ) (f : ℕ → Dir) (p : Point m) (hp : p ∈ localLinks v) :
    Valid f p := by
  simp only [localLinks, List.mem_flatMap, List.mem_append] at hp
  obtain ⟨c, -, h | ⟨d, -, h⟩⟩ := hp
  · simp only [link, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [Valid, leftTurn, relay, port] <;> tauto
  · rcases h with h|h
    · simp only [link, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [Valid, leftTurn, relay] <;> tauto
    · split at h
      · contradiction
      simp only [link, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [Valid, leftTurn, relay, port] <;> grind

private theorem valid_all {es : Edges} {f : ℕ → Dir} (hf : Proper es f)
    (p : Point m) (hp : p ∈ points m es) : Valid f p := by
  have hv (v : ℕ) (h : p ∈ sites v) : Valid f p := by
    simp only [sites, List.mem_flatMap, List.mem_cons, List.mem_map] at h
    obtain ⟨b, -, rfl | rfl | ⟨c, -, rfl⟩⟩ := h <;> trivial
  simp only [points, palette, List.mem_append, List.mem_flatMap, edgeBlock] at hp
  rcases hp with ⟨a,-,h⟩ | ⟨e,he,(((h|h)|h)|h)|⟨c,-,h⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> trivial
  · exact hv _ h
  · exact hv _ h
  · exact valid_local _ _ _ h
  · exact valid_local _ _ _ h
  · have hn := hf e he
    simp only [link, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [Valid, leftTurn, relay, port] <;> grind

private abbrev Fine := ℕ ×ₗ Slot ×ₗ ℕ
private def flat (n : ℕ) : Fine := toLex (n, toLex (slot 0, 0))

private def small (b : Bool) (c d : Dir) : Role → ℕ
  | .arm i => if i = d then 0 else if i = step b d then (if c = d then 5 else 1) else 4
  | .cap => if c = step b d then 5 else 6
  | .probe => if c = d then 3 else if c = step b d then 6 else 3

private def rail (act : Bool) (x : Slot) (h : Bool) : Fine :=
  if act then toLex (2, toLex (x, if h then 0 else 1)) else flat (if h then 8 else 0)

private def refineAt (f : ℕ → Dir) (d : Dir) : Point m → Fine
  | .core s r => flat (small s.1 (f s.2) d r)
  | .wire i u v h => if d = i then rail (leftTurn f d u) (addr v) h
      else if d = nextD i then rail (!leftTurn f d v) (addr u) h else flat 0
  | .mark .. => flat 0

private def rank (f : ℕ → Dir) (a : Axis m) (p : Point m) : Slot ×ₗ Fine :=
  toLex (coord a p, Sum.elim (fun d => refineAt f d p) (fun _ => flat 0) a)

private theorem small_bounds (b : Bool) (c d : Dir) (r : Role) : small b c d r ≤ 6 := by
  cases r <;> simp only [small] <;> split_ifs <;> decide

private theorem small_le (b : Bool) (c d i : Dir) : small b c d (.arm i) ≤ small b c d cap := by
  simp only [small]; split_ifs <;> decide

private theorem small_gap (b : Bool) (c : Dir) (r q : Role) (hrq : r ≠ q)
    (hg : r = probe ∨ q = probe) :
    ∃ d, (r ≠ arm d ∧ (q = arm d ∨ small b c d q < small b c d r)) := by
  revert b c r q
  decide

private theorem flat_le (i j : ℕ) : flat i ≤ flat j ↔ i ≤ j := by
  simp [flat, Prod.Lex.le_iff]
  omega

private theorem rail_mono (a : Bool) {x y : Slot} (h : x ≤ y) (i j : Bool)
    (hij : i = true → j = true) (he : x = y → i = j) : rail a x i ≤ rail a y j := by
  rcases h.eq_or_lt with h|h
  · rw [h, he h]
  cases a
  · cases i <;> cases j <;> simp_all [rail, flat_le]
  · simp [rail, Prod.Lex.le_iff, h]

private theorem rail_cross (a : Bool) (x y : Slot) : rail a x false ≤ rail (!a) y true := by
  cases a <;> simp [rail, flat, Prod.Lex.le_iff]

private theorem rail_rev (x : Slot) : ¬rail true x false ≤ rail true x true := by
  simp [rail, Prod.Lex.le_iff]

private theorem addr_lo (u : Pin) : slot 2 < addr u :=
  lt_trans (by decide : slot 2 < slot 3) (addr_bounds u).1

private theorem addr_bot (u : Pin) : slot 1 < addr u :=
  lt_trans (by decide : slot 1 < slot 2) (addr_lo u)

private theorem addr_top (u : Pin) : addr u < slot 9 := (addr_bounds u).2

private theorem base_bounds (s : Site) (r : Role) (i : Dir) :
    slot 1 < base s r i ∧ base s r i < slot 9 := by
  unfold base
  split
  · decide
  · exact ⟨addr_bot _, addr_top _⟩

private theorem ref_core {s t : Site} {r q : Role} (f : ℕ → Dir) (d : Dir)
    (h : dom (m := m) (core s r) (core t q)) (he : base s r d = base t q d) :
    flat (small s.1 (f s.2) d r) ≤ flat (small t.1 (f t.2) d q) := by
  rw [flat_le]
  unfold base at he
  split at he <;> split at he
  · simp_all [small]
  · exact ((addr_lo _).ne he).elim
  · exact ((addr_lo _).ne' he).elim
  have : s = t := Sum.inl.inj (addr_inj he)
  subst t
  by_cases hr : r = q
  · subst r; exact le_rfl
  have hg := h.2
  have hn : ¬(r = probe ∨ q = probe) := fun h' => hg ⟨rfl, hr, h'⟩
  cases q with
  | arm i =>
    have h' : base s r i ≤ base s (arm i) i := h.1 (.inl i)
    simp [base, hr, (addr_lo (.inl s)).not_ge] at h'
  | probe => exact (hn (.inr rfl)).elim
  | cap => cases r <;> first | apply small_le | contradiction

@[simp] private theorem ne_in (i : Dir) : i ≠ nextD i := (ne_n _).symm
@[simp] private theorem ne_ip (i : Dir) : i ≠ prevD i := (ne_p _).symm
@[simp] private theorem ne_pn (i : Dir) : prevD i ≠ nextD i := (ne_np _).symm

private theorem ref_parallel (f : ℕ → Dir) {i : Dir} {u v x y : Pin} {b c : Bool}
    (h : dom (m := m) (wire i u v b) (wire i x y c)) :
    (u = x → rail (leftTurn f i u) (addr v) b ≤ rail (leftTurn f i x) (addr y) c) ∧
    (v = y → rail (!leftTurn f (nextD i) v) (addr u) b ≤
      rail (!leftTurn f (nextD i) y) (addr x) c) := by
  have hi := h.1 (.inl i)
  have hn := h.1 (.inl (nextD i))
  have hp := h.1 (.inl (prevD i))
  simp only [coord, beam, Sum.elim_inl, ne_n, ne_p, ne_pn, ite_true, ite_false]
    at hi hn hp
  have hbc : b = true → c = true := by
    intro hb
    subst b
    cases c
    · exact (not_le_of_gt (by decide : slot 1 < slot 9) hp).elim
    · rfl
  have eq : u = x → v = y → b = c := by
    rintro rfl rfl
    have hg := h.2
    cases b <;> cases c <;> simp_all [gap]
  constructor
  · rintro rfl
    exact rail_mono _ hn b c hbc (fun e => eq rfl (addr_inj e))
  · rintro rfl
    exact rail_mono _ hi b c hbc (fun e => eq (addr_inj e) rfl)

private theorem ref_wires (f : ℕ → Dir) (d : Dir) {i j : Dir} {u v x y : Pin} {b c : Bool}
    (h : dom (m := m) (wire i u v b) (wire j x y c))
    (he : beam i u v b d = beam j x y c d) :
    refineAt (m := m) f d (wire i u v b) ≤ refineAt (m := m) f d (wire j x y c) := by
  have hn := h.1 (.inl (nextD d))
  have hp := h.1 (.inl (prevD d))
  rcases dirs d i with hi|hi|hi <;> rcases dirs d j with hj|hj|hj <;> subst i <;> subst j <;>
    simp only [refineAt, coord, beam, Sum.elim_inl, nn, np, ite_true,
      ite_eq_right (ne_in _), ite_eq_right (ne_ip _), ite_eq_right (ne_np _),
      ite_eq_right (ne_pn _), ite_eq_right (ne_p _), ite_eq_right (ne_n _)] at he hn hp ⊢
  · exact (ref_parallel f h).1 (addr_inj he)
  · cases c
    · exact ((addr_bot _).ne' he).elim
    · exact ((addr_top _).ne he).elim
  · have e := addr_inj he
    subst y
    cases b <;> cases c
    · exact ((addr_bot _).not_ge hn).elim
    · exact rail_cross _ _ _
    · exact ((addr_bot _).not_ge hn).elim
    · exact ((addr_top _).not_ge hp).elim
  · cases b
    · exact ((addr_bot _).ne he).elim
    · exact ((addr_top _).ne' he).elim
  · exact le_rfl
  · cases b
    · exact ((addr_bot _).ne he).elim
    · exact ((addr_top _).ne' he).elim
  · have e := addr_inj he
    subst x
    cases b <;> cases c
    · exact ((addr_bot _).not_ge hp).elim
    · simpa only [Bool.not_not] using rail_cross (!leftTurn f d v) (addr u) (addr y)
    · exact ((addr_bot _).not_ge hp).elim
    · exact ((addr_top _).not_ge hn).elim
  · cases c
    · exact ((addr_bot _).ne' he).elim
    · exact ((addr_top _).ne he).elim
  · simpa only [np] using (ref_parallel f h).2 (addr_inj he)

private theorem meet {s : Site} {r : Role} {i d : Dir} {u v : Pin} {b : Bool} {f : ℕ → Dir}
    (hv : Valid (m := m) f (wire i u v b)) (he : base s r d = beam i u v b d) :
    r ≠ arm d ∧ ∃ x, x < addr (.inl s) ∧ slot 2 < x ∧
      beam i u v b (step s.1 d) = x ∧
      refineAt (m := m) f d (wire i u v b) = rail (decide (f s.2 ≠ d)) x b := by
  unfold base at he
  split at he
  · unfold beam at he
    split at he
    · exact ((addr_lo _).ne he).elim
    split at he
    · exact ((addr_lo _).ne he).elim
    cases b <;> simp [slot] at he
  rename_i hr
  refine ⟨hr, ?_⟩
  rcases dirs d i with hi|hi|hi <;> subst i <;>
    simp only [beam, nn, np, ne_ip, ne_in, ite_true, ite_false] at he
  · have hu := addr_inj he.symm
    obtain ⟨hs, t, rfl⟩ := hv.1 s hu
    subst u
    refine ⟨_, relay_lt t s, addr_lo _, ?_, ?_⟩
    · simp [step, hs, beam]
    · rcases s with ⟨b',v⟩; change b' = false at hs; subst b'
      simp [refineAt, leftTurn]
  · cases b
    · exact ((addr_bot _).ne' he).elim
    · exact ((addr_top _).ne he).elim
  · have hv' := addr_inj he.symm
    obtain ⟨hs, t, rfl⟩ := hv.2.1 s hv'
    subst v
    refine ⟨_, relay_lt t s, addr_lo _, ?_, ?_⟩
    · simp [step, hs, beam]
    · rcases s with ⟨b',v⟩; change b' = true at hs; subst b'
      simp [refineAt, leftTurn]

private theorem ref_to_core {s : Site} {r : Role} {i d : Dir} {u v : Pin} {b : Bool}
    {f : ℕ → Dir} (hv : Valid (m := m) f (wire i u v b))
    (h : dom (m := m) (wire i u v b) (core s r)) (he : beam i u v b d = base s r d) :
    refineAt (m := m) f d (wire i u v b) ≤ flat (small s.1 (f s.2) d r) := by
  obtain ⟨hr, x, -, hx, hw, hrw⟩ := meet hv he.symm
  have hb : b = false := by
    have hh := h.1 (.inl (prevD i))
    cases b
    · rfl
    · simp only [coord, beam, Sum.elim_inl, ne_p, ne_pn, ite_false, ite_true] at hh
      exact ((base_bounds _ _ _).2.not_ge hh).elim
  have hn : r ≠ arm (step s.1 d) := by
    intro e
    have hh : beam i u v b (step s.1 d) ≤ base s r (step s.1 d) := h.1 (.inl _)
    rw [hw, base, ite_eq_left e] at hh
    exact hx.not_ge hh
  rw [hrw, hb]
  by_cases hc : f s.2 = d
  · simp [hc, rail, flat_le]
  have ht : 2 < small s.1 (f s.2) d r := by
    cases r <;> simp_all only [small, ne_eq, Role.arm.injEq] <;> split_ifs <;> grind
  exact Prod.Lex.le_iff.mpr (.inl (by simpa [rail, hc, flat] using ht))

private theorem ref_from_core {s : Site} {r : Role} {i d : Dir} {u v : Pin} {b : Bool}
    {f : ℕ → Dir} (hv : Valid (m := m) f (wire i u v b))
    (h : dom (m := m) (core s r) (wire i u v b)) (he : base s r d = beam i u v b d) :
    flat (small s.1 (f s.2) d r) ≤ refineAt (m := m) f d (wire i u v b) := by
  obtain ⟨-, x, hx, -, hw, hrw⟩ := meet hv he
  have hb : b = true := by
    have hh := h.1 (.inl (prevD i))
    cases b
    · simp only [coord, beam, Sum.elim_inl, ne_p, ne_pn, ite_false, Bool.false_eq_true] at hh
      exact ((base_bounds _ _ _).1.not_ge hh).elim
    · rfl
  have hn : r = arm (step s.1 d) := by
    by_contra e
    have hh : base s r (step s.1 d) ≤ beam i u v b (step s.1 d) := h.1 (.inl _)
    rw [hw, base, ite_eq_right e] at hh
    exact hx.not_ge hh
  rw [hrw, hb]
  by_cases hc : f s.2 = d
  · simpa [hc, rail, flat_le] using
      (le_trans (small_bounds s.1 d d r) (by decide : 6 ≤ 8))
  rw [hn]
  apply Prod.Lex.le_iff.mpr
  left
  by_cases hs : step s.1 d = d <;> simp [rail, hc, flat, small, hs]

private theorem mark_ne (a : Axis m) (t b : Bool) (d : Dir) (p : Point m)
    (he : coord (.inl d) (mark a t b) = coord (.inl d) p) :
    ∀ f, refineAt f d p = flat 0 := by
  have hout (x : Slot) (h : slot 1 ≤ x ∧ x ≤ slot 9)
      (hx : x ≤ slot 2 ∨ slot 3 < x ∧ (ofLex x).1 ≥ 4) :
      coord (.inl d) (mark a t b) ≠ x := by
    simp only [coord]
    split
    · rename_i ha
      subst a
      rcases hx with hx|hx
      · intro e; rw [← e] at hx; simp [slot, cut, Prod.Lex.le_iff] at hx
      · intro e; rw [← e] at hx; simp [cut] at hx
    · cases b
      · exact (lt_of_lt_of_le (by decide : slot 0 < slot 1) h.1).ne
      · exact (lt_of_le_of_lt h.2 (by decide : slot 9 < slot 10)).ne'
  have hm (u : Pin) : coord (.inl d) (mark a t b) ≠ addr u := by
    apply hout _ ⟨(addr_bot u).le, (addr_top u).le⟩
    refine .inr ⟨(addr_bounds u).1, ?_⟩
    rcases u with ⟨b',v⟩ | ⟨c,v⟩
    · cases b' <;> simp [addr]
    · simp [addr]
  intro f
  cases p with
  | mark => rfl
  | core s r =>
    change _ = base s r d at he
    unfold base at he
    split at he
    · exact (hout _ (by decide) (.inl le_rfl) he).elim
    · exact (hm _ he).elim
  | wire i u v hi =>
    change _ = beam i u v hi d at he
    unfold beam at he
    split at he
    · exact (hm _ he).elim
    split at he
    · exact (hm _ he).elim
    cases hi
    · exact (hout _ (by decide) (.inl (by decide)) he).elim
    · exact (hout _ (by decide) (.inr (by decide)) he).elim

private theorem rank_le {p q : Point m} {f : ℕ → Dir} (vp : Valid f p) (vq : Valid f q)
    (h : dom p q) (a : Axis m) : rank f a p ≤ rank f a q := by
  apply Prod.Lex.le_iff.mpr
  rcases (h.1 a).lt_or_eq with hlt|he
  · exact .inl hlt
  refine .inr ⟨he, ?_⟩
  cases a with
  | inr => exact le_rfl
  | inl d =>
    change refineAt f d p ≤ refineAt f d q
    cases p with
    | mark i t b => exact le_of_eq (mark_ne i t b d q he f).symm
    | core s r =>
      cases q with
      | mark i t b => exact le_of_eq (mark_ne i t b d _ he.symm f)
      | core => exact ref_core f d h he
      | wire => exact ref_from_core (d := d) vq h he
    | wire =>
      cases q with
      | mark i t b => exact le_of_eq (mark_ne i t b d _ he.symm f)
      | core => exact ref_to_core (d := d) vp h he
      | wire => exact ref_wires f d h he

private theorem rank_dom {p q : Point m} {f : ℕ → Dir} (vp : Valid f p) (vq : Valid f q) :
    dom p q ↔ ∀ a, rank f a p ≤ rank f a q := by
  refine ⟨rank_le vp vq, fun h => ?_⟩
  have hc (a : Axis m) : coord a p ≤ coord a q := by
    rcases Prod.Lex.le_iff.mp (h a) with hl|⟨he,-⟩
    · exact le_of_lt hl
    · exact le_of_eq he
  have ht (d : Dir) (he : coord (.inl d) p = coord (.inl d) q) :
      refineAt f d p ≤ refineAt f d q := by
    rcases Prod.Lex.le_iff.mp (h (.inl d)) with hl|⟨-,hf⟩
    · exact (he.not_lt hl).elim
    · exact hf
  refine ⟨hc, fun hg => ?_⟩
  cases p with
  | mark => cases q <;> contradiction
  | core s r =>
    cases q with
    | mark | wire => contradiction
    | core t z =>
      obtain ⟨rfl, hr, hz⟩ := hg
      obtain ⟨d, hr', hd⟩ := small_gap s.1 (f s.2) r z hr hz
      by_cases ha : z = arm d
      · have hl : base s r d ≤ base s z d := hc (.inl d)
        simp [base, ha, hr', (addr_lo _).not_ge] at hl
      have hh := ht d (by simp [coord, base, ha, hr'])
      exact (hd.resolve_left ha).not_ge ((flat_le _ _).mp hh)
  | wire i u v b =>
    cases b
    case true => cases q <;> contradiction
    cases q with
    | core | mark => contradiction
    | wire j x y a =>
      cases a <;> try contradiction
      obtain ⟨e, ex, ey⟩ := hg
      subst j x y
      rcases vp.2.2 with h'|h'
      · have hh := ht i (by simp [coord, beam])
        simp only [refineAt, ite_true, h'] at hh
        exact rail_rev _ hh
      · have hh := ht (nextD i) (by simp [coord, beam])
        simp only [refineAt, ite_eq_right (ne_n i), ite_true, h', Bool.not_false] at hh
        exact rail_rev _ hh

/-! ### Labelling the orders of a realizer -/

private structure Witness (m : ℕ) (es : Edges) where
  val : Axis m → Point m → ℕ
  mono : ∀ {p q}, p ∈ points m es → q ∈ points m es → dom p q → ¬dom q p →
    ∀ a, val a p < val a q
  rev : ∀ {p q}, p ∈ points m es → q ∈ points m es → ¬dom p q → ∃ a, val a q ≤ val a p

private theorem mark_mem (es : Edges) (a : Axis m) (t b : Bool) :
    mark a t b ∈ points m es := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  exact ⟨a, by simp, by cases t <;> cases b <;> simp⟩

private theorem coord_bounds (p : Point m) (a : Axis m) :
    slot 0 ≤ coord a p ∧ coord a p ≤ slot 10 := by
  have ht (u : Pin) : slot 0 ≤ addr u ∧ addr u ≤ slot 10 :=
    ⟨(lt_trans (by decide) (addr_bot u)).le, (lt_trans (addr_top u) (by decide)).le⟩
  cases p with
  | core s r =>
    cases a with
    | inl i =>
      change slot 0 ≤ base s r i ∧ base s r i ≤ slot 10
      exact ⟨(lt_trans (by decide) (base_bounds s r i).1).le,
        (lt_trans (base_bounds s r i).2 (by decide)).le⟩
    | inr => cases r <;> simp only [coord, Sum.elim_inr, level] <;> decide
  | wire i u v b =>
    cases a <;> simp only [coord, Sum.elim_inr, Sum.elim_inl, beam] <;>
      split_ifs <;> first | exact ht _ | decide
  | mark i t b =>
    simp only [coord]
    split
    · cases i <;> cases t <;> cases b <;> simp [cut, slot, Prod.Lex.le_iff]
    · cases b <;> decide

private theorem to_mark {p : Point m} {a : Axis m} {t : Bool}
    (h : coord a p < toLex (cut a t, 0)) :
    dom p (mark a t true) ∧ ¬dom (mark a t true) p := by
  refine ⟨⟨fun b => ?_, ?_⟩, fun he => h.not_ge (by simpa [coord] using he.1 a)⟩
  · by_cases hb : b = a
    · subst b; simpa [coord] using h.le
    · simpa only [coord, ite_eq_right hb, ite_true] using (coord_bounds p b).2
  · cases p <;> simp [gap]

private theorem from_mark {p : Point m} {a : Axis m} {t : Bool}
    (h : toLex (cut a t, 1) < coord a p) :
    dom (mark a t false) p ∧ ¬dom p (mark a t false) := by
  refine ⟨⟨fun b => ?_, ?_⟩, fun he => h.not_ge (by simpa [coord] using he.1 a)⟩
  · by_cases hb : b = a
    · subst b; simpa [coord] using h.le
    · simpa [coord, hb] using (coord_bounds p b).1
  · cases p <;> simp [gap]

private theorem mark_gap (a : Axis m) (t : Bool) : ¬dom (mark a t false) (mark a t true) := by
  intro h
  simpa [coord, Prod.Lex.le_iff] using h.1 a

private theorem mark_cross {a b : Axis m} (t s : Bool) (hab : a ≠ b) :
    dom (mark a t false) (mark b s true) ∧ ¬dom (mark b s true) (mark a t false) := by
  apply to_mark
  simp [coord, hab.symm, slot, Prod.Lex.lt_iff]
  cases b <;> cases s <;> simp [cut]

private structure Labelled (m : ℕ) (es : Edges) extends Witness m es where
  labelled : ∀ a t, val a (mark a t true) ≤ val a (mark a t false)

private theorem relabel {es : Edges} (W : Witness m es) : Nonempty (Labelled m es) := by
  have h (a : Axis m) := W.rev (mark_mem es a false false) (mark_mem es a false true)
    (mark_gap a false)
  choose j hj using h
  have excl (a b : Axis m) (t : Bool)
      (hr : W.val (j b) (mark a t true) ≤ W.val (j b) (mark a t false)) : a = b := by
    by_contra hn
    have h1 := (mark_cross t false hn).elim
      (fun h h' => W.mono (mark_mem ..) (mark_mem ..) h h' (j b))
    have h2 := (mark_cross false t (Ne.symm hn)).elim
      (fun h h' => W.mono (mark_mem ..) (mark_mem ..) h h' (j b))
    exact (lt_asymm (lt_of_le_of_lt hr h1) (lt_of_le_of_lt (hj b) h2))
  have inj : Function.Injective j := fun a b he => excl a b false (he ▸ hj a)
  have sur := Finite.surjective_of_injective inj
  refine ⟨⟨⟨fun a => W.val (j a), fun hp hq h h' a => W.mono hp hq h h' (j a), ?_⟩, ?_⟩⟩
  · intro p q hp hq h'
    obtain ⟨i, hi⟩ := W.rev hp hq h'
    obtain ⟨a, rfl⟩ := sur i
    exact ⟨a, hi⟩
  · intro a t
    obtain ⟨i,hi⟩ := W.rev (mark_mem es a t false) (mark_mem es a t true) (mark_gap a t)
    obtain ⟨b,rfl⟩ := sur i
    exact (excl a b t hi).symm ▸ hi

variable {es : Edges}

private theorem Labelled.forced (W : Labelled m es) {p q : Point m} (hp : p ∈ points m es)
    (hq : q ∈ points m es) (a : Axis m) (t : Bool) (h₁ : coord a p < toLex (cut a t, 0))
    (h₂ : toLex (cut a t, 1) < coord a q) : W.val a p < W.val a q := by
  obtain ⟨ha, ha'⟩ := to_mark h₁
  obtain ⟨hb, hb'⟩ := from_mark h₂
  exact lt_trans (W.mono hp (mark_mem ..) ha ha' a)
    (lt_of_le_of_lt (W.labelled a t) (W.mono (mark_mem ..) hq hb hb' a))

/-! ### Site choices and incompatible wire reversals -/

private def Chosen (W : Labelled m es) (s : Site) (d : Dir) : Prop :=
  W.val (.inl d) (core s probe) ≤ W.val (.inl d) (core s (arm (step s.1 d)))

private theorem addr_above (p : Pin) : toLex (3, 1) < addr p := by
  rcases p with ⟨b,v⟩|⟨c,v⟩
  · cases b <;> simp [addr, Prod.Lex.lt_iff]
  · simp [addr, Prod.Lex.lt_iff]; omega

private theorem arm_le (s : Site) (i : Dir) :
    dom (m := m) (core s (arm i)) (core s cap) ∧ ¬dom (m := m) (core s cap) (core s (arm i)) := by
  refine ⟨⟨?_, by simp [gap]⟩, fun h => (addr_lo (.inl s)).not_ge ?_⟩
  · rintro (d|d)
    · change base s (arm i) d ≤ base s cap d
      by_cases he : i = d <;> simp [base, he, (addr_lo (.inl s)).le]
    · exact (by decide : slot 2 ≤ slot 6)
  · simpa [coord, base] using h.1 (.inl i)

private theorem Labelled.choose (W : Labelled m es) {s : Site}
    (hs : ∀ r, core s r ∈ points m es) : ∃ d, Chosen W s d := by
  obtain ⟨k,hk⟩ := W.rev (hs probe) (hs cap) (fun h => h.2 (by simp [gap]))
  cases k with
  | inr k =>
    exact ((W.forced (hs probe) (hs cap) (.inr k) true (show slot 4 < slot 5 by decide)
      (show toLex (5,1) < slot 6 by decide)).not_ge hk).elim
  | inl k =>
    let d := step s.1 k
    let i := step s.1 d
    obtain ⟨a,ha⟩ := W.rev (hs (arm i)) (hs probe) (fun h => h.2 (by simp [gap]))
    cases a with
    | inr a =>
      exact ((W.forced (hs (arm i)) (hs probe) (.inr a) false
        (show slot 2 < slot 3 by decide) (show toLex (3,1) < slot 4 by decide)).not_ge ha).elim
    | inl a =>
      have tr (b : Bool) (k a : Dir) :
          a = k ∨ a = step b k ∨ a = step b (step b k) := by revert b k a; decide
      rcases tr s.1 k a with h|h|h
      · subst a
        have hl := W.mono (hs (arm i)) (hs cap) (arm_le s i).1 (arm_le s i).2 (.inl k)
        exact (hl.not_ge (le_trans hk ha)).elim
      · exact ⟨a, by rw [h] at ha ⊢; exact ha⟩
      · change a = i at h
        subst a
        exact ((W.forced (hs (arm i)) (hs probe) (.inl i) false
          (by simp [coord, base, cut, slot, Prod.Lex.lt_iff])
          (by simpa [coord, base, cut] using addr_above (.inl s))).not_ge ha).elim

private def Present (m : ℕ) (es : Edges) (i : Dir) (u v : Pin) : Prop :=
  ∀ b, wire i u v b ∈ points m es

private def Flip (W : Labelled m es) (i : Dir) (u v : Pin) (d : Dir) : Prop :=
  W.val (.inl d) (wire i u v true) ≤ W.val (.inl d) (wire i u v false)

private theorem Labelled.flip (W : Labelled m es) {i : Dir} {u v : Pin}
    (h : Present m es i u v) : Flip W i u v i ∨ Flip W i u v (nextD i) := by
  obtain ⟨a,ha⟩ := W.rev (h false) (h true) (fun h => h.2 (by simp [gap]))
  cases a with
  | inr a =>
    exact ((W.forced (h false) (h true) (.inr a) false (show slot 1 < slot 3 by decide)
      (show toLex (3,1) < slot 9 by decide)).not_ge ha).elim
  | inl a =>
    rcases dirs i a with he|he|he
    · exact .inl (by rw [he] at ha; exact ha)
    · exact .inr (by rw [he] at ha; exact ha)
    · subst a
      have hl := W.forced (h false) (h true) (.inl (prevD i)) false
        (by simp [coord, beam, cut, slot, Prod.Lex.lt_iff])
        (by simp [coord, beam, cut, slot, Prod.Lex.lt_iff])
      exact (hl.not_ge ha).elim

private theorem Labelled.turn (W : Labelled m es) {i : Dir} {u v w : Pin}
    (h : Present m es i u v) (h' : Present m es (nextD i) v w)
    (hf : Flip W i u v (nextD i)) : Flip W (nextD i) v w (prevD i) := by
  have h₁ : dom (m := m) (wire i u v false) (wire (nextD i) v w true) ∧
      ¬dom (m := m) (wire (nextD i) v w true) (wire i u v false) := by
    refine ⟨⟨?_, by simp [gap]⟩, fun hh => (addr_top u).not_ge ?_⟩
    · rintro (a|a)
      · rcases dirs i a with ha|ha|ha <;> subst a <;>
          simp [coord, beam, (addr_top u).le, (addr_bot w).le]
      · exact (by decide : slot 1 ≤ slot 9)
    · simpa [coord, beam] using hh.1 (.inl i)
  have h₂ : dom (m := m) (wire (nextD i) v w false) (wire i u v true) ∧
      ¬dom (m := m) (wire i u v true) (wire (nextD i) v w false) := by
    refine ⟨⟨?_, by simp [gap]⟩, fun hh => (addr_bot u).not_ge ?_⟩
    · rintro (a|a)
      · rcases dirs i a with ha|ha|ha <;> subst a <;>
          simp [coord, beam, (addr_bot u).le, (addr_top w).le]
      · exact (by decide : slot 1 ≤ slot 9)
    · simpa [coord, beam] using hh.1 (.inl i)
  rcases W.flip h' with hr|hr
  · have ha := W.mono (h false) (h' true) h₁.1 h₁.2 (.inl (nextD i))
    have hb := W.mono (h' false) (h true) h₂.1 h₂.2 (.inl (nextD i))
    exact (lt_asymm (lt_of_le_of_lt hf ha) (lt_of_le_of_lt hr hb)).elim
  · simpa only [nn] using hr

private theorem Labelled.block (W : Labelled m es) {s : Site} {d i : Dir} {u v : Pin}
    (hs : ∀ r, core s r ∈ points m es) (h : Present m es i u v)
    (hc : Chosen W s d)
    (hx : slot 2 < beam i u v true (step s.1 d))
    (hb : ∀ a, beam i u v false a ≤ addr (.inl s))
    (ht : ∀ a, a ≠ step s.1 d → addr (.inl s) ≤ beam i u v true a) :
    ¬Flip W i u v d := by
  have hlt : slot 1 < addr (.inl s) := addr_bot _
  have h₁ : dom (m := m) (wire i u v false) (core s probe) := by
    refine ⟨?_, by simp [gap]⟩
    rintro (a|a)
    · simpa [coord, base] using hb a
    · exact (by decide : slot 1 ≤ slot 4)
  have h₂ : dom (m := m) (core s (arm (step s.1 d))) (wire i u v true) := by
    refine ⟨?_, by simp [gap]⟩
    rintro (a|a)
    · by_cases he : a = step s.1 d
      · subst a; simpa [coord, base] using hx.le
      · simpa [coord, base, Ne.symm he] using ht a he
    · exact (by decide : slot 2 ≤ slot 9)
  have h₃ : ¬dom (m := m) (core s probe) (wire i u v false) := by
    intro h'
    exact hlt.not_ge (by simpa [coord, base, beam] using h'.1 (.inl (prevD i)))
  have h₄ : ¬dom (m := m) (wire i u v true) (core s (arm (step s.1 d))) := by
    intro h'
    apply (base_bounds s (arm (step s.1 d)) (prevD i)).2.not_ge
    simpa [coord, beam] using h'.1 (.inl (prevD i))
  have h₅ := W.mono (h false) (hs probe) h₁ h₃ (.inl d)
  have h₆ := W.mono (hs _) (h true) h₂ h₄ (.inl d)
  exact (lt_trans h₅ (lt_of_le_of_lt hc h₆)).not_ge

private structure AtVertex (m : ℕ) (es : Edges) (v : ℕ) : Prop where
  site : ∀ b r, core (b,v) r ∈ points m es
  start : ∀ c, Present m es c (port false v) (relay v c)
  cycle : ∀ c d, Present m es d (relay v c) (relay v c)
  sync : ∀ c d, c ≠ d → Present m es (prevD d) (relay v c) (port true v)

private theorem at_vertex (v : ℕ) (h : sites (m := m) v ⊆ points m es)
    (h' : localLinks v ⊆ points m es) : AtVertex m es v := by
  have hl (a : Dir) (d : Dir) (p : Point m)
      (hp : p ∈ link (prevD d) (relay v a) (relay v a) ++
        if a = d then [] else link (prevD d) (relay v a) (port true v)) : p ∈ points m es :=
    h' (List.mem_flatMap.mpr ⟨a, tones_all a,
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, tones_all d, hp⟩)⟩)
  constructor
  · intro b r
    apply h
    apply List.mem_flatMap.mpr
    refine ⟨b, by cases b <;> simp, ?_⟩
    cases r <;> simp [tones_all]
  · intro c b
    apply h'
    exact List.mem_flatMap.mpr ⟨c, tones_all c, List.mem_append_left _ (by cases b <;> simp [link])⟩
  · intro c d b
    apply hl c (nextD d)
    exact List.mem_append_left _ (by cases b <;> simp [link])
  · intro c d hcd b
    apply hl c d
    exact List.mem_append_right _ (by cases b <;> simp [hcd, link])

private theorem edge_access {v w : ℕ} (h : (v, w) ∈ es) (m : ℕ) :
    AtVertex m es v ∧ AtVertex m es w ∧
      ∀ c, Present m es (prevD c) (relay v c) (port true w) := by
  have ha : edgeBlock (m := m) (v,w) ⊆ points m es :=
    fun _ hp => List.mem_append_right _ (List.mem_flatMap.mpr ⟨(v,w),h,hp⟩)
  simp only [edgeBlock] at ha
  refine ⟨at_vertex _ ?_ ?_, at_vertex _ ?_ ?_, ?_⟩
  · intro p hp; apply ha; simp [hp]
  · intro p hp; apply ha; simp [hp]
  · intro p hp; apply ha; simp [hp]
  · intro p hp; apply ha; simp [hp]
  · intro c b
    apply ha
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨c, tones_all c, by cases b <;> simp [link]⟩)

private theorem Labelled.exclude (W : Labelled m es) {v w : ℕ} {c d : Dir}
    (av : AtVertex m es v) (aw : AtVertex m es w)
    (hc : Chosen W (false, v) c) (hd : Chosen W (true, w) d)
    (h : Present m es (prevD d) (relay v c) (port true w)) : False := by
  have hx := relay_lt (c,v) (false,v)
  have hy := relay_lt (c,v) (true,w)
  have h0 : Flip W c (port false v) (relay v c) (nextD c) := by
    refine (W.flip (av.start c)).resolve_left (W.block (av.site false) (av.start c) hc ?_ ?_ ?_)
    · simpa [step, beam] using addr_lo (relay v c)
    · intro a
      rcases dirs c a with he|he|he <;> subst a <;>
        simp [beam, port, relay, hx.le, (addr_bot (.inl (false, v))).le]
    · intro a hn
      rcases dirs c a with he|he|he <;> subst a <;>
        simp [beam, step, port, (addr_top (.inl (false, v))).le] at hn ⊢
  have h1 := W.turn (av.start c) (av.cycle c (nextD c)) h0
  have h2 := W.turn (av.cycle c (nextD c)) (av.cycle c (nextD (nextD c))) (by simpa using h1)
  have h3 := W.turn (av.cycle c (prevD c)) (av.cycle c (nextD (prevD c))) (by simpa using h2)
  have hall (a : Dir) : Flip W a (relay v c) (relay v c) (nextD a) := by
    rcases dirs c a with he|he|he <;> subst a
    · simpa using h3
    · simpa using h1
    · simpa using h2
  have hr : Flip W (prevD d) (relay v c) (port true w) d := by
    have ht := W.turn (av.cycle c (nextD d)) (w := port true w) (by simpa using h) (hall _)
    simpa using ht
  refine W.block (aw.site true) h hd ?_ ?_ ?_ hr
  · simpa [step, beam] using addr_lo (relay v c)
  · intro a
    rcases dirs d a with he|he|he <;> subst a <;>
      simp [beam, port, relay, hy.le, (addr_bot (.inl (true, w))).le]
  · intro a hn
    rcases dirs d a with he|he|he <;> subst a <;>
      simp [beam, step, port, (addr_top (.inl (true, w))).le] at hn ⊢

private theorem Labelled.proper (W : Labelled m es) : ∃ f, Proper es f := by
  classical
  have pick (b : Bool) (v : ℕ) : ∃ c, AtVertex m es v → Chosen W (b,v) c := by
    by_cases h : AtVertex m es v
    · obtain ⟨d,hd⟩ := W.choose (h.site b)
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using pick
  refine ⟨f false, ?_⟩
  rintro ⟨v,w⟩ he heq
  obtain ⟨a,b,h⟩ := edge_access he m
  have eq : f false w = f true w := by
    by_contra hn
    exact W.exclude b b (hf false w b) (hf true w b) (b.sync _ _ hn)
  change f false v = f false w at heq
  exact W.exclude a b (hf false v a) (show Chosen W (true,w) (f false v) by
    rw [heq, eq]; exact hf true w b) (h _)

/-! ### Linear orders on the indices of a finite point list -/

private theorem ordered_perm {n : ℕ} {α : Type} [LinearOrder α] (f : Fin n → α)
    (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, σ i < σ j ↔ f i < f j := by
  classical
  let s (i : Fin n) := Finset.univ.filter fun j => f j < f i
  have hlt (i : Fin n) : (s i).card < n := by
    simpa using Finset.card_lt_univ_of_notMem (s := s i) (x := i) (by simp [s])
  let g (i : Fin n) : Fin n := ⟨_, hlt i⟩
  have hg (i j : Fin n) (h : f i < f j) : g i < g j := by
    change (s i).card < (s j).card
    apply Finset.card_lt_card
    constructor
    · intro k hk
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_trans hk h
    · intro hsub
      have := hsub (show i ∈ s j by simp [s, h])
      simp [s] at this
  have ge (i j : Fin n) (h : g i < g j) : f i < f j := by
    rcases lt_trichotomy (f i) (f j) with hl|he|hl
    · exact hl
    · exact (h.ne (congrArg g (hf he))).elim
    · exact (h.not_ge (hg j i hl).le).elim
  have inj : Function.Injective g := by
    intro i j he
    apply hf
    exact le_antisymm (le_of_not_gt (fun h => (hg _ _ h).ne he.symm))
      (le_of_not_gt (fun h => (hg _ _ h).ne he))
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,rfl⟩),
    fun i j => ⟨ge i j, hg i j⟩⟩

private theorem perm_family {n k : ℕ} (hk : 0 < k) {α : Type} [LinearOrder α]
    (g : Fin k → Fin n → α) : ∃ σ : Fin k → Equiv.Perm (Fin n), ∀ i j,
      ((∀ a, g a i ≤ g a j) ∧ (¬ (∀ a, g a j ≤ g a i) ∨ i < j)) ↔
      ∀ a, σ a i < σ a j := by
  classical
  let s (i : Fin n) := Finset.univ.filter fun j => ∀ a, g a j ≤ g a i
  let b (i : Fin n) := toLex ((s i).card, i)
  let key (a : Fin k) (i : Fin n) := toLex (g a i, b i)
  have hinj (a : Fin k) : Function.Injective (key a) := by
    intro i j he
    simp only [key, b, toLex_inj, Prod.mk.injEq] at he
    exact he.2.2
  choose σ hσ using fun a => ordered_perm (key a) (hinj a)
  refine ⟨σ, fun i j => ?_⟩
  simp only [hσ, key, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro ⟨h, ht⟩ a
    have sub : s i ⊆ s j := by
      intro u hu
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact fun d => le_trans (hu d) (h d)
    have hb : b i < b j := by
      apply Prod.Lex.lt_iff.mpr
      rcases ht with ht|ht
      · have hss : s i ⊂ s j := by
          refine ⟨sub, fun h' => ht ?_⟩
          have := h' (show j ∈ s j by simp [s])
          simpa [s] using this
        exact .inl (Finset.card_lt_card hss)
      · exact (Finset.card_le_card sub).lt_or_eq.imp id (fun he => ⟨he,ht⟩)
    exact (h a).lt_or_eq.imp id (fun he => ⟨he,hb⟩)
  · intro h
    have hle (a : Fin k) := (h a).imp_right And.left
    refine ⟨fun a => le_of_lt_or_eq (hle a), or_iff_not_imp_left.mpr ?_⟩
    intro h'
    have hr := not_not.mp h'
    have eq (a : Fin k) := le_antisymm (le_of_lt_or_eq (hle a)) (hr a)
    have hs : s i = s j := by simp [s, eq]
    have hb := ((h ⟨0,hk⟩).resolve_left (eq _).not_lt).2
    simpa [b, hs, Prod.Lex.toLex_lt_toLex] using hb

open Classical in
private def entry (x y : Point m × ℕ) : Bool :=
  decide (dom x.1 y.1 ∧ (¬dom y.1 x.1 ∨ x.2 < y.2))

private def matrix (m : ℕ) (es : Edges) : List (List Bool) :=
  (points m es).zipIdx.map fun x => (points m es).zipIdx.map (entry x)

private theorem matrix_len (m : ℕ) (es : Edges) : (matrix m es).length = (points m es).length :=
  by simp [matrix]

private theorem matrix_bound (m : ℕ) (es : Edges) : 3 + m ≤ (matrix m es).length := by
  have hl (l : List (Axis m)) : l.length ≤ (l.flatMap fun a =>
      [mark a false false, mark a false true, mark a true false, mark a true true]).length := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.length_cons, List.flatMap_cons, List.length_append,
        List.length_nil]; omega
  have := hl (Finset.univ.toList : List (Axis m))
  simp only [Finset.length_toList, Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
  rw [matrix_len, points, List.length_append]
  exact le_trans this (Nat.le_add_right _ _)

private abbrev Ix (m : ℕ) (es : Edges) := Fin (matrix m es).length

private def pointAt (i : Ix m es) : Point m := (points m es)[i.val]'(by
  rw [← matrix_len]; exact i.isLt)

private theorem at_mem (i : Ix m es) : pointAt i ∈ points m es := List.getElem_mem _

open PartialOrderDimension (Arc PartialOrderDimensionFeasible)

private theorem arc_iff (i j : Ix m es) : Arc (matrix m es, 3 + m) i j ↔
    dom (pointAt i) (pointAt j) ∧ (¬dom (pointAt j) (pointAt i) ∨ i < j) := by
  have hi : i.val < (matrix m es).length := i.isLt
  have hj : j.val < (points m es).zipIdx.length := by simpa [matrix] using j.isLt
  change ((matrix m es).getD i.val []).getD j.val false = true ↔ _
  rw [List.getD_eq_getElem _ _ hi]
  simp only [matrix, List.getElem_map]
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, entry, decide_eq_true_eq,
    pointAt, Fin.lt_def]

private def numbering (m : ℕ) : Axis m ≃ Fin (3 + m) :=
  Fintype.equivFinOfCardEq (by simp [Axis, Dir])

private theorem feasible {f : ℕ → Dir} (hf : Proper es f) (m : ℕ) :
    WellFormed (3 + m) (matrix m es) ∧ PartialOrderDimensionFeasible (matrix m es, 3 + m) := by
  let g (a : Fin (3 + m)) (i : Ix m es) := rank f ((numbering m).symm a) (pointAt i)
  have hr (i j : Ix m es) : dom (pointAt i) (pointAt j) ↔ ∀ a, g a i ≤ g a j := by
    rw [rank_dom (valid_all hf _ (at_mem i)) (valid_all hf _ (at_mem j))]
    exact (numbering m).symm.surjective.forall
  obtain ⟨σ,hσ⟩ := perm_family (by omega : 0 < 3 + m) g
  have ha (i j : Ix m es) : Arc (matrix m es, 3 + m) i j ↔ ∀ a, σ a i < σ a j := by
    rw [arc_iff, hr, hr, hσ]
  refine ⟨⟨?_, ?_, ?_, by simp, le_trans (matrix_bound m es) (Nat.le_self_pow (by decide) _)⟩,
    ⟨3 + m, le_rfl, σ, ha⟩⟩
  · intro row h
    simp only [matrix, List.mem_map] at h
    obtain ⟨x,-,rfl⟩ := h
    simp [matrix]
  · have path {i j : Ix m es} (h : Relation.TransGen (Arc (matrix m es, 3 + m)) i j) :
        σ 0 i < σ 0 j := by
      induction h with
      | single h => exact (ha _ _).mp h 0
      | tail _ h ih => exact lt_trans ih ((ha _ _).mp h 0)
    exact fun i hi => (lt_irrefl _ (path hi))
  · exact fun i j k hij hjk => (ha i k).mpr fun a =>
      lt_trans ((ha i j).mp hij a) ((ha j k).mp hjk a)

private theorem of_feasible (h : PartialOrderDimensionFeasible (matrix m es, 3 + m)) :
    ∃ f, Proper es f := by
  classical
  obtain ⟨k,hk,σ,hσ⟩ := h
  have ex (p : Point m) (hp : p ∈ points m es) : ∃ i : Ix m es, pointAt i = p := by
    obtain ⟨i,hlt,he⟩ := List.mem_iff_getElem.mp hp
    exact ⟨⟨i, by rw [matrix_len]; exact hlt⟩, he⟩
  choose idx hi using ex
  have hk' : 0 < k := by
    let i : Ix m es := ⟨0, lt_of_lt_of_le (by omega) (matrix_bound m es)⟩
    by_contra! h'
    have hi' := (arc_iff i i).mp ((hσ i i).mpr (fun a => by have := a.isLt; omega))
    exact hi'.2.elim (fun h => h hi'.1) (lt_irrefl i)
  let _ : Nonempty (Fin k) := ⟨⟨0, hk'⟩⟩
  let e := Fin.castLE (show k ≤ 3 + m from hk)
  let j (a : Axis m) := Function.invFun e (numbering m a)
  have hj : Function.Surjective j := fun a => ⟨(numbering m).symm (e a), by
    simp only [j, Equiv.apply_symm_apply]
    exact Function.leftInverse_invFun (Fin.castLE_injective _) a⟩
  let val (a : Axis m) (p : Point m) := if hp : p ∈ points m es then
    (σ (j a) (idx p hp)).val else 0
  suffices hw : Nonempty (Witness m es) by exact (relabel hw.some).some.proper
  refine ⟨⟨val, ?_, ?_⟩⟩
  · intro p q hp hq hl hn a
    have ha := (arc_iff (idx p hp) (idx q hq)).mpr (by rw [hi, hi]; exact ⟨hl,.inl hn⟩)
    simpa only [val, dite_eq_left hp, dite_eq_left hq, Fin.lt_def] using (hσ _ _).mp ha (j a)
  · intro p q hp hq hn
    have ha : ¬∀ a, σ a (idx p hp) < σ a (idx q hq) := by
      intro he
      have hd := ((arc_iff _ _).mp ((hσ _ _).mpr he)).1
      rw [hi,hi] at hd
      exact hn hd
    obtain ⟨a,he⟩ := not_forall.mp ha
    obtain ⟨b,rfl⟩ := hj a
    refine ⟨b, ?_⟩
    simpa only [val, dite_eq_left hp, dite_eq_left hq, Fin.le_def] using le_of_not_gt he

/-! ### Polynomial-time encoding of the matrix -/

open Cslib.Complexity.PolynomialEncoding

private abbrev Pair := ℕ × ℕ
private abbrev Stamp := ℕ × Pair × Pair
private abbrev Code := ℕ × Stamp × List (ℕ × Pair)

private def kind : Point m → ℕ
  | .core _ r => if r = probe then 1 else 2
  | .wire _ _ _ b => if b then 4 else 3
  | .mark .. => 0

private def stamp : Point m → Stamp
  | .core s _ => (0, ofLex (addr (.inl s)), (0,0))
  | .wire i u v _ => (i.val, ofLex (addr u), ofLex (addr v))
  | .mark .. => (0,(0,0),(0,0))

private def pack (p : Point m) : Code :=
  (kind p, stamp p, (Finset.univ : Finset (Axis m)).toList.map fun a =>
    ((numbering m a).val, ofLex (coord a p)))

private def badCode (x y : Code) : Prop :=
  x.2.1 = y.2.1 ∧ ((x.1 = 1 ∧ y.1 = 2) ∨ (x.1 = 2 ∧ y.1 = 1) ∨ (x.1 = 3 ∧ y.1 = 4))

private def below (x y : Code) : Prop :=
  (∀ a ∈ x.2.2, ∀ b ∈ y.2.2, a.1 = b.1 → toLex a.2 ≤ toLex b.2) ∧ ¬badCode x y

private theorem addr_eq (u v : Pin) : addr u = addr v ↔ u = v := addr_inj.eq_iff

private theorem bad_pack (p q : Point m) : badCode (pack p) (pack q) ↔ gap p q := by
  cases p with
  | core s r =>
    cases q with
    | core t z => cases r <;> cases z <;> simp [badCode, pack, stamp, kind, gap, addr_eq]
    | wire i u v b =>
      cases b <;> simp [badCode, pack, stamp, kind, gap]; split <;> simp
    | mark => simp [badCode, pack, kind, gap]
  | wire i u v b =>
    cases q with
    | core s r => cases b <;> cases r <;> simp [badCode, pack, kind, gap]
    | wire j x y c => cases b <;> cases c <;>
        simp [badCode, pack, stamp, kind, gap, addr_eq, Fin.ext_iff]
    | mark => cases b <;> simp [badCode, pack, kind, gap]
  | mark => cases q <;> simp [badCode, pack, kind, gap]

private theorem below_pack (p q : Point m) : below (pack p) (pack q) ↔ dom p q := by
  unfold below dom
  rw [bad_pack]
  apply and_congr_left'
  constructor
  · intro h a
    have hm (r : Point m) : ((numbering m a).val, ofLex (coord a r)) ∈ (pack r).2.2 :=
      List.mem_map.mpr ⟨a, by simp, rfl⟩
    exact h _ (hm p) _ (hm q) rfl
  · intro h x hx y hy he
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hy
    have he' : a = b := (numbering m).injective (Fin.ext he)
    subst b
    exact h a

section Raw

variable {α β : Type} [MetaMathlibExt.BitstringEncoding α] [MetaMathlibExt.BitstringEncoding β]

open Classical in
private def Fast (P : α → Prop) : Prop := PolyRaw fun a => decide (P a)

open Classical in
private theorem fast_congr {P : α → Prop} {f : α → Bool} (hf : PolyRaw f)
    (e : ∀ a, f a = true ↔ P a) : Fast P :=
  hf.congr (fun a => Bool.eq_iff_iff.mpr (by simpa using e a))

open Classical in
private theorem Fast.bin {P Q : α → Prop} (hp : Fast P) (hq : Fast Q)
    (g : Bool → Bool → Bool) {R : α → Prop}
    (h : ∀ a, g (decide (P a)) (decide (Q a)) = true ↔ R a) :
    Fast R := fast_congr (PolyRaw.boolOp g hp hq) h

private theorem Fast.conj {P Q : α → Prop} (hp : Fast P) (hq : Fast Q) :
    Fast (fun a => P a ∧ Q a) := hp.bin hq (· && ·) (by simp)

private theorem Fast.disj {P Q : α → Prop} (hp : Fast P) (hq : Fast Q) :
    Fast (fun a => P a ∨ Q a) := hp.bin hq (· || ·) (by simp)

private theorem Fast.neg {P : α → Prop} (hp : Fast P) : Fast (fun a => ¬P a) :=
  hp.bin hp (fun x _ => !x) (by simp)

private theorem Fast.imp {P Q : α → Prop} (hp : Fast P) (hq : Fast Q) :
    Fast (fun a => P a → Q a) := hp.bin hq (fun x y => !x || y) (by simp [imp_iff_not_or])

private theorem fast_eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Fast (fun x => f x = g x) := fast_congr ((hf.pair hg).comp PolyRaw.natEq) (by simp)

private theorem fast_lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Fast (fun x => f x < g x) := fast_congr ((hf.pair hg).comp PolyRaw.natLt) (by simp)

private theorem fast_pair {f g : α → Pair} (hf : PolyRaw f) (hg : PolyRaw g) :
    Fast (fun x => f x = g x) := by
  simp only [Prod.ext_iff]
  exact (fast_eq (hf.comp .fst) (hg.comp .fst)).conj (fast_eq (hf.comp .snd) (hg.comp .snd))

private theorem fast_slot {f g : α → Pair} (hf : PolyRaw f) (hg : PolyRaw g) :
    Fast (fun x => toLex (f x) ≤ toLex (g x)) := by
  simp only [Prod.Lex.toLex_le_toLex]
  simp only [← not_lt]
  exact (fast_lt (hf.comp .fst) (hg.comp .fst)).disj
    ((fast_eq (hf.comp .fst) (hg.comp .fst)).conj (fast_lt (hg.comp .snd) (hf.comp .snd)).neg)

private theorem fast_all {l : α → List β} (hl : PolyRaw l) (P : α → β → Prop)
    (hp : Fast (fun x : α × β => P x.1 x.2)) : Fast (fun x => ∀ y ∈ l x, P x y) := by
  classical
  let f (a : α) (b : β) := if decide (P a b) then ([] : List Bool) else [true]
  have h : PolyRaw (fun a => (l a).flatMap (f a)) :=
    PolyRaw.listFlatMap hl (PolyRaw.ite hp .nil (.const [true]))
  apply fast_congr (((h.comp .length).pair (.const 0)).comp .natEq)
  intro a
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  simp [f]

private theorem fast_below {f g : α → Code} (hf : PolyRaw f) (hg : PolyRaw g) :
    Fast (fun x => below (f x) (g x)) := by
  apply Fast.conj
  · refine fast_all ((hf.comp .snd).comp .snd) (fun x a =>
      ∀ b ∈ (g x).2.2, a.1 = b.1 → toLex a.2 ≤ toLex b.2) ?_
    refine fast_all (PolyRaw.fst.comp ((hg.comp .snd).comp .snd))
      (fun (x : α × ℕ × Pair) b => x.2.1 = b.1 → toLex x.2.2 ≤ toLex b.2) ?_
    exact (fast_eq ((PolyRaw.fst.comp .snd).comp .fst) (.comp .snd .fst)).imp
      (fast_slot ((PolyRaw.fst.comp .snd).comp .snd) (.comp .snd .snd))
  · apply Fast.neg
    apply Fast.conj
    · have hx := (hf.comp .snd).comp .fst
      have hy := (hg.comp .snd).comp .fst
      simp only [Prod.ext_iff (α := ℕ) (β := Pair × Pair), Prod.ext_iff (α := Pair) (β := Pair)]
      exact (fast_eq (hx.comp .fst) (hy.comp .fst)).conj
        ((fast_pair ((hx.comp .snd).comp .fst) ((hy.comp .snd).comp .fst)).conj
          (fast_pair ((hx.comp .snd).comp .snd) ((hy.comp .snd).comp .snd)))
    · exact ((fast_eq (hf.comp .fst) (.const 1)).conj (fast_eq (hg.comp .fst) (.const 2))).disj
        (((fast_eq (hf.comp .fst) (.const 2)).conj (fast_eq (hg.comp .fst) (.const 1))).disj
          ((fast_eq (hf.comp .fst) (.const 3)).conj (fast_eq (hg.comp .fst) (.const 4))))

private theorem fixed_map {ι : Type} (l : List ι) (g : α → ι → β)
    (h : ∀ i, PolyRaw (fun x => g x i)) : PolyRaw (fun x => l.map (g x)) := by
  induction l with
  | nil => exact .nil
  | cons i l ih => exact (h i).cons ih

private def Emits (g : α → List (Point m)) := PolyRaw fun x => (g x).map pack

private theorem fixed_flat {ι : Type} (l : List ι) (g : α → ι → List (Point m))
    (h : ∀ i, Emits (fun x => g x i)) : Emits (fun x => l.flatMap (g x)) := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    unfold Emits at *
    simp only [List.flatMap_cons, List.map_append]
    exact (h i).append ih

private theorem Emits.add {f g : α → List (Point m)} (hf : Emits f) (hg : Emits g) :
    Emits (fun x => f x ++ g x) := by
  simp only [Emits, List.map_append] at *
  exact hf.append hg

private theorem raw_core (m : ℕ) {f : α → ℕ} (hf : PolyRaw f) (b : Bool) (r : Role) :
    PolyRaw (fun x => pack (m := m) (core (b,f x) r)) := by
  have ha : PolyRaw (fun x => ofLex (addr (.inl (b,f x)))) :=
    (.pair (.const (if b then 8 else 7)) hf)
  refine PolyRaw.pair (.const (if r = probe then 1 else 2))
    (.pair (.pair (.const 0) (.pair ha (.const (0,0)))) ?_)
  apply fixed_map
  intro a
  refine PolyRaw.pair (.const _) ?_
  cases a with
  | inl d =>
    by_cases h : r = arm d
    · simp only [coord, Sum.elim_inl, base, ite_eq_left h]; exact .const _
    · simp only [coord, Sum.elim_inl, base, ite_eq_right h]; exact ha
  | inr => exact .const _

private theorem raw_wire (m : ℕ) {u v : α → Pin}
    (hu : PolyRaw (fun x => ofLex (addr (u x)))) (hv : PolyRaw (fun x => ofLex (addr (v x))))
    (i : Dir) (b : Bool) : PolyRaw (fun x => pack (m := m) (wire i (u x) (v x) b)) := by
  unfold pack
  refine PolyRaw.pair (.const (if b then 4 else 3))
    (.pair (.pair (.const i.val) (.pair hu hv)) ?_)
  apply fixed_map
  intro a
  refine PolyRaw.pair (.const _) ?_
  cases a with
  | inl d =>
    simp only [coord, Sum.elim_inl, beam]
    split_ifs <;> first | exact hu | exact hv | exact .const _
  | inr => exact .const _

private theorem raw_link (m : ℕ) (i : Dir) (u v : α → Pin)
    (hu : PolyRaw (fun x => ofLex (addr (u x)))) (hv : PolyRaw (fun x => ofLex (addr (v x)))) :
    Emits (m := m) (fun x => link i (u x) (v x)) :=
  (raw_wire m hu hv i false).cons ((raw_wire m hu hv i true).singleton)

private theorem raw_sites (m : ℕ) {f : α → ℕ} (hf : PolyRaw f) :
    Emits (m := m) (fun x => sites (f x)) := by
  unfold sites
  apply fixed_flat
  intro b
  simp only [Emits, List.map_cons, List.map_map, Function.comp_def]
  exact (raw_core m hf b cap).cons ((raw_core m hf b probe).cons
    (fixed_map tones (fun x c => pack (m := m) (core (b,f x) (arm c)))
      (fun c => raw_core m hf b (arm c))))

private theorem raw_local (m : ℕ) {f : α → ℕ} (hf : PolyRaw f) :
    Emits (m := m) (fun x => localLinks (f x)) := by
  unfold localLinks
  apply fixed_flat
  intro c
  apply Emits.add
  · exact raw_link m c (fun x => port false (f x)) (fun x => relay (f x) c)
      (.pair (.const 7) hf) (.pair (.const (4+c.val)) hf)
  apply fixed_flat
  intro d
  apply Emits.add
  · exact raw_link m (prevD d) (fun x => relay (f x) c) (fun x => relay (f x) c)
      (.pair (.const (4+c.val)) hf) (.pair (.const (4+c.val)) hf)
  by_cases h : c = d
  · simp only [ite_eq_left h]; exact .nil
  · simp only [ite_eq_right h]
    exact raw_link m (prevD d) (fun x => relay (f x) c) (fun x => port true (f x))
      (.pair (.const (4+c.val)) hf) (.pair (.const 8) hf)

private theorem raw_block (m : ℕ) : Emits (edgeBlock (m := m)) := by
  unfold edgeBlock
  apply Emits.add
  · exact (((raw_sites m .fst).add (raw_sites m .snd)).add
      (raw_local m .fst)).add (raw_local m .snd)
  apply fixed_flat
  intro c
  exact raw_link (α := Pair) m (prevD c) (fun x => relay x.1 c) (fun x => port true x.2)
    (.pair (.const (4+c.val)) .fst) (.pair (.const 8) .snd)

private theorem raw_points (m : ℕ) : PolyRaw (fun es => (points m es).map pack) := by
  simp only [points, List.map_append, List.map_flatMap]
  exact PolyRaw.append (.const _) (PolyRaw.listFlatMap (f := fun _ e => (edgeBlock e).map pack)
    .id (PolyRaw.snd.comp (raw_block m)))

open Classical in
private def codeEntry (x y : Code × ℕ) : Bool :=
  decide (below x.1 y.1 ∧ (¬below y.1 x.1 ∨ x.2 < y.2))

private theorem raw_entry {f g : α → Code × ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => codeEntry (f x) (g x)) := by
  have h := (fast_below (hf.comp .fst) (hg.comp .fst)).conj
    ((fast_below (hg.comp .fst) (hf.comp .fst)).neg.disj
      (fast_lt (hf.comp .snd) (hg.comp .snd)))
  unfold Fast at h
  apply h.congr
  intro x
  exact Bool.eq_iff_iff.mpr (by simp [codeEntry])

private theorem raw_matrix (m : ℕ) : PolyRaw (matrix m) := by
  let codes (es : Edges) := ((points m es).map pack).zipIdx
  have hc : PolyRaw codes := (raw_points m).comp .zipIdx
  have hm : PolyRaw (fun es => (codes es).map fun x => (codes es).map (codeEntry x)) := by
    refine PolyRaw.listMap (f := fun es x => (codes es).map (codeEntry x)) hc ?_
    refine PolyRaw.listMap (f := fun p : Edges × Code × ℕ => codeEntry p.2) (PolyRaw.fst.comp hc) ?_
    exact raw_entry (α := (Edges × Code × ℕ) × Code × ℕ) (f := fun p => p.1.2)
      (g := fun p => p.2) (PolyRaw.fst.comp PolyRaw.snd) .snd
  apply hm.congr
  intro l
  simp only [codes, matrix, List.zipIdx_map, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro x _
  apply List.map_congr_left
  intro y _
  apply Bool.eq_iff_iff.mpr
  simp only [entry, codeEntry, decide_eq_true_eq, below_pack, Prod.map_fst, Prod.map_snd, id_eq]

end Raw

/-! ### The reduction on bit strings -/

open FrameLoop
open GraphColoring (GraphColoringInstance)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private def convertGraph (m : ℕ) (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := GraphColoringInstance) x).elim [] fun i => matrix m i.2.1)

private theorem poly_convert (m : ℕ) : IsPolyTime (convertGraph m) := by
  have hc : PolyCanonical GraphColoringInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
  have hd : PolyDecodable GraphColoringInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hr : PolyRaw (fun i : GraphColoringInstance => matrix m i.2.1) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp (raw_matrix m)
  exact (PolyRaw.decodeElim hc hd hr []).comp polyEncode

private theorem convert_correct (m n : ℕ) (es : Edges)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = partialOrderDimensionFixedDec (3 + m)
      (convertGraph m (convF (encodeE n es))) := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have ht : ∀ e ∈ (target n es).2.1, e.1 < (target n es).1 ∧ e.2 < (target n es).1 ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨ha,hb,hc,-⟩ := (wellFormed_target hb').2 e he
    exact ⟨ha,hb,hc⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right hb', ← colorable_target_iff hb, convF_encodeE]
  change (edgeGraph (target n es).1 (target n es).2.1).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper ht]
  simp only [convertGraph, bitDecode_bitEncode, Option.elim_some, partialOrderDimensionFixedDec,
    decide_eq_true_eq]
  exact ⟨fun ⟨_,hf⟩ => feasible hf m, fun h => of_feasible h.2⟩

/-- **SAT reduces to PARTIAL ORDER DIMENSION (fixed $K \ge 3$).** For every fixed integer $K \ge 3$,
an instance is the order matrix of a partial order on $n$ elements with $K \le n^2$, and the
question is whether the order has dimension at most $K$; a bit string that does not encode such an
instance, for example an order with $n^2 < K$, is a no-instance. The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Yannakakis (1982), by a reduction from 3-colourability, as
recorded by Felsner, Mustaţă and Pergel (2017), §1; Garey and Johnson (1979), [OPEN7], for the
question. -/
public theorem satDec_polyManyOneRed_partialOrderDimensionFixed (K : ℕ) (_hK : 3 ≤ K) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (partialOrderDimensionFixedDec K) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le _hK
  refine ⟨convertGraph m ∘ convF ∘ reduceCol,
    (isPolyTime_reduceCol.comp isPolyTime_convF).comp (poly_convert m), fun x => ?_⟩
  obtain ⟨n,es,he,hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he]
  exact convert_correct m n es hb

end

end MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionFixed
