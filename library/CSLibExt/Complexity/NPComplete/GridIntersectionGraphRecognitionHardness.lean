/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GridIntersectionGraphRecognitionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to GRID INTERSECTION GRAPH RECOGNITION

Reduce from MONOTONE 3-SAT. A bit is the order of a pair of parallel segments. In each
literal slot, each variable passes its bit from the left pair of rows to the right pair
and to a pair of columns. The selected columns enter a clause from below, with their
labels exchanged according to the sign. Two turns bring the outside literals to the
middle slot, where a single short column enforces the disjunction.

The frame fixes which side of the middle line each row occupies. The long separators
between slots must occur in order, since successive ones are joined without crossing
any other separator. The proof of necessity uses only the required incidences and
nonincidences, not a prescribed embedding or a general-position assumption.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GridIntersectionGraphRecognition

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding

private abbrev Lit := ℕ × Bool
private abbrev Triple := Lit × Lit × Lit
private abbrev Formula := List Triple

private def sat (s : ℕ → Bool) (t : Triple) : Prop :=
  s t.1.1 = t.1.2 ∨ s t.2.1.1 = t.2.1.2 ∨ s t.2.2.1 = t.2.2.2

private def names (f : Formula) : List ℕ :=
  f.flatMap fun t => [t.1.1, t.2.1.1, t.2.2.1]

private inductive Row where
  | bar (k : Fin 9)
  | wire (j v : ℕ) (b : Bool)
  | test (i : ℕ) (t : Triple) (k : Fin 4)

private inductive Col where
  | bar (k : Fin 8)
  | sep (j : ℕ) (k : Fin 3)
  | tap (j v : ℕ) (k : Fin 4)
  | aux (i : ℕ) (t : Triple)

private def hasRow (f : Formula) : Row → Prop
  | .bar _ => True
  | .wire j v _ => j ≤ 3 * f.length ∧ v ∈ names f
  | .test i t _ => f[i]? = some t

private def hasCol (f : Formula) : Col → Prop
  | .bar _ => True
  | .sep j _ => j ≤ 3 * f.length
  | .tap j v _ => j < 3 * f.length ∧ v ∈ names f
  | .aux i t => f[i]? = some t

-- The first four rows and columns form a complete bipartite graph minus a matching.
-- The next two on each side fix which two missing intersections are horizontal misses.
private def frame : Fin 9 → Fin 8 → Bool :=
  ![![false,true,true,true,true,false,true,false],
    ![true,false,true,true,false,true,false,true],
    ![true,true,false,true,false,false,true,false],
    ![true,true,true,false,true,true,true,false],
    ![false,true,true,true,false,true,true,false],
    ![true,false,true,true,true,false,false,false],
    ![true,true,false,true,false,false,false,true],
    ![true,true,true,false,false,false,false,true],
    ![true,true,true,true,false,false,false,false]]

private def fork (right b : Bool) (k : Fin 4) : Bool :=
  if right then if b then k == 0 || k == 2 else k == 1 || k == 3
  else if b then k != 3 else k != 2

-- The two incoming columns are numbered 0 and 1. The auxiliary column hits rows 1 and 2.
private def gate (r : Fin 4) (b : Bool) : Bool := r == 2 || r == 3 || (r == 0 && b)

private def link (i : ℕ) (t : Triple) (r : Fin 4) (j v : ℕ) (k : Fin 4) : Bool :=
  let b := k == 1
  decide (k < 2) &&
    ((decide (j = 3 * i) && decide (v = t.1.1) && (r == 0 || r == 1) &&
       ((b ^^ t.1.2) == (r == 1))) ||
     (decide (j = 3 * i + 1) && decide (v = t.2.1.1) && gate r (b ^^ !t.2.1.2)) ||
     (decide (j = 3 * i + 2) && decide (v = t.2.2.1) && (r == 2 || r == 3) &&
       ((b ^^ !t.2.2.2) == (r == 3))))

private def adj : Row → Col → Bool
  | .bar r, .bar k => frame r k
  | .bar r, .sep _ k =>
    if k = 0 then r != 5 else if k = 1 then r == 2 || r == 3 else r == 6 || r == 7
  | .bar r, .tap _ _ k => decide (6 ≤ r.val) && decide (k < 2)
  | .wire j _ _, .sep l k => decide (j = l) && k != 1
  | .wire j v b, .tap l w k =>
    (decide (v = w) && ((decide (j = l) && fork false b k) ||
      (decide (j = l + 1) && fork true b k))) ||
    (decide (v < w) && decide (j = l + 1) && decide (k < 2))
  | .test i _ r, .sep l k =>
    decide (l = 3 * i + (if r < 2 then 1 else 2)) && k != 2
  | .test i t r, .tap j v k => link i t r j v k
  | .test i _ r, .aux l _ => decide (i = l) && (r == 1 || r == 2)
  | _, _ => false

private structure Seg (X : Type) where
  p : X
  l : X
  r : X

private def hit {X : Type} [LE X] (h v : Seg X) : Prop :=
  h.l ≤ v.p ∧ v.p ≤ h.r ∧ v.l ≤ h.p ∧ h.p ≤ v.r

private abbrev S := Seg ℤ

private def draws (f : Formula) (h : Row → S) (v : Col → S) : Prop :=
  ∀ r c, hasRow f r → hasCol f c → (hit (h r) (v c) ↔ adj r c = true)

private def flip (s : S) : S := ⟨-s.p, s.l, s.r⟩
private def rev (s : S) : S := ⟨s.p, -s.r, -s.l⟩

private theorem draws.reverseX {f h v} (d : draws f h v) : draws f (rev ∘ h) (flip ∘ v) := by
  intro r c hr hc
  rw [← d _ _ hr hc]
  simp only [Function.comp_apply, rev, flip, hit]
  omega

private theorem draws.reverseY {f h v} (d : draws f h v) : draws f (flip ∘ h) (rev ∘ v) := by
  intro r c hr hc
  rw [← d _ _ hr hc]
  simp only [Function.comp_apply, rev, flip, hit]
  omega

section Necessity

variable {f : Formula} {h : Row → S} {v : Col → S}

-- With both axes oriented, the six-by-six frame forces the four sides of the rectangle.
set_option maxHeartbeats 4000000 in
-- Each missing intersection in the frame has four possible separating inequalities.
private theorem frameBounds (a b c d e f A B C D E F : S)
    (m : ¬hit a A ∧ hit a B ∧ hit a C ∧ hit a D ∧ hit a E ∧ ¬hit a F ∧
      hit b A ∧ ¬hit b B ∧ hit b C ∧ hit b D ∧ ¬hit b E ∧ hit b F ∧
      hit c A ∧ hit c B ∧ ¬hit c C ∧ hit c D ∧ ¬hit c E ∧ ¬hit c F ∧
      hit d A ∧ hit d B ∧ hit d C ∧ ¬hit d D ∧ hit d E ∧ hit d F ∧
      ¬hit e A ∧ hit e B ∧ hit e C ∧ hit e D ∧ ¬hit e E ∧ hit e F ∧
      hit f A ∧ ¬hit f B ∧ hit f C ∧ hit f D ∧ hit f E ∧ ¬hit f F)
    (hx : D.p ≤ C.p) (hy : a.p ≤ b.p) :
    D.p < A.p ∧ A.p < C.p ∧ D.p < B.p ∧ B.p < C.p ∧
      a.p < c.p ∧ c.p < b.p ∧ a.p < d.p ∧ d.p < b.p := by
  grind (splits := 40) only [hit]

-- The short guard crossing rows c,d confines the clause wires above the equator.
-- The corresponding guard crossing g,h confines the variable wires below it.
private structure Bands (f : Formula) (h : Row → S) : Prop where
  above : ∀ i t k, f[i]? = some t →
    (h (.bar 0)).p < (h (.test i t k)).p ∧ (h (.test i t k)).p < (h (.bar 8)).p
  below : ∀ j u b, j ≤ 3 * f.length → u ∈ names f →
    (h (.bar 8)).p < (h (.wire j u b)).p ∧ (h (.wire j u b)).p < (h (.bar 1)).p
  mid : (h (.bar 0)).p < (h (.bar 8)).p ∧ (h (.bar 8)).p < (h (.bar 1)).p

private theorem bands (d : draws f h v) (hx : (v (.bar 3)).p ≤ (v (.bar 2)).p)
    (hy : (h (.bar 0)).p ≤ (h (.bar 1)).p) : Bands f h := by
  have yes (i j) (a : frame i j = true) := (d (.bar i) (.bar j) trivial trivial).mpr a
  have no (i j) (a : frame i j = false) : ¬hit (h (.bar i)) (v (.bar j)) := fun b =>
    Bool.false_ne_true (a.symm.trans ((d (.bar i) (.bar j) trivial trivial).mp b))
  have hb := frameBounds (h (.bar 0)) (h (.bar 1)) (h (.bar 2)) (h (.bar 3)) (h (.bar 4))
    (h (.bar 5)) (v (.bar 0)) (v (.bar 1)) (v (.bar 2)) (v (.bar 3)) (v (.bar 4))
    (v (.bar 5))
    ⟨no 0 0 rfl, yes 0 1 rfl, yes 0 2 rfl, yes 0 3 rfl, yes 0 4 rfl, no 0 5 rfl,
      yes 1 0 rfl, no 1 1 rfl, yes 1 2 rfl, yes 1 3 rfl, no 1 4 rfl, yes 1 5 rfl,
      yes 2 0 rfl, yes 2 1 rfl, no 2 2 rfl, yes 2 3 rfl, no 2 4 rfl, no 2 5 rfl,
      yes 3 0 rfl, yes 3 1 rfl, yes 3 2 rfl, no 3 3 rfl, yes 3 4 rfl, yes 3 5 rfl,
      no 4 0 rfl, yes 4 1 rfl, yes 4 2 rfl, yes 4 3 rfl, no 4 4 rfl, yes 4 5 rfl,
      yes 5 0 rfl, no 5 1 rfl, yes 5 2 rfl, yes 5 3 rfl, yes 5 4 rfl, no 5 5 rfl⟩ hx hy
  have b0 := no 0 0 rfl
  have b1 := no 1 1 rfl
  have b2 := yes 0 2 rfl
  have b3 := yes 0 3 rfl
  have b4 := yes 1 2 rfl
  have b5 := yes 1 3 rfl
  have center (k) (x : frame k 0 = true) (y : frame k 1 = true) :
      (h (.bar 0)).p < (h (.bar k)).p ∧ (h (.bar k)).p < (h (.bar 1)).p := by
    have := yes k 0 x
    have := yes k 1 y
    have := yes 2 0 rfl
    have := yes 2 1 rfl
    grind only [hit]
  have hc := center 8 rfl rfl
  have hg := center 6 rfl rfl
  have hh := center 7 rfl rfl
  have cross (x : S) (i j : Fin 9) (hi : hit (h (.bar i)) x) (hj : hit (h (.bar j)) x)
      (ci : frame i 2 = false) (di : frame i 3 = true)
      (cj : frame j 2 = true) (dj : frame j 3 = false)
      (yi : (h (.bar 0)).p < (h (.bar i)).p ∧ (h (.bar i)).p < (h (.bar 1)).p)
      (yj : (h (.bar 0)).p < (h (.bar j)).p ∧ (h (.bar j)).p < (h (.bar 1)).p) :
      (v (.bar 3)).p < x.p ∧ x.p < (v (.bar 2)).p := by
    have := no i 2 ci
    have := yes i 3 di
    have := yes j 2 cj
    have := no j 3 dj
    grind only [hit]
  have cp := center 2 rfl rfl
  have dp := center 3 rfl rfl
  have m2 := yes 8 2 rfl
  have m3 := yes 8 3 rfl
  have up := cross _ 2 3 (yes 2 6 rfl) (yes 3 6 rfl) rfl rfl rfl rfl cp dp
  have lo := cross _ 6 7 (yes 6 7 rfl) (yes 7 7 rfl) rfl rfl rfl rfl hg hh
  have ub : (h (.bar 2)).p < (h (.bar 8)).p := by
    have := yes 0 6 rfl
    have := yes 2 6 rfl
    have := no 8 6 rfl
    grind only [hit]
  have lb : (h (.bar 8)).p < (h (.bar 6)).p := by
    have := yes 1 7 rfl
    have := yes 6 7 rfl
    have := no 8 7 rfl
    grind only [hit]
  refine ⟨?_, ?_, hc⟩
  · intro i t k ht
    let j := 3 * i + (if k < 2 then 1 else 2)
    have hj : j ≤ 3 * f.length := by
      have := (List.getElem?_eq_some_iff.mp ht).1
      unfold j
      split <;> omega
    have hs (r) := d (.bar r) (.sep j 1) trivial hj
    have h2 := (hs 2).mpr rfl
    have h3 := (hs 3).mpr rfl
    have hn : ¬hit (h (.bar 0)) (v (.sep j 1)) := fun a => Bool.false_ne_true ((hs 0).mp a)
    have hm : ¬hit (h (.bar 8)) (v (.sep j 1)) := fun a => Bool.false_ne_true ((hs 8).mp a)
    have := cross _ 2 3 h2 h3 rfl rfl rfl rfl cp dp
    have := (d (.test i t k) (.sep j 1) ht hj).mpr (by simp [adj, j])
    grind only [hit]
  · intro j u b hj hu
    have hs (r) := d (.bar r) (.sep j 2) trivial hj
    have h6 := (hs 6).mpr rfl
    have h7 := (hs 7).mpr rfl
    have hn : ¬hit (h (.bar 1)) (v (.sep j 2)) := fun a => Bool.false_ne_true ((hs 1).mp a)
    have hm : ¬hit (h (.bar 8)) (v (.sep j 2)) := fun a => Bool.false_ne_true ((hs 8).mp a)
    have := cross _ 6 7 h6 h7 rfl rfl rfl rfl hg hh
    have := (d (.wire j u b) (.sep j 2) ⟨hj, hu⟩ hj).mpr (by simp [adj])
    grind only [hit]

private def rail (v : Col → S) (j : ℕ) := (v (.sep j 0)).p

private def pinned (n : ℕ) (v : Col → S) (r : S) (j : ℕ) : Prop :=
  ∀ k ≤ n, (r.l ≤ rail v k ∧ rail v k ≤ r.r) ↔ k = j

private theorem pins (d : draws f h v) (a : Bands f h) :
    (∀ j u b, j ≤ 3 * f.length → u ∈ names f →
      pinned (3 * f.length) v (h (.wire j u b)) j) ∧
    (∀ i t k, f[i]? = some t → pinned (3 * f.length) v (h (.test i t k))
      (3 * i + (if k < 2 then 1 else 2))) := by
  have mid (r : Row) (hr : hasRow f r) (lo : (h (.bar 0)).p < (h r).p)
      (hi : (h r).p < (h (.bar 1)).p) (k) (hk : k ≤ 3 * f.length) :
      ((h r).l ≤ rail v k ∧ rail v k ≤ (h r).r) ↔ adj r (.sep k 0) = true := by
    rw [← d r (.sep k 0) hr hk]
    have := (d (.bar 0) (.sep k 0) trivial hk).mpr rfl
    have := (d (.bar 1) (.sep k 0) trivial hk).mpr rfl
    simp only [rail, hit] at *
    omega
  constructor
  · intro j u b hj hu k hk
    obtain ⟨y, z⟩ := a.below j u b hj hu
    rw [mid (.wire j u b) ⟨hj, hu⟩ (a.mid.1.trans y) z k hk]
    simp [adj, eq_comm]
  · intro i t r ht k hk
    obtain ⟨y, z⟩ := a.above i t r ht
    rw [mid (.test i t r) ht y (z.trans a.mid.2) k hk]
    simp [adj]

private theorem adjacent {n i j : ℕ} {r s z : S} (hr : pinned n v r i) (hs : pinned n v s j)
    (hi : i ≤ n) (hj : j ≤ n) (ne : i ≠ j) (a : hit r z) (b : hit s z) :
    rail v i ≠ rail v j ∧ (rail v i ≤ rail v j → rail v i < z.p ∧ z.p < rail v j ∧
      ∀ k ≤ n, k ≠ i → k ≠ j → rail v k < rail v i ∨ rail v j < rail v k) := by
  have := (hr i hi).2 rfl
  have := (hs j hj).2 rfl
  have := (hr j hj).not.mpr (Ne.symm ne)
  have := (hs i hi).not.mpr ne
  refine ⟨by grind, fun h => ⟨by grind only [hit], by grind only [hit], ?_⟩⟩
  intro k hk ki kj
  have := (hr k hk).not.mpr ki
  have := (hs k hk).not.mpr kj
  grind only [hit]

private theorem rails (d : draws f h v) (a : Bands f h) (hor : rail v 0 ≤ rail v 1)
    {u : ℕ} (hu : u ∈ names f) (j : ℕ) (hj : j < 3 * f.length) :
    rail v j < rail v (j + 1) := by
  have pin := (pins d a).1
  have step (l) (hl : l < 3 * f.length) := adjacent
    (pin l u false hl.le hu) (pin (l + 1) u true hl hu) hl.le hl (Nat.ne_of_lt (by omega))
    ((d (.wire l u false) (.tap l u 0) ⟨hl.le, hu⟩ ⟨hl, hu⟩).mpr (by simp [adj, fork]))
    ((d (.wire (l+1) u true) (.tap l u 0) ⟨hl, hu⟩ ⟨hl, hu⟩).mpr (by simp [adj, fork]))
  induction j with
  | zero => exact lt_of_le_of_ne hor (step 0 hj).1
  | succ j ih =>
    have hab := ih (by omega)
    have hbc := (step (j + 1) hj).1
    have hc := ((step j (by omega)).2 hab.le).2.2 (j + 2) hj (by omega) (by omega)
    by_contra! bad
    have pin' := (pin (j + 1) u false hj.le hu)
    have hca := (pin' j (by omega)).not.mpr (by omega)
    have hcb := (pin' (j+1) hj.le).mpr rfl
    have pin'' := pin (j + 2) u true hj hu
    have hd := (pin'' j (by omega)).not.mpr (by omega)
    have he := (pin'' (j+2) hj).mpr rfl
    have := (d (.wire (j+1) u false) (.tap (j+1) u 0) ⟨hj.le, hu⟩ ⟨hj, hu⟩).mpr
      (by simp [adj, fork])
    have := (d (.wire (j+2) u true) (.tap (j+1) u 0) ⟨hj, hu⟩ ⟨hj, hu⟩).mpr
      (by simp [adj, fork])
    grind only [hit]

-- The crossing pattern at a fork forces both row orders and the column order to agree.
private theorem forkRule (a b c d x y z w : S) (l r h : ℤ)
    (m : hit a x ∧ hit a y ∧ ¬hit a z ∧ hit a w ∧
      hit b x ∧ hit b y ∧ hit b z ∧ ¬hit b w ∧
      ¬hit c x ∧ hit c y ∧ ¬hit c z ∧ hit c w ∧
      hit d x ∧ ¬hit d y ∧ hit d z ∧ ¬hit d w)
    (s : a.l ≤ l ∧ b.l ≤ l ∧ r ≤ c.r ∧ r ≤ d.r ∧ x.l ≤ h ∧ y.l ≤ h)
    (k : l < x.p ∧ x.p < r ∧ l < y.p ∧ y.p < r ∧ l < z.p ∧ z.p < r ∧ l < w.p ∧ w.p < r)
    (t : h < a.p ∧ h < b.p ∧ h < c.p ∧ h < d.p) :
    (b.p < a.p ↔ d.p < c.p) ∧ (b.p < a.p ↔ y.p < x.p) ∧ x.p ≠ y.p := by
  grind (splits := 20) only [hit]

private def value (h : Row → S) (j u : ℕ) : Bool :=
  decide ((h (.wire j u true)).p < (h (.wire j u false)).p)

private def port (v : Col → S) (j u : ℕ) (b : Bool) := v (.tap j u (if b then 1 else 0))

private theorem copied (d : draws f h v) (a : Bands f h) (hor : rail v 0 ≤ rail v 1)
    (j u : ℕ) (hj : j < 3 * f.length) (hu : u ∈ names f) :
    value h j u = value h (j + 1) u ∧
    (value h j u = true ↔ (port v j u true).p < (port v j u false).p) ∧
    (port v j u false).p ≠ (port v j u true).p ∧
    ∀ b, rail v j < (port v j u b).p ∧ (port v j u b).p < rail v (j+1) ∧
      (port v j u b).r ≥ (h (.bar 8)).p := by
  have l (b k) : hit (h (.wire j u b)) (v (.tap j u k)) ↔ fork false b k = true := by
    rw [d (.wire j u b) (.tap j u k) ⟨hj.le, hu⟩ ⟨hj, hu⟩]
    simp [adj]
  have r (b k) : hit (h (.wire (j+1) u b)) (v (.tap j u k)) ↔ fork true b k = true := by
    rw [d (.wire (j+1) u b) (.tap j u k) ⟨hj, hu⟩ ⟨hj, hu⟩]
    simp [adj]
  have top (k : Fin 4) (hk : k < 2) : hit (h (.bar 8)) (v (.tap j u k)) :=
    (d (.bar 8) (.tap j u k) trivial ⟨hj, hu⟩).mpr (by simp [adj, hk])
  have pin := (pins d a).1
  have pl (b) := pin j u b hj.le hu
  have pr (b) := pin (j+1) u b hj hu
  have inside (k) (b c) (x : fork false b k = true) (y : fork true c k = true) :=
    ((adjacent (pl b) (pr c) hj.le hj (by omega) ((l b k).mpr x) ((r c k).mpr y)).2
      (rails d a hor hu j hj).le)
  have ix := inside 0 false true rfl rfl
  have iy := inside 1 false false rfl rfl
  have iz := inside 2 true true rfl rfl
  have iw := inside 3 false false rfl rfl
  have tx := top 0 (by decide)
  have ty := top 1 (by decide)
  have aa (b) := ((pl b) j hj.le).mpr rfl
  have cc (b) := ((pr b) (j+1) hj).mpr rfl
  have hm (b) := (a.below j u b hj.le hu).1
  have hn (b) := (a.below (j+1) u b hj hu).1
  obtain ⟨h1, h2, h3⟩ := forkRule (h (.wire j u false)) (h (.wire j u true))
    (h (.wire (j+1) u false)) (h (.wire (j+1) u true)) (v (.tap j u 0)) (v (.tap j u 1))
    (v (.tap j u 2)) (v (.tap j u 3)) (rail v j) (rail v (j+1)) (h (.bar 8)).p
    ⟨(l false 0).mpr rfl, (l false 1).mpr rfl, (l false 2).not.mpr (by decide),
      (l false 3).mpr rfl, (l true 0).mpr rfl, (l true 1).mpr rfl, (l true 2).mpr rfl,
      (l true 3).not.mpr (by decide), (r false 0).not.mpr (by decide), (r false 1).mpr rfl,
      (r false 2).not.mpr (by decide), (r false 3).mpr rfl, (r true 0).mpr rfl,
      (r true 1).not.mpr (by decide), (r true 2).mpr rfl, (r true 3).not.mpr (by decide)⟩
    ⟨(aa false).1, (aa true).1, (cc false).2, (cc true).2, tx.2.2.1, ty.2.2.1⟩
    ⟨ix.1, ix.2.1, iy.1, iy.2.1, iz.1, iz.2.1, iw.1, iw.2.1⟩
    ⟨hm false, hm true, hn false, hn true⟩
  refine ⟨decide_eq_decide.mpr h1, by simpa [value, port] using h2, h3, ?_⟩
  rintro (_ | _)
  · exact ⟨ix.1, ix.2.1, tx.2.2.2⟩
  · exact ⟨iy.1, iy.2.1, ty.2.2.2⟩

private theorem value_eq (d : draws f h v) (a : Bands f h) (hor : rail v 0 ≤ rail v 1)
    (j u : ℕ) (hj : j ≤ 3 * f.length) (hu : u ∈ names f) : value h 0 u = value h j u := by
  induction j with
  | zero => rfl
  | succ j ih => exact (ih (by omega)).trans (copied d a hor j u hj hu).1

private theorem gateRule (a b c d x X y Y z Z w : S) (l r h : ℤ)
    (m : hit a x ∧ ¬hit a X ∧ ¬hit b x ∧ hit b X ∧
      hit c z ∧ ¬hit c Z ∧ ¬hit d z ∧ hit d Z ∧
      ¬hit a y ∧ hit a Y ∧ ¬hit a w ∧ ¬hit b y ∧ ¬hit b Y ∧ hit b w ∧
      hit c y ∧ hit c Y ∧ hit c w ∧ hit d y ∧ hit d Y ∧ ¬hit d w)
    (s : a.l ≤ l ∧ l ≤ a.r ∧ b.l ≤ l ∧ l ≤ b.r ∧ c.l ≤ r ∧ r ≤ c.r ∧ d.l ≤ r ∧ r ≤ d.r)
    (k : x.p < l ∧ X.p < l ∧ l < y.p ∧ y.p < r ∧ l < Y.p ∧ Y.p < r ∧
      r < z.p ∧ r < Z.p ∧ l < w.p ∧ w.p < r)
    (t : a.p < h ∧ b.p < h ∧ c.p < h ∧ d.p < h ∧
      h ≤ x.r ∧ h ≤ X.r ∧ h ≤ y.r ∧ h ≤ Y.r ∧ h ≤ z.r ∧ h ≤ Z.r) :
    x.p < X.p ∨ Y.p < y.p ∨ Z.p < z.p := by
  grind (splits := 24) only [hit]

private theorem clause (d : draws f h v) (a : Bands f h) (hor : rail v 0 ≤ rail v 1)
    {i : ℕ} {t : Triple} (ht : f[i]? = some t) : sat (value h 0) t := by
  have hi := (List.getElem?_eq_some_iff.mp ht).1
  have hu : t.1.1 ∈ names f := List.mem_flatMap.mpr ⟨t, List.mem_of_getElem? ht, by simp⟩
  have hv : t.2.1.1 ∈ names f := List.mem_flatMap.mpr ⟨t, List.mem_of_getElem? ht, by simp⟩
  have hw : t.2.2.1 ∈ names f := List.mem_flatMap.mpr ⟨t, List.mem_of_getElem? ht, by simp⟩
  let R (r) := h (.test i t r)
  let x (b : Bool) := port v (3*i) t.1.1 (b ^^ t.1.2)
  let y (b : Bool) := port v (3*i+1) t.2.1.1 (b ^^ !t.2.1.2)
  let z (b : Bool) := port v (3*i+2) t.2.2.1 (b ^^ !t.2.2.2)
  have atPort (r j u b) (hj : j < 3 * f.length) (hu : u ∈ names f) :
      hit (R r) (port v j u b) ↔ link i t r j u (if b then 1 else 0) = true :=
    d (.test i t r) (.tap j u _) ht ⟨hj, hu⟩
  have left (r b) : hit (R r) (x b) ↔ r = (if b then 1 else 0) := by
    unfold x
    rw [atPort _ _ _ _ (by omega) hu]
    cases b <;> cases he : t.1.2 <;> fin_cases r <;> simp [link, he]
  have center (r b) : hit (R r) (y b) ↔ gate r b = true := by
    unfold y
    rw [atPort _ _ _ _ (by omega) hv]
    cases b <;> cases he : t.2.1.2 <;> simp [link, he, gate]
  have right (r b) : hit (R r) (z b) ↔ r = (if b then 3 else 2) := by
    unfold z
    rw [atPort _ _ _ _ (by omega) hw]
    cases b <;> cases he : t.2.2.2 <;> fin_cases r <;> simp [link, he]
  have aux (r) : hit (R r) (v (.aux i t)) ↔ (r = 1 ∨ r = 2) := by
    unfold R
    rw [d (.test i t r) (.aux i t) ht ht]
    simp [adj]
  have pl (k) := (pins d a).2 i t k ht
  have l (k) (hk : k < (2 : Fin 4)) : pinned (3 * f.length) v (R k) (3*i+1) := by
    simpa only [hk, ↓reduceIte] using pl k
  have r (k) (hk : ¬k < (2 : Fin 4)) : pinned (3 * f.length) v (R k) (3*i+2) := by
    simpa only [hk, ↓reduceIte] using pl k
  have l0 := l 0 (by decide)
  have l1 := l 1 (by decide)
  have r2 := r 2 (by decide)
  have r3 := r 3 (by decide)
  have hj : 3*i+1 ≤ 3 * f.length := by omega
  have hk : 3*i+2 ≤ 3 * f.length := by omega
  have inside := (adjacent l1 r2 hj hk (by omega) ((aux 1).mpr (.inl rfl))
    ((aux 2).mpr (.inr rfl))).2 (rails d a hor hu (3*i+1) hk).le
  have sx := (copied d a hor (3*i) _ (by omega) hu).2
  have sy := (copied d a hor (3*i+1) _ (by omega) hv).2
  have sz := (copied d a hor (3*i+2) _ (by omega) hw).2
  have ax (b) := sx.2.2 (b ^^ t.1.2)
  have ay (b) := sy.2.2 (b ^^ !t.2.1.2)
  have az (b) := sz.2.2 (b ^^ !t.2.2.2)
  have p (k) := (a.above i t k ht).2
  have cut := gateRule (R 0) (R 1) (R 2) (R 3) (x false) (x true) (y false) (y true)
    (z false) (z true) (v (.aux i t)) (rail v (3*i+1)) (rail v (3*i+2)) (h (.bar 8)).p
    ⟨(left 0 false).2 rfl, (left 0 true).not.2 (by decide), (left 1 false).not.2 (by decide),
      (left 1 true).2 rfl, (right 2 false).2 rfl, (right 2 true).not.2 (by decide),
      (right 3 false).not.2 (by decide), (right 3 true).2 rfl,
      (center 0 false).not.2 (by decide), (center 0 true).2 rfl, (aux 0).not.2 (by decide),
      (center 1 false).not.2 (by decide), (center 1 true).not.2 (by decide), (aux 1).2 (.inl rfl),
      (center 2 false).2 rfl, (center 2 true).2 rfl, (aux 2).2 (.inr rfl),
      (center 3 false).2 rfl, (center 3 true).2 rfl, (aux 3).not.2 (by decide)⟩
    (by have := (l0 _ hj).2 rfl; have := (l1 _ hj).2 rfl; have := (r2 _ hk).2 rfl
        have := (r3 _ hk).2 rfl; grind only)
    ⟨(ax false).2.1, (ax true).2.1, (ay false).1, (ay false).2.1, (ay true).1, (ay true).2.1,
      (az false).1, (az true).1, inside.1, inside.2.1⟩
    ⟨p 0, p 1, p 2, p 3, (ax false).2.2, (ax true).2.2, (ay false).2.2, (ay true).2.2,
      (az false).2.2, (az true).2.2⟩
  unfold sat
  rw [value_eq d a hor (3*i) _ (by omega) hu, value_eq d a hor (3*i+1) _ hj hv,
    value_eq d a hor (3*i+2) _ hk hw]
  rcases cut with e | e | e
  · left
    unfold x at e
    cases he : t.1.2 <;> simp only [he, Bool.false_xor, Bool.true_xor, Bool.not_false,
      Bool.not_true] at e <;> grind
  · right; left
    unfold y at e
    cases he : t.2.1.2 <;> simp only [he, Bool.false_xor, Bool.true_xor, Bool.not_false,
      Bool.not_true] at e <;> grind
  · right; right
    unfold z at e
    cases he : t.2.2.2 <;> simp only [he, Bool.false_xor, Bool.true_xor, Bool.not_false,
      Bool.not_true] at e <;> grind

private theorem of_drawing (d : draws f h v) : ∃ s, ∀ t ∈ f, sat s t := by
  wlog hy : (h (.bar 0)).p ≤ (h (.bar 1)).p generalizing h v
  · exact this d.reverseY (by simp [flip]; omega)
  wlog hx : (v (.bar 3)).p ≤ (v (.bar 2)).p generalizing h v
  · exact this d.reverseX hy (by simp [flip]; omega)
  have a := bands d hx hy
  have norm {h v} (d : draws f h v) (a : Bands f h) (o : rail v 0 ≤ rail v 1) :
      ∃ s, ∀ t ∈ f, sat s t := by
    refine ⟨value h 0, fun t ht => ?_⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
    exact clause d a o hi
  rcases le_total (rail v 0) (rail v 1) with o | o
  · exact norm d a o
  · exact norm d.reverseX ⟨a.above, a.below, a.mid⟩ (by simpa [rail, flip] using o)

end Necessity

section Layout

-- Keys are lexicographic. The first field reserves a band, so the formula need not
-- provide a unary bound on variable names. In a tap the signal columns have offsets
-- 1 and 3. Offsets 2 and 4 are local to the fork; 0 and 5 are free for the clause.
private abbrev K := ℕ ×ₗ ℕ ×ₗ ℕ
private def key (p : ℕ) (i : ℕ := 0) (k : ℕ := 0) : K := toLex (p, toLex (i, k))
private def px (j u k : ℕ) : K := key 4 (2*j+2) (6*u+k)
private def py (i k : ℕ) : K := key 4 i k
private def wy (u j k : ℕ) : K := key 9 u (2*j+k)

private def barR (i : Fin 9) : Seg K :=
  let s : ℕ × ℕ × ℕ := ![(0,0,8), (11,0,7), (2,0,5), (3,1,8), (1,0,7),
    (12,0,8), (7,0,5), (8,1,6), (6,0,6)] i
  ⟨key s.1, key s.2.1, key s.2.2⟩

private def barC (i : Fin 8) : Seg K :=
  let s : ℕ × ℕ × ℕ := ![(1,2,12), (5,0,8), (6,0,12), (0,0,12), (8,0,12),
    (7,1,11), (2,0,3), (3,7,11)] i
  ⟨key s.1, key s.2.1, key s.2.2⟩

private def divider (j : ℕ) (k : Fin 3) : Seg K :=
  ⟨key 4 (2*j+1) k, key (![0,2,7] k), key (![11,5,10] k)⟩

private def wire (j u : ℕ) (s b : Bool) : Seg K :=
  let p := b ^^ s
  ⟨wy u j p.toNat, key 4 (2*j) (6*u + if p then 1 else 3), px j u (if p then 3 else 4)⟩

private def signal (b : Bool) : ℕ := if b then 3 else 1

private def tooth (j u : ℕ) (s : Bool) (k : Fin 4) (start : K) : Seg K :=
  let b := decide (k = 1 ∨ k = 3) ^^ s
  ⟨px j u (signal b + if k < 2 then 0 else 1),
   if k < 2 then start else wy u j (if b then 0 else 1), wy u j (if b then 2 else 3)⟩

-- l and r record failure of the outside literals; m records success of the middle one.
private def level (l r : Bool) (k : Fin 4) : ℕ :=
  if l && r then 3 - k.val else ![l.toNat, (!l).toNat, 2 + r.toNat, 2 + (!r).toNat] k

private def short (l r : Bool) : ℕ := if l && !r then 5 else 0

private def leftEnd (l r : Bool) (k : Fin 4) : ℕ :=
  ![signal l, signal (!l), min 1 (short l r), 1] k

private def rightEnd (l m r : Bool) (k : Fin 4) : ℕ :=
  ![signal (!m), short l r, signal (!r), signal r] k

private def entry (l r : Bool) (slot : ℕ) (b : Bool) : ℕ :=
  let p := level l r
  if slot = 0 then if b then p 1 else p 0
  else if slot = 1 then if b then min (p 0) (min (p 2) (p 3)) else min (p 2) (p 3)
  else if b then p 3 else p 2

private def fails (s : ℕ → Bool) (a : Lit) := s a.1 ^^ a.2

private def testRow (i : ℕ) (t : Triple) (l m r : Bool) (k : Fin 4) : Seg K :=
  ⟨py i (level l r k),
    px (3*i + if k < 2 then 0 else 1) (if k < 2 then t.1.1 else t.2.1.1) (leftEnd l r k),
    px (3*i + if k < 2 then 1 else 2) (if k < 2 then t.2.1.1 else t.2.2.1) (rightEnd l m r k)⟩

private def extra (i : ℕ) (t : Triple) (l r : Bool) : Seg K :=
  ⟨px (3*i+1) t.2.1.1 (short l r), py i (min (level l r 1) (level l r 2)),
    py i (max (level l r 1) (level l r 2))⟩

private def beginAt (f : Formula) (s : ℕ → Bool) (j u : ℕ) (b : Bool) : K :=
  let i := j / 3
  let t := f[i]?.getD default
  let k := j % 3
  let a := if k = 0 then t.1 else if k = 1 then t.2.1 else t.2.2
  if u = a.1 then py i (entry (fails s t.1) (fails s t.2.2) k
    (b ^^ (if k = 0 then a.2 else !a.2))) else key 6

private def horizontal (s : ℕ → Bool) : Row → Seg K
  | .bar i => barR i
  | .wire j u b => wire j u (s u) b
  | .test i t k => testRow i t (fails s t.1) (!(fails s t.2.1)) (fails s t.2.2) k

private def vertical (f : Formula) (s : ℕ → Bool) : Col → Seg K
  | .bar i => barC i
  | .sep j k => divider j k
  | .tap j u k => tooth j u (s u) k (beginAt f s j u (decide (k = 1)))
  | .aux i t => extra i t (fails s t.1) (fails s t.2.2)

private theorem key_le {p i k q j l} : key p i k ≤ key q j l ↔
    p < q ∨ p = q ∧ (i < j ∨ i = j ∧ k ≤ l) := by
  simp only [key, Prod.Lex.le_iff, ofLex_toLex]

private theorem start_band (f s j u b) :
    (ofLex (beginAt f s j u b)).1 = 4 ∨ (beginAt f s j u b) = key 6 := by
  unfold beginAt
  dsimp only
  split_ifs <;> simp [py, key]

private theorem test_extra (i j : ℕ) (t t' : Triple) (l m r l' r' : Bool) (k : Fin 4)
    (he : i = j → t = t' ∧ l = l' ∧ r = r') :
    hit (testRow i t l m r k) (extra j t' l' r') ↔ (i = j ∧ (k = 1 ∨ k = 2)) := by
  by_cases h : i = j
  · obtain ⟨rfl, rfl, rfl⟩ := he h
    subst j
    fin_cases k <;> simp [hit, testRow, extra, px, py, key_le, leftEnd, rightEnd,
      Matrix.cons_val, level] <;> cases l <;> cases r <;> cases m <;>
      simp [short, signal]
  · simp only [hit, testRow, extra, px, py, key_le]
    omega

set_option maxHeartbeats 1000000 in
-- Check both bit orders at each of the four columns, including crossings with other wires.
private theorem wire_tooth (j u i v : ℕ) (a b s : Bool) (k : Fin 4) (start : K)
    (ha : u = v → a = s) (hs : (ofLex start).1 = 4 ∨ start = key 6) :
    hit (wire j u a b) (tooth i v s k start) ↔
      adj (.wire j u b) (.tap i v k) = true := by
  have le : start ≤ wy u j (b ^^ a).toNat := by
    rw [Prod.Lex.le_iff]
    left
    rcases hs with hs | rfl
    · simp [wy, key, hs]
    · simp [wy, key]
  simp only [wy, key, Prod.Lex.le_iff, ofLex_toLex] at le
  fin_cases k <;> cases a <;> cases s <;> cases b <;>
    simp [hit, wire, tooth, signal, px, adj, fork, wy, key, Prod.Lex.le_iff] at ha le ⊢ <;>
    omega

private theorem bar_tooth (i : Fin 9) (j u : ℕ) (a : Bool) (k : Fin 4) (start : K)
    (hs : (ofLex start).1 = 4 ∨ start = key 6) :
    hit (barR i) (tooth j u a k start) ↔ adj (.bar i) (.tap j u k) = true := by
  have h4 : 4 ≤ (ofLex start).1 := by
    rcases hs with h | rfl
    · exact h.ge
    · decide
  have h6 : start ≤ key 6 := by
    rcases hs with h | rfl
    · exact Prod.Lex.le_iff.mpr (.inl (by simp [key, h]))
    · exact le_rfl
  simp only [key, Prod.Lex.le_iff, ofLex_toLex] at h6
  fin_cases i <;> fin_cases k <;>
    simp [hit, barR, tooth, adj, px, wy, key, Prod.Lex.le_iff, Matrix.cons_val] <;> omega

-- For a fixed order of the three inputs, only the local offsets within a slot matter.
private theorem test_table : ∀ (l m r b : Bool) (k : Fin 4),
    (l = false ∨ m = true ∨ r = false) →
    (((k < 2 ∧ leftEnd l r k ≤ signal (b ^^ l)) ∧ entry l r 0 b ≤ level l r k ↔
        (k = 0 ∨ k = 1) ∧ b = decide (k = 1)) ∧
      (((if k < 2 then signal (b ^^ m) ≤ rightEnd l m r k
          else leftEnd l r k ≤ signal (b ^^ m)) ∧ entry l r 1 b ≤ level l r k) ↔
        gate k b = true) ∧
      ((¬k < 2 ∧ signal (b ^^ !r) ≤ rightEnd l m r k) ∧ entry l r 2 b ≤ level l r k ↔
        (k = 2 ∨ k = 3) ∧ b = decide (k = 3))) := by decide

private theorem signal_twist (a b c : Bool) : ((b ^^ c) ^^ (a ^^ c)) = (b ^^ a) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem test_tooth (f : Formula) (s : ℕ → Bool) (i : ℕ) (t : Triple)
    (ht : f[i]? = some t) (hst : sat s t) (k : Fin 4) (j u : ℕ) (b : Bool) :
    hit (horizontal s (.test i t k)) (vertical f s (.tap j u (if b then 1 else 0))) ↔
      link i t k j u (if b then 1 else 0) = true := by
  let l := fails s t.1
  let m := !(fails s t.2.1)
  let r := fails s t.2.2
  have ok : l = false ∨ m = true ∨ r = false := by
    simpa [sat, l, m, r, fails] using hst
  have sig : vertical f s (.tap j u (if b then 1 else 0)) =
      ⟨px j u (signal (b ^^ s u)), beginAt f s j u b, wy u j (if b ^^ s u then 2 else 3)⟩ := by
    cases b <;> simp [vertical, tooth]
  have li : link i t k j u (if b then 1 else 0) = true ↔
      (j = 3*i ∧ u = t.1.1 ∧ (k = 0 ∨ k = 1) ∧ (b ^^ t.1.2) = decide (k = 1)) ∨
      (j = 3*i+1 ∧ u = t.2.1.1 ∧ gate k (b ^^ !t.2.1.2) = true) ∨
      (j = 3*i+2 ∧ u = t.2.2.1 ∧ (k = 2 ∨ k = 3) ∧ (b ^^ !t.2.2.2) = decide (k = 3)) := by
    cases b <;> fin_cases k <;> simp [link, and_assoc]
  rw [sig, li]
  change hit (testRow i t l m r k) _ ↔ _
  have out (ne : j ≠ 3*i) (ne' : j ≠ 3*i+1) (ne'' : j ≠ 3*i+2) :
      ¬hit (testRow i t l m r k)
        ⟨px j u (signal (b ^^ s u)), beginAt f s j u b, wy u j (if b ^^ s u then 2 else 3)⟩ := by
    simp only [hit, testRow, px, key_le]
    split <;> omega
  by_cases hj : j = 3*i ∨ j = 3*i+1 ∨ j = 3*i+2
  · rcases hj with rfl | rfl | rfl
    · have he : signal (b ^^ s t.1.1) = signal ((b ^^ t.1.2) ^^ l) := by
        exact congrArg signal (signal_twist (s t.1.1) b t.1.2).symm
      have tab := (test_table l m r (b ^^ t.1.2) k ok).1
      rw [← he] at tab
      by_cases hu : u = t.1.1
      · subst u
        simp [hit, testRow, px, py, wy, key_le, beginAt, ht, show 3*i / 3 = i by omega,
          show 3*i % 3 = 0 by omega, l, r] at tab ⊢
        by_cases hh : k < 2 <;> simp [hh] at tab ⊢ <;> grind only
      · simp [hit, testRow, px, py, wy, key_le, beginAt, ht, hu, show 3*i / 3 = i by omega,
          show 3*i % 3 = 0 by omega]
    · have he : signal (b ^^ s t.2.1.1) = signal ((b ^^ !t.2.1.2) ^^ m) := by
        simp only [m, fails]
        cases b <;> cases s t.2.1.1 <;> cases t.2.1.2 <;> rfl
      have tab := (test_table l m r (b ^^ !t.2.1.2) k ok).2.1
      rw [← he] at tab
      by_cases hu : u = t.2.1.1
      · subst u
        simp [hit, testRow, px, py, wy, key_le, beginAt, ht, show (3*i+1) / 3 = i by omega,
          show (3*i+1) % 3 = 1 by omega, l, r] at tab ⊢
        by_cases hh : k < 2 <;> simp [hh] at tab ⊢ <;> grind only
      · simp [hit, testRow, px, py, wy, key_le, beginAt, ht, hu, show (3*i+1) / 3 = i by omega,
          show (3*i+1) % 3 = 1 by omega]
    · have he : signal (b ^^ s t.2.2.1) = signal ((b ^^ !t.2.2.2) ^^ !r) := by
        simp only [r, fails]
        cases b <;> cases s t.2.2.1 <;> cases t.2.2.2 <;> rfl
      have tab := (test_table l m r (b ^^ !t.2.2.2) k ok).2.2
      rw [← he] at tab
      by_cases hu : u = t.2.2.1
      · subst u
        simp [hit, testRow, px, py, wy, key_le, beginAt, ht, show (3*i+2) / 3 = i by omega,
          show (3*i+2) % 3 = 2 by omega, l, r] at tab ⊢
        by_cases hh : k < 2 <;> simp [hh] at tab ⊢ <;> grind only
      · simp [hit, testRow, px, py, wy, key_le, beginAt, ht, hu, show (3*i+2) / 3 = i by omega,
          show (3*i+2) % 3 = 2 by omega]
  · exact iff_of_false (out (by omega) (by omega) (by omega)) (by tauto)

set_option maxHeartbeats 2000000 in
-- The frame and the dividers alone contribute over a hundred cases to the incidence check.
private theorem layout {f : Formula} {s : ℕ → Bool} (ok : ∀ t ∈ f, sat s t)
    (r c) (hr : hasRow f r) (hc : hasCol f c) :
    hit (horizontal s r) (vertical f s c) ↔ adj r c = true := by
  cases r with
  | bar i =>
    cases c with
    | bar j =>
      fin_cases i <;> fin_cases j <;>
        simp [horizontal, vertical, barR, barC, hit, adj, frame, key_le, Matrix.cons_val]
    | sep j k =>
      fin_cases i <;> fin_cases k <;>
        simp [horizontal, vertical, barR, divider, hit, adj, key_le, Matrix.cons_val]
    | tap j u k => exact bar_tooth i j u (s u) k _ (start_band _ _ _ _ _)
    | aux j t => fin_cases i <;>
        simp [horizontal, vertical, barR, extra, hit, px, py, key_le, adj, Matrix.cons_val]
  | wire j u b =>
    cases c with
    | bar i => fin_cases i <;>
        simp [horizontal, vertical, barC, wire, hit, px, wy, key_le, adj, Matrix.cons_val]
    | sep i k => fin_cases k <;>
        simp [horizontal, vertical, wire, divider, hit, px, wy, key_le, adj, Matrix.cons_val] <;>
        omega
    | tap i w k => exact wire_tooth j u i w _ b _ k _ (congrArg s) (start_band _ _ _ _ _)
    | aux i t => simp [horizontal, vertical, wire, extra, hit, px, wy, py, key_le, adj]
  | test i t k =>
    cases c with
    | bar j => fin_cases j <;>
        simp [horizontal, vertical, barC, testRow, hit, px, py, key_le, adj, Matrix.cons_val]
    | sep j l => fin_cases l <;>
        simp [horizontal, vertical, testRow, divider, hit, px, py, key_le, adj, Matrix.cons_val] <;>
        split <;> omega
    | tap j u l =>
      have hst := ok t (List.mem_of_getElem? (show f[i]? = some t from hr))
      fin_cases l
      · exact test_tooth f s i t hr hst k j u false
      · exact test_tooth f s i t hr hst k j u true
      · simp [horizontal, vertical, testRow, tooth, hit, py, wy, key_le, adj, link]
      · simp [horizontal, vertical, testRow, tooth, hit, py, wy, key_le, adj, link]
    | aux j t' =>
      simp only [horizontal, vertical, adj, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq]
      apply test_extra
      rintro rfl
      have he : t = t' := Option.some.inj ((show f[i]? = some t from hr).symm.trans hc)
      subst t'
      exact ⟨rfl, rfl, rfl⟩

end Layout

-- Separate copies of the same coordinate by breaking ties with the vertex index.
-- Even endpoints and odd positions allow an empty interval to become a point that
-- meets nothing.
private theorem rankAxis {X : Type} [LinearOrder X] {n : ℕ} (p : Fin n → X) :
    ∃ (q : Fin n → ℕ) (lo hi : X → ℕ), Function.Injective q ∧
      ∀ i l r, (lo l ≤ q i ∧ q i ≤ max (lo l) (hi r)) ↔ l ≤ p i ∧ p i ≤ r := by
  let x : Fin n → X ×ₗ ℕ := fun i => toLex (p i, i.val + 1)
  let count (k : X ×ₗ ℕ) := (Finset.univ.filter fun i => x i < k).card
  have mono : Monotone count := fun _ _ h => Finset.card_le_card
    (Finset.monotone_filter_right _ fun i _ hi => lt_of_lt_of_le hi h)
  have lt (i : Fin n) (y : X ×ₗ ℕ) (h : x i < y) : count (x i) < count y := by
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans h⟩
    · intro sub
      exact lt_irrefl _ (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, h⟩))).2
  refine ⟨fun i => 2 * count (x i) + 1, fun l => 2 * count (toLex (l, 0)),
    fun r => 2 * count (toLex (r, n+1)), ?_, ?_⟩
  · intro i j he
    dsimp only at he
    rcases lt_trichotomy (x i) (x j) with h | h | h
    · have := lt i _ h
      omega
    · exact Fin.ext (Nat.succ.inj (congrArg (fun z => (ofLex z).2) h))
    · have := lt j _ h
      omega
  · intro i l r
    dsimp only
    have low : count (toLex (l, 0)) ≤ count (x i) ↔ l ≤ p i := by
      constructor
      · intro h
        by_contra! hn
        exact (lt i (toLex (l, 0)) (Prod.Lex.lt_iff.mpr (.inl hn))).not_ge h
      · exact fun h => mono (Prod.Lex.le_iff.mpr (h.lt_or_eq.imp_right fun e => ⟨e, Nat.zero_le _⟩))
    have high : count (x i) < count (toLex (r, n+1)) ↔ p i ≤ r := by
      constructor
      · intro h
        by_contra! hn
        exact h.not_ge (mono (Prod.Lex.le_iff.mpr (.inl hn)))
      · exact fun h => lt i _ (Prod.Lex.lt_iff.mpr (h.lt_or_eq.imp_right fun e =>
          ⟨e, Nat.succ_lt_succ i.isLt⟩))
    rw [← low, ← high]
    omega

private abbrev Inst := GridIntersectionGraphRecognitionInstance

private theorem realize {X : Type} [LinearOrder X] (g : Inst)
    (h : Fin g.1 → Seg X) (v : Fin g.2.1 → Seg X)
    (he : ∀ i j, (i.val, j.val) ∈ g.2.2 ↔ hit (h i) (v j)) :
    GridIntersectionGraphRecognitionFeasible g := by
  obtain ⟨x, l, r, xinj, hx⟩ := rankAxis fun j => (v j).p
  obtain ⟨y, a, b, yinj, hy⟩ := rankAxis fun i => (h i).p
  refine ⟨fun i => (y i, l (h i).l, max (l (h i).l) (r (h i).r)),
    fun j => (x j, a (v j).l, max (a (v j).l) (b (v j).r)),
    fun _ => le_max_left _ _, fun _ => le_max_left _ _,
    fun _ _ ne => .inl (yinj.ne ne), fun _ _ ne => .inl (xinj.ne ne), ?_⟩
  intro i j
  dsimp only
  rw [he, ← and_assoc, hx, hy]
  exact and_assoc.symm

-- Each occurrence supplies a variable name. Enumerating all of them rather than the
-- binary variable bound costs only polynomial space. Repeated labels give twins.
private abbrev Param := (Triple × ℕ) × ℕ
private abbrev Label := ℕ × Param

private inductive RTag where
  | bar (r : Fin 9)
  | wire (k : Fin 4) (b : Bool)
  | test (r : Fin 4)

private inductive CTag where
  | bar (c : Fin 8)
  | sep (k : Fin 4) (c : Fin 3)
  | tap (k : Fin 3) (c : Fin 4)
  | aux

private def rows : List RTag :=
  (List.finRange 9).map RTag.bar ++
    (List.finRange 4).flatMap (fun k => [.wire k false, .wire k true, .test k])

private def cols : List CTag :=
  .aux :: ((List.finRange 8).map CTag.bar ++ (List.finRange 4).flatMap fun k =>
    (List.finRange 3).flatMap fun c => [.sep k c, .tap c k])

private def rowOf : RTag → Param → Row
  | .bar r, _ => .bar r
  | .wire k b, p => .wire (3*p.1.2+k.val) p.2 b
  | .test r, p => .test p.1.2 p.1.1 r

private def colOf : CTag → Param → Col
  | .bar c, _ => .bar c
  | .sep k c, p => .sep (3*p.1.2+k.val) c
  | .tap k c, p => .tap (3*p.1.2+k.val) p.2 c
  | .aux, p => .aux p.1.2 p.1.1

private def params (f : Formula) : List Param := f.zipIdx.product (names f)

private def labels (n : ℕ) (f : Formula) : List Label := (List.range n).product (params f)

private def row (p : Label) := rowOf (rows[p.1]?.getD (.bar 0)) p.2
private def col (p : Label) := colOf (cols[p.1]?.getD .aux) p.2

private theorem mem_params {f : Formula} {p : Param} :
    p ∈ params f ↔ f[p.1.2]? = some p.1.1 ∧ p.2 ∈ names f := by
  cases p
  simp [params, List.product, List.mem_zipIdx_iff_getElem?]

private theorem validRow {f : Formula} {p : Label} (hp : p ∈ labels rows.length f) :
    hasRow f (row p) := by
  obtain ⟨ht, hu⟩ := mem_params.mp (List.mem_product.mp hp).2
  have := (List.getElem?_eq_some_iff.mp ht).1
  unfold row
  cases rows[p.1]?.getD (.bar 0) <;> simp only [rowOf, hasRow]
  · exact ⟨by omega, hu⟩
  · exact ht

private theorem validCol {f : Formula} {p : Label} (hp : p ∈ labels cols.length f) :
    hasCol f (col p) := by
  obtain ⟨ht, hu⟩ := mem_params.mp (List.mem_product.mp hp).2
  have := (List.getElem?_eq_some_iff.mp ht).1
  unfold col
  cases cols[p.1]?.getD .aux <;> simp only [colOf, hasCol]
  · omega
  · exact ⟨by omega, hu⟩
  · exact ht

private theorem allLabels {f : Formula} (ne : f ≠ []) :
    (∀ r, hasRow f r → ∃ p ∈ labels rows.length f, row p = r) ∧
    (∀ c, hasCol f c → ∃ p ∈ labels cols.length f, col p = c) := by
  have hn : 0 < f.length := List.length_pos_iff.mpr ne
  have nm : f[0].1.1 ∈ names f := List.mem_flatMap.mpr ⟨_, List.getElem_mem hn, by simp⟩
  have initial : ((f[0], 0), f[0].1.1) ∈ params f :=
    mem_params.mpr ⟨List.getElem?_eq_getElem hn, nm⟩
  have rlab (r : RTag) (p) (hp : p ∈ params f) :
      ∃ x ∈ labels rows.length f, row x = rowOf r p := by
    have h : r ∈ rows := by cases r <;> simp [rows]; grind
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    refine ⟨(i,p), List.mem_product.mpr ⟨List.mem_range.mpr hi, hp⟩, ?_⟩
    simp [row, hi, he]
  have clab (c : CTag) (p) (hp : p ∈ params f) :
      ∃ x ∈ labels cols.length f, col x = colOf c p := by
    have h : c ∈ cols := by cases c <;> simp [cols]
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    refine ⟨(i,p), List.mem_product.mpr ⟨List.mem_range.mpr hi, hp⟩, ?_⟩
    simp [col, hi, he]
  have slot (j) (hj : j ≤ 3 * f.length) : ∃ i < f.length, ∃ k : Fin 4, 3*i+k.val = j := by
    let i := min (j/3) (f.length-1)
    exact ⟨i, by unfold i; omega, ⟨j-3*i, by unfold i; omega⟩, by dsimp [i]; omega⟩
  constructor
  · intro r hr
    cases r with
    | bar r => exact rlab (.bar r) _ initial
    | wire j u b =>
      obtain ⟨hj, hu⟩ := hr
      obtain ⟨i, hi, k, rfl⟩ := slot j hj
      exact rlab (.wire k b) ((f[i], i), u) (mem_params.mpr ⟨List.getElem?_eq_getElem hi, hu⟩)
    | test i t k => exact rlab (.test k) ((t, i), _) (mem_params.mpr ⟨hr, nm⟩)
  · intro c hc
    cases c with
    | bar c => exact clab (.bar c) _ initial
    | sep j c =>
      obtain ⟨i, hi, k, rfl⟩ := slot j hc
      exact clab (.sep k c) ((f[i], i), _) (mem_params.mpr ⟨List.getElem?_eq_getElem hi, nm⟩)
    | tap j u c =>
      obtain ⟨hj, hu⟩ := hc
      have hi : j/3 < f.length := by omega
      have h := clab (.tap ⟨j%3, by omega⟩ c) ((f[j/3], j/3), u)
        (mem_params.mpr ⟨List.getElem?_eq_getElem hi, hu⟩)
      simpa only [colOf, Nat.div_add_mod] using h
    | aux i t => exact clab .aux ((t,i), _) (mem_params.mpr ⟨hc, nm⟩)

private abbrev Cell := (Label × ℕ) × (Label × ℕ)

private def selected (p : Cell) := adj (row p.1.1) (col p.2.1)
private def indices (p : Cell) := (p.1.2, p.2.2)

private def graph (xs ys : List Label) : Inst :=
  (xs.length, ys.length, ((xs.zipIdx ×ˢ ys.zipIdx).filter selected).map indices)

private theorem graph_edges (xs ys : List Label) (i j : ℕ) :
    (i,j) ∈ (graph xs ys).2.2 ↔ ∃ p q, xs[i]? = some p ∧ ys[j]? = some q ∧
      adj (row p) (col q) = true := by
  simp only [graph, List.mem_map, List.mem_filter, indices, selected, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨p,i⟩,⟨q,j⟩⟩, ⟨m,h⟩,rfl,rfl⟩
    obtain ⟨a,b⟩ := List.mem_product.mp m
    exact ⟨p,q,List.mem_zipIdx_iff_getElem?.mp a,List.mem_zipIdx_iff_getElem?.mp b,h⟩
  · rintro ⟨p,q,a,b,h⟩
    exact ⟨((p,i),(q,j)), ⟨List.mem_product.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr a,
      List.mem_zipIdx_iff_getElem?.mpr b⟩,h⟩,rfl,rfl⟩

private theorem graph_wf (xs ys : List Label) : WellFormed (graph xs ys) := by
  have nd (zs : List Label) : zs.zipIdx.Nodup :=
    List.Nodup.of_map Prod.snd (by rw [List.zipIdx_map_snd]; exact List.nodup_range')
  constructor
  · apply List.Nodup.map_on _ ((List.Nodup.product (nd xs) (nd ys)).filter selected)
    rintro ⟨⟨p,i⟩,⟨q,j⟩⟩ hp ⟨⟨p',i'⟩,⟨q',j'⟩⟩ hq e
    simp only [indices, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [List.mem_filter, List.mem_product, List.mem_zipIdx_iff_getElem?] at hp hq
    rw [Option.some.inj (hp.1.1.symm.trans hq.1.1), Option.some.inj (hp.1.2.symm.trans hq.1.2)]
  · rintro ⟨i,j⟩ h
    obtain ⟨p,q,hp,hq,-⟩ := (graph_edges xs ys i j).mp h
    exact ⟨(List.getElem?_eq_some_iff.mp hp).1, (List.getElem?_eq_some_iff.mp hq).1⟩

private theorem at_cell (xs ys : List Label) (i : Fin xs.length) (j : Fin ys.length) :
    (i.val, j.val) ∈ (graph xs ys).2.2 ↔ adj (row xs[i]) (col ys[j]) = true := by
  simp [graph_edges, i.isLt, j.isLt]

private def instanceOf (f : Formula) : Inst := graph (labels rows.length f) (labels cols.length f)

private theorem pick {α : Type} (xs : List Label) (read : Label → α) (P : α → Prop)
    {a : α} (ha : P a) (all : ∀ r, P r → ∃ p ∈ xs, read p = r) :
    ∃ ix : α → Fin xs.length, ∀ r, P r → read xs[ix r] = r := by
  have sel (r) : ∃ i : Fin xs.length, P r → read xs[i] = r := by
    by_cases h : P r
    · obtain ⟨p, hp, e⟩ := all r h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      exact ⟨⟨i,hi⟩, fun _ => e⟩
    · obtain ⟨p, hp, _⟩ := all a ha
      obtain ⟨i, hi, _⟩ := List.mem_iff_getElem.mp hp
      exact ⟨⟨i,hi⟩, fun hr => (h hr).elim⟩
  exact Classical.axiomOfChoice sel

private def liftSeg (p : ℕ × ℕ × ℕ) : S := ⟨p.1, p.2.1, p.2.2⟩

private theorem graph_correct (f : Formula) :
    GridIntersectionGraphRecognitionFeasible (instanceOf f) ↔ ∃ s, ∀ t ∈ f, sat s t := by
  let xs := labels rows.length f
  let ys := labels cols.length f
  change GridIntersectionGraphRecognitionFeasible (graph xs ys) ↔ _
  constructor
  · intro draw
    by_cases he : f = []
    · exact ⟨fun _ => false, by simp [he]⟩
    obtain ⟨rs, cs⟩ := allLabels he
    obtain ⟨ir, hr⟩ := pick xs row (hasRow f) (a := .bar 0) trivial rs
    obtain ⟨ic, hc⟩ := pick ys col (hasCol f) (a := .bar 0) trivial cs
    obtain ⟨h, v, -, -, -, -, hv⟩ := draw
    apply of_drawing (h := fun r => liftSeg (h (ir r))) (v := fun c => liftSeg (v (ic c)))
    intro r c ar ac
    have edge := (at_cell xs ys (ir r) (ic c)).symm.trans (hv (ir r) (ic c))
    rw [hr r ar, hc c ac] at edge
    simpa [hit, liftSeg] using edge.symm
  · rintro ⟨s, hs⟩
    apply realize (graph xs ys) (fun i => horizontal s (row xs[i.val]))
      (fun j => vertical f s (col ys[j.val]))
    intro i j
    exact (at_cell xs ys i j).trans
      (layout hs _ _ (validRow (List.getElem_mem _)) (validCol (List.getElem_mem _))).symm

section Polynomial

open PolyRaw
variable {α β γ : Type} [MetaMathlibExt.BitstringEncoding α]
  [MetaMathlibExt.BitstringEncoding β] [MetaMathlibExt.BitstringEncoding γ]

private theorem rawProd {xs : α → List β} {ys : α → List γ} (hx : PolyRaw xs) (hy : PolyRaw ys) :
    PolyRaw fun x => (xs x).product (ys x) :=
  listFlatMap (f := fun x y => (ys x).map fun z => (y,z)) hx
    (listMap (fst.comp hy) (pair (fst.comp snd) snd))

private theorem rawFilter {xs : α → List β} {p : α → β → Bool}
    (hx : PolyRaw xs) (hp : PolyRaw fun x : α × β => p x.1 x.2) :
    PolyRaw fun x => (xs x).filter (p x) := by
  refine (listFlatMap (f := fun x y => if p x y then [y] else []) hx
    (PolyRaw.ite hp (singleton snd) nil)).congr fun x => ?_
  induction xs x with
  | nil => rfl
  | cons y ys ih => simp only [List.flatMap_cons, List.filter_cons, ih]; split <;> simp

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun x => decide (f x = g x) := (pair hf hg).comp natEq

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun x => decide (f x < g x) := (pair hf hg).comp natLt

private theorem rawFn (f : Bool → Bool) {g : α → Bool} (hg : PolyRaw g) :
    PolyRaw fun x => f (g x) := boolOp (fun a _ => f a) hg hg

-- A fixed finite control table does not need an encoding of the tags themselves.
private theorem rawTag {δ : Type} (ls : List δ) (d : δ) (F : α → δ → Bool)
    (hf : ∀ k, PolyRaw fun x => F x k) {n : α → ℕ} (hn : PolyRaw n) :
    PolyRaw fun x => F x (ls[n x]?.getD d) := by
  induction ls generalizing n with
  | nil => simpa using hf d
  | cons a l ih =>
    refine (PolyRaw.ite (rawEq hn (const 0)) (hf a) (ih (natSub hn (const 1)))).congr fun x => ?_
    cases n x <;> simp

private theorem rawLabels (n : ℕ) : PolyRaw (labels n) := by
  have hn : PolyRaw names := listFlatMap (h := fun f : Formula => f)
    (f := fun _ t => [t.1.1, t.2.1.1, t.2.2.1]) PolyRaw.id
    (cons (snd.comp (fst.comp fst)) (cons (snd.comp (snd.comp (fst.comp fst)))
      (singleton (snd.comp (snd.comp (snd.comp fst))))))
  exact rawProd (const _) (rawProd zipIdx hn)

private theorem rawLink {t : α → Triple} {i j v : α → ℕ} (ht : PolyRaw t)
    (hi : PolyRaw i) (hj : PolyRaw j) (hv : PolyRaw v) (r k : Fin 4) :
    PolyRaw fun x => link (i x) (t x) r (j x) (v x) k := by
  have base := natMul (const 3) hi
  have a := ht.comp fst
  have b := ht.comp (snd.comp fst)
  have c := ht.comp (snd.comp snd)
  let bit := k == 1
  have l := boolOp (· && ·) (boolOp (· && ·) (boolOp (· && ·)
    (rawEq hj base) (rawEq hv (a.comp fst))) (const (r == 0 || r == 1)))
    (rawFn (fun p => (bit ^^ p) == (r == 1)) (a.comp snd))
  have m := boolOp (· && ·) (boolOp (· && ·) (rawEq hj (natAdd base (const 1)))
    (rawEq hv (b.comp fst))) (rawFn (fun p => gate r (bit ^^ !p)) (b.comp snd))
  have z := boolOp (· && ·) (boolOp (· && ·) (boolOp (· && ·)
    (rawEq hj (natAdd base (const 2))) (rawEq hv (c.comp fst))) (const (r == 2 || r == 3)))
    (rawFn (fun p => (bit ^^ !p) == (r == 3)) (c.comp snd))
  exact boolOp (· && ·) (const _) (boolOp (· || ·) (boolOp (· || ·) l m) z)

private theorem rawSelected : PolyRaw selected := by
  let p (x : Cell) := x.1.1.2
  let q (x : Cell) := x.2.1.2
  have hp : PolyRaw p := fst.comp (fst.comp snd)
  have hq : PolyRaw q := snd.comp (fst.comp snd)
  have x := hp.comp (fst.comp snd)
  have y := hq.comp (fst.comp snd)
  have u := hp.comp snd
  have v := hq.comp snd
  have base := natMul (const 3) x
  have j (k : Fin 4) := natAdd base (const k.val)
  have l (k : ℕ) := natAdd (natMul (const 3) y) (const k)
  refine rawTag rows (.bar 0) (fun z r => adj (rowOf r (p z)) (col z.2.1))
    (fun r => ?_) (fst.comp (fst.comp fst))
  refine rawTag cols .aux (fun z c => adj (rowOf r (p z)) (colOf c (q z)))
    (fun c => ?_) (snd.comp (fst.comp fst))
  cases r <;> cases c <;> simp only [rowOf, colOf, adj] <;> try exact const _
  · rename_i k b i c
    exact boolOp (· && ·) (rawEq (j k) (l i.val)) (const _)
  · rename_i k b i c
    have a := rawEq (j k) (l i.val)
    have e := rawEq (j k) (natAdd (l i.val) (const 1))
    exact boolOp (· || ·) (boolOp (· && ·) (rawEq u v) (boolOp (· || ·)
        (boolOp (· && ·) a (const _)) (boolOp (· && ·) e (const _))))
      (boolOp (· && ·) (boolOp (· && ·) (rawLt u v) e) (const _))
  · rename_i r i c
    exact boolOp (· && ·) (rawEq (l i.val) (natAdd base (const _))) (const _)
  · rename_i r i c
    exact rawLink (hp.comp (fst.comp fst)) x (l i.val) v r c
  · exact boolOp (· && ·) (rawEq x y) (const _)

private theorem rawInstance : PolyRaw instanceOf := by
  have rs := rawLabels rows.length
  have cs := rawLabels cols.length
  have cells := rawProd (rs.comp zipIdx) (cs.comp zipIdx)
  have es := rawFilter (p := fun _ => selected) cells (snd.comp rawSelected)
  exact pair (rs.comp length) (pair (cs.comp length) (listMap (f := fun _ => indices) es
    (snd.comp (pair (fst.comp snd) (snd.comp snd)))))

open Cslib.Logic.LegacyPL
open MonotoneThreeSat (MonotoneThreeSatInstance)
open FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode polyConst)

private theorem rawAll {xs : α → List β} {p : α → β → Bool}
    (hx : PolyRaw xs) (hp : PolyRaw fun x : α × β => p x.1 x.2) :
    PolyRaw fun x => (xs x).all (p x) := by
  have h := rawFilter (p := fun x b => !(p x b)) hx (rawFn (!·) hp)
  refine (rawEq (h.comp length) (const 0)).congr fun x => ?_
  apply Bool.eq_iff_iff.mpr
  simp [List.filter_eq_nil_iff, List.all_eq_true]

private def literal (c : CNFClause) (i : ℕ) : Lit := ((c.drop i).take 1).headD (0,false)

private theorem rawLiteral (i : ℕ) : PolyRaw fun c => literal c i := by
  have head : PolyRaw (fun l : CNFClause => l.headD (0,false)) := by
    let d := bitEncode ((0,false) : Lit)
    refine ⟨fun x => firstFrame (x ++ delimit d),
      (polyAppend polyId (polyConst _)).comp polyFirstFrame, ?_⟩
    rintro (_ | ⟨a,l⟩)
    · change firstFrame (delimit d) = d
      simpa only [List.append_nil] using firstFrame_delimit d []
    · simp only [encode_cons, List.append_assoc, firstFrame_delimit, List.headD_cons]
  exact ((pair PolyRaw.id (const i)).comp dropTakeOne).comp head

private def triple (c : CNFClause) : Triple := (literal c 0, literal c 1, literal c 2)

private def valid (n : ℕ) (c : CNFClause) :=
  decide (c.length = 3) && c.all (fun l => decide (l.1 < n)) &&
    (c.all Prod.snd || c.all fun l => !l.2)

private def bad : Inst := (0, 0, [(0,0)])

private def convert (i : MonotoneThreeSatInstance) : Inst :=
  if i.2.all (valid i.1) then instanceOf (i.2.map triple) else bad

private theorem rawConvert : PolyRaw convert := by
  have test : PolyRaw fun p : MonotoneThreeSatInstance × CNFClause => valid p.1.1 p.2 := by
    have c : PolyRaw fun p : MonotoneThreeSatInstance × CNFClause => p.2 := snd
    have hv := rawAll (p := fun p l => decide (l.1 < p.1.1)) c
      (rawLt (snd.comp fst) (fst.comp (fst.comp fst)))
    have pos := rawAll (p := fun _ => Prod.snd) c (snd.comp snd)
    have neg := rawAll (p := fun _ l => !l.2) c (rawFn (!·) (snd.comp snd))
    exact boolOp (· && ·) (boolOp (· && ·) (rawEq (c.comp length) (const 3)) hv)
      (boolOp (· || ·) pos neg)
  have ok := rawAll (xs := fun p : MonotoneThreeSatInstance => p.2)
    (p := fun p => valid p.1) snd test
  have tri : PolyRaw triple := pair (rawLiteral 0) (pair (rawLiteral 1) (rawLiteral 2))
  exact PolyRaw.ite ok ((listMap (f := fun _ => triple) snd (snd.comp tri)).comp rawInstance)
    (const bad)

end Polynomial

open Cslib.Logic.LegacyPL
open MonotoneThreeSat (MonotoneThreeSatInstance monotoneThreeSatDec)

private theorem valid_iff (i : MonotoneThreeSatInstance) :
    i.2.all (valid i.1) = true ↔ MonotoneThreeSat.WellFormed i := by
  simp only [valid, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', MonotoneThreeSat.WellFormed, and_assoc]

private theorem sat_iff (s : ℕ → Bool) (c : CNFClause) (hc : c.length = 3) :
    sat s (triple c) ↔ c.Satisfies s := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨z,zs⟩⟩⟩⟩ <;> simp at hc
  change (s a.1 = a.2 ∨ s b.1 = b.2 ∨ s d.1 = d.2) ↔ _
  simp [CNFClause.Satisfies, CNFLiteral.Satisfies]

private theorem formula_iff (i : MonotoneThreeSatInstance) (hi : MonotoneThreeSat.WellFormed i) :
    (∃ s, ∀ t ∈ i.2.map triple, sat s t) ↔ MonotoneThreeSat.MonotoneThreeSatFeasible i := by
  constructor
  · rintro ⟨s,hs⟩
    let a := List.ofFn fun j : Fin i.1 => s j.val
    refine ⟨a,List.length_ofFn, fun c hc => ?_⟩
    obtain ⟨l, hl, val⟩ := (sat_iff s c (hi c hc).1).mp (hs _ (List.mem_map_of_mem hc))
    have hb := (hi c hc).2.1 l hl
    refine ⟨l,hl,?_⟩
    change a.getD l.1 false = l.2
    rw [List.getD_eq_getElem _ _ (by simpa [a] using hb)]
    simpa [a] using val
  · rintro ⟨a, -, ha⟩
    refine ⟨fun v => a.getD v false, fun t ht => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    exact (sat_iff _ c (hi c hc).1).mpr (ha c hc)

private theorem convert_correct (i : MonotoneThreeSatInstance) :
    (MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSat.MonotoneThreeSatFeasible i) ↔
    (WellFormed (convert i) ∧ GridIntersectionGraphRecognitionFeasible (convert i)) := by
  unfold convert
  split
  · rename_i h
    have hi := (valid_iff i).mp h
    rw [and_iff_right hi, graph_correct, formula_iff i hi, instanceOf, and_iff_right (graph_wf _ _)]
  · rename_i h
    simp [show ¬MonotoneThreeSat.WellFormed i from (valid_iff i).not.mp h, WellFormed, bad]

/-- **SAT reduces to GRID INTERSECTION GRAPH RECOGNITION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Kratochvíl (1994). -/
public theorem satDec_polyManyOneRed_gridIntersectionGraphRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec gridIntersectionGraphRecognitionDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim bad convert),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
            FrameLoop.polyDecodable_bool)))) rawConvert bad).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none =>
    simp [monotoneThreeSatDec, gridIntersectionGraphRecognitionDec, hx, bad, WellFormed]
  | some i =>
    simp only [monotoneThreeSatDec, gridIntersectionGraphRecognitionDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (convert_correct i)

end MetaMathlibExt.Complexity.NPComplete.GridIntersectionGraphRecognition
