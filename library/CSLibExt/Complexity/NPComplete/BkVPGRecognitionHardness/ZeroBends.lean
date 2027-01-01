/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GridIntersectionGraphRecognitionDefs
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Straight
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# GRID INTERSECTION GRAPH RECOGNITION reduces to RECOGNITION OF B₀-VPG graphs

Every edge `uw` of a bipartite graph gets a private induced four-cycle `u, w, t, s`. In a model by
grid paths without bends, that is by horizontal and vertical segments, the four-cycle forces the
segments of `u` and `w` to cross: they are neither collinear nor a single point. So along each edge
the two segments have opposite directions. Swapping coordinates where the segment of the first side
is vertical, and separating the two classes, gives a grid intersection model. Conversely, a grid
intersection model, scaled by four, leaves room for the four-cycles next to each crossing.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition
open MetaMathlibExt.Complexity.NPComplete.GridIntersectionGraphRecognition

/- Of an induced four-cycle `u, w, p, q` of segments, the segments `u` and `w` cross: they have
opposite directions and more than one point each. -/
private theorem Seg.cross_of_cycle {u w p q : Seg} (hu : u.a ≤ u.b) (hw : w.a ≤ w.b)
    (hp : p.a ≤ p.b)
    (hq : q.a ≤ q.b) (h₁ : u.Meets w) (h₂ : w.Meets p) (h₃ : p.Meets q) (h₄ : q.Meets u)
    (h₅ : ¬u.Meets p) (h₆ : ¬w.Meets q) : u.horiz ≠ w.horiz ∧ u.a < u.b ∧ w.a < w.b := by
  obtain ⟨hu', uc, ua, ub⟩ := u
  obtain ⟨hw', wc, wa, wb⟩ := w
  obtain ⟨hp', pc, pa, pb⟩ := p
  obtain ⟨hq', qc, qa, qb⟩ := q
  simp only at *
  cases hu' <;> cases hw' <;> cases hp' <;> cases hq' <;>
    simp only [Seg.Meets, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false] at * <;>
    first | (exfalso; omega) | exact ⟨by decide, by omega, by omega⟩

private theorem Seg.meets_comm {s t : Seg} : s.Meets t ↔ t.Meets s := by
  unfold Seg.Meets
  split_ifs with h₁ h₂ h₂
  · omega
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · omega

abbrev Src := GridIntersectionGraphRecognitionInstance

/-! ### The graph -/

/- The vertices: the two sides, and the two new vertices of the four-cycle of the `j`-th edge. -/
inductive Kind where
  | row (u : ℕ)
  | col (w : ℕ)
  | top (j : ℕ)
  | side (j : ℕ)

def code (a b : ℕ) : Kind → ℕ
  | .row u => u
  | .col w => a + w
  | .top j => a + b + 2 * j
  | .side j => a + b + 2 * j + 1

def Valid (i : Src) : Kind → Prop
  | .row u => u < i.1
  | .col w => w < i.2.1
  | .top j => j < i.2.2.length
  | .side j => j < i.2.2.length

def kindOf (a b x : ℕ) : Kind :=
  if x < a then .row x else if x < a + b then .col (x - a)
  else if (x - (a + b)) % 2 = 0 then .top ((x - (a + b)) / 2) else .side ((x - (a + b)) / 2)

theorem code_kindOf (a b x : ℕ) : code a b (kindOf a b x) = x := by
  unfold kindOf
  split_ifs <;> simp only [code] <;> omega

theorem valid_kindOf {i : Src} {x : ℕ} (hx : x < i.1 + i.2.1 + 2 * i.2.2.length) :
    Valid i (kindOf i.1 i.2.1 x) := by
  unfold kindOf
  split_ifs <;> simp only [Valid] <;> omega

private theorem kindOf_code {i : Src} {k : Kind} (hk : Valid i k) :
    kindOf i.1 i.2.1 (code i.1 i.2.1 k) = k := by
  cases k with
  | row u =>
    have h : u < i.1 := hk
    simp only [kindOf, code, h, ↓reduceIte]
  | col w =>
    have h : w < i.2.1 := hk
    simp only [kindOf, code, show ¬i.1 + w < i.1 by omega, show i.1 + w < i.1 + i.2.1 by omega,
      ↓reduceIte, Kind.col.injEq]
    omega
  | top j =>
    simp only [kindOf, code, show ¬i.1 + i.2.1 + 2 * j < i.1 by omega,
      show ¬i.1 + i.2.1 + 2 * j < i.1 + i.2.1 by omega,
      show (i.1 + i.2.1 + 2 * j - (i.1 + i.2.1)) % 2 = 0 by omega, ↓reduceIte, Kind.top.injEq]
    omega
  | side j =>
    simp only [kindOf, code, show ¬i.1 + i.2.1 + 2 * j + 1 < i.1 by omega,
      show ¬i.1 + i.2.1 + 2 * j + 1 < i.1 + i.2.1 by omega,
      show ¬(i.1 + i.2.1 + 2 * j + 1 - (i.1 + i.2.1)) % 2 = 0 by omega, ↓reduceIte,
      Kind.side.injEq]
    omega

/- The edges, each in one direction. -/
def Dir (E : List (ℕ × ℕ)) : Kind → Kind → Prop
  | .row u, .col w => (u, w) ∈ E
  | .col w, .top j => ∃ u, E[j]? = some (u, w)
  | .top j, .side j' => j = j'
  | .side j, .row u => ∃ w, E[j]? = some (u, w)
  | _, _ => False

def gadget (a b : ℕ) (e : (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) :=
  [(e.1.1, a + e.1.2), (a + e.1.2, a + b + 2 * e.2), (a + b + 2 * e.2, a + b + 2 * e.2 + 1),
    (a + b + 2 * e.2 + 1, e.1.1)]

def build (i : Src) : BkVPGInstance :=
  (i.1 + i.2.1 + 2 * i.2.2.length, i.2.2.zipIdx.flatMap (gadget i.1 i.2.1))

def InRange (i : Src) : Prop := ∀ e ∈ i.2.2, e.1 < i.1 ∧ e.2 < i.2.1

private theorem mem_zipIdx' {E : List (ℕ × ℕ)} {e : ℕ × ℕ} {j : ℕ} :
    (e, j) ∈ E.zipIdx ↔ E[j]? = some e := by
  rw [List.mem_zipIdx_iff_getElem?]

private theorem mem_build {i : Src} (hr : InRange i) {x y : ℕ} :
    (x, y) ∈ (build i).2 ↔ ∃ k₁ k₂, Valid i k₁ ∧ Valid i k₂ ∧ Dir i.2.2 k₁ k₂ ∧
      x = code i.1 i.2.1 k₁ ∧ y = code i.1 i.2.1 k₂ := by
  obtain ⟨a, b, E⟩ := i
  have key : (x, y) ∈ (build (a, b, E)).2 ↔ ∃ j u w, E[j]? = some (u, w) ∧
      (x, y) ∈ gadget a b ((u, w), j) := by
    simp only [build, List.mem_flatMap]
    constructor
    · rintro ⟨⟨⟨u, w⟩, j⟩, hj, hm⟩
      exact ⟨j, u, w, mem_zipIdx'.mp hj, hm⟩
    · rintro ⟨j, u, w, hj, hm⟩
      exact ⟨((u, w), j), mem_zipIdx'.mpr hj, hm⟩
  rw [key]
  constructor
  · rintro ⟨j, u, w, hj, hm⟩
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    have he := hr _ (List.mem_of_getElem? hj)
    simp only at he
    simp only [gadget, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨.row u, .col w, he.1, he.2, List.mem_of_getElem? hj, hx, hy⟩
    · exact ⟨.col w, .top j, he.2, hj', ⟨u, hj⟩, hx, hy⟩
    · exact ⟨.top j, .side j, hj', hj', rfl, hx, hy⟩
    · exact ⟨.side j, .row u, hj', he.1, ⟨w, hj⟩, hx, hy⟩
  · rintro ⟨k₁, k₂, v₁, v₂, hd, rfl, rfl⟩
    match k₁, k₂, v₁, v₂, hd with
    | .row u, .col w, _, _, hd =>
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
      exact ⟨j, u, w, hj, by simp [gadget, code]⟩
    | .col w, .top j, _, _, ⟨u, hj⟩ => exact ⟨j, u, w, hj, by simp [gadget, code]⟩
    | .top j, .side j', v, _, hd =>
      have e : j = j' := hd
      subst e
      have hj : j < E.length := v
      exact ⟨j, E[j].1, E[j].2, List.getElem?_eq_getElem hj, by simp [gadget, code]⟩
    | .side j, .row u, _, _, ⟨w, hj⟩ => exact ⟨j, u, w, hj, by simp [gadget, code]⟩

private theorem code_lt {i : Src} {k : Kind} (hk : Valid i k) :
    code i.1 i.2.1 k < (build i).1 := by
  cases k <;> simp only [Valid] at hk <;> simp only [code, build] <;> omega

private theorem code_inj {i : Src} {k₁ k₂ : Kind} (h₁ : Valid i k₁) (h₂ : Valid i k₂)
    (e : code i.1 i.2.1 k₁ = code i.1 i.2.1 k₂) : k₁ = k₂ := by
  rw [← kindOf_code h₁, ← kindOf_code h₂, e]

theorem mem_build_code {i : Src} (hr : InRange i) {k₁ k₂ : Kind} (h₁ : Valid i k₁)
    (h₂ : Valid i k₂) : (code i.1 i.2.1 k₁, code i.1 i.2.1 k₂) ∈ (build i).2 ↔ Dir i.2.2 k₁ k₂ := by
  rw [mem_build hr]
  constructor
  · rintro ⟨k₁', k₂', v₁, v₂, hd, e₁, e₂⟩
    rwa [code_inj h₁ v₁ e₁, code_inj h₂ v₂ e₂]
  · exact fun hd => ⟨k₁, k₂, h₁, h₂, hd, rfl, rfl⟩

/- Adjacency between the vertices of two kinds. -/
private theorem adj_code {i : Src} (hr : InRange i) {k₁ k₂ : Kind} (h₁ : Valid i k₁)
    (h₂ : Valid i k₂) :
    (Graph (build i)).Adj ⟨_, code_lt h₁⟩ ⟨_, code_lt h₂⟩ ↔
      k₁ ≠ k₂ ∧ (Dir i.2.2 k₁ k₂ ∨ Dir i.2.2 k₂ k₁) := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
    Fin.mk.injEq]
  rw [mem_build_code hr h₁ h₂, mem_build_code hr h₂ h₁]
  constructor
  · rintro ⟨hne, hd⟩
    exact ⟨fun e => hne (congrArg _ e), hd⟩
  · rintro ⟨hne, hd⟩
    exact ⟨fun e => hne (code_inj h₁ h₂ e), hd⟩

/-! ### From a model without bends to a grid intersection model -/

theorem feasible_of_bkVPG {i : Src} (hr : InRange i) (h : IsBkVPG 0 (Graph (build i))) :
    GridIntersectionGraphRecognitionFeasible i := by
  obtain ⟨P, hP, hadj⟩ := h
  choose s hs using fun v => seg_of_path (hP v).1 (Nat.le_zero.mp (hP v).2)
  let seg (k : Kind) : Seg :=
    if h : code i.1 i.2.1 k < (build i).1 then s ⟨_, h⟩ else ⟨true, 0, 0, 0⟩
  have seg_eq {k : Kind} (hk : Valid i k) : seg k = s ⟨_, code_lt hk⟩ := by
    simp only [seg, code_lt hk, ↓reduceDIte]
  have seg_ok {k : Kind} (hk : Valid i k) : (seg k).a ≤ (seg k).b := by
    rw [seg_eq hk]; exact (hs _).1
  have meets {k₁ k₂ : Kind} (h₁ : Valid i k₁) (h₂ : Valid i k₂) (hne : k₁ ≠ k₂) :
      (seg k₁).Meets (seg k₂) ↔ Dir i.2.2 k₁ k₂ ∨ Dir i.2.2 k₂ k₁ := by
    rw [seg_eq h₁, seg_eq h₂, ← Seg.meets_iff (hs _).1 (hs _).1]
    have hv : (⟨_, code_lt h₁⟩ : Fin (build i).1) ≠ ⟨_, code_lt h₂⟩ :=
      fun e => hne (code_inj h₁ h₂ (Fin.mk.inj_iff.mp e))
    rw [← (adj_code hr h₁ h₂).trans (and_iff_right hne), hadj _ _ hv]
    exact exists_congr fun p => and_congr ((hs _).2 p).symm ((hs _).2 p).symm
  -- Along each edge the two segments cross.
  have cross {u w : ℕ} (he : (u, w) ∈ i.2.2) :
      (seg (.row u)).horiz ≠ (seg (.col w)).horiz := by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    have hj' : j < i.2.2.length := (List.getElem?_eq_some_iff.mp hj).1
    have hu : Valid i (.row u) := (hr _ he).1
    have hw : Valid i (.col w) := (hr _ he).2
    have ht : Valid i (.top j) := hj'
    have hs' : Valid i (.side j) := hj'
    refine (Seg.cross_of_cycle (seg_ok hu) (seg_ok hw) (seg_ok ht) (seg_ok hs') ?_ ?_ ?_ ?_ ?_
      ?_).1
    · exact (meets hu hw (by simp)).mpr (.inl he)
    · exact (meets hw ht (by simp)).mpr (.inl ⟨u, hj⟩)
    · exact (meets ht hs' (by simp)).mpr (.inl rfl)
    · exact (meets hs' hu (by simp)).mpr (.inl ⟨w, hj⟩)
    · rw [meets hu ht (by simp)]; simp [Dir]
    · rw [meets hw hs' (by simp)]; simp [Dir]
  -- Coordinates of the two classes are separated by `M`.
  let M := 1 + ∑ v : Fin (build i).1, ((s v).c + (s v).a + (s v).b)
  have bound {k : Kind} (hk : Valid i k) : (seg k).c < M ∧ (seg k).a < M ∧ (seg k).b < M := by
    rw [seg_eq hk]
    have := Finset.single_le_sum (f := fun v : Fin (build i).1 => (s v).c + (s v).a + (s v).b)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨_, code_lt hk⟩)
    omega
  let shift (f : Bool) (z : ℕ) : ℕ := if f then z + M else z
  let fU (u : ℕ) : Bool := !(seg (.row u)).horiz
  let fW (w : ℕ) : Bool := (seg (.col w)).horiz
  refine ⟨fun u => (shift (fU u) (seg (.row u)).c, shift (fU u) (seg (.row u)).a,
      shift (fU u) (seg (.row u)).b),
    fun w => (shift (fW w) (seg (.col w)).c, shift (fW w) (seg (.col w)).a,
      shift (fW w) (seg (.col w)).b), ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    have := seg_ok (k := .row u) u.2
    simp only [shift]; split <;> omega
  · intro w
    have := seg_ok (k := .col w) w.2
    simp only [shift]; split <;> omega
  · intro u u' hne
    have hu : Valid i (.row u) := u.2
    have hu' : Valid i (.row u') := u'.2
    have hm := (meets hu hu' (by simpa [Fin.val_inj] using hne)).not.mpr (by simp [Dir])
    have b₁ := bound hu
    have b₂ := bound hu'
    simp only [Seg.Meets] at hm
    simp only [shift, fU]
    cases e₁ : (seg (.row u)).horiz <;> cases e₂ : (seg (.row u')).horiz <;>
      simp only [e₁, e₂, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hm ⊢ <;>
      omega
  · intro w w' hne
    have hw : Valid i (.col w) := w.2
    have hw' : Valid i (.col w') := w'.2
    have hm := (meets hw hw' (by simpa [Fin.val_inj] using hne)).not.mpr (by simp [Dir])
    have b₁ := bound hw
    have b₂ := bound hw'
    simp only [Seg.Meets] at hm
    simp only [shift, fW]
    cases e₁ : (seg (.col w)).horiz <;> cases e₂ : (seg (.col w')).horiz <;>
      simp only [e₁, e₂, Bool.false_eq_true, ↓reduceIte] at hm ⊢ <;> omega
  · intro u w
    have hu : Valid i (.row u) := u.2
    have hw : Valid i (.col w) := w.2
    have hm : (seg (.row u)).Meets (seg (.col w)) ↔ ((u : ℕ), (w : ℕ)) ∈ i.2.2 := by
      rw [meets hu hw (by simp)]; simp [Dir]
    have hc : (seg (.row u)).Meets (seg (.col w)) →
        (seg (.row u)).horiz ≠ (seg (.col w)).horiz := fun h => cross (hm.mp h)
    have b₁ := bound hu
    have b₂ := bound hw
    rw [← hm]
    simp only [Seg.Meets, shift, fU, fW] at hc ⊢
    cases e₁ : (seg (.row u)).horiz <;> cases e₂ : (seg (.col w)).horiz <;>
      simp only [e₁, e₂, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
        ne_eq, not_true_eq_false, imp_false, Bool.true_eq_false, not_false_eq_true] at hc ⊢ <;>
      omega

/-! ### From a grid intersection model to a model without bends -/

/- The layout: segments scaled by four and lengthened by one at each end, with the four-cycle of
each edge in the unit square above and to the right of its crossing. -/
private def layout (E : List (ℕ × ℕ)) (H V : ℕ → ℕ × ℕ × ℕ) : Kind → Seg
  | .row u => ⟨true, 4 * (H u).1 + 4, 4 * (H u).2.1 + 3, 4 * (H u).2.2 + 5⟩
  | .col w => ⟨false, 4 * (V w).1 + 4, 4 * (V w).2.1 + 3, 4 * (V w).2.2 + 5⟩
  | .top j => ⟨true, 4 * (H (E[j]?.getD (0, 0)).1).1 + 5, 4 * (V (E[j]?.getD (0, 0)).2).1 + 4,
      4 * (V (E[j]?.getD (0, 0)).2).1 + 5⟩
  | .side j => ⟨false, 4 * (V (E[j]?.getD (0, 0)).2).1 + 5, 4 * (H (E[j]?.getD (0, 0)).1).1 + 4,
      4 * (H (E[j]?.getD (0, 0)).1).1 + 5⟩

private theorem layout_ok (E : List (ℕ × ℕ)) {H V : ℕ → ℕ × ℕ × ℕ}
    (hH : ∀ u, (H u).2.1 ≤ (H u).2.2) (hV : ∀ w, (V w).2.1 ≤ (V w).2.2) (k : Kind) :
    (layout E H V k).a ≤ (layout E H V k).b := by
  cases k with
  | row u => have := hH u; simp only [layout]; omega
  | col w => have := hV w; simp only [layout]; omega
  | top j => simp only [layout]; omega
  | side j => simp only [layout]; omega

/- A grid intersection model, indexed by natural numbers. -/
private structure Model (i : Src) (H V : ℕ → ℕ × ℕ × ℕ) : Prop where
  rows : ∀ u u', u < i.1 → u' < i.1 → u ≠ u' →
    (H u).1 ≠ (H u').1 ∨ (H u).2.2 < (H u').2.1 ∨ (H u').2.2 < (H u).2.1
  cols : ∀ w w', w < i.2.1 → w' < i.2.1 → w ≠ w' →
    (V w).1 ≠ (V w').1 ∨ (V w).2.2 < (V w').2.1 ∨ (V w').2.2 < (V w).2.1
  rowOk : ∀ u, (H u).2.1 ≤ (H u).2.2
  colOk : ∀ w, (V w).2.1 ≤ (V w).2.2
  hit : ∀ u w, u < i.1 → w < i.2.1 → ((u, w) ∈ i.2.2 ↔
    ((H u).2.1 ≤ (V w).1 ∧ (V w).1 ≤ (H u).2.2 ∧ (V w).2.1 ≤ (H u).1 ∧ (H u).1 ≤ (V w).2.2))

/- A row at the height of an edge whose abscissa it covers is the row of that edge. -/
private theorem Model.row_eq {i : Src} {H V : ℕ → ℕ × ℕ × ℕ} (m : Model i H V) (hr : InRange i)
    {u u' w : ℕ} (hu : u < i.1)
    (he : (u', w) ∈ i.2.2) (h₁ : (H u).1 = (H u').1) (h₂ : (H u).2.1 ≤ (V w).1)
    (h₃ : (V w).1 ≤ (H u).2.2) : u = u' := by
  have r := hr _ he
  have := (m.hit u' w r.1 r.2).mp he
  by_contra hne
  have := m.rows u u' hu r.1 hne
  omega

private theorem Model.col_eq {i : Src} {H V : ℕ → ℕ × ℕ × ℕ} (m : Model i H V) (hr : InRange i)
    {w w' u : ℕ} (hw : w < i.2.1)
    (he : (u, w') ∈ i.2.2) (h₁ : (V w).1 = (V w').1) (h₂ : (V w).2.1 ≤ (H u).1)
    (h₃ : (H u).1 ≤ (V w).2.2) : w = w' := by
  have r := hr _ he
  have := (m.hit u w' r.1 r.2).mp he
  by_contra hne
  have := m.cols w w' hw r.2 hne
  omega

/- Two edges with the same crossing are equal. -/
private theorem Model.edge_eq {i : Src} {H V : ℕ → ℕ × ℕ × ℕ} (m : Model i H V) (hr : InRange i)
    (hnd : i.2.2.Nodup) {j j' : ℕ} (hj : j < i.2.2.length) (hj' : j' < i.2.2.length)
    (h₁ : (H i.2.2[j].1).1 = (H i.2.2[j'].1).1) (h₂ : (V i.2.2[j].2).1 = (V i.2.2[j'].2).1) :
    j = j' := by
  have m₁ : (i.2.2[j].1, i.2.2[j].2) ∈ i.2.2 := List.getElem_mem hj
  have m₂ : (i.2.2[j'].1, i.2.2[j'].2) ∈ i.2.2 := List.getElem_mem hj'
  have e₁ := hr _ m₁
  have e₂ := hr _ m₂
  have t₁ := (m.hit _ _ e₁.1 e₁.2).mp m₁
  have t₂ := (m.hit _ _ e₂.1 e₂.2).mp m₂
  dsimp only at t₁ t₂
  have hu : i.2.2[j].1 = i.2.2[j'].1 := m.row_eq hr e₁.1 m₂ h₁ (by omega) (by omega)
  have hw : i.2.2[j].2 = i.2.2[j'].2 :=
    m.col_eq hr e₁.2 m₂ h₂ (by rw [← hu]; omega) (by rw [← hu]; omega)
  exact (hnd.getElem_inj_iff).mp (Prod.ext hu hw)

private def Kind.idx : Kind → ℕ
  | .row _ => 0
  | .col _ => 1
  | .top _ => 2
  | .side _ => 3

private theorem layout_meets_aux {i : Src} {H V : ℕ → ℕ × ℕ × ℕ} (m : Model i H V)
    (hr : InRange i) (hnd : i.2.2.Nodup) {k₁ k₂ : Kind} (h₁ : Valid i k₁) (h₂ : Valid i k₂)
    (hne : k₁ ≠ k₂) (hle : k₁.idx ≤ k₂.idx) :
    (layout i.2.2 H V k₁).Meets (layout i.2.2 H V k₂) ↔ Dir i.2.2 k₁ k₂ ∨ Dir i.2.2 k₂ k₁ := by
  have get {j : ℕ} (hj : j < i.2.2.length) : i.2.2[j]?.getD (0, 0) = i.2.2[j] := by
    simp [List.getElem?_eq_getElem hj]
  have mem {j : ℕ} (hj : j < i.2.2.length) : (i.2.2[j].1, i.2.2[j].2) ∈ i.2.2 :=
    List.getElem_mem hj
  have hitj {j : ℕ} (hj : j < i.2.2.length) := (m.hit _ _ (hr _ (mem hj)).1 (hr _ (mem hj)).2).mp
    (mem hj)
  have colTop {w j : ℕ} (hj : j < i.2.2.length) :
      (∃ u, i.2.2[j]? = some (u, w)) ↔ i.2.2[j].2 = w := by
    rw [List.getElem?_eq_getElem hj]
    constructor
    · rintro ⟨u, hu⟩; rw [Option.some.inj hu]
    · intro e; exact ⟨i.2.2[j].1, by rw [← e]⟩
  have sideRow {u j : ℕ} (hj : j < i.2.2.length) :
      (∃ w, i.2.2[j]? = some (u, w)) ↔ i.2.2[j].1 = u := by
    rw [List.getElem?_eq_getElem hj]
    constructor
    · rintro ⟨w, hw⟩; rw [Option.some.inj hw]
    · intro e; exact ⟨i.2.2[j].2, by rw [← e]⟩
  match k₁, k₂, h₁, h₂, hne, hle with
  | .row u, .row u', (hu : u < i.1), (hu' : u' < i.1), hne, _ =>
    have := m.rows u u' hu hu' (fun e => hne (e ▸ rfl))
    have := m.rowOk u
    have := m.rowOk u'
    simp only [layout, Seg.Meets, Dir, ↓reduceIte, or_self, iff_false]
    omega
  | .row u, .col w, (hu : u < i.1), (hw : w < i.2.1), _, _ =>
    simp only [layout, Seg.Meets, Dir, Bool.true_eq_false, ↓reduceIte, or_false]
    rw [m.hit u w hu hw]
    constructor <;> intro h <;> omega
  | .row u, .top j, _, (hj : j < i.2.2.length), _, _ =>
    simp only [layout, Seg.Meets, Dir, ↓reduceIte, or_self, iff_false, get hj]
    omega
  | .row u, .side j, (hu : u < i.1), (hj : j < i.2.2.length), _, _ =>
    simp only [layout, Seg.Meets, Dir, Bool.true_eq_false, ↓reduceIte, false_or, get hj,
      sideRow hj]
    have := hitj hj
    dsimp only at this
    constructor
    · intro h
      exact (m.row_eq hr hu (mem hj) (by omega) (by omega) (by omega)).symm
    · intro e
      subst e
      omega
  | .col w, .col w', (hw : w < i.2.1), (hw' : w' < i.2.1), hne, _ =>
    have := m.cols w w' hw hw' (fun e => hne (e ▸ rfl))
    have := m.colOk w
    have := m.colOk w'
    simp only [layout, Seg.Meets, Dir, ↓reduceIte, or_self, iff_false]
    omega
  | .col w, .top j, (hw : w < i.2.1), (hj : j < i.2.2.length), _, _ =>
    simp only [layout, Seg.Meets, Dir, Bool.false_eq_true, ↓reduceIte, or_false, get hj,
      colTop hj]
    have := hitj hj
    dsimp only at this
    constructor
    · intro h
      exact (m.col_eq hr hw (mem hj) (by omega) (by omega) (by omega)).symm
    · intro e
      subst e
      omega
  | .col w, .side j, _, (hj : j < i.2.2.length), _, _ =>
    simp only [layout, Seg.Meets, Dir, ↓reduceIte, or_self, iff_false, get hj]
    omega
  | .top j, .top j', (hj : j < i.2.2.length), (hj' : j' < i.2.2.length), hne, _ =>
    have hjj : j ≠ j' := fun e => hne (e ▸ rfl)
    simp only [layout, Seg.Meets, Dir, ↓reduceIte, or_self, iff_false, get hj, get hj']
    intro h
    exact hjj (m.edge_eq hr hnd hj hj' (by omega) (by omega))
  | .top j, .side j', (hj : j < i.2.2.length), (hj' : j' < i.2.2.length), _, _ =>
    simp only [layout, Seg.Meets, Dir, Bool.true_eq_false, ↓reduceIte, or_false, get hj,
      get hj']
    constructor
    · intro h
      exact m.edge_eq hr hnd hj hj' (by omega) (by omega)
    · rintro rfl
      omega
  | .side j, .side j', (hj : j < i.2.2.length), (hj' : j' < i.2.2.length), hne, _ =>
    have hjj : j ≠ j' := fun e => hne (e ▸ rfl)
    simp only [layout, Seg.Meets, Dir, ↓reduceIte, or_self, iff_false, get hj, get hj']
    intro h
    exact hjj (m.edge_eq hr hnd hj hj' (by omega) (by omega))
  | .col _, .row _, _, _, _, hle => simp [Kind.idx] at hle
  | .top _, .row _, _, _, _, hle => simp [Kind.idx] at hle
  | .top _, .col _, _, _, _, hle => simp [Kind.idx] at hle
  | .side _, .row _, _, _, _, hle => simp [Kind.idx] at hle
  | .side _, .col _, _, _, _, hle => simp [Kind.idx] at hle
  | .side _, .top _, _, _, _, hle => simp [Kind.idx] at hle

private theorem layout_meets {i : Src} {H V : ℕ → ℕ × ℕ × ℕ} (m : Model i H V)
    (hr : InRange i) (hnd : i.2.2.Nodup) {k₁ k₂ : Kind} (h₁ : Valid i k₁) (h₂ : Valid i k₂)
    (hne : k₁ ≠ k₂) :
    (layout i.2.2 H V k₁).Meets (layout i.2.2 H V k₂) ↔ Dir i.2.2 k₁ k₂ ∨ Dir i.2.2 k₂ k₁ := by
  rcases le_total k₁.idx k₂.idx with hle | hle
  · exact layout_meets_aux m hr hnd h₁ h₂ hne hle
  · rw [Seg.meets_comm, or_comm]
    exact layout_meets_aux m hr hnd h₂ h₁ (Ne.symm hne) hle

private theorem adj_iff_kind {i : Src} (hr : InRange i) (x y : Fin (build i).1) :
    (Graph (build i)).Adj x y ↔ x ≠ y ∧ (Dir i.2.2 (kindOf i.1 i.2.1 x) (kindOf i.1 i.2.1 y) ∨
      Dir i.2.2 (kindOf i.1 i.2.1 y) (kindOf i.1 i.2.1 x)) := by
  have hx := valid_kindOf (i := i) x.2
  have hy := valid_kindOf (i := i) y.2
  have e₁ := mem_build_code hr hx hy
  have e₂ := mem_build_code hr hy hx
  rw [code_kindOf, code_kindOf] at e₁ e₂
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, e₁, e₂]

private theorem bkVPG_of_feasible {i : Src} (hr : InRange i) (hnd : i.2.2.Nodup)
    (h : GridIntersectionGraphRecognitionFeasible i) : IsBkVPG 0 (Graph (build i)) := by
  obtain ⟨h, v, hh, hv, hU, hW, hE⟩ := h
  let H (u : ℕ) : ℕ × ℕ × ℕ := if hu : u < i.1 then h ⟨u, hu⟩ else (0, 0, 0)
  let V (w : ℕ) : ℕ × ℕ × ℕ := if hw : w < i.2.1 then v ⟨w, hw⟩ else (0, 0, 0)
  have m : Model i H V :=
    { rows := fun u u' hu hu' hne => by
        simpa [H, hu, hu'] using hU ⟨u, hu⟩ ⟨u', hu'⟩ (by simpa [Fin.ext_iff] using hne)
      cols := fun w w' hw hw' hne => by
        simpa [V, hw, hw'] using hW ⟨w, hw⟩ ⟨w', hw'⟩ (by simpa [Fin.ext_iff] using hne)
      rowOk := fun u => by
        by_cases hu : u < i.1
        · simpa [H, hu] using hh ⟨u, hu⟩
        · simp [H, hu]
      colOk := fun w => by
        by_cases hw : w < i.2.1
        · simpa [V, hw] using hv ⟨w, hw⟩
        · simp [V, hw]
      hit := fun u w hu hw => by simpa [H, V, hu, hw] using hE ⟨u, hu⟩ ⟨w, hw⟩ }
  refine ⟨fun x => (layout i.2.2 H V (kindOf i.1 i.2.1 x)).points, fun x => ?_,
    fun x y hxy => ?_⟩
  · have := Seg.isGridPath_points (layout_ok i.2.2 m.rowOk m.colOk (kindOf i.1 i.2.1 x))
    exact ⟨this.1, this.2.le⟩
  · have hx := valid_kindOf (i := i) x.2
    have hy := valid_kindOf (i := i) y.2
    have hne : kindOf i.1 i.2.1 x ≠ kindOf i.1 i.2.1 y := fun e => hxy (Fin.ext (by
      rw [← code_kindOf i.1 i.2.1 x, ← code_kindOf i.1 i.2.1 y, e]))
    rw [adj_iff_kind hr, and_iff_right hxy, ← layout_meets m hr hnd hx hy hne,
      ← Seg.meets_iff (layout_ok i.2.2 m.rowOk m.colOk _) (layout_ok i.2.2 m.rowOk m.colOk _)]
    simp only [Seg.mem_points]

/-! ### Well-formedness -/

private theorem gadget_nodup (a b : ℕ) (e : (ℕ × ℕ) × ℕ) (he : e.1.1 < a) :
    (gadget a b e).Nodup := by
  simp only [gadget, List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true, not_false_eq_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega

theorem wellFormed_build {i : Src} (hr : InRange i) :
    WellFormed (build i) ↔ i.2.2.Nodup := by
  obtain ⟨a, b, E⟩ := i
  constructor
  · intro hw
    have single (l : List ((ℕ × ℕ) × ℕ)) :
        l.flatMap (fun x => [(x.1.1, a + x.1.2)]) = l.map (fun x => (x.1.1, a + x.1.2)) := by
      induction l with
      | nil => rfl
      | cons x xs ih => simp [ih]
    have hf : (build (a, b, E)).2.filter (fun e => decide (e.1 < a)) =
        E.map fun e => (e.1, a + e.2) := by
      simp only [build, List.filter_flatMap]
      rw [List.flatMap_congr (g := fun x => [(x.1.1, a + x.1.2)]), single]
      · conv_rhs => rw [← List.zipIdx_map_fst 0 E]
        rw [List.map_map]
        rfl
      · intro x hx
        obtain ⟨⟨u, w⟩, j⟩ := x
        have he := hr (u, w) (List.mem_of_getElem? (mem_zipIdx'.mp hx))
        simp only at he
        simp only [gadget, List.filter_cons, List.filter_nil, decide_eq_true_eq, he.1,
          show ¬(a + w < a) by omega, show ¬(a + b + 2 * j < a) by omega,
          show ¬(a + b + 2 * j + 1 < a) by omega, ↓reduceIte]
    have := (hw.1.filter (fun e => decide (e.1 < a)))
    rw [hf] at this
    exact List.Nodup.of_map _ this
  · intro hnd
    refine ⟨?_, fun e he => ?_⟩
    · rw [build, List.nodup_flatMap]
      refine ⟨fun x hx => gadget_nodup a b x ?_, ?_⟩
      · obtain ⟨⟨u, w⟩, j⟩ := x
        exact (hr (u, w) (List.mem_of_getElem? (mem_zipIdx'.mp hx))).1
      · rw [List.pairwise_iff_getElem]
        intro t t' ht ht' htt' x hx hx'
        simp only [List.length_zipIdx] at ht ht'
        simp only [List.getElem_zipIdx, Nat.zero_add, gadget, List.mem_cons, List.not_mem_nil,
          or_false] at hx hx'
        have r₁ := hr _ (List.getElem_mem ht)
        have r₂ := hr _ (List.getElem_mem ht')
        dsimp only at r₁ r₂ hnd ht ht' hx hx' ⊢
        rcases hx with rfl | rfl | rfl | rfl <;>
          rcases hx' with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> try omega
        exact absurd ((hnd.getElem_inj_iff).mp (Prod.ext h.1 (by omega))) (by omega)
    · obtain ⟨x, y⟩ := e
      obtain ⟨k₁, k₂, v₁, v₂, hd, rfl, rfl⟩ := (mem_build hr).mp he
      refine ⟨code_lt v₁, code_lt v₂, fun e => ?_, fun he' => ?_⟩
      · have := code_inj v₁ v₂ e
        subst this
        cases k₁ <;> simp [Dir] at hd
      · obtain ⟨k₂', k₁', v₂', v₁', hd', e₂, e₁⟩ := (mem_build hr).mp he'
        rw [← code_inj v₂ v₂' e₂, ← code_inj v₁ v₁' e₁] at hd'
        cases k₁ <;> cases k₂ <;> simp [Dir] at hd hd'

/-! ### The reduction -/

def inRange (i : Src) : Bool :=
  i.2.2.all fun e => decide (e.1 < i.1) && decide (e.2 < i.2.1)

theorem inRange_iff (i : Src) : inRange i = true ↔ InRange i := by
  simp [inRange, InRange]

def bad : BkVPGInstance := (0, [(0, 0)])

private def convert (i : Src) : BkVPGInstance := if inRange i then build i else bad

private theorem convert_correct (i : Src) :
    (GridIntersectionGraphRecognition.WellFormed i ∧ GridIntersectionGraphRecognitionFeasible i) ↔
      (WellFormed (convert i) ∧ IsBkVPG 0 (Graph (convert i))) := by
  by_cases h : inRange i = true
  · have hr := (inRange_iff i).mp h
    have hc : convert i = build i := by simp [convert, h]
    rw [hc, wellFormed_build hr]
    constructor
    · rintro ⟨⟨hnd, -⟩, hf⟩
      exact ⟨hnd, bkVPG_of_feasible hr hnd hf⟩
    · rintro ⟨hnd, hb⟩
      exact ⟨⟨hnd, hr⟩, feasible_of_bkVPG hr hb⟩
  · have hr : ¬InRange i := fun hr => h ((inRange_iff i).mpr hr)
    have hc : convert i = bad := by simp [convert, h]
    rw [hc]
    constructor
    · rintro ⟨⟨-, hr'⟩, -⟩
      exact absurd hr' hr
    · rintro ⟨hw, -⟩
      exact absurd (hw.2 (0, 0) (by simp [bad])).1 (by simp [bad])

/-! ### Polynomial time -/

section Polynomial

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding PolyRaw

private theorem all_eq_isEmpty {α : Type} (p : α → Bool) (l : List α) :
    l.all p = (l.flatMap fun e => if p e then [] else [e]).isEmpty := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih]

theorem rawInRange : PolyRaw inRange := by
  have hp : PolyRaw (fun q : Src × (ℕ × ℕ) => decide (q.2.1 < q.1.1) && decide (q.2.2 < q.1.2.1)) :=
    boolOp (· && ·) ((pair (snd.comp fst) (fst.comp fst)).comp natLt)
      ((pair (snd.comp snd) (fst.comp (snd.comp fst))).comp natLt)
  refine (isNil (listFlatMap (h := fun i : Src => i.2.2)
    (f := fun i e => if decide (e.1 < i.1) && decide (e.2 < i.2.1) then [] else [e])
    (snd.comp snd) (PolyRaw.ite hp nil (singleton snd)))).congr fun i => ?_
  rw [inRange, all_eq_isEmpty]

private theorem rawGadget : PolyRaw (fun p : Src × ((ℕ × ℕ) × ℕ) => gadget p.1.1 p.1.2.1 p.2) := by
  have ha : PolyRaw (fun p : Src × ((ℕ × ℕ) × ℕ) => p.1.1) := fst.comp fst
  have hb : PolyRaw (fun p : Src × ((ℕ × ℕ) × ℕ) => p.1.2.1) := fst.comp (snd.comp fst)
  have hu : PolyRaw (fun p : Src × ((ℕ × ℕ) × ℕ) => p.2.1.1) := snd.comp (fst.comp fst)
  have hw : PolyRaw (fun p : Src × ((ℕ × ℕ) × ℕ) => p.2.1.2) := snd.comp (fst.comp snd)
  have hj : PolyRaw (fun p : Src × ((ℕ × ℕ) × ℕ) => p.2.2) := snd.comp snd
  have hc := natAdd ha hw
  have hp := natAdd (natAdd ha hb) (natMul (const 2) hj)
  have hq := natAdd hp (const 1)
  exact cons (pair hu hc) (cons (pair hc hp) (cons (pair hp hq) (singleton (pair hq hu))))

theorem rawBuild : PolyRaw build :=
  pair (natAdd (natAdd fst (snd.comp fst)) (natMul (const 2) ((snd.comp snd).comp length)))
    (listFlatMap (h := fun i : Src => i.2.2.zipIdx) (f := fun i e => gadget i.1 i.2.1 e)
      ((snd.comp snd).comp zipIdx) rawGadget)

private theorem rawConvert : PolyRaw convert :=
  PolyRaw.ite rawInRange rawBuild (const bad)

end Polynomial

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding in
/- GRID INTERSECTION GRAPH RECOGNITION reduces in polynomial time to RECOGNITION OF `B₀`-VPG
graphs. -/
theorem gridIntersectionGraphRecognitionDec_polyManyOneRed_bkVPGRecognitionDec_zero :
    Cslib.Complexity.PolyManyOneRed gridIntersectionGraphRecognitionDec
      (bkVPGRecognitionDec 0) := by
  refine ⟨fun x => bitEncode ((bitDecode (α := Src) x).elim bad convert),
    MetaMathlibExt.ComplexityTheory.IsPolyTime.comp (PolyRaw.decodeElim
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
        (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
          (FrameLoop.polyDecodable_list
            (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
              FrameLoop.polyDecodable_nat))))
      rawConvert bad) MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
    fun x => ?_⟩
  cases hx : bitDecode (α := Src) x with
  | none =>
    simp [gridIntersectionGraphRecognitionDec, bkVPGRecognitionDec, hx, bad, WellFormed]
  | some i =>
    simp only [gridIntersectionGraphRecognitionDec, bkVPGRecognitionDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (convert_correct i)

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
