/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.SelfridgeConway
import Mathlib.Tactic.Linarith

/-! # The cut calls of Selfridge–Conway

Unlike the set of recorded coordinates, the trace records which player
was asked to cut and counts calls with repeated answers separately. It
omits the entire trimming stage when the two largest values tie.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, pp. 81–83.
-/

@[expose] public section

set_option autoImplicit false

open Set
open MathlibExt.GameTheory.FairDivision.RobertsonWebb

namespace MathlibExt.GameTheory.FairDivision.SelfridgeConway

/-- One cut call, with the agent, left endpoint and requested value, its
answer, and the right endpoint of the subinterval being divided. The right
endpoint is the protocol's bound, not an extra argument to the oracle.

Derived here as a record of a Robertson–Webb cut operation.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, p. 83. -/
structure CutCall where
  agent : Fin 3
  start : ℝ
  limit : ℝ
  target : ℝ
  answer : ℝ

/-- A legal call is in the domain of the cut oracle, returns its leftmost
answer, and stays within the intended interval of the cake.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, p. 83,
with the leftmost convention of the Robertson–Webb model used here. -/
def CutCall.IsValid (V : Fin 3 → RWValuation) (q : CutCall) : Prop :=
  q.start ∈ Icc 0 1 ∧ q.target ∈ Icc 0 ((V q.agent).eval q.start 1) ∧
    q.answer ∈ Icc q.start q.limit ∧ q.limit ≤ 1 ∧
    ∃ hx hα, q.answer = (V q.agent).cut q.start q.target hx hα

private theorem valid_call (V : Fin 3 → RWValuation) (i : Fin 3) {x y u : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ (V i).eval x y) :
    (CutCall.mk i x y u ((V i).cutFrom x u)).IsValid V := by
  have ha := (V i).cutFrom_spec_of_le hx hxy hy hu hu'
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx, hxy.trans hy⟩
  have hu'' : u ∈ Icc 0 ((V i).eval x 1) := ⟨hu, hu'.trans ((V i).eval_mono_right hy)⟩
  exact ⟨hx', hu'', ⟨ha.1, ha.2.1⟩, hy, hx', hu'', (V i).cutFrom_eq_cut hx' hu''⟩

/-- The two dependent cut calls used to trisect `[x,y]` or `(x,y]`
according to player `i`. The second starts at the answer to the first.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, pp. 81, 83. -/
noncomputable def trisectCalls (V : Fin 3 → RWValuation) (i : Fin 3) (x y : ℝ) : List CutCall :=
  let u := (V i).eval x y / 3
  [⟨i, x, y, u, trisect₁ (V i) x y⟩, ⟨i, trisect₁ (V i) x y, y, u, trisect₂ (V i) x y⟩]

/-- Both trisection calls are legal in their intended interval, including
when its value is zero and the two calls may return the same coordinate.

Derived here from the prescribed queries and the available value after the first cut.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, pp. 81, 83. -/
theorem trisectCalls_valid (V : Fin 3 → RWValuation) (i : Fin 3) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ∀ q ∈ trisectCalls V i x y, q.IsValid V := by
  let W := V i
  obtain ⟨h1, h12, h2, he1, _, _⟩ := trisect_spec W hx hxy hy
  have hv := W.eval_nonneg x y
  have hsplit := W.eval_add_eval h1 (h12.trans h2)
  intro q hq
  simp only [trisectCalls, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact valid_call V i hx hxy hy (by linarith) (by linarith)
  · exact valid_call V i (hx.trans h1) (h12.trans h2) hy (by linarith)
      (by linarith only [hsplit, he1, hv])

open Classical in
/-- The actual ordered cut calls for a run. The initial cutter makes two
calls. If the trimmer strictly prefers the named piece, there is one trim
call followed by two calls from the nonrecipient of the trimmed piece.
On a tie there are no additional calls; the empty scrap slots need no cut.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, pp. 81–83.
-/
noncomputable def Run.cutTrace (ρ : Run) (V : Fin 3 → RWValuation) : List CutCall :=
  trisectCalls V 0 0 1 ++
    if Trims V ρ.top then
      ⟨1, (cutterPieces V).left ρ.top, (cutterPieces V).right ρ.top,
        runnerUp (trimmerValues V) ρ.top, trimCut V ρ.top⟩ ::
      trisectCalls V ρ.scrapCutter (trimCut V ρ.top) ((cutterPieces V).right ρ.top)
    else []

/-- A legal run's cut trace uses only valid cut calls and never makes use
of the fallback of the totalized `cutFrom` function.

Derived here by checking the initial and trim intervals and then the interval of scraps.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, pp. 81–83. -/
theorem Run.IsLegal.cutTrace_valid {V : Fin 3 → RWValuation} {ρ : Run} (h : ρ.IsLegal V) :
    ∀ q ∈ ρ.cutTrace V, q.IsValid V := by
  intro q hq
  rw [Run.cutTrace, List.mem_append] at hq
  rcases hq with hq | hq
  · exact trisectCalls_valid V 0 le_rfl zero_le_one le_rfl q hq
  split_ifs at hq with ht
  · have ho := cutterPieces_isOrdered V
    have hl : 0 ≤ (cutterPieces V).left ρ.top := (cutterPieces V).x₀_le_left ho ρ.top
    have hr : (cutterPieces V).right ρ.top ≤ 1 := (cutterPieces V).right_le_x₃ ho ρ.top
    rcases List.mem_cons.mp hq with rfl | hs
    · have hz : trimCut V ρ.top =
          (V 1).cutFrom ((cutterPieces V).left ρ.top) (runnerUp (trimmerValues V) ρ.top) := by
        exact ite_eq_left ht
      have hβ := runnerUp_le _ h.top_isLargest
      change runnerUp (trimmerValues V) ρ.top ≤ pieceValues (V 1) (cutterPieces V) ρ.top at hβ
      rw [pieceValues_eq] at hβ
      rw [hz]
      exact valid_call V 1 hl ((cutterPieces V).left_le_right ho ρ.top) hr
        (runnerUp_nonneg (V 1) (cutterPieces V) ρ.top) hβ
    · exact trisectCalls_valid V ρ.scrapCutter (trimCut_nonneg h.top_isLargest)
        (trimCut_mem h.top_isLargest).2 hr q hs
  · exact (List.not_mem_nil hq).elim

open Classical in
/-- The trace counts calls, not distinct output coordinates: there are
five with a strict trim and two when the trimmings are skipped.

Derived here by counting the two initial, one optional trim and two optional scrap calls.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, pp. 81–83. -/
theorem Run.length_cutTrace (ρ : Run) (V : Fin 3 → RWValuation) :
    (ρ.cutTrace V).length = if Trims V ρ.top then 5 else 2 := by
  unfold Run.cutTrace
  split_ifs <;> rfl

/-- Selfridge–Conway uses at most five individual cut calls. Evaluation
queries and comparisons are not counted as cuts.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, pp. 81–83. -/
theorem Run.length_cutTrace_le (ρ : Run) (V : Fin 3 → RWValuation) :
    (ρ.cutTrace V).length ≤ 5 := by
  rw [ρ.length_cutTrace V]
  split_ifs <;> decide

open Classical in
/-- The answers in a run's cut trace, in query order. On the no-trim branch
the stored boundary of the named piece and the two empty scrap slots do
not introduce extra calls.

Derived here from the protocol's definitions of the two trisections.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, pp. 81–83. -/
theorem Run.cutTrace_answers (ρ : Run) (V : Fin 3 → RWValuation) :
    (ρ.cutTrace V).map CutCall.answer = [(cutterPieces V).x₁, (cutterPieces V).x₂] ++
      if Trims V ρ.top then [trimCut V ρ.top, (scrapPieces V ρ.top (ρ.pick 2)).x₁,
        (scrapPieces V ρ.top (ρ.pick 2)).x₂] else [] := by
  unfold Run.cutTrace
  rw [List.map_append]
  split_ifs <;> rfl

/-- When the whole interval is worth zero, the two trisection calls both
return the left endpoint. They remain two calls, not one distinct point.

Derived here from the least-answer convention for zero-value cuts.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, p. 83,
with the Robertson–Webb leftmost convention. -/
theorem trisectCalls_of_eval_zero (V : Fin 3 → RWValuation) (i : Fin 3) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hz : (V i).eval x y = 0) :
    trisectCalls V i x y = [⟨i, x, y, 0, x⟩, ⟨i, x, y, 0, x⟩] := by
  have h := (V i).isLeast_cutFrom hx ⟨le_rfl, (V i).eval_nonneg x 1⟩
  have h0 : (V i).cutFrom x 0 = x :=
    le_antisymm (h.2 ⟨⟨le_rfl, hx.2⟩, (V i).eval_self x⟩) h.1.1.1
  simp only [trisectCalls, trisect₂, trisect₁, hz, zero_div, h0]

/-- A strict trim yields nonempty scraps, and on a tie they are empty.
Strictness is with respect to the trimmer's valuation, not the scrap
cutter's, who can value a nonempty scrap interval at zero.

Derived here from the trim-value identity and endpoint bounds.

Source: Procaccia, <https://doi.org/10.1145/2483852.2483870>, p. 81. -/
theorem Run.IsLegal.trims_iff_scraps_nonempty {ρ : Run} {V : Fin 3 → RWValuation}
    (h : ρ.IsLegal V) : Trims V ρ.top ↔ (scraps V ρ.top).Nonempty := by
  constructor
  · intro ht
    have hle := (trimCut_mem h.top_isLargest).2
    have hlt := hle.lt_of_ne fun he => by
      have hv := eval_trimPoint (V 1) (cutterPieces_isOrdered V) le_rfl le_rfl h.top_isLargest
      change (V 1).eval ((cutterPieces V).left ρ.top) (trimCut V ρ.top) =
        runnerUp (trimmerValues V) ρ.top at hv
      rw [he, ← pieceValues_eq] at hv
      exact ht.ne' hv
    exact ⟨(cutterPieces V).right ρ.top, hlt, le_rfl⟩
  · intro hs
    by_contra hn
    rw [scraps_eq_empty hn] at hs
    exact hs.ne_empty rfl

end MathlibExt.GameTheory.FairDivision.SelfridgeConway
