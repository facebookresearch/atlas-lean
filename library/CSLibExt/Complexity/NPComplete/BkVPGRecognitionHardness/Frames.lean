/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Placement
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.ZeroBends

/-!
# Completeness of the pinned graph

From a grid-intersection model: put rows and columns on distinct lines, push the ends of the
segments out, scale, and place a pin at the left end of each horizontal line and at the bottom end
of each vertical line. The two new vertices of an edge get short lines next to its crossing.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition
open MetaMathlibExt.Complexity.NPComplete.GridIntersectionGraphRecognition

/- Raw data: a number `n`, and for each row and each column its line and the two ends of its
segment. From it the coordinates `rY`, `rL`, `rH` of rows and `cX`, `cL`, `cH` of columns are
computed below, with the ends pushed out by `n`. Different rows `u`, `u'` with `u + 2 ≤ n` and
`u' + 2 ≤ n` get different lines, and so do columns; for the rows and columns in range, `GoodNorm`
ensures this bound. -/
structure Norm where
  n : ℕ
  hY : ℕ → ℕ × ℕ × ℕ
  vX : ℕ → ℕ × ℕ × ℕ

namespace Norm

variable (N : Norm)

private def S : ℕ := 4 * N.n
private def rY (u : ℕ) : ℕ := N.S * ((N.hY u).1 + 1) + u + 1
private def rL (u : ℕ) : ℕ := N.S * ((N.hY u).2.1 + 1) - N.n
private def rH (u : ℕ) : ℕ := N.S * ((N.hY u).2.2 + 1) + N.n
private def cX (w : ℕ) : ℕ := N.S * ((N.vX w).1 + 1) + w + 1
private def cL (w : ℕ) : ℕ := N.S * ((N.vX w).2.1 + 1) - N.n
private def cH (w : ℕ) : ℕ := N.S * ((N.vX w).2.2 + 1) + N.n

private theorem rY_inj {u u' : ℕ} (hu : u + 2 ≤ N.n) (hu' : u' + 2 ≤ N.n) (h : N.rY u = N.rY u') :
    u = u' := by
  unfold rY S at h
  have h1 : 4 * N.n * ((N.hY u).1 + 1) + u = 4 * N.n * ((N.hY u').1 + 1) + u' := by omega
  rcases Nat.lt_trichotomy (N.hY u).1 (N.hY u').1 with hl | he | hl
  · have : 4 * N.n * ((N.hY u).1 + 1) + 4 * N.n ≤ 4 * N.n * ((N.hY u').1 + 1) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [he] at h1; omega
  · have : 4 * N.n * ((N.hY u').1 + 1) + 4 * N.n ≤ 4 * N.n * ((N.hY u).1 + 1) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega

private theorem cX_inj {w w' : ℕ} (hw : w + 2 ≤ N.n) (hw' : w' + 2 ≤ N.n) (h : N.cX w = N.cX w') :
    w = w' := by
  unfold cX S at h
  have h1 : 4 * N.n * ((N.vX w).1 + 1) + w = 4 * N.n * ((N.vX w').1 + 1) + w' := by omega
  rcases Nat.lt_trichotomy (N.vX w).1 (N.vX w').1 with hl | he | hl
  · have : 4 * N.n * ((N.vX w).1 + 1) + 4 * N.n ≤ 4 * N.n * ((N.vX w').1 + 1) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [he] at h1; omega
  · have : 4 * N.n * ((N.vX w').1 + 1) + 4 * N.n ≤ 4 * N.n * ((N.vX w).1 + 1) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega

/- Comparing a scaled line coordinate with a scaled end. -/
private theorem lt_iff_scaled {n A B c : ℕ} (hc : c + 2 ≤ n) :
    (4 * n * (A + 1) - n < 4 * n * (B + 1) + c + 1 ↔ A ≤ B) ∧
    (4 * n * (B + 1) + c + 1 < 4 * n * (A + 1) + n ↔ B ≤ A) := by
  constructor
  · constructor
    · intro h
      by_contra hlt
      push Not at hlt
      have : 4 * n * (B + 1) + 4 * n ≤ 4 * n * (A + 1) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    · intro h
      have : 4 * n * (A + 1) ≤ 4 * n * (B + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  · constructor
    · intro h
      by_contra hlt
      push Not at hlt
      have : 4 * n * (A + 1) + 4 * n ≤ 4 * n * (B + 1) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    · intro h
      have : 4 * n * (B + 1) ≤ 4 * n * (A + 1) := Nat.mul_le_mul_left _ (by omega)
      omega

end Norm

/- The scale of the global drawing and the gap between the two tips of a pin. -/
private def Mk (k : ℕ) : ℕ := 1000 * (k + 10)
private def gk (k : ℕ) : ℕ := 10 * k + 50

private theorem mlt (k : ℕ) {A B : ℕ} (h : A < B) : Mk k * A + Mk k ≤ Mk k * B := by
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h

private theorem mle (k : ℕ) {A B : ℕ} (h : A ≤ B) : Mk k * A ≤ Mk k * B := Nat.mul_le_mul_left _ h

private theorem msep (k : ℕ) {A B : ℕ} (h : A ≠ B) : Mk k * A + Mk k ≤ Mk k * B ∨
    Mk k * B + Mk k ≤ Mk k * A := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact .inl (mlt k h)
  · exact .inr (mlt k h)

private theorem mpos (k : ℕ) {A : ℕ} (h : 1 ≤ A) : Mk k ≤ Mk k * A := by
  have := mle k h; simpa using this

/- The frames of the vertices of the gadget graph. -/
private def gFrame (k : ℕ) (N : Norm) (E : List (ℕ × ℕ)) : Kind → Frame
  | .row u => ⟨false, Mk k * N.rY u, Mk k * N.rL u, Mk k * N.rH u⟩
  | .col w => ⟨true, Mk k * N.cX w, Mk k * N.cL w, Mk k * N.cH w⟩
  | .top j => ⟨false, Mk k * N.rY (E.getD j (0, 0)).1 + 3 * gk k,
      Mk k * N.cX (E.getD j (0, 0)).2 - 2 * gk k, Mk k * N.cX (E.getD j (0, 0)).2 + 5 * gk k⟩
  | .side j => ⟨true, Mk k * N.cX (E.getD j (0, 0)).2 + 3 * gk k,
      Mk k * N.rY (E.getD j (0, 0)).1 - 2 * gk k, Mk k * N.rY (E.getD j (0, 0)).1 + 5 * gk k⟩

private theorem tips_meet_HV {k : ℕ} {F F' : Frame} (hF : F.vert = false) (hF' : F'.vert = true)
    (s s' : Bool) :
    (∃ p, InTip k F s p ∧ InTip k F' s' p) ↔
      (F.lo ≤ F'.c + (if s' then 10 * k + 50 else 0) ∧
        F'.c + (if s' then 10 * k + 50 else 0) ≤ F.hi ∧
        F'.lo ≤ F.c + (if s then 10 * k + 50 else 0) ∧
          F.c + (if s then 10 * k + 50 else 0) ≤ F'.hi) := by
  simp only [InTip, hF, hF', Bool.false_eq_true, ite_false, ite_true]
  constructor
  · rintro ⟨p, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
    exact ⟨h4 ▸ h2, h4 ▸ h3, h1 ▸ h5, h1 ▸ h6⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(F'.c + (if s' then 10 * k + 50 else 0), F.c + (if s then 10 * k + 50 else 0)),
      ⟨rfl, h1, h2⟩, ⟨rfl, h3, h4⟩⟩

private theorem tips_meet_same {k : ℕ} {F F' : Frame} (hF : F.vert = F'.vert) (s s' : Bool) :
    (∃ p, InTip k F s p ∧ InTip k F' s' p) →
      F.c + (if s then 10 * k + 50 else 0) = F'.c + (if s' then 10 * k + 50 else 0) ∧
        F.lo ≤ F'.hi ∧ F'.lo ≤ F.hi := by
  rintro ⟨p, h1, h2⟩
  unfold InTip at h1 h2
  rw [hF] at h1
  cases hv : F'.vert <;> simp only [hv, Bool.false_eq_true, ite_false, ite_true] at h1 h2 <;> omega

/- What the frames need from the data, for `a` rows and `b` columns in range: `n` is at least
`a + b + 2`, the ends of the segments are in order, and a row and a column cross exactly for the
edges in `E`, which are in range and not repeated. -/
structure GoodNorm (N : Norm) (a b : ℕ) (E : List (ℕ × ℕ)) : Prop where
  hn : a + b + 2 ≤ N.n
  rows : ∀ u < a, (N.hY u).2.1 ≤ (N.hY u).2.2
  cols : ∀ w < b, (N.vX w).2.1 ≤ (N.vX w).2.2
  cross : ∀ u < a, ∀ w < b, (u, w) ∈ E ↔ ((N.hY u).2.1 ≤ (N.vX w).1 ∧ (N.vX w).1 ≤ (N.hY u).2.2 ∧
    (N.vX w).2.1 ≤ (N.hY u).1 ∧ (N.hY u).1 ≤ (N.vX w).2.2)
  inr : ∀ e ∈ E, e.1 < a ∧ e.2 < b
  nodup : E.Nodup

private theorem getD_mem {E : List (ℕ × ℕ)} {j : ℕ} (hj : j < E.length) : E.getD j (0, 0) ∈ E := by
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

namespace GoodNorm

variable {N : Norm} {a b : ℕ} {E : List (ℕ × ℕ)} (G : GoodNorm N a b E)
include G

private theorem cross' {u w : ℕ} (hu : u < a) (hw : w < b) :
    (u, w) ∈ E ↔ (N.rL u < N.cX w ∧ N.cX w < N.rH u ∧ N.cL w < N.rY u ∧ N.rY u < N.cH w) := by
  have hn := G.hn
  have e1 := (Norm.lt_iff_scaled (n := N.n) (A := (N.hY u).2.1) (B := (N.vX w).1) (c := w)
    (by omega)).1
  have e2 := (Norm.lt_iff_scaled (n := N.n) (A := (N.hY u).2.2) (B := (N.vX w).1) (c := w)
    (by omega)).2
  have e3 := (Norm.lt_iff_scaled (n := N.n) (A := (N.vX w).2.1) (B := (N.hY u).1) (c := u)
    (by omega)).1
  have e4 := (Norm.lt_iff_scaled (n := N.n) (A := (N.vX w).2.2) (B := (N.hY u).1) (c := u)
    (by omega)).2
  simp only [Norm.rL, Norm.cX, Norm.rH, Norm.cL, Norm.rY, Norm.cH, Norm.S]
  rw [G.cross u hu w hw, e1, e2, e3, e4]

private theorem ne_cX_rL {u w : ℕ} (hw : w < b) : N.cX w ≠ N.rL u := by
  have hn := G.hn
  intro h
  simp only [Norm.rL, Norm.cX, Norm.S] at h
  rcases Nat.lt_or_ge (N.hY u).2.1 ((N.vX w).1 + 1) with h1 | h1
  · have : 4 * N.n * ((N.hY u).2.1 + 1) ≤ 4 * N.n * ((N.vX w).1 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · have : 4 * N.n * ((N.vX w).1 + 1) + 4 * N.n ≤ 4 * N.n * ((N.hY u).2.1 + 1) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega

private theorem ne_cX_rH {u w : ℕ} (hw : w < b) : N.cX w ≠ N.rH u := by
  have hn := G.hn
  intro h
  simp only [Norm.rH, Norm.cX, Norm.S] at h
  rcases Nat.lt_or_ge (N.vX w).1 ((N.hY u).2.2 + 1) with h1 | h1
  · have : 4 * N.n * ((N.vX w).1 + 1) ≤ 4 * N.n * ((N.hY u).2.2 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · have : 4 * N.n * ((N.hY u).2.2 + 1) + 4 * N.n ≤ 4 * N.n * ((N.vX w).1 + 1) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega

private theorem ne_rY_cL {u w : ℕ} (hu : u < a) : N.rY u ≠ N.cL w := by
  have hn := G.hn
  intro h
  simp only [Norm.cL, Norm.rY, Norm.S] at h
  rcases Nat.lt_or_ge (N.vX w).2.1 ((N.hY u).1 + 1) with h1 | h1
  · have : 4 * N.n * ((N.vX w).2.1 + 1) ≤ 4 * N.n * ((N.hY u).1 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · have : 4 * N.n * ((N.hY u).1 + 1) + 4 * N.n ≤ 4 * N.n * ((N.vX w).2.1 + 1) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega

private theorem ne_rY_cH {u w : ℕ} (hu : u < a) : N.rY u ≠ N.cH w := by
  have hn := G.hn
  intro h
  simp only [Norm.cH, Norm.rY, Norm.S] at h
  rcases Nat.lt_or_ge (N.hY u).1 ((N.vX w).2.2 + 1) with h1 | h1
  · have : 4 * N.n * ((N.hY u).1 + 1) ≤ 4 * N.n * ((N.vX w).2.2 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · have : 4 * N.n * ((N.vX w).2.2 + 1) + 4 * N.n ≤ 4 * N.n * ((N.hY u).1 + 1) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega

end GoodNorm

namespace GoodNorm

variable {N : Norm} {a b : ℕ} {E : List (ℕ × ℕ)} (G : GoodNorm N a b E) (k : ℕ)
include G

private theorem sepYY {u u' : ℕ} (hu : u < a) (hu' : u' < a) : u = u' ∨
    (Mk k * N.rY u + Mk k ≤ Mk k * N.rY u' ∨ Mk k * N.rY u' + Mk k ≤ Mk k * N.rY u) := by
  have hn := G.hn
  by_cases h : u = u'
  · exact .inl h
  · exact .inr (msep k fun e => h (Norm.rY_inj N (by omega) (by omega) e))

private theorem sepXX {w w' : ℕ} (hw : w < b) (hw' : w' < b) : w = w' ∨
    (Mk k * N.cX w + Mk k ≤ Mk k * N.cX w' ∨ Mk k * N.cX w' + Mk k ≤ Mk k * N.cX w) := by
  have hn := G.hn
  by_cases h : w = w'
  · exact .inl h
  · exact .inr (msep k fun e => h (Norm.cX_inj N (by omega) (by omega) e))

private theorem sepXL (u : ℕ) {w : ℕ} (hw : w < b) :
    Mk k * N.cX w + Mk k ≤ Mk k * N.rL u ∨ Mk k * N.rL u + Mk k ≤ Mk k * N.cX w :=
  msep k (G.ne_cX_rL hw)

private theorem sepXH (u : ℕ) {w : ℕ} (hw : w < b) :
    Mk k * N.cX w + Mk k ≤ Mk k * N.rH u ∨ Mk k * N.rH u + Mk k ≤ Mk k * N.cX w :=
  msep k (G.ne_cX_rH hw)

private theorem sepYL {u : ℕ} (w : ℕ) (hu : u < a) :
    Mk k * N.rY u + Mk k ≤ Mk k * N.cL w ∨ Mk k * N.cL w + Mk k ≤ Mk k * N.rY u :=
  msep k (G.ne_rY_cL hu)

private theorem sepYH {u : ℕ} (w : ℕ) (hu : u < a) :
    Mk k * N.rY u + Mk k ≤ Mk k * N.cH w ∨ Mk k * N.cH w + Mk k ≤ Mk k * N.rY u :=
  msep k (G.ne_rY_cH hu)

private theorem posAll (u w : ℕ) : Mk k ≤ Mk k * N.rY u ∧ Mk k ≤ Mk k * N.cX w ∧
    Mk k ≤ Mk k * N.rL u ∧ Mk k ≤ Mk k * N.cL w := by
  have hn := G.hn
  refine ⟨mpos k (by unfold Norm.rY; omega), mpos k (by unfold Norm.cX; omega), mpos k ?_,
    mpos k ?_⟩
  · have : 4 * N.n * 1 ≤ 4 * N.n * ((N.hY u).2.1 + 1) := Nat.mul_le_mul_left _ (by omega)
    unfold Norm.rL Norm.S; omega
  · have : 4 * N.n * 1 ≤ 4 * N.n * ((N.vX w).2.1 + 1) := Nat.mul_le_mul_left _ (by omega)
    unfold Norm.cL Norm.S; omega

private theorem leRow {u : ℕ} (hu : u < a) : Mk k * N.rL u ≤ Mk k * N.rH u := by
  refine mle k ?_
  have : 4 * N.n * ((N.hY u).2.1 + 1) ≤ 4 * N.n * ((N.hY u).2.2 + 1) :=
    Nat.mul_le_mul_left _ (by have := G.rows u hu; omega)
  unfold Norm.rL Norm.rH Norm.S; omega

private theorem leCol {w : ℕ} (hw : w < b) : Mk k * N.cL w ≤ Mk k * N.cH w := by
  refine mle k ?_
  have : 4 * N.n * ((N.vX w).2.1 + 1) ≤ 4 * N.n * ((N.vX w).2.2 + 1) :=
    Nat.mul_le_mul_left _ (by have := G.cols w hw; omega)
  unfold Norm.cL Norm.cH Norm.S; omega

private theorem crossM {u w : ℕ} (h : (u, w) ∈ E) :
    Mk k * N.rL u + Mk k ≤ Mk k * N.cX w ∧ Mk k * N.cX w + Mk k ≤ Mk k * N.rH u ∧
      Mk k * N.cL w + Mk k ≤ Mk k * N.rY u ∧ Mk k * N.rY u + Mk k ≤ Mk k * N.cH w := by
  obtain ⟨hu, hw⟩ := G.inr _ h
  obtain ⟨h1, h2, h3, h4⟩ := (G.cross' hu hw).mp h
  exact ⟨mlt k h1, mlt k h2, mlt k h3, mlt k h4⟩

private theorem crossM_conv {u w : ℕ} (hu : u < a) (hw : w < b)
    (h1 : Mk k * N.rL u + Mk k ≤ Mk k * N.cX w) (h2 : Mk k * N.cX w + Mk k ≤ Mk k * N.rH u)
    (h3 : Mk k * N.cL w + Mk k ≤ Mk k * N.rY u) (h4 : Mk k * N.rY u + Mk k ≤ Mk k * N.cH w) :
    (u, w) ∈ E := by
  have hM : 0 < Mk k := by unfold Mk; omega
  refine (G.cross' hu hw).mpr ⟨?_, ?_, ?_, ?_⟩ <;>
    refine Nat.lt_of_mul_lt_mul_left (a := Mk k) ?_ <;> omega

private theorem getD_inj {j j' : ℕ} (hj : j < E.length) (hj' : j' < E.length)
    (h1 : (E.getD j (0, 0)).1 = (E.getD j' (0, 0)).1)
    (h2 : (E.getD j (0, 0)).2 = (E.getD j' (0, 0)).2) : j = j' := by
  have h := Prod.ext h1 h2
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at h
  exact (List.Nodup.getElem_inj_iff G.nodup).mp h

private theorem c1 {κ : Kind} (h : Valid (a, b, E) κ) : Fits k (gFrame k N E κ) := by
  have hM : Mk k = 1000 * k + 10000 := by unfold Mk; omega
  cases κ with
  | row u =>
    have hu : u < a := h
    have := G.posAll k u 0
    have := G.leRow k hu
    simp only [Fits, gFrame, tip0, boxW]; omega
  | col w =>
    have hw : w < b := h
    have := G.posAll k 0 w
    have := G.leCol k hw
    simp only [Fits, gFrame, tip0, boxW]; omega
  | top j =>
    have := G.posAll k (E.getD j (0, 0)).1 (E.getD j (0, 0)).2
    simp only [Fits, gFrame, tip0, boxW, gk]; omega
  | side j =>
    have := G.posAll k (E.getD j (0, 0)).1 (E.getD j (0, 0)).2
    simp only [Fits, gFrame, tip0, boxW, gk]; omega

private theorem c2 {κ κ' : Kind} (h : Valid (a, b, E) κ) (h' : Valid (a, b, E) κ') (hne : κ ≠ κ')
    (p : ℕ × ℕ) (hp : InBox k (gFrame k N E κ) p) : ¬ InBox k (gFrame k N E κ') p := by
  have hM : Mk k = 1000 * k + 10000 := by unfold Mk; omega
  intro hp'
  cases κ with
  | row u =>
    have hu : u < a := h
    have P := G.posAll k u 0
    cases κ' with
    | row u' =>
      have hu' : u' < a := h'
      have P' := G.posAll k u' 0
      rcases G.sepYY k hu hu' with e | e
      · exact hne (by rw [e])
      · simp only [InBox, gFrame, tip0, boxW, boxH, Bool.false_eq_true, ite_false] at hp hp'; omega
    | col w =>
      have hw : w < b := h'
      have P' := G.posAll k u w
      have e := G.sepXL k u hw
      simp only [InBox, gFrame, tip0, boxW, boxH, Bool.false_eq_true, ite_false, ite_true] at hp hp'
      omega
    | top j =>
      have hj : j < E.length := h'
      have ho := G.inr _ (getD_mem hj)
      have P' := G.posAll k (E.getD j (0, 0)).1 (E.getD j (0, 0)).2
      have e := G.sepXL k u ho.2
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, Bool.false_eq_true, ite_false] at hp hp'
      omega
    | side j =>
      have hj : j < E.length := h'
      have ho := G.inr _ (getD_mem hj)
      have P' := G.posAll k (E.getD j (0, 0)).1 (E.getD j (0, 0)).2
      have e := G.sepXL k u ho.2
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, Bool.false_eq_true, ite_false, ite_true]
        at hp hp'
      omega
  | col w =>
    have hw : w < b := h
    have P := G.posAll k 0 w
    cases κ' with
    | row u =>
      have hu : u < a := h'
      have P' := G.posAll k u w
      have e := G.sepXL k u hw
      simp only [InBox, gFrame, tip0, boxW, boxH, Bool.false_eq_true, ite_false, ite_true] at hp hp'
      omega
    | col w' =>
      have hw' : w' < b := h'
      have P' := G.posAll k 0 w'
      rcases G.sepXX k hw hw' with e | e
      · exact hne (by rw [e])
      · simp only [InBox, gFrame, tip0, boxW, boxH, ite_true] at hp hp'; omega
    | top j =>
      have hj : j < E.length := h'
      have ho := G.inr _ (getD_mem hj)
      have P' := G.posAll k (E.getD j (0, 0)).1 (E.getD j (0, 0)).2
      have e := G.sepYL k w ho.1
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, Bool.false_eq_true, ite_false, ite_true]
        at hp hp'
      omega
    | side j =>
      have hj : j < E.length := h'
      have ho := G.inr _ (getD_mem hj)
      have P' := G.posAll k (E.getD j (0, 0)).1 (E.getD j (0, 0)).2
      have e := G.sepYL k w ho.1
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, ite_true] at hp hp'
      omega
  | top j =>
    have hj : j < E.length := h
    have ho := G.inr _ (getD_mem hj)
    have P := G.posAll k (E.getD j (0, 0)).1 (E.getD j (0, 0)).2
    cases κ' with
    | row u =>
      have hu : u < a := h'
      have P' := G.posAll k u 0
      have e := G.sepXL k u ho.2
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, Bool.false_eq_true, ite_false] at hp hp'
      omega
    | col w =>
      have hw : w < b := h'
      have P' := G.posAll k 0 w
      have e := G.sepYL k w ho.1
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, Bool.false_eq_true, ite_false, ite_true]
        at hp hp'
      omega
    | top j' =>
      have hj' : j' < E.length := h'
      have ho' := G.inr _ (getD_mem hj')
      have P' := G.posAll k (E.getD j' (0, 0)).1 (E.getD j' (0, 0)).2
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, Bool.false_eq_true, ite_false] at hp hp'
      rcases G.sepYY k ho.1 ho'.1 with e | e
      · rcases G.sepXX k ho.2 ho'.2 with e' | e'
        · exact hne (by rw [G.getD_inj hj hj' e e'])
        · omega
      · omega
    | side j' =>
      have hj' : j' < E.length := h'
      have ho' := G.inr _ (getD_mem hj')
      have P' := G.posAll k (E.getD j' (0, 0)).1 (E.getD j' (0, 0)).2
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, Bool.false_eq_true, ite_false, ite_true]
        at hp hp'
      rcases G.sepXX k ho.2 ho'.2 with e | e
      · rw [e] at hp; omega
      · omega
  | side j =>
    have hj : j < E.length := h
    have ho := G.inr _ (getD_mem hj)
    have P := G.posAll k (E.getD j (0, 0)).1 (E.getD j (0, 0)).2
    cases κ' with
    | row u =>
      have hu : u < a := h'
      have P' := G.posAll k u 0
      have e := G.sepXL k u ho.2
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, Bool.false_eq_true, ite_false, ite_true]
        at hp hp'
      omega
    | col w =>
      have hw : w < b := h'
      have P' := G.posAll k 0 w
      have e := G.sepYL k w ho.1
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, ite_true] at hp hp'
      omega
    | top j' =>
      have hj' : j' < E.length := h'
      have ho' := G.inr _ (getD_mem hj')
      have P' := G.posAll k (E.getD j' (0, 0)).1 (E.getD j' (0, 0)).2
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, Bool.false_eq_true, ite_false, ite_true]
        at hp hp'
      rcases G.sepXX k ho.2 ho'.2 with e | e
      · rw [e] at hp; omega
      · omega
    | side j' =>
      have hj' : j' < E.length := h'
      have ho' := G.inr _ (getD_mem hj')
      have P' := G.posAll k (E.getD j' (0, 0)).1 (E.getD j' (0, 0)).2
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, ite_true] at hp hp'
      rcases G.sepYY k ho.1 ho'.1 with e | e
      · rcases G.sepXX k ho.2 ho'.2 with e' | e'
        · exact hne (by rw [G.getD_inj hj hj' e e'])
        · omega
      · omega

private theorem c3 {κ κ' : Kind} (h : Valid (a, b, E) κ) (h' : Valid (a, b, E) κ')
    (hne : κ ≠ κ') (s : Bool) (p : ℕ × ℕ) (hp : InTip k (gFrame k N E κ) s p) :
    ¬ InBox k (gFrame k N E κ') p := by
  have hM : Mk k = 1000 * k + 10000 := by unfold Mk; omega
  have hs : (if s then 10 * k + 50 else 0) ≤ 10 * k + 50 := by split_ifs <;> omega
  intro hp'
  cases κ with
  | row u =>
    have hu : u < a := h
    have P := G.posAll k u 0
    have L := G.leRow k hu
    cases κ' with
    | row u' =>
      have hu' : u' < a := h'
      have P' := G.posAll k u' 0
      have L' := G.leRow k hu'
      simp only [InTip, gFrame, Bool.false_eq_true, ite_false] at hp
      simp only [InBox, gFrame, tip0, boxW, boxH, Bool.false_eq_true, ite_false] at hp'
      generalize (if s = true then 10 * k + 50 else 0) = q at hp hs
      rcases G.sepYY k hu hu' with e | e
      · exact hne (by rw [e])
      · omega
    | col w' =>
      have hw' : w' < b := h'
      have P' := G.posAll k 0 w'
      have L' := G.leCol k hw'
      have a0 := G.sepXL k u hw'
      have a1 := G.sepXH k u hw'
      have a2 := G.sepYL k w' hu
      have a3 := G.sepYH k w' hu
      simp only [InTip, gFrame, Bool.false_eq_true, ite_false] at hp
      simp only [InBox, gFrame, tip0, boxW, boxH, ite_true] at hp'
      generalize (if s = true then 10 * k + 50 else 0) = q at hp hs
      omega
    | top j' =>
      have hj' : j' < E.length := h'
      have ho' := G.inr _ (getD_mem hj')
      have P' := G.posAll k (E.getD j' (0, 0)).1 (E.getD j' (0, 0)).2
      have a0 := G.sepXL k u ho'.2
      have a1 := G.sepXH k u ho'.2
      simp only [InTip, gFrame, Bool.false_eq_true, ite_false] at hp
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, Bool.false_eq_true, ite_false] at hp'
      generalize (if s = true then 10 * k + 50 else 0) = q at hp hs
      rcases G.sepYY k hu ho'.1 with e | e
      · simp only [e] at *; omega
      · omega
    | side j' =>
      have hj' : j' < E.length := h'
      have ho' := G.inr _ (getD_mem hj')
      have P' := G.posAll k (E.getD j' (0, 0)).1 (E.getD j' (0, 0)).2
      have a0 := G.sepXL k u ho'.2
      have a1 := G.sepXH k u ho'.2
      simp only [InTip, gFrame, Bool.false_eq_true, ite_false] at hp
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, ite_true] at hp'
      generalize (if s = true then 10 * k + 50 else 0) = q at hp hs
      rcases G.sepYY k hu ho'.1 with e | e
      · simp only [e] at *; omega
      · omega
  | col w =>
    have hw : w < b := h
    have P := G.posAll k 0 w
    have L := G.leCol k hw
    cases κ' with
    | row u' =>
      have hu' : u' < a := h'
      have P' := G.posAll k u' 0
      have L' := G.leRow k hu'
      have a0 := G.sepYL k w hu'
      have a1 := G.sepYH k w hu'
      have a2 := G.sepXL k u' hw
      have a3 := G.sepXH k u' hw
      simp only [InTip, gFrame, ite_true] at hp
      simp only [InBox, gFrame, tip0, boxW, boxH, Bool.false_eq_true, ite_false] at hp'
      generalize (if s = true then 10 * k + 50 else 0) = q at hp hs
      omega
    | col w' =>
      have hw' : w' < b := h'
      have P' := G.posAll k 0 w'
      have L' := G.leCol k hw'
      simp only [InTip, gFrame, ite_true] at hp
      simp only [InBox, gFrame, tip0, boxW, boxH, ite_true] at hp'
      generalize (if s = true then 10 * k + 50 else 0) = q at hp hs
      rcases G.sepXX k hw hw' with e | e
      · exact hne (by rw [e])
      · omega
    | top j' =>
      have hj' : j' < E.length := h'
      have ho' := G.inr _ (getD_mem hj')
      have P' := G.posAll k (E.getD j' (0, 0)).1 (E.getD j' (0, 0)).2
      have a0 := G.sepYL k w ho'.1
      have a1 := G.sepYH k w ho'.1
      simp only [InTip, gFrame, ite_true] at hp
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, Bool.false_eq_true, ite_false] at hp'
      generalize (if s = true then 10 * k + 50 else 0) = q at hp hs
      rcases G.sepXX k hw ho'.2 with e | e
      · simp only [e] at *; omega
      · omega
    | side j' =>
      have hj' : j' < E.length := h'
      have ho' := G.inr _ (getD_mem hj')
      have P' := G.posAll k (E.getD j' (0, 0)).1 (E.getD j' (0, 0)).2
      have a0 := G.sepYL k w ho'.1
      have a1 := G.sepYH k w ho'.1
      simp only [InTip, gFrame, ite_true] at hp
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, ite_true] at hp'
      generalize (if s = true then 10 * k + 50 else 0) = q at hp hs
      rcases G.sepXX k hw ho'.2 with e | e
      · simp only [e] at *; omega
      · omega
  | top j =>
    have hj : j < E.length := h
    have ho := G.inr _ (getD_mem hj)
    have P := G.posAll k (E.getD j (0, 0)).1 (E.getD j (0, 0)).2
    cases κ' with
    | row u' =>
      have hu' : u' < a := h'
      have P' := G.posAll k u' 0
      have L' := G.leRow k hu'
      have a0 := G.sepXL k u' ho.2
      have a1 := G.sepXH k u' ho.2
      simp only [InTip, gFrame, gk, Bool.false_eq_true, ite_false] at hp
      simp only [InBox, gFrame, tip0, boxW, boxH, Bool.false_eq_true, ite_false] at hp'
      generalize (if s = true then 10 * k + 50 else 0) = q at hp hs
      rcases G.sepYY k ho.1 hu' with e | e
      · simp only [e] at *; omega
      · omega
    | col w' =>
      have hw' : w' < b := h'
      have P' := G.posAll k 0 w'
      have L' := G.leCol k hw'
      have a0 := G.sepYL k w' ho.1
      have a1 := G.sepYH k w' ho.1
      simp only [InTip, gFrame, gk, Bool.false_eq_true, ite_false] at hp
      simp only [InBox, gFrame, tip0, boxW, boxH, ite_true] at hp'
      generalize (if s = true then 10 * k + 50 else 0) = q at hp hs
      rcases G.sepXX k ho.2 hw' with e | e
      · simp only [e] at *; omega
      · omega
    | top j' =>
      have hj' : j' < E.length := h'
      have ho' := G.inr _ (getD_mem hj')
      have P' := G.posAll k (E.getD j' (0, 0)).1 (E.getD j' (0, 0)).2
      simp only [InTip, gFrame, gk, Bool.false_eq_true, ite_false] at hp
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, Bool.false_eq_true, ite_false] at hp'
      generalize (if s = true then 10 * k + 50 else 0) = q at hp hs
      rcases G.sepYY k ho.1 ho'.1 with e | e
      · rcases G.sepXX k ho.2 ho'.2 with e' | e'
        · exact hne (by rw [G.getD_inj hj hj' e e'])
        · rw [e] at hp; omega
      · omega
    | side j' =>
      have hj' : j' < E.length := h'
      have ho' := G.inr _ (getD_mem hj')
      have P' := G.posAll k (E.getD j' (0, 0)).1 (E.getD j' (0, 0)).2
      simp only [InTip, gFrame, gk, Bool.false_eq_true, ite_false] at hp
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, ite_true] at hp'
      generalize (if s = true then 10 * k + 50 else 0) = q at hp hs
      rcases G.sepYY k ho.1 ho'.1 with e | e
      · rcases G.sepXX k ho.2 ho'.2 with e' | e'
        · rw [e, e'] at hp; omega
        · rw [e] at hp; omega
      · omega
  | side j =>
    have hj : j < E.length := h
    have ho := G.inr _ (getD_mem hj)
    have P := G.posAll k (E.getD j (0, 0)).1 (E.getD j (0, 0)).2
    cases κ' with
    | row u' =>
      have hu' : u' < a := h'
      have P' := G.posAll k u' 0
      have L' := G.leRow k hu'
      have a0 := G.sepXL k u' ho.2
      have a1 := G.sepXH k u' ho.2
      simp only [InTip, gFrame, gk, ite_true] at hp
      simp only [InBox, gFrame, tip0, boxW, boxH, Bool.false_eq_true, ite_false] at hp'
      generalize (if s = true then 10 * k + 50 else 0) = q at hp hs
      rcases G.sepYY k ho.1 hu' with e | e
      · simp only [e] at *; omega
      · omega
    | col w' =>
      have hw' : w' < b := h'
      have P' := G.posAll k 0 w'
      have L' := G.leCol k hw'
      have a0 := G.sepYL k w' ho.1
      have a1 := G.sepYH k w' ho.1
      simp only [InTip, gFrame, gk, ite_true] at hp
      simp only [InBox, gFrame, tip0, boxW, boxH, ite_true] at hp'
      generalize (if s = true then 10 * k + 50 else 0) = q at hp hs
      rcases G.sepXX k ho.2 hw' with e | e
      · simp only [e] at *; omega
      · omega
    | top j' =>
      have hj' : j' < E.length := h'
      have ho' := G.inr _ (getD_mem hj')
      have P' := G.posAll k (E.getD j' (0, 0)).1 (E.getD j' (0, 0)).2
      simp only [InTip, gFrame, gk, ite_true] at hp
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, Bool.false_eq_true, ite_false] at hp'
      generalize (if s = true then 10 * k + 50 else 0) = q at hp hs
      rcases G.sepYY k ho.1 ho'.1 with e | e
      · rcases G.sepXX k ho.2 ho'.2 with e' | e'
        · rw [e, e'] at hp; omega
        · rw [e] at hp; omega
      · omega
    | side j' =>
      have hj' : j' < E.length := h'
      have ho' := G.inr _ (getD_mem hj')
      have P' := G.posAll k (E.getD j' (0, 0)).1 (E.getD j' (0, 0)).2
      simp only [InTip, gFrame, gk, ite_true] at hp
      simp only [InBox, gFrame, tip0, boxW, boxH, gk, ite_true] at hp'
      generalize (if s = true then 10 * k + 50 else 0) = q at hp hs
      rcases G.sepYY k ho.1 ho'.1 with e | e
      · rcases G.sepXX k ho.2 ho'.2 with e' | e'
        · exact hne (by rw [G.getD_inj hj hj' e e'])
        · rw [e] at hp; omega
      · omega

/- Tips of the same direction in the pins of different vertices in range never meet. -/
private theorem c4_same {κ κ' : Kind} (h : Valid (a, b, E) κ) (h' : Valid (a, b, E) κ')
    (hne : κ ≠ κ')
    (hv : (gFrame k N E κ).vert = (gFrame k N E κ').vert) (s s' : Bool) :
    ¬ ∃ p, InTip k (gFrame k N E κ) s p ∧ InTip k (gFrame k N E κ') s' p := by
  have hM : Mk k = 1000 * k + 10000 := by unfold Mk; omega
  intro hp
  have t := tips_meet_same hv s s' hp
  have hs : (if s then 10 * k + 50 else 0) = 0 ∨ (if s then 10 * k + 50 else 0) = 10 * k + 50 := by
    split_ifs <;> omega
  have hs' : (if s' then 10 * k + 50 else 0) = 0 ∨
    (if s' then 10 * k + 50 else 0) = 10 * k + 50 := by
    split_ifs <;> omega
  generalize (if s = true then 10 * k + 50 else 0) = q at t hs
  generalize (if s' = true then 10 * k + 50 else 0) = q' at t hs'
  cases κ with
  | row u =>
    have hu : u < a := h
    cases κ' with
    | row u' =>
      have hu' : u' < a := h'
      simp only [gFrame] at t
      rcases G.sepYY k hu hu' with e | e
      · exact hne (by rw [e])
      · omega
    | col w => simp [gFrame] at hv
    | top j =>
      have hj : j < E.length := h'
      have ho := G.inr _ (getD_mem hj)
      simp only [gFrame, gk] at t
      rcases G.sepYY k hu ho.1 with e | e
      · rw [e] at t; omega
      · omega
    | side j => simp [gFrame] at hv
  | col w =>
    have hw : w < b := h
    cases κ' with
    | row u => simp [gFrame] at hv
    | col w' =>
      have hw' : w' < b := h'
      simp only [gFrame] at t
      rcases G.sepXX k hw hw' with e | e
      · exact hne (by rw [e])
      · omega
    | top j => simp [gFrame] at hv
    | side j =>
      have hj : j < E.length := h'
      have ho := G.inr _ (getD_mem hj)
      simp only [gFrame, gk] at t
      rcases G.sepXX k hw ho.2 with e | e
      · rw [e] at t; omega
      · omega
  | top j =>
    have hj : j < E.length := h
    have ho := G.inr _ (getD_mem hj)
    have P := G.posAll k (E.getD j (0, 0)).1 (E.getD j (0, 0)).2
    cases κ' with
    | row u =>
      have hu : u < a := h'
      simp only [gFrame, gk] at t
      rcases G.sepYY k hu ho.1 with e | e
      · rw [e] at t; omega
      · omega
    | col w => simp [gFrame] at hv
    | top j' =>
      have hj' : j' < E.length := h'
      have ho' := G.inr _ (getD_mem hj')
      have P' := G.posAll k (E.getD j' (0, 0)).1 (E.getD j' (0, 0)).2
      simp only [gFrame, gk] at t
      rcases G.sepYY k ho.1 ho'.1 with e | e
      · rcases G.sepXX k ho.2 ho'.2 with e' | e'
        · exact hne (by rw [G.getD_inj hj hj' e e'])
        · omega
      · omega
    | side j' => simp [gFrame] at hv
  | side j =>
    have hj : j < E.length := h
    have ho := G.inr _ (getD_mem hj)
    have P := G.posAll k (E.getD j (0, 0)).1 (E.getD j (0, 0)).2
    cases κ' with
    | row u => simp [gFrame] at hv
    | col w =>
      have hw : w < b := h'
      simp only [gFrame, gk] at t
      rcases G.sepXX k hw ho.2 with e | e
      · rw [e] at t; omega
      · omega
    | top j' => simp [gFrame] at hv
    | side j' =>
      have hj' : j' < E.length := h'
      have ho' := G.inr _ (getD_mem hj')
      have P' := G.posAll k (E.getD j' (0, 0)).1 (E.getD j' (0, 0)).2
      simp only [gFrame, gk] at t
      rcases G.sepXX k ho.2 ho'.2 with e | e
      · rcases G.sepYY k ho.1 ho'.1 with e' | e'
        · exact hne (by rw [G.getD_inj hj hj' e' e])
        · omega
      · omega

/- A horizontal tip and a vertical tip, in the pins of vertices in range, meet exactly for edges. -/
private theorem c4_HV {κ κ' : Kind} (h : Valid (a, b, E) κ) (h' : Valid (a, b, E) κ')
    (hH : (gFrame k N E κ).vert = false) (hV : (gFrame k N E κ').vert = true) (s s' : Bool) :
    (∃ p, InTip k (gFrame k N E κ) s p ∧ InTip k (gFrame k N E κ') s' p) ↔
      (Dir E κ κ' ∨ Dir E κ' κ) := by
  have hM : Mk k = 1000 * k + 10000 := by unfold Mk; omega
  rw [tips_meet_HV hH hV]
  have hs : (if s then 10 * k + 50 else 0) ≤ 10 * k + 50 := by split_ifs <;> omega
  have hs' : (if s' then 10 * k + 50 else 0) ≤ 10 * k + 50 := by split_ifs <;> omega
  generalize (if s = true then 10 * k + 50 else 0) = q at hs ⊢
  generalize (if s' = true then 10 * k + 50 else 0) = q' at hs' ⊢
  have get : ∀ {j}, j < E.length → E[j]? = some (E.getD j (0, 0)) := fun {j} hj => by
    rw [List.getD_eq_getElem _ _ hj, List.getElem?_eq_getElem hj]
  cases κ with
  | row u =>
    have hu : u < a := h
    have P := G.posAll k u 0
    cases κ' with
    | row u' => simp [gFrame] at hV
    | col w =>
      have hw : w < b := h'
      have P' := G.posAll k u w
      simp only [gFrame, Dir, or_false]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        have a0 := G.sepXL k u hw
        have a1 := G.sepXH k u hw
        have a2 := G.sepYL k w hu
        have a3 := G.sepYH k w hu
        exact G.crossM_conv k hu hw (by omega) (by omega) (by omega) (by omega)
      · intro he
        have := G.crossM k he
        omega
    | top j => simp [gFrame] at hV
    | side j =>
      have hj : j < E.length := h'
      have hE := getD_mem hj
      have ho := G.inr _ hE
      have P' := G.posAll k (E.getD j (0, 0)).1 (E.getD j (0, 0)).2
      have cr := G.crossM k (u := (E.getD j (0, 0)).1) (w := (E.getD j (0, 0)).2) hE
      simp only [gFrame, gk, Dir, false_or]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        rcases G.sepYY k hu ho.1 with e | e
        · exact ⟨(E.getD j (0, 0)).2, by rw [get hj, e]⟩
        · omega
      · rintro ⟨w, hw⟩
        rw [get hj, Option.some.injEq] at hw
        have e : (E.getD j (0, 0)).1 = u := by rw [hw]
        rw [e] at cr ⊢
        omega
  | col w => simp [gFrame] at hH
  | top j =>
    have hj : j < E.length := h
    have hE := getD_mem hj
    have ho := G.inr _ hE
    have P := G.posAll k (E.getD j (0, 0)).1 (E.getD j (0, 0)).2
    have cr := G.crossM k (u := (E.getD j (0, 0)).1) (w := (E.getD j (0, 0)).2) hE
    cases κ' with
    | row u => simp [gFrame] at hV
    | col w =>
      have hw : w < b := h'
      simp only [gFrame, gk, Dir, false_or]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        rcases G.sepXX k hw ho.2 with e | e
        · exact ⟨(E.getD j (0, 0)).1, by rw [get hj, e]⟩
        · omega
      · rintro ⟨u, hu⟩
        rw [get hj, Option.some.injEq] at hu
        have e : (E.getD j (0, 0)).2 = w := by rw [hu]
        rw [e] at cr P ⊢
        omega
    | top j' => simp [gFrame] at hV
    | side j' =>
      have hj' : j' < E.length := h'
      have ho' := G.inr _ (getD_mem hj')
      have P' := G.posAll k (E.getD j' (0, 0)).1 (E.getD j' (0, 0)).2
      simp only [gFrame, gk, Dir, or_false]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        rcases G.sepYY k ho.1 ho'.1 with e | e
        · rcases G.sepXX k ho.2 ho'.2 with e' | e'
          · exact G.getD_inj hj hj' e e'
          · omega
        · omega
      · rintro rfl
        omega
  | side j => simp [gFrame] at hH

private theorem c4 {κ κ' : Kind} (h : Valid (a, b, E) κ) (h' : Valid (a, b, E) κ') (hne : κ ≠ κ')
    (s s' : Bool) : (∃ p, InTip k (gFrame k N E κ) s p ∧ InTip k (gFrame k N E κ') s' p) ↔
      (Dir E κ κ' ∨ Dir E κ' κ) := by
  cases hv : (gFrame k N E κ).vert <;> cases hv' : (gFrame k N E κ').vert
  · refine iff_of_false (G.c4_same k h h' hne (hv.trans hv'.symm) s s') ?_
    cases κ <;> cases κ' <;> simp [gFrame, Dir] at hv hv' ⊢
  · exact G.c4_HV k h h' hv hv' s s'
  · rw [or_comm, ← G.c4_HV k h' h hv' hv s' s]
    exact ⟨fun ⟨p, h1, h2⟩ => ⟨p, h2, h1⟩, fun ⟨p, h1, h2⟩ => ⟨p, h2, h1⟩⟩
  · refine iff_of_false (G.c4_same k h h' hne (hv.trans hv'.symm) s s') ?_
    cases κ <;> cases κ' <;> simp [gFrame, Dir] at hv hv' ⊢

end GoodNorm

/- **Completeness of the pinned graph.** Let a bipartite graph be given by edges in range, none
repeated. A grid intersection model of it gives a model of the pinned gadget graph with at most `k`
bends per path. -/
theorem pins_complete (k : ℕ) {i : Src} (hr : InRange i) (hnd : i.2.2.Nodup)
    (hf : GridIntersectionGraphRecognitionFeasible i) : IsBkVPG k (Graph (pins k (build i))) := by
  classical
  obtain ⟨h, v, h1, h2, -, -, h5⟩ := hf
  set N : Norm := ⟨i.1 + i.2.1 + 2, fun u => if hu : u < i.1 then h ⟨u, hu⟩ else (0, 0, 0),
    fun w => if hw : w < i.2.1 then v ⟨w, hw⟩ else (0, 0, 0)⟩
  have eh : ∀ u (hu : u < i.1), N.hY u = h ⟨u, hu⟩ := fun u hu => by simp only [N, dite_eq_left hu]
  have ev : ∀ w (hw : w < i.2.1), N.vX w = v ⟨w, hw⟩ :=
    fun w hw => by simp only [N, dite_eq_left hw]
  have G : GoodNorm N i.1 i.2.1 i.2.2 :=
    { hn := le_rfl
      rows := fun u hu => by rw [eh u hu]; exact h1 _
      cols := fun w hw => by rw [ev w hw]; exact h2 _
      cross := fun u hu w hw => by rw [eh u hu, ev w hw]; exact h5 ⟨u, hu⟩ ⟨w, hw⟩
      inr := hr
      nodup := hnd }
  have hW : WellFormed (build i) := (wellFormed_build hr).mpr hnd
  have val : ∀ x ∈ pinVerts (build i), Valid (i.1, i.2.1, i.2.2) (kindOf i.1 i.2.1 x) := by
    intro x hx
    refine valid_kindOf (i := i) ?_
    obtain ⟨e, he, h | h⟩ := mem_pinVerts.mp hx <;> rw [← h]
    exacts [(hW.2 e he).1, (hW.2 e he).2.1]
  have ne : ∀ {x y : ℕ}, x ≠ y → kindOf i.1 i.2.1 x ≠ kindOf i.1 i.2.1 y := fun {x y} hxy e =>
    hxy (by rw [← code_kindOf i.1 i.2.1 x, e, code_kindOf])
  have edge : ∀ x ∈ pinVerts (build i), ∀ y ∈ pinVerts (build i),
      ((x, y) ∈ (build i).2 ↔ Dir i.2.2 (kindOf i.1 i.2.1 x) (kindOf i.1 i.2.1 y)) := by
    intro x hx y hy
    have := mem_build_code hr (val x hx) (val y hy)
    rwa [code_kindOf, code_kindOf] at this
  refine placement hW (fun x => gFrame k N i.2.2 (kindOf i.1 i.2.1 x))
    (fun x hx => G.c1 k (val x hx))
    (fun x hx y hy hxy p => G.c2 k (val x hx) (val y hy) (ne hxy) p)
    (fun x hx y hy hxy s p => G.c3 k (val x hx) (val y hy) (ne hxy) s p)
    (fun x hx y hy hxy s s' => ?_)
  rw [G.c4 k (val x hx) (val y hy) (ne hxy) s s', edge x hx y hy, edge y hy x hx]

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
