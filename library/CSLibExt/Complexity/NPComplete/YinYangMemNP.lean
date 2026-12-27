/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.YinYangDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# YIN-YANG belongs to NP

The certificate lists records `(row, column, color, level)` of the cells; levels decrease along
paths to the one cell of level one of each color.
-/

namespace MetaMathlibExt.Complexity.NPComplete.YinYang

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (polyNatAdd length_encode_list_le)

/-! ### The checks on a decoded certificate -/

-- `f` is a grid neighbor of `e`.
private def nearB (e f : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (decide (e.1 + 1 = f.1) || decide (f.1 + 1 = e.1)) && decide (e.2.1 = f.2.1) ||
    decide (e.1 = f.1) && (decide (e.2.1 + 1 = f.2.1) || decide (f.2.1 + 1 = e.2.1))

-- `f` lies below `e`, right of it, or diagonally below right of it.
private def quadB (e f : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (e.1 + 1 = f.1) && (decide (e.2.1 = f.2.1) || decide (e.2.1 + 1 = f.2.1)) ||
    decide (e.1 = f.1) && decide (e.2.1 + 1 = f.2.1)

-- The checks on a record `e` of the certificate `L`, for the rows `R` of width `w`.
private def cellB (w : ℕ) (R : List (List ℕ)) (L : List (ℕ × ℕ × ℕ × ℕ))
    (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (e.1 < R.length) && (decide (e.2.1 < (R.getD e.1 []).length) &&
  ((decide ((R.getD e.1 []).getD e.2.1 0 = 0) || decide ((R.getD e.1 []).getD e.2.1 0 = e.2.2.1)) &&
  (decide (0 < e.2.2.1) && (decide (e.2.2.1 < 3) && (decide (0 < e.2.2.2) &&
  ((!decide (e.1 + 1 < R.length) ||
      L.any fun f => decide (e.1 + 1 = f.1) && decide (e.2.1 = f.2.1)) &&
  ((!decide (e.2.1 + 1 < w) || L.any fun f => decide (e.1 = f.1) && decide (e.2.1 + 1 = f.2.1)) &&
  ((decide (e.2.2.2 = 1) ||
      L.any fun f => nearB e f && (decide (f.2.2.1 = e.2.2.1) && decide (f.2.2.2 < e.2.2.2))) &&
  (!decide (e.1 + 1 < R.length) || (!decide (e.2.1 + 1 < w) ||
      L.any fun f => quadB e f && !decide (f.2.2.1 = e.2.2.1)))))))))))

-- Records of one cell agree, and each color has at most one record of level one.
private def pairB (e f : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (!decide (e.1 = f.1) || (!decide (e.2.1 = f.2.1) ||
      decide (e.2.2.1 = f.2.2.1) && decide (e.2.2.2 = f.2.2.2))) &&
  (!decide (e.2.2.2 = 1) || (!decide (f.2.2.2 = 1) || (!decide (e.2.2.1 = f.2.2.1) ||
      decide (e.1 = f.1) && decide (e.2.1 = f.2.1))))

-- Every check of the verifier, on a decoded instance and certificate.
private def certB (i : YinYangInstance) (L : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  (i.2.all fun row => decide (row.length = i.1) && row.all fun x => decide (x < 3)) &&
  (L.all (cellB i.1 i.2 L) && (L.all (fun e => L.all (pairB e)) &&
  (L.any (fun e => decide (e.1 = 0) && decide (e.2.1 = 0)) &&
  (L.any (fun e => decide (e.2.2.2 = 1) && decide (e.2.2.1 = 1)) &&
    L.any fun e => decide (e.2.2.2 = 1) && decide (e.2.2.1 = 2)))))

/-! ### Soundness -/

-- Steps down and right from the origin reach every cell, by induction on `row + column`.
private theorem reach_cells {w : ℕ} {R : List (List ℕ)} {L : List (ℕ × ℕ × ℕ × ℕ)}
    (h0 : ∃ e ∈ L, e.1 = 0 ∧ e.2.1 = 0)
    (hd : ∀ e ∈ L, e.1 + 1 < R.length → ∃ f ∈ L, e.1 + 1 = f.1 ∧ e.2.1 = f.2.1)
    (hr : ∀ e ∈ L, e.2.1 + 1 < w → ∃ f ∈ L, e.1 = f.1 ∧ e.2.1 + 1 = f.2.1) :
    ∀ n r c, r + c = n → r < R.length → c < w → ∃ e ∈ L, e.1 = r ∧ e.2.1 = c := by
  intro n
  induction n with
  | zero =>
    intro r c hn _ _
    obtain ⟨e, he, h1, h2⟩ := h0
    exact ⟨e, he, by omega, by omega⟩
  | succ n ih =>
    intro r c hn hrl hcw
    rcases c with _ | c
    · obtain ⟨e, he, h1, h2⟩ := ih (r - 1) 0 (by omega) (by omega) hcw
      obtain ⟨f, hf, h3, h4⟩ := hd e he (by omega)
      exact ⟨f, hf, by omega, by omega⟩
    · obtain ⟨e, he, h1, h2⟩ := ih r c (by omega) hrl (by omega)
      obtain ⟨f, hf, h3, h4⟩ := hr e he (by omega)
      exact ⟨f, hf, by omega, by omega⟩

private theorem certB_sound {i : YinYangInstance} {L : List (ℕ × ℕ × ℕ × ℕ)}
    (h : certB i L = true) : WellFormed i ∧ YinYangFeasible i := by
  obtain ⟨w, R⟩ := i
  simp only [certB, cellB, pairB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hwell, hcell, hpair, h0, ⟨b₁, hb₁, hb₁d, hb₁k⟩, ⟨b₂, hb₂, hb₂d, hb₂k⟩⟩ := h
  have hwf : WellFormed (w, R) := (wellFormed_iff _).mpr fun row hrow =>
    ⟨(hwell row hrow).1, fun x hx => by have := (hwell row hrow).2 x hx; omega⟩
  have hin (e) (he : e ∈ L) : e.1 < R.length ∧ e.2.1 < w := by
    obtain ⟨h1, h2, -⟩ := hcell e he
    refine ⟨h1, ?_⟩
    rwa [List.getD_eq_getElem _ _ h1, (hwell _ (List.getElem_mem h1)).1] at h2
  have hcov (u : Cell (w, R)) : ∃ e ∈ L, e.1 = u.1 ∧ e.2.1 = u.2 :=
    reach_cells h0 (fun e he hlt => (hcell e he).2.2.2.2.2.2.1.resolve_left (not_not.mpr hlt))
      (fun e he hlt => (hcell e he).2.2.2.2.2.2.2.1.resolve_left (not_not.mpr hlt)) _ u.1 u.2 rfl
      u.1.isLt u.2.isLt
  have hk (e) (he : e ∈ L) : e.2.2.1 = 1 ∨ e.2.2.1 = 2 := by
    have := (hcell e he).2.2.2.1
    have := (hcell e he).2.2.2.2.1
    omega
  -- A cell is black when one of its records has color one; all its records agree.
  let black : Cell (w, R) → Bool := fun u =>
    L.any fun e => decide (e.1 = u.1) && decide (e.2.1 = u.2) && decide (e.2.2.1 = 1)
  have hcol (e) (he : e ∈ L) (u : Cell (w, R)) (h1 : e.1 = u.1) (h2 : e.2.1 = u.2) :
      black u = true ↔ e.2.2.1 = 1 := by
    simp only [black, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨f, hf, ⟨hf1, hf2⟩, hf3⟩
      rcases (hpair e he f hf).1 with h | h | h
      · exact absurd (h1.trans hf1.symm) h
      · exact absurd (h2.trans hf2.symm) h
      · rw [h.1, hf3]
    · exact fun h3 => ⟨e, he, ⟨h1, h2⟩, h3⟩
  have hdiff (e) (he : e ∈ L) (f) (hf : f ∈ L) (u v : Cell (w, R)) (h1 : e.1 = u.1)
      (h2 : e.2.1 = u.2) (h3 : f.1 = v.1) (h4 : f.2.1 = v.2) (hne : ¬f.2.2.1 = e.2.2.1) :
      black v ≠ black u := by
    intro hb
    have hu := hcol e he u h1 h2
    have hv := hcol f hf v h3 h4
    rw [hb] at hv
    have := hu.symm.trans hv
    have := hk e he
    have := hk f hf
    omega
  have hconn (c : Bool) (b) (hb : b ∈ L) (hbd : b.2.2.2 = 1) (hbk : b.2.2.1 = 1 ↔ c = true) :
      ((gridGraph (w, R)).induce {u | black u = c}).Connected := by
    let cell (e : ℕ × ℕ × ℕ × ℕ) (he : e ∈ L) : Cell (w, R) :=
      (⟨e.1, (hin e he).1⟩, ⟨e.2.1, (hin e he).2⟩)
    have hmem (e) (he : e ∈ L) (hke : e.2.2.1 = 1 ↔ c = true) : black (cell e he) = c :=
      Bool.eq_iff_iff.mpr ((hcol e he (cell e he) rfl rfl).trans hke)
    let root : {u | black u = c} := ⟨cell b hb, hmem b hb hbk⟩
    have hreach : ∀ n, ∀ e (he : e ∈ L) (hke : e.2.2.1 = 1 ↔ c = true), e.2.2.2 = n →
        ((gridGraph (w, R)).induce {u | black u = c}).Reachable root
          ⟨cell e he, hmem e he hke⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro e he hke hn
        rcases (hcell e he).2.2.2.2.2.2.2.2.1 with h1 | ⟨f, hf, hnear, hfk, hfd⟩
        · have heb : cell e he = cell b hb := by
            have hkb : e.2.2.1 = b.2.2.1 := by
              have := hke.trans hbk.symm
              have := hk e he
              have := hk b hb
              omega
            rcases (hpair e he b hb).2 with h | h | h | ⟨hr, hc⟩
            · exact absurd h1 h
            · exact absurd hbd h
            · exact absurd hkb h
            · exact Prod.ext (Fin.ext hr) (Fin.ext hc)
          have : (⟨cell e he, hmem e he hke⟩ : {u | black u = c}) = root := Subtype.ext heb
          rw [this]
        · have hfk' : f.2.2.1 = 1 ↔ c = true := hfk ▸ hke
          have hadj : ((gridGraph (w, R)).induce {u | black u = c}).Adj
              ⟨cell f hf, hmem f hf hfk'⟩ ⟨cell e he, hmem e he hke⟩ := by
            rw [SimpleGraph.induce_adj]
            simp only [nearB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hnear
            simp only [cell, gridGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj,
              Fin.ext_iff]
            omega
          exact (ih f.2.2.2 (hn ▸ hfd) f hf hfk' rfl).trans hadj.reachable
    have hall (u : {u | black u = c}) :
        ((gridGraph (w, R)).induce {u | black u = c}).Reachable root u := by
      obtain ⟨e, he, h1, h2⟩ := hcov u.1
      have hke : e.2.2.1 = 1 ↔ c = true :=
        (hcol e he u.1 h1 h2).symm.trans (by rw [show black u.1 = c from u.2])
      have : (⟨cell e he, hmem e he hke⟩ : {u | black u = c}) = u :=
        Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
      exact this ▸ hreach _ e he hke rfl
    have : Nonempty {u | black u = c} := ⟨root⟩
    exact ⟨fun u v => (hall u).symm.trans (hall v)⟩
  refine ⟨hwf, (yinYangFeasible_iff _).mpr ⟨black, ?_, ?_,
    hconn true b₁ hb₁ hb₁d (by simp [hb₁k]), hconn false b₂ hb₂ hb₂d (by simp [hb₂k]), ?_⟩⟩
  · intro u hu
    obtain ⟨e, he, h1, h2⟩ := hcov u
    rw [entry_eq_getD] at hu
    dsimp only at hu
    have hagree := (hcell e he).2.2.1
    rw [h1, h2] at hagree
    rw [hcol e he u h1 h2]
    omega
  · intro u hu
    obtain ⟨e, he, h1, h2⟩ := hcov u
    rw [entry_eq_getD] at hu
    dsimp only at hu
    have hagree := (hcell e he).2.2.1
    rw [h1, h2] at hagree
    refine Bool.eq_false_iff.mpr fun hb => ?_
    have := (hcol e he u h1 h2).mp hb
    omega
  · rintro u h₁ h₂ ⟨hd, hr, hdr⟩
    obtain ⟨e, he, e1, e2⟩ := hcov u
    have h₁' : u.1.val + 1 < R.length := h₁
    have h₂' : u.2.val + 1 < w := h₂
    rcases (hcell e he).2.2.2.2.2.2.2.2.2 with h | h | ⟨f, hf, hq, hfk⟩
    · omega
    · omega
    · simp only [quadB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
      rcases hq with ⟨hq1, hq2 | hq2⟩ | ⟨hq1, hq2⟩
      · exact hdiff e he f hf u (⟨u.1 + 1, h₁⟩, u.2) e1 e2 (by change f.1 = u.1.val + 1; omega)
          (by change f.2.1 = u.2.val; omega) hfk hd
      · exact hdiff e he f hf u (⟨u.1 + 1, h₁⟩, ⟨u.2 + 1, h₂⟩) e1 e2
          (by change f.1 = u.1.val + 1; omega) (by change f.2.1 = u.2.val + 1; omega) hfk hdr
      · exact hdiff e he f hf u (u.1, ⟨u.2 + 1, h₂⟩) e1 e2 (by change f.1 = u.1.val; omega)
          (by change f.2.1 = u.2.val + 1; omega) hfk hr

/-! ### Completeness -/

private theorem certB_complete {i : YinYangInstance} (hw : WellFormed i)
    (hf : YinYangFeasible i) :
    ∃ L : List (ℕ × ℕ × ℕ × ℕ), L.length = i.2.length * i.1 ∧
      (∀ e ∈ L, e.1 < i.2.length ∧ e.2.1 < i.1 ∧ e.2.2.1 < 3 ∧ e.2.2.2 ≤ i.2.length * i.1) ∧
      certB i L = true := by
  classical
  obtain ⟨w, R⟩ := i
  obtain ⟨black, h1, h2, hc₁, hc₂, hq⟩ := (yinYangFeasible_iff _).mp hf
  have hwf := (wellFormed_iff _).mp hw
  have hcon (c : Bool) : ((gridGraph (w, R)).induce {u | black u = c}).Connected := by
    cases c
    · exact hc₂
    · exact hc₁
  -- A root of each color, and levels: one more than the distance to the root of the color.
  let ρ (c : Bool) : {u | black u = c} := (hcon c).nonempty.some
  let lvl (u : Cell (w, R)) : ℕ :=
    ((gridGraph (w, R)).induce {v | black v = black u}).dist (ρ (black u)) ⟨u, rfl⟩ + 1
  have hlvl (c : Bool) (v : {u | black u = c}) :
      lvl v.1 = ((gridGraph (w, R)).induce {u | black u = c}).dist (ρ c) v + 1 := by
    obtain ⟨v, hv⟩ := v
    change black v = c at hv
    subst hv
    rfl
  have hdist (c : Bool) (v : {u | black u = c}) :
      ((gridGraph (w, R)).induce {u | black u = c}).dist (ρ c) v < R.length * w := by
    obtain ⟨p⟩ := (hcon c).preconnected (ρ c) v
    calc _ ≤ p.bypass.length := SimpleGraph.dist_le _
      _ < Fintype.card {u | black u = c} := p.bypass_isPath.length_lt
      _ ≤ Fintype.card (Cell (w, R)) := Fintype.card_subtype_le _
      _ = R.length * w := by simp
  let col (u : Cell (w, R)) : ℕ := if black u then 1 else 2
  have hcol (u v : Cell (w, R)) (h : black v ≠ black u) : ¬col v = col u := by
    simp only [col]
    cases hv : black v <;> cases hu : black u <;> simp_all
  let L : List (ℕ × ℕ × ℕ × ℕ) := (List.finRange R.length).flatMap fun (r : Fin R.length) =>
    (List.finRange w).map fun (c : Fin w) => (r.val, c.val, col (r, c), lvl (r, c))
  have hmem (e : ℕ × ℕ × ℕ × ℕ) :
      e ∈ L ↔ ∃ u : Cell (w, R), ((u.1 : ℕ), (u.2 : ℕ), col u, lvl u) = e := by
    simp [L, Prod.exists]
  refine ⟨L, by simp [L], fun e he => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := (hmem e).mp he
    have := hdist (black u) ⟨u, rfl⟩
    refine ⟨u.1.isLt, u.2.isLt, by simp only [col]; split <;> omega, ?_⟩
    simp only [lvl]
    omega
  simp only [certB, cellB, pairB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true]
  refine ⟨fun row hrow => ⟨(hwf row hrow).1, fun x hx => by
    have := (hwf row hrow).2 x hx; omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨u, rfl⟩ := (hmem e).mp he
    have hrow : (R.getD u.1 []).length = w := by
      rw [List.getD_eq_getElem _ _ u.1.isLt]
      exact (hwf _ (List.getElem_mem _)).1
    have hc : (u.2 : ℕ) < (R.getD u.1 []).length := by
      rw [hrow]
      exact u.2.isLt
    have hent : (R.getD u.1 []).getD u.2 0 ≤ 2 := by
      rw [List.getD_eq_getElem _ _ hc]
      revert hc
      rw [List.getD_eq_getElem _ _ u.1.isLt]
      exact fun hc => (hwf _ (List.getElem_mem _)).2 _ (List.getElem_mem _)
    have he1 := h1 u
    have he2 := h2 u
    rw [entry_eq_getD] at he1 he2
    dsimp only at he1 he2 ⊢
    refine ⟨u.1.isLt, hc, ?_, by simp only [col]; split <;> omega,
      by simp only [col]; split <;> omega, by simp only [lvl]; omega, ?_, ?_, ?_, ?_⟩
    · rcases (by omega : (R.getD u.1 []).getD u.2 0 = 0 ∨ (R.getD u.1 []).getD u.2 0 = 1 ∨
          (R.getD u.1 []).getD u.2 0 = 2) with h | h | h
      · exact Or.inl h
      · rw [show col u = 1 by simp [col, he1 h]]
        exact Or.inr h
      · rw [show col u = 2 by simp [col, he2 h]]
        exact Or.inr h
    · by_cases hd : (u.1 : ℕ) + 1 < R.length
      · exact Or.inr ⟨_, (hmem _).mpr ⟨(⟨u.1 + 1, hd⟩, u.2), rfl⟩, rfl, rfl⟩
      · exact Or.inl hd
    · by_cases hr : (u.2 : ℕ) + 1 < w
      · exact Or.inr ⟨_, (hmem _).mpr ⟨(u.1, ⟨u.2 + 1, hr⟩), rfl⟩, rfl, rfl⟩
      · exact Or.inl hr
    · by_cases h0 : ((gridGraph (w, R)).induce {v | black v = black u}).dist (ρ (black u))
          ⟨u, rfl⟩ = 0
      · left
        simp only [lvl]
        omega
      · right
        have hne : (⟨u, rfl⟩ : {v | black v = black u}) ≠ ρ (black u) := by
          intro h
          rw [h, SimpleGraph.dist_self] at h0
          exact h0 rfl
        obtain ⟨p, hadj, hp⟩ := SimpleGraph.exists_parent (hcon (black u)) hne
        refine ⟨_, (hmem _).mpr ⟨p.1, rfl⟩, ?_, ?_, ?_⟩
        · rw [SimpleGraph.induce_adj] at hadj
          simp only [gridGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj,
            Fin.ext_iff] at hadj
          simp only [nearB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          omega
        · simp only [col]
          rw [show black p.1 = black u from p.2]
        · rw [hlvl (black u) p]
          simp only [lvl]
          omega
    · by_cases hd : (u.1 : ℕ) + 1 < R.length
      · by_cases hr : (u.2 : ℕ) + 1 < w
        · right
          right
          have hn := hq u hd hr
          by_cases e1 : black (⟨u.1 + 1, hd⟩, u.2) = black u
          · by_cases e2 : black (u.1, ⟨u.2 + 1, hr⟩) = black u
            · exact ⟨_, (hmem _).mpr ⟨(⟨u.1 + 1, hd⟩, ⟨u.2 + 1, hr⟩), rfl⟩, by simp [quadB],
                hcol _ _ fun e3 => hn ⟨e1, e2, e3⟩⟩
            · exact ⟨_, (hmem _).mpr ⟨(u.1, ⟨u.2 + 1, hr⟩), rfl⟩, by simp [quadB],
                hcol _ _ e2⟩
          · exact ⟨_, (hmem _).mpr ⟨(⟨u.1 + 1, hd⟩, u.2), rfl⟩, by simp [quadB], hcol _ _ e1⟩
        · exact Or.inr (Or.inl hr)
      · exact Or.inl hd
  · intro e he f hf
    obtain ⟨u, rfl⟩ := (hmem e).mp he
    obtain ⟨v, rfl⟩ := (hmem f).mp hf
    dsimp only
    have hroot (u : Cell (w, R)) (h : lvl u = 1) : (ρ (black u)).1 = u := by
      have h0 : ((gridGraph (w, R)).induce {v | black v = black u}).dist (ρ (black u))
          ⟨u, rfl⟩ = 0 := by
        simp only [lvl] at h
        omega
      rw [SimpleGraph.Reachable.dist_eq_zero_iff ((hcon _).preconnected _ _)] at h0
      rw [h0]
    refine ⟨?_, ?_⟩
    · by_cases e1 : (u.1 : ℕ) = v.1
      · by_cases e2 : (u.2 : ℕ) = v.2
        · obtain rfl : u = v := Prod.ext (Fin.ext e1) (Fin.ext e2)
          exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl e2)
      · exact Or.inl e1
    · by_cases d1 : lvl u = 1
      · by_cases d2 : lvl v = 1
        · by_cases hk : col u = col v
          · have hb : black u = black v := by
              by_contra hb
              exact hcol v u hb hk
            have : u = v := (hroot u d1).symm.trans
              ((congrArg (fun c => (ρ c).1) hb).trans (hroot v d2))
            subst this
            exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inl hk))
        · exact Or.inr (Or.inl d2)
      · exact Or.inl d1
  · exact ⟨_, (hmem _).mpr ⟨(⟨0, (ρ true).1.1.pos⟩, ⟨0, (ρ true).1.2.pos⟩), rfl⟩, rfl, rfl⟩
  · refine ⟨_, (hmem _).mpr ⟨(ρ true).1, rfl⟩, ?_, ?_⟩
    · rw [hlvl true (ρ true), SimpleGraph.dist_self]
    · simp [col, show black (ρ true).1 = true from (ρ true).2]
  · refine ⟨_, (hmem _).mpr ⟨(ρ false).1, rfl⟩, ?_, ?_⟩
    · rw [hlvl false (ρ false), SimpleGraph.dist_self]
    · simp [col, show black (ρ false).1 = false from (ρ false).2]

/-! ### The verifier on bit strings -/

-- A test on two decoded records, applied to the raw records `a` and `b`.
private def lift (T : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ → Bool) (a b : List Bool) : Bool :=
  T (decodeNat (firstFrame a), decodeNat (firstFrame (afterFrame a)),
      decodeNat (firstFrame (afterFrame (afterFrame a))),
      decodeNat (afterFrame (afterFrame (afterFrame a))))
    (decodeNat (firstFrame b), decodeNat (firstFrame (afterFrame b)),
      decodeNat (firstFrame (afterFrame (afterFrame b))),
      decodeNat (afterFrame (afterFrame (afterFrame b))))

-- `cellB` on raw frames; the context is the rows, the width and the certificate.
private def cellR (ctx a : List Bool) : Bool :=
  let R := firstFrame ctx
  let W := decodeNat (firstFrame (afterFrame ctx))
  let L := afterFrame (afterFrame ctx)
  let r := decodeNat (firstFrame a)
  let c := decodeNat (firstFrame (afterFrame a))
  let k := decodeNat (firstFrame (afterFrame (afterFrame a)))
  let d := decodeNat (afterFrame (afterFrame (afterFrame a)))
  let row := frameAt (firstFrame a) R
  let x := decodeNat (frameAt (firstFrame (afterFrame a)) row)
  frameLt (firstFrame a) R && (frameLt (firstFrame (afterFrame a)) row &&
  ((decide (x = 0) || decide (x = k)) && (decide (0 < k) && (decide (k < 3) && (decide (0 < d) &&
  ((!frameLt (encodeNat (r + 1)) R ||
      anyF (lift fun e f => decide (e.1 + 1 = f.1) && decide (e.2.1 = f.2.1)) a L) &&
  ((!decide (decodeNat (encodeNat (c + 1)) < W) ||
      anyF (lift fun e f => decide (e.1 = f.1) && decide (e.2.1 + 1 = f.2.1)) a L) &&
  ((decide (d = 1) || anyF (lift fun e f =>
      nearB e f && (decide (f.2.2.1 = e.2.2.1) && decide (f.2.2.2 < e.2.2.2))) a L) &&
  (!frameLt (encodeNat (r + 1)) R || (!decide (decodeNat (encodeNat (c + 1)) < W) ||
      anyF (lift fun e f => quadB e f && !decide (f.2.2.1 = e.2.2.1)) a L))))))))))

private def checkRaw (x w : List Bool) : Bool :=
  ((bitDecode (α := YinYangInstance) x).isSome &&
    (bitDecode (α := List (ℕ × ℕ × ℕ × ℕ)) w).isSome) &&
  (allF (fun W row => frameCountEq W row && allF (fun _ y => decide (decodeNat y < 3)) [] row)
      (firstFrame x) (afterFrame x) &&
  (allF cellR (delimit (afterFrame x) ++ (delimit (firstFrame x) ++ w)) w &&
  (allF (fun l a => allF (lift pairB) a l) w w &&
  (anyF (fun _ b => lift (fun _ f => decide (f.1 = 0) && decide (f.2.1 = 0)) b b) [] w &&
  (anyF (fun _ b => lift (fun _ f => decide (f.2.2.2 = 1) && decide (f.2.2.1 = 1)) b b) [] w &&
    anyF (fun _ b => lift (fun _ f => decide (f.2.2.2 = 1) && decide (f.2.2.1 = 2)) b b) [] w)))))

/-! ### The verifier computes the checks on decoded data -/

private theorem lift_eq (T : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ → Bool) {a b : List Bool}
    {e f : ℕ × ℕ × ℕ × ℕ} (ha : bitDecode a = some e) (hb : bitDecode b = some f) :
    lift T a b = T e f := by
  obtain ⟨h₁, ha⟩ := decode_pair_fields ha
  obtain ⟨h₂, ha⟩ := decode_pair_fields ha
  obtain ⟨h₃, h₄⟩ := decode_pair_fields ha
  obtain ⟨h₅, hb⟩ := decode_pair_fields hb
  obtain ⟨h₆, hb⟩ := decode_pair_fields hb
  obtain ⟨h₇, h₈⟩ := decode_pair_fields hb
  rw [lift, Option.some.inj h₁, Option.some.inj h₂, Option.some.inj h₃, Option.some.inj h₄,
    Option.some.inj h₅, Option.some.inj h₆, Option.some.inj h₇, Option.some.inj h₈]

private theorem cell_eq {R W l a : List Bool} {Rv : List (List ℕ)}
    {L : List (ℕ × ℕ × ℕ × ℕ)} {e : ℕ × ℕ × ℕ × ℕ} (hR : bitDecode R = some Rv)
    (hl : bitDecode l = some L) (ha : bitDecode a = some e) :
    cellR (delimit R ++ (delimit W ++ l)) a = cellB (decodeNat W) Rv L e := by
  obtain ⟨hr, h⟩ := decode_pair_fields ha
  obtain ⟨hc, h⟩ := decode_pair_fields h
  obtain ⟨hk, hd⟩ := decode_pair_fields h
  replace hr : decodeNat (firstFrame a) = e.1 := Option.some.inj hr
  replace hc : decodeNat (firstFrame (afterFrame a)) = e.2.1 := Option.some.inj hc
  replace hk : decodeNat (firstFrame (afterFrame (afterFrame a))) = e.2.2.1 := Option.some.inj hk
  replace hd : decodeNat (afterFrame (afterFrame (afterFrame a))) = e.2.2.2 := Option.some.inj hd
  have hany (T : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ → Bool) : anyF (lift T) a l = L.any (T e) :=
    anyF_decode hl fun b f hb => lift_eq T ha hb
  unfold cellR cellB
  simp only [firstFrame_delimit, afterFrame_delimit, frameLt_decode hR, decode_encodeNat, hany,
    hr, hc, hk, hd]
  by_cases h1 : e.1 < Rv.length
  · have hrow : bitDecode (α := List ℕ) (frameAt (firstFrame a) R) = some Rv[e.1] := by
      have key (n : ℕ) (hn : n < Rv.length) (h : decodeNat (firstFrame a) = n) :
          bitDecode (α := List ℕ) (frameAt (firstFrame a) R) = some Rv[n] := by
        subst h
        exact frameAt_decode hR hn
      exact key e.1 h1 hr
    rw [frameLt_decode hrow, hc, List.getD_eq_getElem _ _ h1]
    by_cases h2 : e.2.1 < Rv[e.1].length
    · have hx : decodeNat (frameAt (firstFrame (afterFrame a)) (frameAt (firstFrame a) R)) =
          Rv[e.1][e.2.1] := by
        have key (n : ℕ) (hn : n < Rv[e.1].length) (h : decodeNat (firstFrame (afterFrame a)) = n) :
            decodeNat (frameAt (firstFrame (afterFrame a)) (frameAt (firstFrame a) R)) =
              Rv[e.1][n] := by
          subst h
          exact Option.some.inj (frameAt_decode hrow hn)
        exact key e.2.1 h2 hc
      rw [hx, List.getD_eq_getElem _ _ h2]
    · simp [h1, h2]
  · simp [h1]

private theorem checkRaw_eq {x w : List Bool} {i : YinYangInstance} {L : List (ℕ × ℕ × ℕ × ℕ)}
    (hx : bitDecode x = some i) (hw : bitDecode w = some L) : checkRaw x w = certB i L := by
  obtain ⟨wd, R⟩ := i
  obtain ⟨hW, hR⟩ := decode_pair_fields hx
  have eW : decodeNat (firstFrame x) = wd := Option.some.inj hW
  unfold checkRaw certB
  rw [hx, hw, Option.isSome_some, Option.isSome_some, Bool.true_and, Bool.true_and,
    allF_decode hR (Q := fun row => decide (row.length = wd) && row.all fun y => decide (y < 3))
      fun b row hb => by
        rw [frameCountEq_decode hb, eW, allF_decode hb (Q := fun y => decide (y < 3))
          fun y n hy => by rw [show decodeNat y = n from Option.some.inj hy]],
    allF_decode hw (Q := cellB wd R L) fun a e ha => by rw [← eW]; exact cell_eq hR hw ha,
    allF_decode hw (Q := fun e => L.all (pairB e)) fun a e ha => by
      exact allF_decode hw fun b f hb => lift_eq pairB ha hb,
    anyF_decode hw (Q := fun e => decide (e.1 = 0) && decide (e.2.1 = 0))
      fun b f hb => lift_eq _ hb hb,
    anyF_decode hw (Q := fun e => decide (e.2.2.2 = 1) && decide (e.2.2.1 = 1))
      fun b f hb => lift_eq _ hb hb,
    anyF_decode hw (Q := fun e => decide (e.2.2.2 = 1) && decide (e.2.2.1 = 2))
      fun b f hb => lift_eq _ hb hb]

/-! ### Polynomial time -/

private theorem polyCheckRaw {X Y : List Bool → List Bool} (hX : IsPolyTime X)
    (hY : IsPolyTime Y) : IsPolyTime fun s => checkRaw (X s) (Y s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have one := polyConst [true]
  -- The fields of the records `firstFrame s` and `afterFrame s`.
  have r₁ := f.comp f
  have c₁ := (f.comp g).comp f
  have k₁ := ((f.comp g).comp g).comp f
  have d₁ := ((f.comp g).comp g).comp g
  have r₂ := g.comp f
  have c₂ := (g.comp g).comp f
  have k₂ := ((g.comp g).comp g).comp f
  have d₂ := ((g.comp g).comp g).comp g
  have hnear : IsPolyTime fun s => lift nearB (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (combine Bool.or (polyNatAdd r₁ one r₂) (polyNatAdd r₂ one r₁))
        (polyNatEq c₁ c₂))
      (combine Bool.and (polyNatEq r₁ r₂) (combine Bool.or (polyNatAdd c₁ one c₂)
        (polyNatAdd c₂ one c₁)))
  have hquad : IsPolyTime fun s => lift quadB (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatAdd r₁ one r₂) (combine Bool.or (polyNatEq c₁ c₂)
        (polyNatAdd c₁ one c₂)))
      (combine Bool.and (polyNatEq r₁ r₂) (polyNatAdd c₁ one c₂))
  have hpair : IsPolyTime fun s => lift pairB (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.or (polyNotB (polyNatEq r₁ r₂)) (combine Bool.or (polyNotB (polyNatEq c₁ c₂))
        (combine Bool.and (polyNatEq k₁ k₂) (polyNatEq d₁ d₂))))
      (combine Bool.or (polyNotB (polyNatEq d₁ one)) (combine Bool.or (polyNotB (polyNatEq d₂ one))
        (combine Bool.or (polyNotB (polyNatEq k₁ k₂))
          (combine Bool.and (polyNatEq r₁ r₂) (polyNatEq c₁ c₂)))))
  -- In `cellR`, the context `firstFrame s` holds the rows, the width and the certificate.
  have hL := (f.comp g).comp g
  have hrow := polyFrameAt r₂ r₁
  have hx := polyFrameAt c₂ hrow
  have hr1 := polyFrameLt (polyEncodeAdd r₂ one) r₁
  have hc1 := polyNatLt (polyEncodeAdd c₂ one) c₁
  have hcell : IsPolyTime fun s => cellR (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt r₂ r₁) (combine Bool.and (polyFrameLt c₂ hrow)
    (combine Bool.and (combine Bool.or (polyNatEq hx (polyConst [])) (polyNatEq hx k₂))
    (combine Bool.and (polyNatLt (polyConst []) k₂)
    (combine Bool.and (polyNatLt k₂ (polyConst [true, true]))
    (combine Bool.and (polyNatLt (polyConst []) d₂)
    (combine Bool.and (combine Bool.or (polyNotB hr1)
      (polyAnyF (combine Bool.and (polyNatAdd r₁ one r₂) (polyNatEq c₁ c₂)) g hL))
    (combine Bool.and (combine Bool.or (polyNotB hc1)
      (polyAnyF (combine Bool.and (polyNatEq r₁ r₂) (polyNatAdd c₁ one c₂)) g hL))
    (combine Bool.and (combine Bool.or (polyNatEq d₂ one)
      (polyAnyF (combine Bool.and hnear (combine Bool.and (polyNatEq k₂ k₁) (polyNatLt d₂ d₁)))
        g hL))
    (combine Bool.or (polyNotB hr1) (combine Bool.or (polyNotB hc1)
      (polyAnyF (combine Bool.and hquad (polyNotB (polyNatEq k₂ k₁))) g hL)))))))))))
  have hnat := polyDecodable_nat
  have hlist := polyDecodable_list hnat
  have hi := polyDecodable_prod hnat (polyDecodable_list hlist)
  have hc := polyDecodable_list (polyDecodable_prod hnat (polyDecodable_prod hnat
    (polyDecodable_prod hnat hnat)))
  have hwell := polyAllF (P := fun W row => frameCountEq W row &&
      allF (fun _ y => decide (decodeNat y < 3)) [] row)
    (combine Bool.and (polyFrameCountEq f g)
      (polyAllF (P := fun _ y => decide (decodeNat y < 3)) (polyNatLt g (polyConst [true, true]))
        (polyConst []) g))
    (hX.comp f) (hX.comp g)
  refine combine Bool.and (combine Bool.and (hi _ hX) (hc _ hY)) (combine Bool.and hwell
    (combine Bool.and (polyAllF hcell (polyPack (hX.comp g) (polyPack (hX.comp f) hY)) hY)
    (combine Bool.and (polyAllF (P := fun l a => allF (lift pairB) a l)
      (polyAllF hpair g f) hY hY)
    (combine Bool.and (polyAnyF (P := fun _ b => lift (fun _ f => decide (f.1 = 0) &&
        decide (f.2.1 = 0)) b b) (combine Bool.and (polyNatEq r₂ (polyConst []))
          (polyNatEq c₂ (polyConst []))) (polyConst []) hY)
    (combine Bool.and (polyAnyF (P := fun _ b => lift (fun _ f => decide (f.2.2.2 = 1) &&
        decide (f.2.2.1 = 1)) b b) (combine Bool.and (polyNatEq d₂ one) (polyNatEq k₂ one))
        (polyConst []) hY)
      (polyAnyF (P := fun _ b => lift (fun _ f => decide (f.2.2.2 = 1) &&
        decide (f.2.2.1 = 2)) b b)
        (combine Bool.and (polyNatEq d₂ one) (polyNatEq k₂ (polyConst [false, true])))
        (polyConst []) hY))))))

/-! ### The size of the certificate -/

private theorem cert_size {x : List Bool} {i : YinYangInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {L : List (ℕ × ℕ × ℕ × ℕ)} (hlen : L.length = i.2.length * i.1)
    (hL : ∀ e ∈ L, e.1 < i.2.length ∧ e.2.1 < i.1 ∧ e.2.2.1 < 3 ∧ e.2.2.2 ≤ i.2.length * i.1) :
    (bitEncode L).length ≤ 25 * (x.length + 1) ^ 4 := by
  obtain ⟨w, R⟩ := i
  obtain ⟨-, hR⟩ := decode_pair_fields hx
  have hh : R.length ≤ x.length := (decoded_list_length_le hR).trans (length_afterFrame_le x)
  rcases Nat.eq_zero_or_pos R.length with h0 | hpos
  · have hnil : L = [] := List.eq_nil_of_length_eq_zero (by rw [hlen]; simp [h0])
    rw [hnil]
    exact Nat.zero_le _
  have hwx : w ≤ x.length := by
    have hsum := sum_le_of_decode List.length (fun b a hb => decoded_list_length_le hb) hR
    have hmem : R[0] ∈ R := List.getElem_mem hpos
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hmem)
    have h2 := ((wellFormed_iff _).mp hw _ hmem).1
    have h3 := length_afterFrame_le x
    dsimp only at h2
    omega
  have hs (n : ℕ) : (bitEncode n).length ≤ n := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hrec : ∀ e ∈ L, (bitEncode e).length ≤ 12 * (x.length + 1) ^ 2 := by
    intro e he
    obtain ⟨h1, h2, h3, h4⟩ := hL e he
    have he' : (bitEncode e).length = 2 * (bitEncode e.1).length + 1 +
        (2 * (bitEncode e.2.1).length + 1 + (2 * (bitEncode e.2.2.1).length + 1 +
          (bitEncode e.2.2.2).length)) := by
      change (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++
        (delimit (bitEncode e.2.2.1) ++ bitEncode e.2.2.2))).length = _
      simp only [List.length_append, length_delimit]
    have hd : e.2.2.2 ≤ (x.length + 1) * (x.length + 1) :=
      h4.trans (Nat.mul_le_mul (by dsimp only; omega) (by dsimp only; omega))
    have := hs e.1
    have := hs e.2.1
    have := hs e.2.2.1
    have := hs e.2.2.2
    dsimp only at h1 h2
    rw [he']
    nlinarith
  have hLx : L.length ≤ (x.length + 1) * (x.length + 1) := by
    rw [hlen]
    exact Nat.mul_le_mul (by dsimp only; omega) (by dsimp only; omega)
  calc (bitEncode L).length ≤ L.length * (2 * (12 * (x.length + 1) ^ 2) + 1) :=
        length_encode_list_le _ _ hrec
    _ ≤ ((x.length + 1) * (x.length + 1)) * (25 * (x.length + 1) ^ 2) :=
        Nat.mul_le_mul hLx (by nlinarith)
    _ = 25 * (x.length + 1) ^ 4 := by ring

/-- **YIN-YANG belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem yinYang_mem_NP :
    yinYangDec ∈ Cslib.Complexity.NP := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  refine ⟨Polynomial.C 25 * (Polynomial.X + 1) ^ 4, fun q => checkRaw q.1 q.2,
    polyFromRaw (polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => ?_,
    fun x => ?_⟩
  · -- The pair `(x, w)` is encoded as `δ(x̂) ŵ`, where `x̂` and `ŵ` frame the bits of `x` and `w`.
    change checkRaw (StreamScan.unframeBits (firstFrame (delimit (bitEncode q.1) ++ bitEncode q.2)))
      (StreamScan.unframeBits (afterFrame (delimit (bitEncode q.1) ++ bitEncode q.2))) = _
    rw [firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
      StreamScan.unframeBits_encode]
  rw [yinYangDec_eq_true_iff]
  constructor
  · rintro ⟨i, hx, hw, hf⟩
    obtain ⟨L, hlen, hL, hcert⟩ := certB_complete hw hf
    refine ⟨bitEncode L, by simpa using cert_size hx hw hlen hL, ?_⟩
    change checkRaw x (bitEncode L) = true
    rw [checkRaw_eq hx (bitDecode_bitEncode _)]
    exact hcert
  · rintro ⟨w, -, hv⟩
    change checkRaw x w = true at hv
    cases hx : bitDecode (α := YinYangInstance) x with
    | none => simp [checkRaw, hx] at hv
    | some i =>
      cases hw : bitDecode (α := List (ℕ × ℕ × ℕ × ℕ)) w with
      | none => simp [checkRaw, hw] at hv
      | some L => exact ⟨i, rfl, certB_sound (checkRaw_eq hx hw ▸ hv)⟩

end MetaMathlibExt.Complexity.NPComplete.YinYang
