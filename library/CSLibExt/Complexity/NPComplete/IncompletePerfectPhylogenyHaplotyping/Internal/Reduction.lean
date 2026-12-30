/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotypingDefs
public import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import Mathlib.Logic.Relation

/-!
Internal finite-matrix reduction derived here from `MONOTONE 3-SAT` to the repository's unrooted
`IncompletePerfectPhylogenyHaplotypingFeasible` predicate.

Source separation:
- Published journal article (not read separately; unverified): G. Kimmel and R. Shamir,
  "The incomplete perfect phylogeny haplotype problem", Journal of Bioinformatics and
  Computational Biology 3(2) (2005), 359-384, doi:10.1142/S0219720005001090.
- Open thesis edition read: G. Kimmel, *Computational Problems in Modern Human Genetics*, PhD
  thesis, Tel Aviv University (2006), Article 2.2 (reprints the 2005 article with journal
  pagination pp. 359-384: Problem 2 p. 363; Section 1 pp. 359-362; Section 2 definitions
  pp. 362-364; Section 3, Theorems 1 and 2 and Figures 3-4, pp. 368-374).
- Unrooted hardness attribution in Section 1 (p. 361): M. A. Steel, "The complexity of
  reconstructing trees from qualitative characters and subtrees", Journal of Classification 9
  (1992), 91-116, doi:10.1007/BF02618470 (not read; unverified).

Adaptation: Kimmel and Shamir's Section 3 construction (Theorems 1 and 2, pp. 368-374) proves
NP-completeness of the rooted IPPH problem via an intermediate mixed-graph realization problem
(CMGC), noting on p. 368 that prepending a root row reduces rooted compatibility to unrooted
compatibility. This module instead constructs a direct finite-matrix reduction from
`MONOTONE 3-SAT` to the repository's unrooted predicate without CMGC, adapting the clause and
XOR-square gadget structure and prepending an all-zero genotype row so that unrooted four-gamete
compatibility reduces to laminar-set compatibility relative to that zero row.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping.Internal

open HaplotypeInferencePureParsimony (Explains)
open Cslib.Bioinformatics.Phylogenetics.Splits (IsPerfectPhylogeny FourGametes
  exists_perfectPhylogeny_iff)
open MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat

-- Fixed yes-instance returned by `toIpph` on the empty formula.
abbrev yesInst : IncompletePerfectPhylogenyHaplotypingInstance := (1, [[0]])

-- Fixed no-instance provided for a caller (such as a bitstring reduction) that rejects malformed
-- inputs; `toIpph` itself does not validate well-formedness or select `noInst`, and `toIpph_iff`
-- assumes `MonotoneThreeSat.WellFormed`.
abbrev noInst : IncompletePerfectPhylogenyHaplotypingInstance :=
  (2, [[0, 1], [1, 0], [0, 0], [1, 1]])

theorem yesInst_wf_feasible :
    WellFormed yesInst ∧ IncompletePerfectPhylogenyHaplotypingFeasible yesInst := by
  refine ⟨by unfold WellFormed yesInst; decide, ?_⟩
  let H : Fin 1 × Bool → Fin 1 → Bool := fun _ _ => false
  refine ⟨fun _ => [0], H, ?_, ?_⟩
  · intro j
    refine ⟨by unfold Completes yesInst; revert j; decide,
            by unfold Explains; revert j; decide⟩
  · refine (exists_perfectPhylogeny_iff (by decide) H).2 fun k₁ k₂ hfg => ?_
    obtain ⟨x, hx, _⟩ := hfg true true
    exact Bool.noConfusion hx

theorem not_noInst_wf_feasible :
    ¬ (WellFormed noInst ∧ IncompletePerfectPhylogenyHaplotypingFeasible noInst) := by
  rintro ⟨-, c, H, hc, T, hT⟩
  have hlen : ∀ j : Fin noInst.2.length, (noInst.2.get j).length = 2 := by decide
  have hne3 : ∀ (j : Fin noInst.2.length) (k : Fin 2), (noInst.2.get j).getD k 0 ≠ 3 := by decide
  have h01 : ∀ (j : Fin noInst.2.length) (k : Fin 2),
      (noInst.2.get j).getD k 0 = 0 ∨ (noInst.2.get j).getD k 0 = 1 := by decide
  have hrow : ∀ (j : Fin noInst.2.length) (k : Fin 2),
      H (j, false) k = decide ((noInst.2.get j).getD k 0 = 1) := by
    intro j k
    obtain ⟨⟨-, -, hagree⟩, hexp⟩ := hc j
    have hval := hagree k (by have := k.isLt; have := hlen j; omega) (hne3 j k)
    obtain ⟨h0, h1, -⟩ := hexp k
    rw [hval] at h0 h1
    rcases h01 j k with h | h
    · rw [(h0 h).1, h]; rfl
    · rw [(h1 h).1, h]; rfl
  have hfour : FourGametes (H · 0) (H · 1) := by
    intro b c
    cases b <;> cases c
    · exact ⟨(⟨2, by decide⟩, false), (hrow _ _).trans rfl, (hrow _ _).trans rfl⟩
    · exact ⟨(⟨0, by decide⟩, false), (hrow _ _).trans rfl, (hrow _ _).trans rfl⟩
    · exact ⟨(⟨1, by decide⟩, false), (hrow _ _).trans rfl, (hrow _ _).trans rfl⟩
    · exact ⟨(⟨3, by decide⟩, false), (hrow _ _).trans rfl, (hrow _ _).trans rfl⟩
  exact (exists_perfectPhylogeny_iff (by decide) H).1 ⟨T, hT⟩ 0 1 hfour

-- First occurrence index of variable `v` in a flat list of literals.
def firstIdx (lits : List (ℕ × Bool)) (v : ℕ) : ℕ :=
  lits.findIdx (fun l => decide (l.1 = v))

theorem firstIdx_lt {lits : List (ℕ × Bool)} {v : ℕ} (h : ∃ b, (v, b) ∈ lits) :
    firstIdx lits v < lits.length :=
  List.findIdx_lt_length_of_exists (let ⟨b, hb⟩ := h; ⟨(v, b), hb, by simp⟩)

theorem getD_firstIdx {lits : List (ℕ × Bool)} {v : ℕ} (h : ∃ b, (v, b) ∈ lits) :
    (lits.getD (firstIdx lits v) (0, false)).1 = v := by
  have hlt : firstIdx lits v < lits.length := firstIdx_lt h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact of_decide_eq_true (List.findIdx_getElem (w := hlt))

-- Column indexing for `s` clauses (`m = 30 * s` columns).
def numCols (s : ℕ) : ℕ := 30 * s
def varX0 (p : ℕ) : ℕ := 2 * p
def varX1 (p : ℕ) : ℕ := 2 * p + 1
def clV (s j u : ℕ) : ℕ := 6 * s + 6 * j + u
def conV (s j k u : ℕ) : ℕ := 12 * s + 18 * j + 6 * k + u

-- Cell value for a pair row (all `3` except `va` at `a` and `vb` at `b`).
def pairCell (a va b vb col : ℕ) : ℕ :=
  if col = a then va else if col = b then vb else 3

private theorem pairCell_left (a va b vb : ℕ) : pairCell a va b vb a = va := by
  simp [pairCell]

private theorem pairCell_right {a b : ℕ} (h : b ≠ a) (va vb : ℕ) : pairCell a va b vb b = vb := by
  simp [pairCell, h]

-- Cell value for a quad XOR row (all `3` except `2` at `u0, u1, u2, u3`).
def quadCell (u0 u1 u2 u3 col : ℕ) : ℕ :=
  if col = u0 || col = u1 || col = u2 || col = u3 then 2 else 3

-- Cell value for one of the 16 sub-rows (`r ∈ 0..15`) of connector `(j, k)` with variable pair
-- `(x0, x1)`, polarity `pol`, clause endpoints `(ck, ck1)`, and internal base `vBase`.
def connCell (x0 x1 ck ck1 vBase : ℕ) (pol : Bool) (r col : ℕ) : ℕ :=
  let v0 := vBase
  let v1 := vBase + 1
  let v2 := vBase + 2
  let v3 := vBase + 3
  let v4 := vBase + 4
  let v5 := vBase + 5
  match r with
  | 0 => pairCell x0 1 v0 1 col
  | 1 => pairCell x1 1 v1 0 col
  | 2 => pairCell x1 0 v1 1 col
  | 3 => quadCell x0 x1 v0 v1 col
  | 4 => pairCell v0 1 v2 0 col
  | 5 => pairCell v0 0 v2 1 col
  | 6 => pairCell v1 1 v3 1 col
  | 7 => quadCell v0 v1 v2 v3 col
  | 8 => if pol then pairCell v2 1 v4 1 col else pairCell v2 1 ck 1 col
  | 9 => if pol then pairCell v3 1 v5 0 col else pairCell v3 1 ck1 0 col
  | 10 => if pol then pairCell v3 0 v5 1 col else pairCell v3 0 ck1 1 col
  | 11 => if pol then quadCell v2 v3 v4 v5 col else quadCell v2 v3 ck ck1 col
  | 12 => if pol then pairCell v4 1 ck 0 col else 3
  | 13 => if pol then pairCell v4 0 ck 1 col else 3
  | 14 => if pol then pairCell v5 1 ck1 1 col else 3
  | 15 => if pol then quadCell v4 v5 ck ck1 col else 3
  | _ => 3

-- In an XOR square, `a,c` form the solid edge and `b,d` the dashed edge.
-- We use the same four rows to read a square from a solution and to construct one.
private def SquareRows (P : (ℕ → ℕ) → Prop) (a b c d : ℕ) : Prop :=
  P (pairCell a 1 c 1) ∧ P (pairCell b 1 d 0) ∧ P (pairCell b 0 d 1) ∧ P (quadCell a b c d)

private theorem quadCell_swap (a b c d : ℕ) : quadCell a b c d = quadCell b a d c := by
  funext col
  simp only [quadCell, Bool.or_eq_true, decide_eq_true_eq, or_left_comm, or_comm]

-- The second and fourth squares have their solid edge on the opposite side.
private theorem connCell_rows_iff (P : (ℕ → ℕ) → Prop) (x0 x1 ck ck1 v : ℕ) (pol : Bool) :
    (∀ r < 16, P (connCell x0 x1 ck ck1 v pol r)) ↔
      SquareRows P x0 x1 v (v + 1) ∧ SquareRows P (v + 1) v (v + 3) (v + 2) ∧
      if pol then
        SquareRows P (v + 2) (v + 3) (v + 4) (v + 5) ∧ SquareRows P (v + 5) (v + 4) ck1 ck
      else SquareRows P (v + 2) (v + 3) ck ck1 ∧ P (fun _ => 3) := by
  unfold SquareRows
  rw [quadCell_swap (v + 1) v (v + 3) (v + 2), quadCell_swap (v + 5) (v + 4) ck1 ck]
  cases pol <;>
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
      true_and, Bool.false_eq_true, ↓reduceIte, and_assoc] <;> tauto

-- Cell value for one of the 9 clause rows (`t ∈ 0..8`) of clause `j` with clause base `cBase`.
def clauseBaseCell (cBase : ℕ) (t col : ℕ) : ℕ :=
  match t with
  | 0 => pairCell (cBase + 5) 1 (cBase + 4) 0 col
  | 1 => pairCell (cBase + 5) 1 (cBase + 4) 1 col
  | 2 => pairCell (cBase + 4) 1 (cBase + 3) 0 col
  | 3 => pairCell (cBase + 3) 1 (cBase + 2) 0 col
  | 4 => pairCell (cBase + 2) 1 (cBase + 1) 0 col
  | 5 => pairCell (cBase + 1) 1 cBase 0 col
  | 6 => pairCell (cBase + 1) 1 cBase 1 col
  | 7 => pairCell (cBase + 5) 1 cBase 0 col
  | 8 => pairCell (cBase + 5) 0 cBase 1 col
  | _ => 3

-- Cell value for clause `j`, sub-row `t ∈ 0..56`, column `col`.
def clauseCell (lits : List (ℕ × Bool)) (s j t col : ℕ) : ℕ :=
  let cBase := clV s j 0
  if t < 9 then
    clauseBaseCell cBase t col
  else if t < 25 then
    let l := lits.getD (3 * j) (0, false)
    let p := firstIdx lits l.1
    connCell (varX0 p) (varX1 p) (cBase + 1) (cBase + 2) (conV s j 0 0) l.2 (t - 9) col
  else if t < 41 then
    let l := lits.getD (3 * j + 1) (0, false)
    let p := firstIdx lits l.1
    connCell (varX0 p) (varX1 p) (cBase + 2) (cBase + 3) (conV s j 1 0) l.2 (t - 25) col
  else
    let l := lits.getD (3 * j + 2) (0, false)
    let p := firstIdx lits l.1
    connCell (varX0 p) (varX1 p) (cBase + 3) (cBase + 4) (conV s j 2 0) l.2 (t - 41) col

-- Full row list for a nonempty formula `φ` with `s = φ.length` and `lits = φ.flatten`.
def clauseRows (lits : List (ℕ × Bool)) (s : ℕ) : List (List ℕ) :=
  (List.range s).flatMap fun j =>
    (List.range 57).map fun t =>
      (List.range (numCols s)).map fun col => clauseCell lits s j t col

def matrixRows (φ : Cslib.Logic.LegacyPL.CNF) : List (List ℕ) :=
  List.replicate (numCols φ.length) 0 :: clauseRows φ.flatten φ.length

-- Handles the empty formula via `yesInst`; does not validate well-formedness or select `noInst`
-- (the correctness theorem `toIpph_iff` assumes `MonotoneThreeSat.WellFormed`).
def toIpph (i : MonotoneThreeSatInstance) : IncompletePerfectPhylogenyHaplotypingInstance :=
  if i.2.isEmpty then yesInst else (numCols i.2.length, matrixRows i.2)

private theorem pairCell_le_three (a va b vb col : ℕ) (ha : va ≤ 3) (hb : vb ≤ 3) :
    pairCell a va b vb col ≤ 3 := by
  unfold pairCell; split_ifs <;> omega

private theorem quadCell_le_three (u0 u1 u2 u3 col : ℕ) :
    quadCell u0 u1 u2 u3 col ≤ 3 := by
  unfold quadCell; split_ifs <;> omega

private theorem connCell_le_three (x0 x1 ck ck1 vBase : ℕ) (pol : Bool) (r col : ℕ) :
    connCell x0 x1 ck ck1 vBase pol r col ≤ 3 := by
  unfold connCell
  match r with
  | 0 | 1 | 2 | 4 | 5 | 6 => exact pairCell_le_three _ _ _ _ _ (by omega) (by omega)
  | 3 | 7 => exact quadCell_le_three _ _ _ _ _
  | 8 | 9 | 10 =>
    cases pol <;> exact pairCell_le_three _ _ _ _ _ (by omega) (by omega)
  | 11 => cases pol <;> exact quadCell_le_three _ _ _ _ _
  | 12 | 13 | 14 =>
    cases pol
    · exact le_rfl
    · exact pairCell_le_three _ _ _ _ _ (by omega) (by omega)
  | 15 =>
    cases pol
    · exact le_rfl
    · exact quadCell_le_three _ _ _ _ _
  | _ + 16 => exact le_rfl

private theorem clauseBaseCell_le_three (cBase t col : ℕ) :
    clauseBaseCell cBase t col ≤ 3 := by
  unfold clauseBaseCell
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
    exact pairCell_le_three _ _ _ _ _ (by omega) (by omega)
  | _ + 9 => exact le_rfl

private theorem clauseCell_le_three (lits : List (ℕ × Bool)) (s j t col : ℕ) :
    clauseCell lits s j t col ≤ 3 := by
  unfold clauseCell
  split_ifs
  · exact clauseBaseCell_le_three _ _ _
  · exact connCell_le_three _ _ _ _ _ _ _ _
  · exact connCell_le_three _ _ _ _ _ _ _ _
  · exact connCell_le_three _ _ _ _ _ _ _ _

theorem toIpph_wellFormed (i : MonotoneThreeSatInstance) : WellFormed (toIpph i) := by
  unfold toIpph
  split_ifs with h
  · exact yesInst_wf_feasible.1
  · refine ⟨by simp [matrixRows], fun g hg => ?_⟩
    simp only [matrixRows, List.mem_cons] at hg
    rcases hg with rfl | hg
    · refine ⟨by simp, fun x hx => ?_⟩
      simp only [List.mem_replicate] at hx
      omega
    · simp only [clauseRows, List.mem_flatMap, List.mem_map, List.mem_range] at hg
      obtain ⟨j, _, t, _, rfl⟩ := hg
      refine ⟨by simp, fun x hx => ?_⟩
      obtain ⟨col, _, rfl⟩ := List.mem_map.mp hx
      exact clauseCell_le_three _ _ _ _ _

-- Indexing into `matrixRows` and `φ.flatten`.
theorem flatten_length_of_wf {n : ℕ} {φ : Cslib.Logic.LegacyPL.CNF}
    (hw : MonotoneThreeSat.WellFormed (n, φ)) : φ.flatten.length = 3 * φ.length := by
  induction φ with
  | nil => simp
  | cons C rest ih =>
    have hC := hw C (List.mem_cons_self ..)
    have hrest := ih fun D hD => hw D (List.mem_cons_of_mem _ hD)
    simp only [List.flatten_cons, List.length_append, hC.1, hrest, List.length_cons]
    omega

private theorem flatten_getD_eq {n : ℕ} {φ : Cslib.Logic.LegacyPL.CNF}
    (hw : MonotoneThreeSat.WellFormed (n, φ)) {j : ℕ} (hj : j < φ.length) {k : ℕ} (hk : k < 3) :
    φ.flatten.getD (3 * j + k) (0, false) =
      (φ[j]'hj)[k]'(by have := (hw _ (List.getElem_mem hj)).1; omega) := by
  induction φ generalizing j with
  | nil => simp at hj
  | cons C rest ih =>
    have hC := (hw C (List.mem_cons_self ..)).1
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    | succ j =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      have hlen : 3 * (j + 1) + k = C.length + (3 * j + k) := by omega
      rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      exact ih (fun D hD => hw D (List.mem_cons_of_mem _ hD)) (by simpa using hj)

private theorem mem_matrixRows_clause {φ : Cslib.Logic.LegacyPL.CNF} {j : ℕ} (hj : j < φ.length)
    {t : ℕ} (ht : t < 57) :
    ((List.range (numCols φ.length)).map fun col => clauseCell φ.flatten φ.length j t col) ∈
      matrixRows φ := by
  simp only [matrixRows, clauseRows, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inr ⟨j, hj, t, ht, rfl⟩

/-! ### Backward direction: feasible IPPH implies satisfiable Monotone 3-SAT -/

section Backward

-- Under `Completes` + `Explains`, a `0` entry forces both haplotypes to `false`, a `1` entry
-- forces both to `true`, and a `2` entry forces them to differ.
private theorem row_val_zero {m : ℕ} {g c : List ℕ} {h₀ h₁ : Fin m → Bool}
    (hcomp : Completes g c) (hexp : Explains c h₀ h₁) {k : Fin m} (hg : g.length = m)
    (hval : g.getD k.val 0 = 0) : h₀ k = false ∧ h₁ k = false := by
  have hc := hcomp.2.2 k.val (by omega) (by omega)
  rw [hval] at hc
  exact (hexp k).1 hc

private theorem row_val_one {m : ℕ} {g c : List ℕ} {h₀ h₁ : Fin m → Bool}
    (hcomp : Completes g c) (hexp : Explains c h₀ h₁) {k : Fin m} (hg : g.length = m)
    (hval : g.getD k.val 0 = 1) : h₀ k = true ∧ h₁ k = true := by
  have hc := hcomp.2.2 k.val (by omega) (by omega)
  rw [hval] at hc
  exact (hexp k).2.1 hc

private theorem row_val_two {m : ℕ} {g c : List ℕ} {h₀ h₁ : Fin m → Bool}
    (hcomp : Completes g c) (hexp : Explains c h₀ h₁) {k : Fin m} (hg : g.length = m)
    (hval : g.getD k.val 0 = 2) : h₀ k ≠ h₁ k := by
  have hc := hcomp.2.2 k.val (by omega) (by omega)
  rw [hval] at hc
  exact (hexp k).2.2 hc

-- Given a matrix `H` with no four gametes and an all-false row `r0`, define `disj H a b` to mean
-- `a` and `b` are never simultaneously `true`.
private def Disj {X ι : Type} (H : X → ι → Bool) (a b : ι) : Prop :=
  ∀ r, ¬ (H r a = true ∧ H r b = true)

private theorem no_fg_imp_sub_of_one_zero {X ι : Type} {H : X → ι → Bool}
    (hnofg : ∀ a b, ¬ FourGametes (H · a) (H · b)) {r0 : X} (hr0 : ∀ a, H r0 a = false)
    {a b : ι} (h10 : ∃ r, H r a = true ∧ H r b = false) (hnd : ¬ Disj H a b) :
    ∀ r, H r b = true → H r a = true := by
  intro r hrb
  by_contra hra
  have hraf : H r a = false := Bool.eq_false_iff.mpr hra
  have h11 : ∃ r', H r' a = true ∧ H r' b = true := by
    by_contra hnone
    apply hnd
    intro r' hr'
    exact hnone ⟨r', hr'⟩
  apply hnofg a b
  intro x y
  cases x <;> cases y
  · exact ⟨r0, hr0 a, hr0 b⟩
  · exact ⟨r, hraf, hrb⟩
  · exact h10
  · exact h11

private theorem disj_of_zero_one_one_zero {X ι : Type} {H : X → ι → Bool}
    (hnofg : ∀ a b, ¬ FourGametes (H · a) (H · b)) {r0 : X} (hr0 : ∀ a, H r0 a = false)
    {a b : ι} (h10 : ∃ r, H r a = true ∧ H r b = false)
    (h01 : ∃ r, H r a = false ∧ H r b = true) : Disj H a b := by
  intro r ⟨ha, hb⟩
  apply hnofg a b
  intro x y
  cases x <;> cases y
  · exact ⟨r0, hr0 a, hr0 b⟩
  · exact h01
  · exact h10
  · exact ⟨r, ha, hb⟩

-- For two columns both having `2` in the same genotype row, their disjointness is `h₀ a ≠ h₀ b`.
private theorem disj_iff_xor_of_two {X ι : Type} {H : X × Bool → ι → Bool}
    (hnofg : ∀ a b, ¬ FourGametes (H · a) (H · b)) {r0 : X × Bool} (hr0 : ∀ a, H r0 a = false)
    {j : X} {a b : ι} (ha : H (j, false) a ≠ H (j, true) a)
    (hb : H (j, false) b ≠ H (j, true) b) :
    Disj H a b ↔ H (j, false) a ≠ H (j, false) b := by
  have hat : H (j, true) a = !H (j, false) a := by
    cases h1 : H (j, false) a <;> cases h2 : H (j, true) a <;> simp_all
  have hbt : H (j, true) b = !H (j, false) b := by
    cases h1 : H (j, false) b <;> cases h2 : H (j, true) b <;> simp_all
  constructor
  · intro hd heq
    cases hv : H (j, false) a
    · exact hd (j, true) ⟨by simp [hat, hv], by simp [hbt, ← heq, hv]⟩
    · exact hd (j, false) ⟨hv, by rw [← heq, hv]⟩
  · intro hne
    apply disj_of_zero_one_one_zero hnofg hr0
    · cases hv : H (j, false) a
      · exact ⟨(j, true), by simp [hat, hv], by
          cases hw : H (j, false) b <;> simp_all⟩
      · exact ⟨(j, false), hv, by cases hw : H (j, false) b <;> simp_all⟩
    · cases hv : H (j, false) a
      · exact ⟨(j, false), hv, by cases hw : H (j, false) b <;> simp_all⟩
      · exact ⟨(j, true), by simp [hat, hv], by
          cases hw : H (j, false) b <;> simp_all⟩

-- In one XOR square `{a0, b0, a1, b1}`, if one vertical edge is solid (`¬ Disj`) and the other
-- is dashed (`Disj`), then `Disj a1 b1 ↔ ¬ Disj a0 b0`.
private theorem xor_square_flip {X ι : Type} {H : X × Bool → ι → Bool}
    (hnofg : ∀ a b, ¬ FourGametes (H · a) (H · b)) {r0 : X × Bool} (hr0 : ∀ a, H r0 a = false)
    {j : X} {a0 b0 a1 b1 : ι}
    (ha0 : H (j, false) a0 ≠ H (j, true) a0) (hb0 : H (j, false) b0 ≠ H (j, true) b0)
    (ha1 : H (j, false) a1 ≠ H (j, true) a1) (hb1 : H (j, false) b1 ≠ H (j, true) b1)
    (hside : (¬ Disj H a0 a1 ∧ Disj H b0 b1) ∨ (Disj H a0 a1 ∧ ¬ Disj H b0 b1)) :
    Disj H a1 b1 ↔ ¬ Disj H a0 b0 := by
  have d0 := disj_iff_xor_of_two hnofg hr0 ha0 hb0
  have d1 := disj_iff_xor_of_two hnofg hr0 ha1 hb1
  have da := disj_iff_xor_of_two hnofg hr0 ha0 ha1
  have db := disj_iff_xor_of_two hnofg hr0 hb0 hb1
  rw [d0, d1]
  rw [da, db] at hside
  cases h1 : H (j, false) a0 <;> cases h2 : H (j, false) b0 <;>
    cases h3 : H (j, false) a1 <;> cases h4 : H (j, false) b1 <;> simp_all

-- One indexed pair of rows of `H` agrees with all specified cells.
private def MatchesRow {X : Type} {m : ℕ} (H : X × Bool → Fin m → Bool) (cell : ℕ → ℕ) : Prop :=
  ∃ i : X,
    (∀ k : Fin m, cell k.val = 0 → H (i, false) k = false ∧ H (i, true) k = false) ∧
    (∀ k : Fin m, cell k.val = 1 → H (i, false) k = true ∧ H (i, true) k = true) ∧
    (∀ k : Fin m, cell k.val = 2 → H (i, false) k ≠ H (i, true) k)

private theorem disj_comm {X ι : Type} {H : X → ι → Bool} (a b : ι) :
    Disj H a b ↔ Disj H b a := by
  simp only [Disj, and_comm]

private theorem disj_flip_of_square {X : Type} {m : ℕ} {H : X × Bool → Fin m → Bool}
    (hnofg : ∀ a b, ¬ FourGametes (H · a) (H · b)) {r0 : X × Bool} (hr0 : ∀ a, H r0 a = false)
    (a b c d : Fin m) (hac : c.val ≠ a.val) (hbd : d.val ≠ b.val)
    (hs : SquareRows (MatchesRow H) a.val b.val c.val d.val) :
    Disj H c d ↔ ¬ Disj H a b := by
  obtain ⟨⟨i, _, h11, _⟩, ⟨j, hj0, hj1, _⟩, ⟨k, hk0, hk1, _⟩, ⟨l, _, _, h2⟩⟩ := hs
  have hsol : ¬ Disj H a c := fun h =>
    h (i, false) ⟨(h11 a (pairCell_left ..)).1, (h11 c (pairCell_right hac ..)).1⟩
  have hdash : Disj H b d := disj_of_zero_one_one_zero hnofg hr0
    ⟨(j, false), (hj1 b (pairCell_left ..)).1, (hj0 d (pairCell_right hbd ..)).1⟩
    ⟨(k, false), (hk0 b (pairCell_left ..)).1, (hk1 d (pairCell_right hbd ..)).1⟩
  exact xor_square_flip hnofg hr0 (h2 a (by simp [quadCell])) (h2 b (by simp [quadCell]))
    (h2 c (by simp [quadCell])) (h2 d (by simp [quadCell])) (Or.inl ⟨hsol, hdash⟩)

theorem backward_of_feasible {n : ℕ} {φ : Cslib.Logic.LegacyPL.CNF}
    (hw : MonotoneThreeSat.WellFormed (n, φ))
    (hfe : IncompletePerfectPhylogenyHaplotypingFeasible (toIpph (n, φ))) :
    MonotoneThreeSatFeasible (n, φ) := by
  by_cases hempty : φ.isEmpty = true
  · have hnil : φ = [] := List.isEmpty_iff.mp hempty
    subst hnil
    exact ⟨List.replicate n false, by simp, by simp [Cslib.Logic.LegacyPL.CNF.Satisfies]⟩
  · have hne : φ ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hempty)
    have hs : 0 < φ.length := List.length_pos_iff.mpr hne
    have hto : toIpph (n, φ) = (numCols φ.length, matrixRows φ) := by
      simp [toIpph, hempty]
    rw [hto] at hfe
    set s := φ.length
    set m := numCols s
    set G := matrixRows φ
    set lits := φ.flatten
    have hlitsLen : lits.length = 3 * s := flatten_length_of_wf hw
    obtain ⟨c, H, hce, T, hT⟩ := hfe
    have hcard : 1 < Fintype.card (Fin G.length × Bool) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, G, matrixRows,
        List.length_cons]
      omega
    have hnofg := (exists_perfectPhylogeny_iff hcard H).1 ⟨T, hT⟩
    -- Root row is row 0 of `G`.
    have hr0 : ∀ col : Fin m, H (⟨0, by simp [G, matrixRows]⟩, false) col = false := by
      intro col
      obtain ⟨hcomp, hexp⟩ := hce ⟨0, by simp [G, matrixRows]⟩
      have hg : G.get ⟨0, by simp [G, matrixRows]⟩ = List.replicate m 0 := rfl
      refine (row_val_zero hcomp hexp (by rw [hg]; simp) ?_).1
      rw [hg, List.getD_replicate 0 col.isLt]
    set r0 : Fin G.length × Bool := (⟨0, by simp [G, matrixRows]⟩, false)
    -- Helper: extract facts from clause row `(j, t)`.
    have getRow : ∀ (j : ℕ) (hj : j < s) (t : ℕ) (ht : t < 57),
        MatchesRow H (clauseCell lits s j t) := by
      intro j hj t ht
      obtain ⟨idx, hidx⟩ := List.get_of_mem (mem_matrixRows_clause hj ht)
      obtain ⟨hcomp, hexp⟩ := hce idx
      have hlen : (G.get idx).length = m := by rw [hidx]; simp [m, s]
      have hval : ∀ col : Fin m, (G.get idx).getD col.val 0 = clauseCell lits s j t col.val := by
        intro col
        rw [hidx, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem
            (by simp only [List.length_map, List.length_range]; exact col.isLt),
          Option.getD_some]
        simp [m, s, lits]
      refine ⟨idx, fun col hc => ?_, fun col hc => ?_, fun col hc => ?_⟩
      · exact row_val_zero hcomp hexp hlen (by rw [hval, hc])
      · exact row_val_one hcomp hexp hlen (by rw [hval, hc])
      · exact row_val_two hcomp hexp hlen (by rw [hval, hc])
    -- Helper: solid edge `(a, b)` gives `¬ Disj`, dashed gives `Disj`, directed gives subset, etc.
    have get_pair11 : ∀ (j : ℕ) (hj : j < s) (t : ℕ) (ht : t < 57) (a b : Fin m),
        clauseCell lits s j t a.val = 1 → clauseCell lits s j t b.val = 1 → ¬ Disj H a b := by
      intro j hj t ht a b ha hb hd
      obtain ⟨idx, _, h1, _⟩ := getRow j hj t ht
      exact hd (idx, false) ⟨(h1 a ha).1, (h1 b hb).1⟩
    have get_pair10 : ∀ (j : ℕ) (hj : j < s) (t : ℕ) (ht : t < 57) (a b : Fin m),
        clauseCell lits s j t a.val = 1 → clauseCell lits s j t b.val = 0 →
        ∃ r, H r a = true ∧ H r b = false := by
      intro j hj t ht a b ha hb
      obtain ⟨idx, h0, h1, _⟩ := getRow j hj t ht
      exact ⟨(idx, false), (h1 a ha).1, (h0 b hb).1⟩
    -- Define the truth assignment on `Fin n`: `v` is true iff `Disj H (varX0 p) (varX1 p)`.
    classical
    let tau : ℕ → Bool := fun v =>
      if hp : firstIdx lits v < 3 * s then
        decide (Disj H ⟨varX0 (firstIdx lits v), by simp [varX0, m, numCols]; omega⟩
                       ⟨varX1 (firstIdx lits v), by simp [varX1, m, numCols]; omega⟩)
      else false
    refine ⟨List.ofFn (fun i : Fin n => tau i.val), by simp, ?_⟩
    rw [Cslib.Logic.LegacyPL.CNF.Satisfies]
    intro C hC
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hC
    have hjs : j < s := hj
    -- Show that at least one of the 3 literals of clause `j` is satisfied.
    have hClen : φ[j].length = 3 := (hw φ[j] (List.getElem_mem hj)).1
    have hCbd : ∀ l ∈ φ[j], l.1 < n := (hw φ[j] (List.getElem_mem hj)).2.1
    -- Clause columns `c0 .. c5`.
    let cV : Fin 6 → Fin m := fun u => ⟨clV s j u.val, by
      simp [clV, m, numCols]; have := u.isLt; omega⟩
    -- First show: if none of `(cV 1, cV 2)`, `(cV 2, cV 3)`, `(cV 3, cV 4)` is disjoint, we get
    -- a contradiction in `Cl_j`.
    have hclause_or : Disj H (cV 1) (cV 2) ∨ Disj H (cV 2) (cV 3) ∨ Disj H (cV 3) (cV 4) := by
      by_contra hall
      push Not at hall
      obtain ⟨h12, h23, h34⟩ := hall
      have h54_10 := get_pair10 j hj 0 (by omega) (cV 5) (cV 4)
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
      have h54_11 := get_pair11 j hj 1 (by omega) (cV 5) (cV 4)
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
      have h43_10 := get_pair10 j hj 2 (by omega) (cV 4) (cV 3)
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
      have h32_10 := get_pair10 j hj 3 (by omega) (cV 3) (cV 2)
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
      have h21_10 := get_pair10 j hj 4 (by omega) (cV 2) (cV 1)
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
      have h10_10 := get_pair10 j hj 5 (by omega) (cV 1) (cV 0)
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
      have h10_11 := get_pair11 j hj 6 (by omega) (cV 1) (cV 0)
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
      have h50_10 := get_pair10 j hj 7 (by omega) (cV 5) (cV 0)
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
      have h50_01 := get_pair10 j hj 8 (by omega) (cV 0) (cV 5)
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
        (by simp [clauseCell, clauseBaseCell, pairCell, cV, clV])
      have hsub54 := no_fg_imp_sub_of_one_zero hnofg hr0 h54_10 h54_11
      have hsub43 := no_fg_imp_sub_of_one_zero hnofg hr0 h43_10 (mt (disj_comm _ _).mp h34)
      have hsub32 := no_fg_imp_sub_of_one_zero hnofg hr0 h32_10 (mt (disj_comm _ _).mp h23)
      have hsub21 := no_fg_imp_sub_of_one_zero hnofg hr0 h21_10 (mt (disj_comm _ _).mp h12)
      have hsub10 := no_fg_imp_sub_of_one_zero hnofg hr0 h10_10 h10_11
      have hdisj50 : Disj H (cV 5) (cV 0) :=
        disj_of_zero_one_one_zero hnofg hr0 h50_10
          (by obtain ⟨r, h1, h2⟩ := h50_01; exact ⟨r, h2, h1⟩)
      obtain ⟨r, hrc0, _⟩ := h50_01
      exact hdisj50 r ⟨hsub54 r (hsub43 r (hsub32 r (hsub21 r (hsub10 r hrc0)))), hrc0⟩
    -- Next, show for each slot `k < 3`, `Disj H (cV (k+1)) (cV (k+2))` implies literal `k` is true.
    have hconn : ∀ (k : Fin 3),
        Disj H (cV ⟨k.val + 1, by omega⟩) (cV ⟨k.val + 2, by omega⟩) →
        let lit := φ[j][k.val]'(by omega)
        ((List.ofFn (fun i : Fin n => tau i.val)).getD lit.1 false) = lit.2 := by
      intro k hdk
      let lit := φ[j][k.val]'(by omega)
      have hlit_eq : lits.getD (3 * j + k.val) (0, false) = lit :=
        flatten_getD_eq hw hj k.isLt
      have hlit_mem : lit ∈ lits := by
        have hlt : 3 * j + k.val < lits.length := by have := k.isLt; omega
        rw [← hlit_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      have hp_lt : firstIdx lits lit.1 < 3 * s := by
        rw [← hlitsLen]
        exact firstIdx_lt ⟨lit.2, hlit_mem⟩
      set p := firstIdx lits lit.1
      let x0 : Fin m := ⟨varX0 p, by simp [varX0, m, numCols]; omega⟩
      let x1 : Fin m := ⟨varX1 p, by simp [varX1, m, numCols]; omega⟩
      let ck : Fin m := cV ⟨k.val + 1, by omega⟩
      let ck1 : Fin m := cV ⟨k.val + 2, by omega⟩
      let vV : Fin 6 → Fin m := fun u => ⟨conV s j k.val u.val, by
        simp [conV, m, numCols]; have := k.isLt; have := u.isLt; omega⟩
      -- Base sub-row offset `base = 9 + 16 * k`.
      let base : ℕ := 9 + 16 * k.val
      have hcell : ∀ r < 16, clauseCell lits s j (base + r) =
          connCell x0.val x1.val ck.val ck1.val (conV s j k.val 0) lit.2 r := by
        intro r hr
        funext col
        fin_cases k
        · dsimp only [Fin.zero_eta, Fin.val_zero, base, x0, x1, ck, ck1, cV] at hlit_eq ⊢
          have hlit0 : lits.getD (3 * j) (0, false) = lit := by simpa using hlit_eq
          simp only [mul_zero, add_zero, zero_add, clauseCell,
            show ¬ (9 + r < 9) by omega, show 9 + r < 25 by omega, ↓reduceIte,
            Nat.add_sub_cancel_left, hlit0, clV, p]
        · dsimp only [Fin.mk_one, Fin.val_one, base, x0, x1, ck, ck1, cV] at hlit_eq ⊢
          simp only [mul_one, clauseCell,
            show ¬ (9 + 16 + r < 9) by omega, show ¬ (9 + 16 + r < 25) by omega,
            show 9 + 16 + r < 41 by omega, ↓reduceIte,
            show 9 + 16 + r - 25 = r by omega, hlit_eq, clV, p]
        · dsimp only [Fin.reduceFinMk, Fin.val_two, base, x0, x1, ck, ck1, cV] at hlit_eq ⊢
          simp only [clauseCell,
            show ¬ (9 + 16 * 2 + r < 9) by omega, show ¬ (9 + 16 * 2 + r < 25) by omega,
            show ¬ (9 + 16 * 2 + r < 41) by omega, ↓reduceIte,
            show 9 + 16 * 2 + r - 41 = r by omega, hlit_eq, clV, p]
      have hne_v0_x0 : (vV 0).val ≠ x0.val := by simp [vV, x0, conV, varX0]; have := k.isLt; omega
      have hne_v1_x1 : (vV 1).val ≠ x1.val := by simp [vV, x1, conV, varX1]; have := k.isLt; omega
      have hne_ck_v2 : ck.val ≠ (vV 2).val := by simp [ck, cV, vV, clV, conV]; have := k.isLt; omega
      have hne_ck1_v3 : ck1.val ≠ (vV 3).val := by
        simp [ck1, cV, vV, clV, conV]; have := k.isLt; omega
      have hne_ck_v4 : ck.val ≠ (vV 4).val := by
        simp [ck, cV, vV, clV, conV]; have := k.isLt; omega
      have hne_ck1_v5 : ck1.val ≠ (vV 5).val := by
        simp [ck1, cV, vV, clV, conV]; have := k.isLt; omega
      obtain ⟨sq01, sq12, rest⟩ :=
        (connCell_rows_iff (MatchesRow H) x0.val x1.val ck.val ck1.val (conV s j k.val 0) lit.2).mp
          fun r hr => hcell r hr ▸ getRow j hj (base + r) (by have := k.isLt; omega)
      have hs01 := disj_flip_of_square hnofg hr0 x0 x1 (vV 0) (vV 1) hne_v0_x0 hne_v1_x1 sq01
      have hs12 : Disj H (vV 2) (vV 3) ↔ ¬ Disj H (vV 0) (vV 1) := by
        rw [disj_comm (vV 2) (vV 3), disj_comm (vV 0) (vV 1)]
        exact disj_flip_of_square hnofg hr0 (vV 1) (vV 0) (vV 3) (vV 2)
          (by simp [vV, conV]) (by simp [vV, conV]) sq12
      have hlit_lt : lit.1 < n := hCbd lit (List.getElem_mem _)
      have hget : (List.ofFn (fun i : Fin n => tau i.val)).getD lit.1 false =
          decide (Disj H x0 x1) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlit_lt]),
          Option.getD_some, List.getElem_ofFn]
        dsimp only [tau]
        rw [dite_eq_left hp_lt]
      change ((List.ofFn (fun i : Fin n => tau i.val)).getD lit.1 false) = lit.2
      rw [hget]
      cases hpol : lit.2 <;> simp only [hpol, Bool.false_eq_true, ↓reduceIte] at rest
      · -- Negative connector: Step 2-3 flips directly to `(ck, ck1)`.
        have hs23 := disj_flip_of_square hnofg hr0 (vV 2) (vV 3) ck ck1
          hne_ck_v2 hne_ck1_v3 rest.1
        have hnd : ¬ Disj H x0 x1 := fun hd0 =>
          (hs23.mp hdk) (hs12.mpr (fun h01 => hs01.mp h01 hd0))
        exact decide_eq_false hnd
      · -- Positive connector: Step 2-3 and Step 3-4 preserve.
        have hs23 := disj_flip_of_square hnofg hr0 (vV 2) (vV 3) (vV 4) (vV 5)
          (by simp [vV, conV]) (by simp [vV, conV]) rest.1
        have hs34 : Disj H ck ck1 ↔ ¬ Disj H (vV 4) (vV 5) := by
          rw [disj_comm ck ck1, disj_comm (vV 4) (vV 5)]
          exact disj_flip_of_square hnofg hr0 (vV 5) (vV 4) ck1 ck
            hne_ck1_v5 hne_ck_v4 rest.2
        have hd0 : Disj H x0 x1 := by
          have h45 : ¬ Disj H (vV 4) (vV 5) := hs34.mp hdk
          have h23 : Disj H (vV 2) (vV 3) := by_contra fun h => h45 (hs23.mpr h)
          have h01 : ¬ Disj H (vV 0) (vV 1) := hs12.mp h23
          exact by_contra fun h => h01 (hs01.mpr h)
        exact decide_eq_true hd0
    rcases hclause_or with h | h | h
    · exact ⟨φ[j][0]'(by omega), List.getElem_mem _, hconn 0 h⟩
    · exact ⟨φ[j][1]'(by omega), List.getElem_mem _, hconn 1 h⟩
    · exact ⟨φ[j][2]'(by omega), List.getElem_mem _, hconn 2 h⟩

end Backward

/-! ### Forward direction: satisfiable Monotone 3-SAT implies feasible IPPH -/

section Forward

-- Ancestor relation of a single-parent forest `parent : ℕ → Option ℕ`.
private def Anc (parent : ℕ → Option ℕ) (u v : ℕ) : Prop :=
  Relation.ReflTransGen (fun a b => parent b = some a) u v

private theorem anc_refl (parent : ℕ → Option ℕ) (v : ℕ) : Anc parent v v :=
  Relation.ReflTransGen.refl

private theorem anc_of_parent {parent : ℕ → Option ℕ} {u v : ℕ} (h : parent v = some u) :
    Anc parent u v :=
  Relation.ReflTransGen.single h

private theorem anc_trans {parent : ℕ → Option ℕ} {a b c : ℕ}
    (h1 : Anc parent a b) (h2 : Anc parent b c) : Anc parent a c :=
  h1.trans h2

private theorem anc_forest {parent : ℕ → Option ℕ} {a b c : ℕ}
    (ha : Anc parent a c) (hb : Anc parent b c) : Anc parent a b ∨ Anc parent b a := by
  induction hb with
  | refl => exact Or.inl ha
  | tail hb' hstep ih =>
    rcases Relation.ReflTransGen.cases_tail ha with rfl | ⟨d, had, hd⟩
    · exact Or.inr (hb'.tail hstep)
    · rw [hstep] at hd
      exact ih (Option.some.inj hd ▸ had)

-- Follow `parent` pointers for `fuel` steps to find the root of a tree.
private def follow (parent : ℕ → Option ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | n + 1, v => match parent v with | none => v | some u => follow parent n u

private theorem follow_of_none {parent : ℕ → Option ℕ} {v : ℕ} (hv : parent v = none) :
    ∀ k, follow parent k v = v
  | 0 => rfl
  | _ + 1 => by simp [follow, hv]

private theorem follow_succ_of_rank {parent : ℕ → Option ℕ} {rank : ℕ → ℕ}
    (hr : ∀ v u, parent v = some u → rank u < rank v) :
    ∀ k v, rank v ≤ k → follow parent (k + 1) v = follow parent k v
  | 0, v, h => by
    cases hp : parent v with
    | none => simp [follow, hp]
    | some u => have := hr v u hp; omega
  | k + 1, v, h => by
    cases hp : parent v with
    | none => simp [follow, hp]
    | some u =>
      simp only [follow, hp]
      exact follow_succ_of_rank hr k u (by have := hr v u hp; omega)

private theorem follow_eq_of_parent {parent : ℕ → Option ℕ} {rank : ℕ → ℕ}
    (hr : ∀ v u, parent v = some u → rank u < rank v)
    {k u v : ℕ} (hp : parent v = some u) (hvk : rank v ≤ k) :
    follow parent k v = follow parent k u := by
  cases k with
  | zero => have := hr v u hp; omega
  | succ k =>
    simp only [follow, hp]
    exact (follow_succ_of_rank hr k u (by have := hr v u hp; omega)).symm

private theorem follow_eq_of_anc {parent : ℕ → Option ℕ} {rank : ℕ → ℕ}
    (hr : ∀ v u, parent v = some u → rank u < rank v)
    {k u v : ℕ} (h : Anc parent u v) (hvk : rank v ≤ k) :
    follow parent k u = follow parent k v := by
  induction h with
  | refl => rfl
  | tail huv hstep ih =>
    rename_i y w
    have hyw : rank y < rank w := hr w y hstep
    rw [ih (by omega), ← follow_eq_of_parent hr hstep hvk]

private theorem not_anc_of_follow_ne {parent : ℕ → Option ℕ} {rank : ℕ → ℕ}
    (hr : ∀ v u, parent v = some u → rank u < rank v)
    {k a b : ℕ} (ha : rank a ≤ k) (hb : rank b ≤ k)
    (hne : follow parent k a ≠ follow parent k b) :
    ¬ Anc parent a b ∧ ¬ Anc parent b a :=
  ⟨fun h => hne (follow_eq_of_anc hr h hb), fun h => hne (follow_eq_of_anc hr h ha).symm⟩

private theorem anc_rank_le {parent : ℕ → Option ℕ} {rank : ℕ → ℕ}
    (hr : ∀ v u, parent v = some u → rank u < rank v)
    {u v : ℕ} (h : Anc parent u v) : rank u ≤ rank v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => have := hr _ _ hstep; omega

-- Master lemma: a binary matrix whose every row is an ancestor-cone of `parent` (or all-false)
-- has no four gametes.
private theorem no_fourGametes_of_anc_rows {X : Type} {m : ℕ} (parent : ℕ → Option ℕ)
    (H : X → Fin m → Bool)
    (hH : ∀ r, (∀ col, H r col = false) ∨
      ∃ t : ℕ, ∀ col : Fin m, H r col = true ↔ Anc parent col.val t) :
    ∀ k₁ k₂ : Fin m, ¬ FourGametes (H · k₁) (H · k₂) := by
  intro k₁ k₂ hfg
  by_cases h12 : Anc parent k₁.val k₂.val
  · obtain ⟨r, hr1, hr2⟩ := hfg false true
    dsimp only at hr1 hr2
    rcases hH r with hzero | ⟨t, ht⟩
    · rw [hzero k₂] at hr2; exact Bool.noConfusion hr2
    · have h2 := (ht k₂).mp hr2
      have h1 := (ht k₁).mpr (anc_trans h12 h2)
      rw [hr1] at h1; exact Bool.noConfusion h1
  · by_cases h21 : Anc parent k₂.val k₁.val
    · obtain ⟨r, hr1, hr2⟩ := hfg true false
      dsimp only at hr1 hr2
      rcases hH r with hzero | ⟨t, ht⟩
      · rw [hzero k₁] at hr1; exact Bool.noConfusion hr1
      · have h1 := (ht k₁).mp hr1
        have h2 := (ht k₂).mpr (anc_trans h21 h1)
        rw [hr2] at h2; exact Bool.noConfusion h2
    · obtain ⟨r, hr1, hr2⟩ := hfg true true
      dsimp only at hr1 hr2
      rcases hH r with hzero | ⟨t, ht⟩
      · rw [hzero k₁] at hr1; exact Bool.noConfusion hr1
      · rcases anc_forest ((ht k₁).mp hr1) ((ht k₂).mp hr2) with h | h
        · exact h12 h
        · exact h21 h

-- Haplotype vector induced by `opt : Option ℕ` (`none` = all-false, `some t` = ancestors of `t`).
private noncomputable def hapOf (m : ℕ) (parent : ℕ → Option ℕ) (opt : Option ℕ) : Fin m → Bool :=
  fun col => match opt with
    | none => false
    | some t => @decide (Anc parent col.val t) (Classical.propDecidable _)

private theorem hapOf_spec (m : ℕ) (parent : ℕ → Option ℕ) (opt : Option ℕ) :
    (∀ col : Fin m, hapOf m parent opt col = false) ∨
      ∃ t : ℕ, ∀ col : Fin m, hapOf m parent opt col = true ↔ Anc parent col.val t := by
  cases opt with
  | none => left; intro col; rfl
  | some t => right; exact ⟨t, fun col => by simp [hapOf]⟩

-- Completing a row `g` from any pair of haplotypes `(h0, h1)` that agrees on non-`3` entries.
private def completionOf {m : ℕ} (h₀ h₁ : Fin m → Bool) : List ℕ :=
  List.ofFn fun k : Fin m => if h₀ k ≠ h₁ k then 2 else if h₀ k then 1 else 0

private theorem completes_and_explains_of_hap {m : ℕ} {g : List ℕ} (hglen : g.length = m)
    {h₀ h₁ : Fin m → Bool}
    (h0 : ∀ k : Fin m, g.getD k.val 0 = 0 → h₀ k = false ∧ h₁ k = false)
    (h1 : ∀ k : Fin m, g.getD k.val 0 = 1 → h₀ k = true ∧ h₁ k = true)
    (h2 : ∀ k : Fin m, g.getD k.val 0 = 2 → h₀ k ≠ h₁ k)
    (hle : ∀ k : Fin m, g.getD k.val 0 ≤ 3) :
    Completes g (completionOf h₀ h₁) ∧ Explains (completionOf h₀ h₁) h₀ h₁ := by
  have hget : ∀ k : Fin m, (completionOf h₀ h₁).getD k.val 0 =
      if h₀ k ≠ h₁ k then 2 else if h₀ k then 1 else 0 := by
    intro k
    rw [completionOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [k.isLt]),
      Option.getD_some, List.getElem_ofFn]
  constructor
  · refine ⟨by simp [completionOf, hglen], ?_, ?_⟩
    · intro x hx
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
      split_ifs <;> omega
    · intro k hk hne3
      have hkm : k < m := by omega
      let kf : Fin m := ⟨k, hkm⟩
      have hle' : g.getD k 0 ≤ 3 := hle kf
      have hcases : g.getD k 0 = 0 ∨ g.getD k 0 = 1 ∨ g.getD k 0 = 2 := by omega
      rw [hget kf]
      rcases hcases with hv | hv | hv
      · obtain ⟨a, b⟩ := h0 kf hv; rw [hv]; simp [a, b]
      · obtain ⟨a, b⟩ := h1 kf hv; rw [hv]; simp [a, b]
      · have hne := h2 kf hv; rw [hv]; simp [hne]
  · intro k
    rw [hget k]
    cases h₀ k <;> cases h₁ k <;> simp

-- Truth values used in the forward forest construction.
private def varBool (lits : List (ℕ × Bool)) (assign : List Bool) (p : ℕ) : Bool :=
  assign.getD (lits.getD p (0, false)).1 false

private def litVal (lits : List (ℕ × Bool)) (assign : List Bool) (j k : ℕ) : Bool :=
  let l := lits.getD (3 * j + k) (0, false)
  if l.2 then varBool lits assign (firstIdx lits l.1) else !varBool lits assign (firstIdx lits l.1)

private def clParent (s j : ℕ) (lits : List (ℕ × Bool)) (assign : List Bool) : ℕ → Option ℕ
  | 5 => none
  | 4 => some (clV s j 5)
  | 3 => if litVal lits assign j 2 then none else some (clV s j 4)
  | 2 => if litVal lits assign j 1 then none else some (clV s j 3)
  | 1 => if litVal lits assign j 0 then none else some (clV s j 2)
  | _ => some (clV s j 1)

private def conParent (s j k p : ℕ) (pol b : Bool) : ℕ → Option ℕ
  | 0 => if b then some (varX0 p) else some (varX1 p)
  | 1 =>
    match pol, b with
    | true, true => some (conV s j k 0)
    | true, false => none
    | false, true => some (conV s j k 0)
    | false, false => some (conV s j k 2)
  | 2 =>
    match pol, b with
    | true, true => some (conV s j k 4)
    | true, false => some (conV s j k 1)
    | false, true => some (clV s j (k + 1))
    | false, false => some (conV s j k 3)
  | 3 =>
    match pol, b with
    | true, true => some (conV s j k 1)
    | true, false => some (conV s j k 2)
    | false, true => some (conV s j k 1)
    | false, false => some (clV s j (k + 1))
  | 4 =>
    match pol, b with
    | true, true => some (conV s j k 5)
    | true, false => some (conV s j k 3)
    | false, _ => none
  | _ =>
    match pol, b with
    | true, true => some (clV s j (k + 2))
    | true, false => some (clV s j (k + 1))
    | false, _ => none

private def conRank (pol b : Bool) : ℕ → ℕ
  | 0 => 10
  | 1 => match pol, b with
    | true, true => 11 | true, false => 10 | false, true => 11 | false, false => 12
  | 2 => match pol, b with
    | true, true => 12 | true, false => 11 | false, true => 10 | false, false => 11
  | 3 => match pol, b with
    | true, true => 12 | true, false => 12 | false, true => 12 | false, false => 10
  | 4 => match pol, b with
    | true, true => 11 | true, false => 13 | false, _ => 10
  | _ => 10

private theorem conRank_le (pol b : Bool) (u : ℕ) : conRank pol b u ≤ 13 := by
  cases pol <;> cases b <;> match u with | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [conRank]

-- Parent function of the forest for a satisfying assignment.
private def parentOf (s : ℕ) (lits : List (ℕ × Bool)) (assign : List Bool) (col : ℕ) : Option ℕ :=
  if col < 6 * s then
    if col % 2 = 0 then none
    else if varBool lits assign (col / 2) then none else some (2 * (col / 2))
  else if col < 12 * s then
    clParent s ((col - 6 * s) / 6) lits assign ((col - 6 * s) % 6)
  else if col < 30 * s then
    let off := col - 12 * s
    let j := off / 18
    let rem := off % 18
    let k := rem / 6
    let u := rem % 6
    let l := lits.getD (3 * j + k) (0, false)
    let p := firstIdx lits l.1
    conParent s j k p l.2 (varBool lits assign p) u
  else none

-- Rank function witnessing acyclicity of `parentOf`, with every rank `≤ 13`.
private def rankOf (s : ℕ) (lits : List (ℕ × Bool)) (assign : List Bool) (col : ℕ) : ℕ :=
  if col < 6 * s then
    if col % 2 = 0 then 0 else 1
  else if col < 12 * s then
    5 - (col - 6 * s) % 6
  else if col < 30 * s then
    let off := col - 12 * s
    let j := off / 18
    let rem := off % 18
    let k := rem / 6
    let u := rem % 6
    let l := lits.getD (3 * j + k) (0, false)
    conRank l.2 (varBool lits assign (firstIdx lits l.1)) u
  else 0

private theorem rankOf_le (s : ℕ) (lits : List (ℕ × Bool)) (assign : List Bool) (col : ℕ) :
    rankOf s lits assign col ≤ 13 := by
  unfold rankOf
  split_ifs
  · omega
  · omega
  · omega
  · exact conRank_le _ _ _
  · omega

-- Evaluation helpers for `parentOf` and `rankOf` on structured vertices.
private theorem rankOf_varX0 {s p : ℕ} (hp : p < 3 * s) (lits : List (ℕ × Bool))
    (assign : List Bool) : rankOf s lits assign (varX0 p) = 0 := by
  simp [rankOf, varX0, show 2 * p < 6 * s by omega]

private theorem rankOf_varX1 {s p : ℕ} (hp : p < 3 * s) (lits : List (ℕ × Bool))
    (assign : List Bool) : rankOf s lits assign (varX1 p) = 1 := by
  simp [rankOf, varX1, show 2 * p + 1 < 6 * s by omega]

private theorem rankOf_clV {s j u : ℕ} (hj : j < s) (hu : u < 6) (lits : List (ℕ × Bool))
    (assign : List Bool) :
    rankOf s lits assign (clV s j u) = 5 - u := by
  have h1 : ¬ clV s j u < 6 * s := by simp [clV]; omega
  have h2 : clV s j u < 12 * s := by simp [clV]; omega
  have h3 : (clV s j u - 6 * s) % 6 = u := by simp [clV]; omega
  simp [rankOf, h1, h2, h3]

private theorem parentOf_varX0 {s p : ℕ} (hp : p < 3 * s) (lits : List (ℕ × Bool))
    (assign : List Bool) :
    parentOf s lits assign (varX0 p) = none := by
  simp [parentOf, varX0, show 2 * p < 6 * s by omega]

private theorem parentOf_varX1 {s p : ℕ} (hp : p < 3 * s) (lits : List (ℕ × Bool))
    (assign : List Bool) :
    parentOf s lits assign (varX1 p) =
      if varBool lits assign p then none else some (varX0 p) := by
  have h1 : 2 * p + 1 < 6 * s := by omega
  have h2 : (2 * p + 1) % 2 = 1 := by omega
  have h3 : (2 * p + 1) / 2 = p := by omega
  simp [parentOf, varX0, varX1, h1, h2, h3]

private theorem parentOf_clV {s j u : ℕ} (hj : j < s) (hu : u < 6) (lits : List (ℕ × Bool))
    (assign : List Bool) :
    parentOf s lits assign (clV s j u) = clParent s j lits assign u := by
  have h1 : ¬ clV s j u < 6 * s := by simp [clV]; omega
  have h2 : clV s j u < 12 * s := by simp [clV]; omega
  have h3 : (clV s j u - 6 * s) / 6 = j := by simp [clV]; omega
  have h4 : (clV s j u - 6 * s) % 6 = u := by simp [clV]; omega
  simp [parentOf, h1, h2, h3, h4]

-- The connector column lies in its block and decodes to the original clause, slot and vertex.
private theorem conV_decode {s j k u : ℕ} (hj : j < s) (hk : k < 3) (hu : u < 6) :
    let v := conV s j k u
    ¬ v < 6 * s ∧ ¬ v < 12 * s ∧ v < 30 * s ∧ (v - 12 * s) / 18 = j ∧
      ((v - 12 * s) % 18) / 6 = k ∧ ((v - 12 * s) % 18) % 6 = u := by
  dsimp only [conV]
  omega

private theorem parentOf_conV {s j k u : ℕ} (hj : j < s) (hk : k < 3) (hu : u < 6)
    (lits : List (ℕ × Bool)) (assign : List Bool) :
    parentOf s lits assign (conV s j k u) =
      let l := lits.getD (3 * j + k) (0, false)
      let p := firstIdx lits l.1
      conParent s j k p l.2 (varBool lits assign p) u := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := conV_decode hj hk hu
  simp [parentOf, h1, h2, h3, h4, h5, h6]

private theorem rankOf_conV {s j k u : ℕ} (hj : j < s) (hk : k < 3) (hu : u < 6)
    (lits : List (ℕ × Bool)) (assign : List Bool) :
    rankOf s lits assign (conV s j k u) =
      let l := lits.getD (3 * j + k) (0, false)
      conRank l.2 (varBool lits assign (firstIdx lits l.1)) u := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := conV_decode hj hk hu
  simp [rankOf, h1, h2, h3, h4, h5, h6]

private theorem parentOf_rank_lt {s : ℕ} {lits : List (ℕ × Bool)} (hlen : lits.length = 3 * s)
    (assign : List Bool) :
    ∀ v u, parentOf s lits assign v = some u →
      rankOf s lits assign u < rankOf s lits assign v := by
  intro v u hp
  by_cases h1 : v < 6 * s
  · have hm : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases hm with hm | hm
    · simp [parentOf, h1, hm] at hp
    · have hvp : v / 2 < 3 * s := by omega
      have hveq : v = varX1 (v / 2) := by simp [varX1]; omega
      rw [hveq] at hp ⊢
      rw [parentOf_varX1 hvp] at hp
      cases hvb : varBool lits assign (v / 2)
      · simp only [hvb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp
        rw [← hp, rankOf_varX0 hvp, rankOf_varX1 hvp]; omega
      · simp [hvb] at hp
  · by_cases h2 : v < 12 * s
    · generalize hj_eq : (v - 6 * s) / 6 = j
      generalize hw_eq : (v - 6 * s) % 6 = w
      have hj : j < s := by omega
      have hw : w < 6 := by omega
      have hveq : v = clV s j w := by simp [clV]; omega
      rw [hveq] at hp ⊢
      rw [parentOf_clV hj hw] at hp
      rw [rankOf_clV hj hw]
      have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [clParent, Option.some.injEq] at hp; rw [← hp]
        rw [rankOf_clV hj (by omega)]; omega
      · cases hv : litVal lits assign j 0
        · simp only [clParent, hv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp
          rw [← hp, rankOf_clV hj (by omega)]; omega
        · simp [clParent, hv] at hp
      · cases hv : litVal lits assign j 1
        · simp only [clParent, hv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp
          rw [← hp, rankOf_clV hj (by omega)]; omega
        · simp [clParent, hv] at hp
      · cases hv : litVal lits assign j 2
        · simp only [clParent, hv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp
          rw [← hp, rankOf_clV hj (by omega)]; omega
        · simp [clParent, hv] at hp
      · simp only [clParent, Option.some.injEq] at hp; rw [← hp]
        rw [rankOf_clV hj (by omega)]; omega
      · simp [clParent] at hp
    · by_cases h3 : v < 30 * s
      · generalize hj_eq : (v - 12 * s) / 18 = j
        generalize hk_eq : ((v - 12 * s) % 18) / 6 = k
        generalize hw_eq : ((v - 12 * s) % 18) % 6 = w
        have hj : j < s := by omega
        have hk : k < 3 := by omega
        have hw : w < 6 := by omega
        have hveq : v = conV s j k w := by simp [conV]; omega
        rw [hveq] at hp ⊢
        rw [parentOf_conV hj hk hw] at hp
        rw [rankOf_conV hj hk hw]
        have hlt3 : 3 * j + k < lits.length := by omega
        have hlmem : lits.getD (3 * j + k) (0, false) ∈ lits := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt3, Option.getD_some]
          exact List.getElem_mem hlt3
        have hp_lt : firstIdx lits (lits.getD (3 * j + k) (0, false)).1 < 3 * s := by
          rw [← hlen]
          exact firstIdx_lt ⟨(lits.getD (3 * j + k) (0, false)).2, by
            simpa using hlmem⟩
        dsimp only at hp ⊢
        have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 := by omega
        cases hpol : (lits.getD (3 * j + k) (0, false)).2 <;>
        cases hb : varBool lits assign (firstIdx lits (lits.getD (3 * j + k) (0, false)).1) <;>
        simp only [hpol, hb] at hp ⊢ <;>
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [conParent, conRank, Option.some.injEq, reduceCtorEq] at hp ⊢ <;>
        cases hp
        all_goals
          first
          | (rw [rankOf_varX0 hp_lt]; omega)
          | (rw [rankOf_varX1 hp_lt]; omega)
          | (rw [rankOf_clV hj (by omega)]; omega)
          | (rw [rankOf_conV hj hk (by omega)]; simp only [hpol, hb, conRank]; omega)
      · simp [parentOf, h1, h2, h3] at hp

-- Root location bounds for `follow (parentOf s lits assign) 13`:
-- clause vertices stay in `[clV s j u, clV s j 5]`.
private theorem follow_clV_bounds {s j u : ℕ} (hj : j < s) (hu : u < 6)
    {lits : List (ℕ × Bool)} (hlen : lits.length = 3 * s) (assign : List Bool) :
    clV s j u ≤ follow (parentOf s lits assign) 13 (clV s j u) ∧
      follow (parentOf s lits assign) 13 (clV s j u) ≤ clV s j 5 := by
  have hr := parentOf_rank_lt hlen assign
  have h13 : ∀ w, rankOf s lits assign w ≤ 13 := rankOf_le _ _ _
  have hstep : ∀ d u, u < 6 → 5 - u = d →
      clV s j u ≤ follow (parentOf s lits assign) 13 (clV s j u) ∧
        follow (parentOf s lits assign) 13 (clV s j u) ≤ clV s j 5 := by
    intro d
    induction d with
    | zero =>
      intro u hu h5
      have : u = 5 := by omega
      subst this
      have hp5 : parentOf s lits assign (clV s j 5) = none := by
        rw [parentOf_clV hj (by omega)]; rfl
      rw [follow_of_none hp5]
      exact ⟨le_rfl, le_rfl⟩
    | succ d ih =>
      intro u hu hd
      have hp := parentOf_clV hj hu lits assign
      have hsub : parentOf s lits assign (clV s j u) = some (clV s j (u + 1)) →
          clV s j u ≤ follow (parentOf s lits assign) 13 (clV s j u) ∧
            follow (parentOf s lits assign) 13 (clV s j u) ≤ clV s j 5 := by
        intro h
        rw [follow_eq_of_parent hr h (h13 _)]
        obtain ⟨a, b⟩ := ih (u + 1) (by omega) (by omega)
        exact ⟨by simp only [clV] at a ⊢; omega, b⟩
      have hcases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact hsub (by simpa [clParent] using hp)
      · by_cases hv : litVal lits assign j 0 = true
        · have hpn : parentOf s lits assign (clV s j 1) = none := by simpa [clParent, hv] using hp
          rw [follow_of_none hpn]; simp [clV]
        · exact hsub (by simpa [clParent, hv] using hp)
      · by_cases hv : litVal lits assign j 1 = true
        · have hpn : parentOf s lits assign (clV s j 2) = none := by simpa [clParent, hv] using hp
          rw [follow_of_none hpn]; simp [clV]
        · exact hsub (by simpa [clParent, hv] using hp)
      · by_cases hv : litVal lits assign j 2 = true
        · have hpn : parentOf s lits assign (clV s j 3) = none := by simpa [clParent, hv] using hp
          rw [follow_of_none hpn]; simp [clV]
        · exact hsub (by simpa [clParent, hv] using hp)
      · exact hsub (by simpa [clParent] using hp)
  exact hstep (5 - u) u hu rfl

-- When a clause `j` is satisfied, `clV s j 0` and `clV s j 5` have distinct roots.
private theorem follow_clV0_lt_clV5 {s j : ℕ} (hj : j < s)
    {lits : List (ℕ × Bool)} (hlen : lits.length = 3 * s) (assign : List Bool)
    (hsat : litVal lits assign j 0 = true ∨ litVal lits assign j 1 = true ∨
      litVal lits assign j 2 = true) :
    follow (parentOf s lits assign) 13 (clV s j 0) <
      follow (parentOf s lits assign) 13 (clV s j 5) := by
  have hr := parentOf_rank_lt hlen assign
  have h13 : ∀ v, rankOf s lits assign v ≤ 13 := rankOf_le _ _ _
  have hp5 : parentOf s lits assign (clV s j 5) = none := by
    rw [parentOf_clV hj (by omega)]; rfl
  rw [follow_of_none hp5]
  have hp0 : parentOf s lits assign (clV s j 0) = some (clV s j 1) := by
    rw [parentOf_clV hj (by omega)]; rfl
  rw [follow_eq_of_parent hr hp0 (h13 _)]
  by_cases h0 : litVal lits assign j 0 = true
  · have hp1 : parentOf s lits assign (clV s j 1) = none := by
      rw [parentOf_clV hj (by omega)]; simp [clParent, h0]
    rw [follow_of_none hp1]; simp [clV]
  · have hp1 : parentOf s lits assign (clV s j 1) = some (clV s j 2) := by
      rw [parentOf_clV hj (by omega)]; simp [clParent, h0]
    rw [follow_eq_of_parent hr hp1 (h13 _)]
    by_cases h1 : litVal lits assign j 1 = true
    · have hp2 : parentOf s lits assign (clV s j 2) = none := by
        rw [parentOf_clV hj (by omega)]; simp [clParent, h1]
      rw [follow_of_none hp2]; simp [clV]
    · have h2 : litVal lits assign j 2 = true := by tauto
      have hp2 : parentOf s lits assign (clV s j 2) = some (clV s j 3) := by
        rw [parentOf_clV hj (by omega)]; simp [clParent, h1]
      have hp3 : parentOf s lits assign (clV s j 3) = none := by
        rw [parentOf_clV hj (by omega)]; simp [clParent, h2]
      rw [follow_eq_of_parent hr hp2 (h13 _), follow_of_none hp3]; simp [clV]

-- Helper: a pair row `pairCell a va b vb` (with `a ≠ b`) is satisfied by `(some t, some t)`
-- whenever `t` puts the right truth values at `a` and `b`.
private theorem row_pair_ok {m a va b vb : ℕ} (parent : ℕ → Option ℕ)
    (g : List ℕ) (hglen : g.length = m)
    (hg : ∀ col : Fin m, g.getD col.val 0 = pairCell a va b vb col.val)
    (hva : va = 0 ∨ va = 1) (hvb : vb = 0 ∨ vb = 1) (t : ℕ)
    (h1 : (va = 1 → Anc parent a t) ∧ (va = 0 → ¬ Anc parent a t))
    (h2 : (vb = 1 → Anc parent b t) ∧ (vb = 0 → ¬ Anc parent b t)) :
    Completes g (completionOf (hapOf m parent (some t)) (hapOf m parent (some t))) ∧
      Explains (completionOf (hapOf m parent (some t)) (hapOf m parent (some t)))
        (hapOf m parent (some t)) (hapOf m parent (some t)) := by
  apply completes_and_explains_of_hap hglen
  · intro col hc
    rw [hg col] at hc
    unfold pairCell at hc
    split_ifs at hc with ca cb
    · subst ca; simp [hapOf, h1.2 hc]
    · subst cb; simp [hapOf, h2.2 hc]
  · intro col hc
    rw [hg col] at hc
    unfold pairCell at hc
    split_ifs at hc with ca cb
    · subst ca; simp [hapOf, h1.1 hc]
    · subst cb; simp [hapOf, h2.1 hc]
    · exact absurd hc (by decide)
  · intro col hc
    rw [hg col] at hc
    unfold pairCell at hc
    split_ifs at hc <;> omega
  · intro col
    rw [hg col]
    exact pairCell_le_three a va b vb col.val (by omega) (by omega)

-- A quad XOR row `quadCell u0 u1 u2 u3` is satisfied by `(some t0, some t1)` when each `u`
-- is an ancestor of exactly one of `t0, t1`.
private theorem row_quad_ok {m u0 u1 u2 u3 : ℕ} (parent : ℕ → Option ℕ)
    (g : List ℕ) (hglen : g.length = m)
    (hg : ∀ col : Fin m, g.getD col.val 0 = quadCell u0 u1 u2 u3 col.val)
    (t0 t1 : ℕ)
    (hu : ∀ u, u = u0 ∨ u = u1 ∨ u = u2 ∨ u = u3 →
      (Anc parent u t0 ∧ ¬ Anc parent u t1) ∨ (¬ Anc parent u t0 ∧ Anc parent u t1)) :
    Completes g (completionOf (hapOf m parent (some t0)) (hapOf m parent (some t1))) ∧
      Explains (completionOf (hapOf m parent (some t0)) (hapOf m parent (some t1)))
        (hapOf m parent (some t0)) (hapOf m parent (some t1)) := by
  apply completes_and_explains_of_hap hglen
  · intro col hc; rw [hg col] at hc; unfold quadCell at hc; split_ifs at hc
  · intro col hc; rw [hg col] at hc; unfold quadCell at hc; split_ifs at hc <;> omega
  · intro col hc
    rw [hg col] at hc
    unfold quadCell at hc
    split_ifs at hc with hmem
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hmem
      have hdisj : col.val = u0 ∨ col.val = u1 ∨ col.val = u2 ∨ col.val = u3 := by tauto
      rcases hu col.val hdisj with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [hapOf, a, b]
    · omega
  · intro col; rw [hg col]; exact quadCell_le_three _ _ _ _ _

-- A row pattern can be completed by two targets in the forest, at any matrix width.
private def Realizes (par : ℕ → Option ℕ) (cell : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (g : List ℕ), g.length = m → (∀ col : Fin m, g.getD col.val 0 = cell col.val) →
    ∃ opt0 opt1 : Option ℕ,
      Completes g (completionOf (hapOf m par opt0) (hapOf m par opt1)) ∧
        Explains (completionOf (hapOf m par opt0) (hapOf m par opt1))
          (hapOf m par opt0) (hapOf m par opt1)

private theorem realizes_pair11 {par : ℕ → Option ℕ} {a b : ℕ}
    (hor : Anc par a b ∨ Anc par b a) : Realizes par (pairCell a 1 b 1) := by
  intro m g hglen hrow
  rcases hor with h | h
  · exact ⟨some b, some b, row_pair_ok par g hglen hrow (Or.inr rfl) (Or.inr rfl) b
      ⟨fun _ => h, by omega⟩ ⟨fun _ => anc_refl _ _, by omega⟩⟩
  · exact ⟨some a, some a, row_pair_ok par g hglen hrow (Or.inr rfl) (Or.inr rfl) a
      ⟨fun _ => anc_refl _ _, by omega⟩ ⟨fun _ => h, by omega⟩⟩

private theorem realizes_pair10 {par : ℕ → Option ℕ} {a b : ℕ}
    (hna : ¬ Anc par b a) : Realizes par (pairCell a 1 b 0) := by
  intro m g hglen hrow
  exact ⟨some a, some a, row_pair_ok par g hglen hrow (Or.inr rfl) (Or.inl rfl) a
    ⟨fun _ => anc_refl _ _, by omega⟩ ⟨by omega, fun _ => hna⟩⟩

private theorem realizes_pair01 {par : ℕ → Option ℕ} {a b : ℕ}
    (hna : ¬ Anc par a b) : Realizes par (pairCell a 0 b 1) := by
  intro m g hglen hrow
  exact ⟨some b, some b, row_pair_ok par g hglen hrow (Or.inl rfl) (Or.inr rfl) b
    ⟨by omega, fun _ => hna⟩ ⟨fun _ => anc_refl _ _, by omega⟩⟩

private theorem realizes_all3 (par : ℕ → Option ℕ) : Realizes par (fun _ => 3) := by
  intro m g hglen hrow
  refine ⟨none, none, completes_and_explains_of_hap hglen ?_ ?_ ?_ ?_⟩
  all_goals intro col; rw [hrow col]
  all_goals simp

-- A true variable gives the same initial chain for either polarity.
private theorem true_connector_chain {par : ℕ → Option ℕ} {s j k p : ℕ} {pol : Bool}
    (hpar : ∀ u < 6, par (conV s j k u) = conParent s j k p pol true u) :
    let v := conV s j k 0
    Anc par (varX0 p) v ∧ Anc par v (v + 1) ∧ Anc par (v + 1) (v + 3) := by
  cases pol <;> exact ⟨anc_of_parent (hpar 0 (by decide)), anc_of_parent (hpar 1 (by decide)),
    anc_of_parent (hpar 3 (by decide))⟩

-- Both solid endpoints and one dashed endpoint are ancestors of `t`. The other dashed
-- endpoint is in a different tree, so it supplies the second target of the quad row.
private theorem realizes_square {par : ℕ → Option ℕ} {rank : ℕ → ℕ}
    (hr : ∀ v u, par v = some u → rank u < rank v) (h13 : ∀ v, rank v ≤ 13)
    {a b c d t : ℕ} (hne : follow par 13 b ≠ follow par 13 d)
    (ha : Anc par a t) (hc : Anc par c t) (hside : Anc par b t ∨ Anc par d t) :
    SquareRows (Realizes par) a b c d := by
  obtain ⟨hbd, hdb⟩ := not_anc_of_follow_ne hr (h13 _) (h13 _) hne
  refine ⟨realizes_pair11 (anc_forest ha hc), realizes_pair10 hdb, realizes_pair01 hbd, ?_⟩
  obtain ⟨w, htw, hb, hd⟩ : ∃ w, follow par 13 t ≠ follow par 13 w ∧
      (Anc par b t ∨ Anc par b w) ∧ (Anc par d t ∨ Anc par d w) := by
    rcases hside with h | h
    · exact ⟨d, by rwa [← follow_eq_of_anc hr h (h13 _)], Or.inl h, Or.inr (anc_refl _ _)⟩
    · exact ⟨b, by rw [← follow_eq_of_anc hr h (h13 _)]; exact hne.symm,
        Or.inr (anc_refl _ _), Or.inl h⟩
  intro m g hglen hrow
  refine ⟨some t, some w, row_quad_ok par g hglen hrow t w fun u hu => ?_⟩
  have h : Anc par u t ∨ Anc par u w := by
    rcases hu with rfl | rfl | rfl | rfl
    · exact Or.inl ha
    · exact hb
    · exact Or.inl hc
    · exact hd
  have hnot : Anc par u t → ¬ Anc par u w := fun h₁ h₂ =>
    htw ((follow_eq_of_anc hr h₁ (h13 _)).symm.trans (follow_eq_of_anc hr h₂ (h13 _)))
  exact h.elim (fun h₁ => Or.inl ⟨h₁, hnot h₁⟩) (fun h₂ => Or.inr ⟨fun h₁ => hnot h₁ h₂, h₂⟩)

-- Every clause row `(j, t)` has a pair of targets `(opt0, opt1)` valid for `parentOf`.
private theorem exists_targets_clauseRow {n : ℕ} {φ : Cslib.Logic.LegacyPL.CNF}
    (hw : MonotoneThreeSat.WellFormed (n, φ)) {assign : List Bool}
    (hsat : Cslib.Logic.LegacyPL.CNF.Satisfies (fun x => assign.getD x false) φ)
    {j : ℕ} (hj : j < φ.length) {t : ℕ} (ht : t < 57) :
    let s := φ.length
    let m := numCols s
    let lits := φ.flatten
    let par := parentOf s lits assign
    let g := (List.range m).map fun col => clauseCell lits s j t col
    ∃ opt0 opt1 : Option ℕ,
      Completes g (completionOf (hapOf m par opt0) (hapOf m par opt1)) ∧
        Explains (completionOf (hapOf m par opt0) (hapOf m par opt1))
          (hapOf m par opt0) (hapOf m par opt1) := by
  intro s m lits par g
  have hlitsLen : lits.length = 3 * s := flatten_length_of_wf hw
  have hr := parentOf_rank_lt hlitsLen assign
  have h13 : ∀ v, rankOf s lits assign v ≤ 13 := rankOf_le _ _ _
  have hglen : g.length = m := by simp [g]
  have hget : ∀ col : Fin m, g.getD col.val 0 = clauseCell lits s j t col.val := by
    intro col
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [g, col.isLt]),
      Option.getD_some]
    simp [g]
  have hjSat : litVal lits assign j 0 = true ∨ litVal lits assign j 1 = true ∨
      litVal lits assign j 2 = true := by
    obtain ⟨lit, hmem, hval⟩ := hsat φ[j] (List.getElem_mem hj)
    have hClen : φ[j].length = 3 := (hw φ[j] (List.getElem_mem hj)).1
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hk3 : k < 3 := by omega
    have hlEq : lits.getD (3 * j + k) (0, false) = φ[j][k] := flatten_getD_eq hw hj hk3
    have hlMem : φ[j][k] ∈ lits := by
      rw [← hlEq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem _
    have hfirst : (lits.getD (firstIdx lits (φ[j][k]).1) (0, false)).1 = (φ[j][k]).1 :=
      getD_firstIdx ⟨(φ[j][k]).2, by simpa using hlMem⟩
    have hlv : litVal lits assign j k = true := by
      simp only [litVal, hlEq, varBool, hfirst]
      cases hpol : (φ[j][k]).2 <;> simp_all
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl hlv
    · exact Or.inr (Or.inl hlv)
    · exact Or.inr (Or.inr hlv)
  by_cases ht9 : t < 9
  · -- Clause base rows `t = 0..8`.
    have hcl : ∀ col : Fin m, g.getD col.val 0 = clauseBaseCell (clV s j 0) t col.val := by
      intro col; rw [hget col]; simp [clauseCell, ht9]
    suffices h : Realizes par (clauseBaseCell (clV s j 0) t) from h m g hglen hcl
    have hdisj := not_anc_of_follow_ne hr (h13 _) (h13 _)
      (ne_of_lt (follow_clV0_lt_clV5 hj hlitsLen assign hjSat))
    have hanc54 : Anc par (clV s j 5) (clV s j 4) :=
      anc_of_parent (by
        rw [show par = parentOf s lits assign from rfl, parentOf_clV hj (by omega)]; rfl)
    have hanc10 : Anc par (clV s j 1) (clV s j 0) :=
      anc_of_parent (by
        rw [show par = parentOf s lits assign from rfl, parentOf_clV hj (by omega)]; rfl)
    have hnot_rank : ∀ u w, u < 6 → w < 6 → u < w → ¬ Anc par (clV s j u) (clV s j w) := by
      intro u w hu hw hlt hanc
      have := anc_rank_le hr hanc
      rw [rankOf_clV hj hu, rankOf_clV hj hw] at this
      omega
    have htcases :
        t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
    rcases htcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact realizes_pair10 (hnot_rank 4 5 (by omega) (by omega) (by omega))
    · exact realizes_pair11 (Or.inl hanc54)
    · exact realizes_pair10 (hnot_rank 3 4 (by omega) (by omega) (by omega))
    · exact realizes_pair10 (hnot_rank 2 3 (by omega) (by omega) (by omega))
    · exact realizes_pair10 (hnot_rank 1 2 (by omega) (by omega) (by omega))
    · exact realizes_pair10 (hnot_rank 0 1 (by omega) (by omega) (by omega))
    · exact realizes_pair11 (Or.inl hanc10)
    · exact realizes_pair10 hdisj.1
    · exact realizes_pair01 hdisj.2
  · -- Connector rows: identify slot `k ∈ {0, 1, 2}` and sub-row `r < 16`.
    let k : ℕ := if t < 25 then 0 else if t < 41 then 1 else 2
    let r : ℕ := if t < 25 then t - 9 else if t < 41 then t - 25 else t - 41
    have hk : k < 3 := by dsimp [k]; split_ifs <;> omega
    have hr16 : r < 16 := by dsimp [r]; split_ifs <;> omega
    let l := lits.getD (3 * j + k) (0, false)
    let p := firstIdx lits l.1
    let b := varBool lits assign p
    let x0 := varX0 p
    let x1 := varX1 p
    let ck := clV s j (k + 1)
    let ck1 := clV s j (k + 2)
    let vb := conV s j k 0
    have hlt3 : 3 * j + k < lits.length := by omega
    have hlmem : l ∈ lits := by
      dsimp [l]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt3, Option.getD_some]
      exact List.getElem_mem hlt3
    have hp_lt : p < 3 * s := by
      rw [← hlitsLen]; exact firstIdx_lt ⟨l.2, by simpa using hlmem⟩
    have hconCell : ∀ col : Fin m, g.getD col.val 0 =
        connCell x0 x1 ck ck1 vb l.2 r col.val := by
      intro col
      rw [hget col]
      unfold clauseCell
      by_cases h25 : t < 25
      · simp only [ht9, h25, ↓reduceIte, k, r, l, p, x0, x1, ck, ck1, vb, clV, Nat.add_zero]
      · by_cases h41 : t < 41
        · simp only [ht9, h25, h41, ↓reduceIte, k, r, l, p, x0, x1, ck, ck1, vb, clV]
        · simp only [ht9, h25, h41, ↓reduceIte, k, r, l, p, x0, x1, ck, ck1, vb, clV]
    have hpar_con : ∀ u < 6, par (conV s j k u) = conParent s j k p l.2 b u :=
      fun u hu => parentOf_conV hj hk hu lits assign
    have hpar_ck : par ck = if litVal lits assign j k then none else some ck1 := by
      have hpc := parentOf_clV hj (show k + 1 < 6 by omega) lits assign
      have hkc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hkc with hk0 | hk1 | hk2
      · simpa [par, ck, ck1, clParent, hk0] using hpc
      · simpa [par, ck, ck1, clParent, hk1] using hpc
      · simpa [par, ck, ck1, clParent, hk2] using hpc
    have hlit_eq : litVal lits assign j k = if l.2 then b else !b := rfl
    have hfx0 : follow par 13 x0 = x0 :=
      follow_of_none (parentOf_varX0 hp_lt lits assign) 13
    have hfx1_t : b = true → follow par 13 x1 = x1 := fun hb =>
      follow_of_none (by
        dsimp only [b] at hb
        simp only [par, x1, parentOf_varX1 hp_lt, hb, ↓reduceIte]) 13
    have hfx1_f : b = false → par x1 = some x0 := fun hb => by
      dsimp only [b] at hb
      simp only [par, x1, x0, parentOf_varX1 hp_lt, hb, Bool.false_eq_true, ↓reduceIte]
    have hfck1_bd : ck1 ≤ follow par 13 ck1 ∧ follow par 13 ck1 ≤ clV s j 5 :=
      follow_clV_bounds hj (show k + 2 < 6 by omega) hlitsLen assign
    have root {a b : ℕ} (h : Anc par a b) : follow par 13 a = follow par 13 b :=
      follow_eq_of_anc hr h (h13 _)
    have hne_ck : ck ≠ follow par 13 ck1 := by
      have := hfck1_bd.1; simp [ck, ck1, clV] at this ⊢; omega
    refine (connCell_rows_iff (Realizes par) x0 x1 ck ck1 vb l.2).mpr ?_ r hr16 m g hglen hconCell
    rw [hlit_eq] at hpar_ck
    cases hb : b <;> rw [hb] at hpar_con hpar_ck
    · -- The false variable puts both variable vertices above `vb`.
      have hx : Anc par x0 x1 := anc_of_parent (hfx1_f hb)
      have hx1 : Anc par x1 vb := anc_of_parent (hpar_con 0 (by decide))
      have hfv0 : follow par 13 vb = x0 := by rw [← root hx1, ← root hx, hfx0]
      have sq01 (hne : x0 ≠ follow par 13 (vb + 1)) :
          SquareRows (Realizes par) x0 x1 vb (vb + 1) :=
        realizes_square hr h13 (by rw [← root hx, hfx0]; exact hne)
          (anc_trans hx hx1) (anc_refl _ _) (Or.inl hx1)
      cases hpol : l.2 <;> rw [hpol] at hpar_con hpar_ck
      · -- Negative: `ck` is the root of the chain through vertices 3, 2, 1.
        have hc3 : Anc par ck (vb + 3) := anc_of_parent (hpar_con 3 (by decide))
        have h32 : Anc par (vb + 3) (vb + 2) := anc_of_parent (hpar_con 2 (by decide))
        have h21 : Anc par (vb + 2) (vb + 1) := anc_of_parent (hpar_con 1 (by decide))
        have hf3 : follow par 13 (vb + 3) = ck := by rw [← root hc3, follow_of_none hpar_ck]
        have hne : x0 ≠ ck := by simp [x0, ck, varX0, clV]; omega
        exact ⟨sq01 (by rw [← root h21, ← root h32, hf3]; exact hne),
          realizes_square hr h13 (by rw [hfv0, ← root h32, hf3]; exact hne)
            (anc_refl _ _) (anc_trans h32 h21) (Or.inr h21),
          realizes_square hr h13 (by rw [hf3]; exact hne_ck)
            (anc_refl _ _) (anc_trans hc3 h32) (Or.inl h32), realizes_all3 par⟩
      · -- Positive: vertex 1 is a root; vertex 5 belongs to the clause tree.
        have h12 : Anc par (vb + 1) (vb + 2) := anc_of_parent (hpar_con 2 (by decide))
        have h23 : Anc par (vb + 2) (vb + 3) := anc_of_parent (hpar_con 3 (by decide))
        have h34 : Anc par (vb + 3) (vb + 4) := anc_of_parent (hpar_con 4 (by decide))
        have hc5 : Anc par ck (vb + 5) := anc_of_parent (hpar_con 5 (by decide))
        have hcc : Anc par ck1 ck := anc_of_parent hpar_ck
        have hf1 : follow par 13 (vb + 1) = vb + 1 := follow_of_none (hpar_con 1 (by decide)) 13
        have hne : x0 ≠ vb + 1 := by simp [x0, vb, varX0, conV]; omega
        have hne' : vb + 1 ≠ follow par 13 ck1 := by
          have := hfck1_bd.2; simp [vb, conV, clV] at this ⊢; omega
        have hf3 : follow par 13 (vb + 3) = vb + 1 := by rw [← root h23, ← root h12, hf1]
        exact ⟨sq01 (by rw [hf1]; exact hne),
          realizes_square hr h13 (by rw [hfv0, ← root h12, hf1]; exact hne)
            (anc_trans h12 h23) (anc_refl _ _) (Or.inr h23),
          realizes_square hr h13 (by rw [hf3, ← root hc5, ← root hcc]; exact hne')
            (anc_trans h23 h34) (anc_refl _ _) (Or.inl h34),
          realizes_square hr h13 (by rw [← root h34, hf3, ← root hcc]; exact hne')
            (anc_refl _ _) (anc_trans hcc hc5) (Or.inr hc5)⟩
    · -- For a true variable the first two squares share the chain `x0, vb, vb+1, vb+3`.
      obtain ⟨hx0, h01, hv13⟩ := true_connector_chain hpar_con
      have hf0 : follow par 13 vb = x0 := by rw [← root hx0, hfx0]
      have hf1 : follow par 13 (vb + 1) = x0 := by rw [← root h01, hf0]
      have hf3 : follow par 13 (vb + 3) = x0 := by rw [← root hv13, hf1]
      have hne : x0 ≠ follow par 13 ck1 := by
        have := hfck1_bd.1; simp [x0, ck1, varX0, clV] at this ⊢; omega
      have sq12 (hf2 : follow par 13 (vb + 2) = follow par 13 ck1) :
          SquareRows (Realizes par) (vb + 1) vb (vb + 3) (vb + 2) :=
        realizes_square hr h13 (by rw [hf0, hf2]; exact hne)
          hv13 (anc_refl _ _) (Or.inl (anc_trans h01 hv13))
      refine ⟨realizes_square hr h13 (by rw [hfx1_t hb, hf1]; simp [x0, x1, varX0, varX1])
        (anc_trans hx0 h01) h01 (Or.inr (anc_refl _ _)), ?_⟩
      cases hpol : l.2 <;> rw [hpol] at hpar_con hpar_ck
      · -- Negative: the clause chain ends at vertex 2.
        have hc2 : Anc par ck (vb + 2) := anc_of_parent (hpar_con 2 (by decide))
        have hcc : Anc par ck1 ck := anc_of_parent hpar_ck
        exact ⟨sq12 (root (anc_trans hcc hc2)).symm,
          realizes_square hr h13 (by rw [hf3]; exact hne)
            (anc_refl _ _) hc2 (Or.inr (anc_trans hcc hc2)), realizes_all3 par⟩
      · -- Positive: the clause chain runs through vertices 5, 4, 2 and skips `ck`.
        have hc5 : Anc par ck1 (vb + 5) := anc_of_parent (hpar_con 5 (by decide))
        have h54 : Anc par (vb + 5) (vb + 4) := anc_of_parent (hpar_con 4 (by decide))
        have h42 : Anc par (vb + 4) (vb + 2) := anc_of_parent (hpar_con 2 (by decide))
        have hc4 := anc_trans hc5 h54
        exact ⟨sq12 (root (anc_trans hc4 h42)).symm,
          realizes_square hr h13 (by rw [hf3, ← root hc5]; exact hne)
            (anc_refl _ _) h42 (Or.inr (anc_trans h54 h42)),
          realizes_square hr h13 (by rw [← root hc4, follow_of_none hpar_ck]; exact hne_ck.symm)
            h54 hc4 (Or.inl (anc_refl _ _))⟩

theorem forward_of_feasible {n : ℕ} {φ : Cslib.Logic.LegacyPL.CNF}
    (hw : MonotoneThreeSat.WellFormed (n, φ))
    (hfe : MonotoneThreeSatFeasible (n, φ)) :
    IncompletePerfectPhylogenyHaplotypingFeasible (toIpph (n, φ)) := by
  by_cases hempty : φ.isEmpty = true
  · simp [toIpph, hempty, yesInst_wf_feasible.2]
  · have hto : toIpph (n, φ) = (numCols φ.length, matrixRows φ) := by simp [toIpph, hempty]
    rw [hto]
    obtain ⟨assign, _, hsat⟩ := hfe
    set s := φ.length
    set m := numCols s
    set G := matrixRows φ
    set par := parentOf s φ.flatten assign
    have hall : ∀ idx : Fin G.length, ∃ opt0 opt1 : Option ℕ,
        Completes (G.get idx) (completionOf (hapOf m par opt0) (hapOf m par opt1)) ∧
          Explains (completionOf (hapOf m par opt0) (hapOf m par opt1))
            (hapOf m par opt0) (hapOf m par opt1) := by
      intro idx
      have hmem : G.get idx ∈ matrixRows φ := List.get_mem G idx
      simp only [matrixRows, List.mem_cons] at hmem
      rcases hmem with hroot | hcl
      · rw [hroot]
        refine ⟨none, none, completes_and_explains_of_hap (List.length_replicate ..) ?_ ?_ ?_ ?_⟩
        · intro col _; simp [hapOf]
        all_goals simp
      · simp only [clauseRows, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
        obtain ⟨j, hj, t, ht, heq⟩ := hcl
        rw [← heq]
        exact exists_targets_clauseRow hw hsat hj ht
    choose opt0 opt1 hce using hall
    let c : Fin G.length → List ℕ := fun idx =>
      completionOf (hapOf m par (opt0 idx)) (hapOf m par (opt1 idx))
    let H : Fin G.length × Bool → Fin m → Bool := fun x =>
      if x.2 then hapOf m par (opt1 x.1) else hapOf m par (opt0 x.1)
    have hcard : 1 < Fintype.card (Fin G.length × Bool) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, G, matrixRows,
        List.length_cons]
      omega
    refine ⟨c, H, fun idx => hce idx, ?_⟩
    refine (exists_perfectPhylogeny_iff hcard H).2 (no_fourGametes_of_anc_rows par H fun x => ?_)
    dsimp only [H]
    cases x.2
    · exact hapOf_spec m par (opt0 x.1)
    · exact hapOf_spec m par (opt1 x.1)

end Forward

theorem toIpph_iff {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i) :
    MonotoneThreeSatFeasible i ↔
      WellFormed (toIpph i) ∧ IncompletePerfectPhylogenyHaplotypingFeasible (toIpph i) := by
  obtain ⟨n, φ⟩ := i
  exact ⟨fun hf => ⟨toIpph_wellFormed (n, φ), forward_of_feasible hw hf⟩,
         fun ⟨_, hf⟩ => backward_of_feasible hw hf⟩

end MetaMathlibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping.Internal
