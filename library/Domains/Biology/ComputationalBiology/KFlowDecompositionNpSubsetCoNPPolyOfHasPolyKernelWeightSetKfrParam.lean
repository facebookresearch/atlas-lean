/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.FlowDecomposition
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Computability.Partrec
public import Domains.Biology.ComputationalBiology.KFlowDecompositionCardRoutingsLeSqrtMulPow
public import CSLibExt.Computability.Complexity.PolyAdviceKernels
public import Domains.Biology.ComputationalBiology.KFlowDecompositionNpSubsetCoNPPolyOfHasPolyKernelWeightSetKfdParam
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# No polynomial kernel for U-k-Flow Routing unless NP ⊆ coNP/poly

The main result is the theorem `np_subset_coNPPoly_of_hasPolyKernel_weightSetKfrParam` in the
namespace `WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted`: if the U-k-Flow
Routing problem `weightSetKfrParam`, parameterized by the number `k` of prescribed weights, has a
polynomial kernel, then NP ⊆ coNP/poly. All other declarations of the module are private.

The proof composes any number of `good` 3-CNF formulas (rows of clauses with at most three
distinct variables below `N`) into one instance of `weightSetKfrParam` whose number of weights
`3N + 8` does not depend on the number of rows, and which is a yes-instance exactly when some
`good` row is satisfiable:

* The network is a series of regions, one per row. A token path of weight `2` starts on a
  pre-track and has to end on a post-track. The only arcs from the pre-track to the post-track are
  the chains of the regions; the chain of a region has one stage per clause, with three slots:
  one per literal of the clause and slots of flow `1` for the rest (a clause that does not have
  at most three literals on distinct variables below `N` after deduplication becomes a stage of
  three slots of flow `1`, which the token cannot pass).
* Variable `i` has two heavy paths, of weights `(N + 8) * 3 ^ i` and `(N + 8) * 3 ^ i - 1`, which
  run along two lanes in every region, one lane per truth value; a lane passes the slots of the
  literals of its variable that its truth value falsifies, and the token fits into a slot only
  next to the lighter path. Paths of weight `1` carry the remaining flow.
* Completeness routes all paths explicitly. Soundness follows from counting, at every top-cut,
  the heavy paths in base `3`: every lane arc carries exactly one heavy path of its variable, so
  the token crosses the chain of some region and the lanes of that region give an assignment that
  satisfies all its stages.
* The composed instance is computable in polynomial time.

The rows are computed from the inputs of an NP language by its polynomial-time reduction to
MONOTONE 3-SAT, `MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat.monotoneThreeSatDec`, with
the variables renumbered. For each input length, a counting argument over the kernel outputs of
compositions of many rejected inputs gives a short list of rejecting kernel outputs as advice, and
a verifier that guesses the other inputs of such a composition places the complement of the
language in NP/poly.

Source: K. Kloster, P. Kuinke, M. P. O'Brien, F. Reidl, F. Sánchez Villaamil, B. D. Sullivan and
A. van der Poel, *A practical fpt algorithm for Flow Decomposition and transcript assembly*,
arXiv:1706.07851 (v3, 2017), Corollary 15, <https://doi.org/10.48550/arXiv.1706.07851>. The
source obtains Corollary 15 from an AND-cross-composition; the OR-composition used here is derived
here.
-/

namespace WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted

namespace OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork

/-! ## The composed network -/

/-- Composition data: a number of variables and a list of rows (CNF formulas). -/
private structure Data where
  N : ℕ
  rows : List (List (List (ℕ × Bool)))

/-- Clauses that the gadget checks: after deduplication, at most three literals on distinct
variables below `N`. Other clauses become the empty stage. -/
private def good (N : ℕ) (c : List (ℕ × Bool)) : Bool :=
  decide ((c.dedup.map Prod.fst).Nodup) && decide (c.dedup.length ≤ 3) &&
    c.all fun l => decide (l.1 < N)

private def clean (N : ℕ) (c : List (ℕ × Bool)) : List (ℕ × Bool) :=
  if good N c then c.dedup else []

namespace Data

variable (D : Data)

private def R : ℕ := D.rows.length

private def m (j : ℕ) : ℕ := (D.rows.getD j []).length

private def stage (j c : ℕ) : List (ℕ × Bool) := clean D.N ((D.rows.getD j []).getD c [])

/-- Block size of a region. -/
private def S : ℕ := D.N + 2 + 2 * (D.rows.map List.length).sum

/-- Stages of region `j` passed by lane `(i, b)`: those containing the literal `(i, !b)`. -/
private def ps (j i : ℕ) (b : Bool) : List ℕ :=
  (List.range (D.m j)).filter fun c => decide ((i, !b) ∈ D.stage j c)

/-- Slot index of `(i, !b)` in stage `c`, or `(D.stage j c).length` when absent. -/
private def kpos (j c i : ℕ) (b : Bool) : ℕ := (D.stage j c).idxOf (i, !b)

private def A (i : ℕ) : ℕ := (D.N + 8) * 3 ^ i

end Data

private inductive Vert
  | src
  | Q (j : ℕ)
  | B (j i : ℕ)
  | P (j : ℕ)
  | X (j c : ℕ)
  | Y (j c : ℕ)
  | snk
  deriving DecidableEq

private def Vert.id (D : Data) : Vert → ℕ
  | .src => 0
  | .Q j => 1 + j * D.S
  | .B j i => 2 + j * D.S + i
  | .P j => 2 + j * D.S + D.N
  | .X j c => 3 + j * D.S + D.N + 2 * c
  | .Y j c => 4 + j * D.S + D.N + 2 * c
  | .snk => 3 + D.R * D.S + D.N

private inductive Lab
  | startP
  | startQ (a : ℕ)
  | startV (i : ℕ)
  | startU (i : ℕ)
  | pre (j : ℕ)
  | post (j : ℕ)
  | ret (j : ℕ)
  | conn (j c : ℕ)
  | slot (j c k : ℕ)
  | lane (j i : ℕ) (b : Bool) (q : ℕ)
  | endQ
  | endP (a : ℕ)
  | endV (i : ℕ)
  | endU (i : ℕ)
  deriving DecidableEq

namespace Data

variable (D : Data)

private def tl : Lab → Vert
  | .startP | .startQ _ | .startV _ | .startU _ => .src
  | .pre j => .P j
  | .post j => .Q j
  | .ret j => .Q j
  | .conn j c => if c = 0 then .P j else .Y j (c - 1)
  | .slot j c _ => .X j c
  | .lane j i b q => if q = 0 then .B j i else .Y j ((D.ps j i b).getD (q - 1) 0)
  | .endQ => .Q D.R
  | .endP _ => .P D.R
  | .endV i | .endU i => .B D.R i

private def hd : Lab → Vert
  | .startP => .P 0
  | .startQ _ => .Q 0
  | .startV i | .startU i => .B 0 i
  | .pre j => .P (j + 1)
  | .post j => .Q (j + 1)
  | .ret j => .P j
  | .conn j c => if c = D.m j then .Q (j + 1) else .X j c
  | .slot j c _ => .Y j c
  | .lane j i b q =>
      if q = (D.ps j i b).length then .B (j + 1) i else .X j ((D.ps j i b).getD q 0)
  | .endQ | .endP _ | .endV _ | .endU _ => .snk

private def fl : Lab → ℕ
  | .startP => 3
  | .startQ _ => 1
  | .startV i => 2 * D.A i - 1
  | .startU _ => 1
  | .pre _ | .post _ | .ret _ | .conn _ _ => 3
  | .slot j c k => if k < (D.stage j c).length then D.A ((D.stage j c).getD k (0, false)).1 + 1
      else 1
  | .lane _ i _ _ => D.A i
  | .endQ => 6
  | .endP _ => 1
  | .endV i => 2 * D.A i - 1
  | .endU _ => 1

private def regionLabs (j : ℕ) : List Lab :=
  [.pre j, .post j, .ret j] ++ (List.range (D.m j + 1)).map (.conn j) ++
    (List.range (D.m j)).flatMap (fun c => (List.range 3).map (.slot j c)) ++
    (List.range D.N).flatMap (fun i => [true, false].flatMap fun b =>
      (List.range ((D.ps j i b).length + 1)).map (.lane j i b))

private def labs : List Lab :=
  [.startP] ++ (List.range 6).map .startQ ++
    (List.range D.N).flatMap (fun i => [.startV i, .startU i]) ++
    (List.range D.R).flatMap D.regionLabs ++
    [.endQ] ++ (List.range 3).map .endP ++
    (List.range D.N).flatMap (fun i => [.endV i, .endU i])

private def arc (l : Lab) : (ℕ × ℕ) × ℕ := (((D.tl l).id D, (D.hd l).id D), D.fl l)

private def arcs : List ((ℕ × ℕ) × ℕ) := D.labs.map D.arc

private inductive PId
  | tau
  | vee (i : ℕ)
  | nee (i : ℕ)
  | you (i : ℕ)
  | tee (a : ℕ)
  deriving DecidableEq

private def pids : List PId :=
  [.tau] ++ (List.range D.N).flatMap (fun i => [.vee i, .nee i]) ++
    (List.range D.N).map .you ++ (List.range 7).map .tee

private def wt : PId → ℕ
  | .tau => 2
  | .vee i => D.A i
  | .nee i => D.A i - 1
  | .you _ => 1
  | .tee _ => 1

private def wts : List ℕ := D.pids.map D.wt

private def net : NetworkCode := (0, Vert.snk.id D, D.arcs)

private def inst : List Bool := MetaMathlibExt.BitstringEncoding.bitEncode (D.net, D.wts, D.wts)

/-- Region `j` is satisfiable: some assignment satisfies every stage of region `j`. -/
private def RegionSat (j : ℕ) : Prop := ∃ α : ℕ → Bool, ∀ c < D.m j, ∃ l ∈ D.stage j c, α l.1 = l.2

end Data

end OrComp

namespace OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork

namespace Data

variable (D : Data)

private def ValidLab : Lab → Prop
  | .startP => True
  | .startQ a => a < 6
  | .startV i | .startU i => i < D.N
  | .pre j | .post j | .ret j => j < D.R
  | .conn j c => j < D.R ∧ c ≤ D.m j
  | .slot j c k => j < D.R ∧ c < D.m j ∧ k < 3
  | .lane j i b q => j < D.R ∧ i < D.N ∧ q ≤ (D.ps j i b).length
  | .endQ => True
  | .endP a => a < 3
  | .endV i | .endU i => i < D.N

private theorem mem_labs (l : Lab) : l ∈ D.labs ↔ D.ValidLab l := by
  cases l with
  | lane j i b q => cases b <;> simp [labs, regionLabs, ValidLab, Nat.lt_add_one_iff]
  | _ => simp [labs, regionLabs, ValidLab, Nat.lt_add_one_iff]

private def VValid : Vert → Prop
  | .src | .snk => True
  | .Q j | .P j => j ≤ D.R
  | .B j i => j ≤ D.R ∧ i < D.N
  | .X j c | .Y j c => j < D.R ∧ c < D.m j

private theorem m_le_sum {j : ℕ} (hj : j < D.R) : D.m j ≤ (D.rows.map List.length).sum := by
  unfold m
  rw [List.getD_eq_getElem _ _ hj]
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩)

private theorem two_m_lt_S {j : ℕ} (hj : j < D.R) : D.N + 2 + 2 * D.m j ≤ D.S := by
  have := D.m_le_sum hj
  unfold S
  omega

private theorem block_eq {S j j' o o' : ℕ} (ho : o < S) (ho' : o' < S)
    (h : j * S + o = j' * S + o') :
    j = j' ∧ o = o' := by
  rcases lt_trichotomy j j' with hl | rfl | hl
  · have := Nat.mul_le_mul_right S (show j + 1 ≤ j' by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  · omega
  · have := Nat.mul_le_mul_right S (show j' + 1 ≤ j by omega)
    rw [Nat.add_mul, one_mul] at this
    omega

/-- Offset of an interior vertex inside its region block (`0` for `.src`/`.snk`). -/
private def off : Vert → ℕ
  | .src | .snk => 0
  | .Q _ => 0
  | .B _ i => 1 + i
  | .P _ => 1 + D.N
  | .X _ c => 2 + D.N + 2 * c
  | .Y _ c => 3 + D.N + 2 * c

private def blk : Vert → ℕ
  | .src | .snk => 0
  | .Q j | .B j _ | .P j | .X j _ | .Y j _ => j

private theorem id_eq_blk {v : Vert} (hs : v ≠ .src) (ht : v ≠ .snk) :
    v.id D = 1 + (blk v * D.S + D.off v) := by
  cases v <;> simp_all [Vert.id, blk, off] <;> omega

private theorem off_lt {v : Vert} (hv : D.VValid v) (hs : v ≠ .src) (ht : v ≠ .snk) :
    D.off v < D.S ∧ (blk v = D.R → D.off v ≤ D.N + 1) ∧ blk v ≤ D.R := by
  have hS : D.N + 2 ≤ D.S := by unfold S; omega
  cases v with
  | src => exact absurd rfl hs
  | snk => exact absurd rfl ht
  | Q j => simp only [off, blk, VValid] at hv ⊢; omega
  | B j i => simp only [off, blk, VValid] at hv ⊢; omega
  | P j => simp only [off, blk, VValid] at hv ⊢; omega
  | X j c =>
    simp only [off, blk, VValid] at hv ⊢
    have := D.two_m_lt_S hv.1
    omega
  | Y j c =>
    simp only [off, blk, VValid] at hv ⊢
    have := D.two_m_lt_S hv.1
    omega

private theorem id_lt_snk {v : Vert} (hv : D.VValid v) (ht : v ≠ .snk)
    : v.id D < Vert.snk.id D := by
  by_cases hs : v = .src
  · subst hs; simp [Vert.id]
  rw [D.id_eq_blk hs ht]
  obtain ⟨h1, h2, h3⟩ := D.off_lt hv hs ht
  simp only [Vert.id]
  rcases Nat.lt_or_ge (blk v) D.R with hl | hl
  · have := Nat.mul_le_mul_right D.S (show blk v + 1 ≤ D.R by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  · have he : blk v = D.R := by omega
    have := h2 he
    rw [he]
    omega

private theorem id_inj {v v' : Vert} (hv : D.VValid v) (hv' : D.VValid v') (h : v.id D = v'.id D) :
    v = v' := by
  by_cases hs : v = .src
  · subst hs
    by_contra hne
    by_cases ht' : v' = .snk
    · subst ht'; simp only [Vert.id] at h; omega
    rw [D.id_eq_blk (Ne.symm hne) ht'] at h
    simp only [Vert.id] at h; omega
  by_cases hs' : v' = .src
  · subst hs'
    by_cases ht : v = .snk
    · subst ht; simp only [Vert.id] at h; omega
    rw [D.id_eq_blk hs ht] at h
    simp only [Vert.id] at h; omega
  by_cases ht : v = .snk
  · subst ht
    by_contra hne
    exact absurd h (Nat.ne_of_gt (D.id_lt_snk hv' (Ne.symm hne)))
  by_cases ht' : v' = .snk
  · subst ht'
    exact absurd h (Nat.ne_of_lt (D.id_lt_snk hv ht))
  rw [D.id_eq_blk hs ht, D.id_eq_blk hs' ht'] at h
  obtain ⟨hb, ho⟩ := block_eq (j := blk v) (j' := blk v') (D.off_lt hv hs ht).1
    (D.off_lt hv' hs' ht').1 (by omega)
  cases v <;> cases v' <;> simp only [blk, off, VValid] at hb ho hv hv' <;>
    first
    | (simp only [Vert.Q.injEq, Vert.B.injEq, Vert.P.injEq, Vert.X.injEq, Vert.Y.injEq]; omega)
    | (exfalso; omega)
    | simp_all

end Data

end OrComp

namespace OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork

namespace Data

variable (D : Data)

private theorem ps_lt {j i : ℕ} {b : Bool} {c : ℕ} (h : c ∈ D.ps j i b) : c < D.m j := by
  simp only [ps, List.mem_filter, List.mem_range] at h
  exact h.1

private theorem mem_ps {j i : ℕ} {b : Bool} {c : ℕ} :
    c ∈ D.ps j i b ↔ c < D.m j ∧ (i, !b) ∈ D.stage j c := by
  simp [ps]

private theorem ps_pairwise (j i : ℕ) (b : Bool) : (D.ps j i b).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

private theorem ps_getD_mem {j i : ℕ} {b : Bool} {q : ℕ} (hq : q < (D.ps j i b).length) :
    (D.ps j i b).getD q 0 ∈ D.ps j i b := by
  rw [List.getD_eq_getElem _ _ hq]
  exact List.getElem_mem hq

private theorem ps_getD_lt {j i : ℕ} {b : Bool} {q : ℕ} (hq : q + 1 < (D.ps j i b).length) :
    (D.ps j i b).getD q 0 < (D.ps j i b).getD (q + 1) 0 := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hq]
  exact List.pairwise_iff_getElem.mp (D.ps_pairwise j i b) _ _ (by omega) hq (by omega)

private theorem valid_tl {l : Lab} (hl : D.ValidLab l) : D.VValid (D.tl l) := by
  cases l with
  | conn j c =>
    simp only [ValidLab] at hl
    simp only [tl]
    split
    · simp [VValid]; omega
    · simp [VValid]; omega
  | lane j i b q =>
    simp only [ValidLab] at hl
    simp only [tl]
    split
    · simp [VValid]; omega
    · exact ⟨hl.1, D.ps_lt (D.ps_getD_mem (by omega))⟩
  | pre j | post j | ret j => exact Nat.le_of_lt hl
  | _ => simp_all [ValidLab, tl, VValid]

private theorem valid_hd {l : Lab} (hl : D.ValidLab l) : D.VValid (D.hd l) := by
  cases l with
  | conn j c =>
    simp only [ValidLab] at hl
    simp only [hd]
    split
    · simp [VValid]; omega
    · simp [VValid]; omega
  | lane j i b q =>
    simp only [ValidLab] at hl
    simp only [hd]
    split
    · simp [VValid]; omega
    · exact ⟨hl.1, D.ps_lt (D.ps_getD_mem (by omega))⟩
  | pre j | post j => exact Nat.succ_le_of_lt hl
  | ret j => exact Nat.le_of_lt hl
  | _ => simp_all [ValidLab, hd, VValid]

private theorem S_pos : D.N + 2 ≤ D.S := by unfold S; omega

private theorem id_lt {l : Lab} (hl : D.ValidLab l) : (D.tl l).id D < (D.hd l).id D := by
  have hS := D.S_pos
  cases l with
  | pre j =>
    simp only [tl, hd, Vert.id, Nat.add_mul, one_mul]; omega
  | post j =>
    simp only [tl, hd, Vert.id, Nat.add_mul, one_mul]; omega
  | ret j => simp only [tl, hd, Vert.id]; omega
  | conn j c =>
    simp only [ValidLab] at hl
    have h2 := D.two_m_lt_S hl.1
    simp only [tl, hd]
    split <;> split <;> simp only [Vert.id, Nat.add_mul, one_mul] <;> omega
  | slot j c k => simp only [tl, hd, Vert.id]; omega
  | lane j i b q =>
    simp only [ValidLab] at hl
    have h2 := D.two_m_lt_S hl.1
    simp only [tl, hd]
    split <;> split
    · simp only [Vert.id, Nat.add_mul, one_mul]; omega
    · simp only [Vert.id]; omega
    · have := D.ps_lt (D.ps_getD_mem (j := j) (i := i) (b := b) (q := q - 1) (by omega))
      simp only [Vert.id, Nat.add_mul, one_mul]; omega
    · have := D.ps_getD_lt (j := j) (i := i) (b := b) (q := q - 1) (by omega)
      rw [show q - 1 + 1 = q by omega] at this
      simp only [Vert.id]; omega
  | endQ =>
    have := D.id_lt_snk (v := .Q D.R) (by simp [VValid]) (by simp)
    simpa [tl, hd] using this
  | endP a =>
    have := D.id_lt_snk (v := .P D.R) (by simp [VValid]) (by simp)
    simpa [tl, hd] using this
  | endV i =>
    simp only [ValidLab] at hl
    have := D.id_lt_snk (v := .B D.R i) (by simp [VValid]; omega) (by simp)
    simpa [tl, hd] using this
  | endU i =>
    simp only [ValidLab] at hl
    have := D.id_lt_snk (v := .B D.R i) (by simp [VValid]; omega) (by simp)
    simpa [tl, hd] using this
  | _ => simp [tl, hd, Vert.id]

private theorem hd_ne_src {l : Lab} : D.hd l ≠ .src := by
  cases l <;> simp only [hd, ne_eq, reduceCtorEq, not_false_eq_true] <;> split <;> simp

private theorem tl_ne_snk {l : Lab} : D.tl l ≠ .snk := by
  cases l <;> simp only [tl, ne_eq, reduceCtorEq, not_false_eq_true] <;> split <;> simp

private theorem exists_in {l : Lab} (hl : D.ValidLab l) (h : D.tl l ≠ .src) :
    ∃ l', D.ValidLab l' ∧ D.hd l' = D.tl l := by
  have pv (j : ℕ) (hj : j ≤ D.R) : ∃ l', D.ValidLab l' ∧ D.hd l' = .P j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨.startP, trivial, rfl⟩
    · exact ⟨.pre (j - 1), by simp [ValidLab]; omega, by simp [hd]; omega⟩
  have qv (j : ℕ) (hj : j ≤ D.R) : ∃ l', D.ValidLab l' ∧ D.hd l' = .Q j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨.startQ 0, by simp [ValidLab], rfl⟩
    · exact ⟨.post (j - 1), by simp [ValidLab]; omega, by simp [hd]; omega⟩
  have bv (j i : ℕ) (hj : j ≤ D.R) (hi : i < D.N) : ∃ l', D.ValidLab l' ∧ D.hd l' = .B j i := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨.startV i, hi, rfl⟩
    · refine ⟨.lane (j - 1) i true (D.ps (j - 1) i true).length, ⟨by omega, hi, le_rfl⟩, ?_⟩
      simp only [hd, ↓reduceIte]
      congr 1
      omega
  have yv (j c : ℕ) (hj : j < D.R) (hc : c < D.m j) : ∃ l', D.ValidLab l' ∧ D.hd l' = .Y j c :=
    ⟨.slot j c 0, ⟨hj, hc, by omega⟩, rfl⟩
  have tv := D.valid_tl hl
  cases l with
  | startP | startQ _ | startV _ | startU _ => exact absurd rfl h
  | pre j => exact pv j (by simp_all [tl, VValid])
  | post j => exact qv j (by simp_all [tl, VValid])
  | ret j => exact qv j (by simp_all [tl, VValid])
  | conn j c =>
    simp only [tl] at tv ⊢
    split
    · exact pv j (by simp_all [ValidLab]; omega)
    · rename_i hc
      simp only [hc, ↓reduceIte, VValid] at tv
      exact yv j _ tv.1 tv.2
  | slot j c k =>
    simp only [ValidLab] at hl
    exact ⟨.conn j c, ⟨hl.1, by omega⟩, by simp [hd, tl, Nat.ne_of_lt hl.2.1]⟩
  | lane j i b q =>
    simp only [tl] at tv ⊢
    split
    · simp only [ValidLab] at hl
      exact bv j i (by omega) hl.2.1
    · rename_i hq
      simp only [hq, ↓reduceIte, VValid] at tv
      exact yv j _ tv.1 tv.2
  | endQ => exact qv D.R le_rfl
  | endP _ => exact pv D.R le_rfl
  | endV i => exact bv D.R i le_rfl hl
  | endU i => exact bv D.R i le_rfl hl

private theorem exists_out {l : Lab} (hl : D.ValidLab l) (h : D.hd l ≠ .snk) :
    ∃ l', D.ValidLab l' ∧ D.tl l' = D.hd l := by
  have pv (j : ℕ) (hj : j ≤ D.R) : ∃ l', D.ValidLab l' ∧ D.tl l' = .P j := by
    rcases Nat.lt_or_ge j D.R with hj' | hj'
    · exact ⟨.pre j, hj', rfl⟩
    · exact ⟨.endP 0, by simp [ValidLab], by simp [tl]; omega⟩
  have qv (j : ℕ) (hj : j ≤ D.R) : ∃ l', D.ValidLab l' ∧ D.tl l' = .Q j := by
    rcases Nat.lt_or_ge j D.R with hj' | hj'
    · exact ⟨.post j, hj', rfl⟩
    · exact ⟨.endQ, trivial, by simp [tl]; omega⟩
  have bv (j i : ℕ) (hj : j ≤ D.R) (hi : i < D.N) : ∃ l', D.ValidLab l' ∧ D.tl l' = .B j i := by
    rcases Nat.lt_or_ge j D.R with hj' | hj'
    · exact ⟨.lane j i true 0, ⟨hj', hi, Nat.zero_le _⟩, by simp [tl]⟩
    · exact ⟨.endV i, hi, by simp [tl]; omega⟩
  have xv (j c : ℕ) (hj : j < D.R) (hc : c < D.m j) : ∃ l', D.ValidLab l' ∧ D.tl l' = .X j c :=
    ⟨.slot j c 0, ⟨hj, hc, by omega⟩, rfl⟩
  have yv (j c : ℕ) (hj : j < D.R) (hc : c < D.m j) : ∃ l', D.ValidLab l' ∧ D.tl l' = .Y j c :=
    ⟨.conn j (c + 1), ⟨hj, by omega⟩, by simp [tl]⟩
  have hv := D.valid_hd hl
  cases l with
  | startP => exact pv 0 (Nat.zero_le _)
  | startQ _ => exact qv 0 (Nat.zero_le _)
  | startV i => exact bv 0 i (Nat.zero_le _) hl
  | startU i => exact bv 0 i (Nat.zero_le _) hl
  | pre j => exact pv _ (by simp_all [hd, VValid])
  | post j => exact qv _ (by simp_all [hd, VValid])
  | ret j => exact pv _ (by simp_all [hd, VValid])
  | conn j c =>
    simp only [hd] at hv ⊢
    split
    · rename_i hc
      simp only [hc, ↓reduceIte, VValid] at hv
      exact qv _ hv
    · rename_i hc
      simp only [hc, ↓reduceIte, VValid] at hv
      exact xv j c hv.1 hv.2
  | slot j c k =>
    simp only [ValidLab] at hl
    exact yv j c hl.1 hl.2.1
  | lane j i b q =>
    simp only [hd] at hv ⊢
    split
    · rename_i hq
      simp only [hq, ↓reduceIte, VValid] at hv
      exact bv _ i hv.1 hv.2
    · rename_i hq
      simp only [hq, ↓reduceIte, VValid] at hv
      exact xv j _ hv.1 hv.2
  | endQ | endP _ | endV _ | endU _ => exact absurd rfl h

end Data

end OrComp

namespace OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork

private theorem isArcWalk_map {V E F : Type*} {tail head : E → V} {o d : V} {g : F → E}
    {l : List F} :
    IsArcWalk tail head o d (l.map g) ↔
      IsArcWalk (fun x => tail (g x)) (fun x => head (g x)) o d l := by
  unfold IsArcWalk
  simp [List.isChain_map, List.head?_map, List.getLast?_map]

private theorem isArcWalk_congr {V E : Type*} {t₁ h₁ t₂ h₂ : E → V} {o d : V} {l : List E}
    (h : ∀ x ∈ l, t₁ x = t₂ x ∧ h₁ x = h₂ x) :
    IsArcWalk t₁ h₁ o d l ↔ IsArcWalk t₂ h₂ o d l := by
  unfold IsArcWalk
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, fun e he => ?_, ?_, fun e he => ?_⟩
    · rw [← (h e (List.mem_of_mem_head? he)).1]; exact h1 e he
    · refine List.IsChain.imp_of_mem_imp (fun a b ha hb hab => ?_) h2
      rw [← (h a ha).2, ← (h b hb).1]; exact hab
    · rw [← (h e (List.mem_of_mem_getLast? he)).2]; exact h3 e he
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, fun e he => ?_, ?_, fun e he => ?_⟩
    · rw [(h e (List.mem_of_mem_head? he)).1]; exact h1 e he
    · refine List.IsChain.imp_of_mem_imp (fun a b ha hb hab => ?_) h2
      rw [(h a ha).2, (h b hb).1]; exact hab
    · rw [(h e (List.mem_of_mem_getLast? he)).2]; exact h3 e he

private theorem isArcWalk_comp {V W E : Type*} {tail head : E → V} {o d : V} {l : List E}
    (g : V → W)
    (h : IsArcWalk tail head o d l) :
    IsArcWalk (fun x => g (tail x)) (fun x => g (head x)) (g o) (g d) l := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨fun hl => by rw [h0 hl], fun e he => by simp only [h1 e he], ?_,
    fun e he => by simp only [h3 e he]⟩
  exact h2.imp fun a b hab => by simp only [hab]

namespace Data

variable (D : Data)

private def kd : Lab → ℕ
  | .startP => 0 | .startQ _ => 1 | .startV _ => 2 | .startU _ => 3 | .pre _ => 4 | .post _ => 5
  | .ret _ => 6 | .conn _ _ => 7 | .slot _ _ _ => 8 | .lane _ _ _ _ => 9 | .endQ => 10
  | .endP _ => 11 | .endV _ => 12 | .endU _ => 13

private def rg : Lab → ℕ
  | .pre j | .post j | .ret j | .conn j _ | .slot j _ _ | .lane j _ _ _ => j
  | .startV i | .startU i | .endV i | .endU i => i
  | _ => 0

private def sub : Lab → ℕ
  | .slot _ c _ => c
  | .lane _ i _ _ => i
  | _ => 0

private def pol : Lab → ℕ
  | .lane _ _ b _ => if b then 1 else 0
  | _ => 0

private theorem disj_of {l₁ l₂ : List Lab} (g : Lab → ℕ) (h : ∀ x ∈ l₁, ∀ y ∈ l₂, g x ≠ g y) :
    ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b := fun a ha b hb hab => h a ha b hb (by rw [hab])

private theorem disj_of' {l₁ l₂ : List Lab} (g : Lab → ℕ) (h : ∀ x ∈ l₁, ∀ y ∈ l₂, g x ≠ g y) :
    l₁.Disjoint l₂ := fun x hx hy => h x hx x hy rfl

private theorem nodup_map_range {f : ℕ → Lab} (hf : Function.Injective f) (n : ℕ) :
    ((List.range n).map f).Nodup := List.nodup_range.map hf

private theorem nodup_flatMap_range {f : ℕ → List Lab} (n : ℕ) (g : Lab → ℕ)
    (hf : ∀ x < n, (f x).Nodup) (hg : ∀ x < n, ∀ y ∈ f x, g y = x) :
    ((List.range n).flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun x hx => hf x (List.mem_range.mp hx), ?_⟩
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) List.nodup_range
  exact disj_of' g fun y hy z hz hyz =>
    hab ((hg a (List.mem_range.mp ha) y hy).symm.trans
      (hyz.trans (hg b (List.mem_range.mp hb) z hz)))

private theorem disj_kd {l₁ l₂ : List Lab} (k : ℕ) (h1 : ∀ x ∈ l₁, kd x < k)
    (h2 : ∀ y ∈ l₂, k ≤ kd y) : ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b := fun a ha b hb hab => by
  have := h1 a ha; have := h2 b hb; rw [hab] at *; omega

private theorem kd_map {f : ℕ → Lab} {k : ℕ} (hf : ∀ x, kd (f x) = k) (n : ℕ) :
    ∀ y ∈ (List.range n).map f, kd y = k := by
  intro y hy; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; exact hf x

private theorem kd_flatMap {f : ℕ → List Lab} {k : ℕ} (hf : ∀ x, ∀ y ∈ f x, kd y = k) (n : ℕ) :
    ∀ y ∈ (List.range n).flatMap f, kd y = k := by
  intro y hy; obtain ⟨x, _, h⟩ := List.mem_flatMap.mp hy; exact hf x y h

private theorem kd_region (j : ℕ) : ∀ y ∈ D.regionLabs j, 4 ≤ kd y ∧ kd y ≤ 9 := by
  intro y hy
  simp only [regionLabs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range, List.mem_flatMap] at hy
  rcases hy with ((( rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
    ⟨_, _, _, _, _, _, rfl⟩ <;> simp [kd]

private theorem regionLabs_nodup (j : ℕ) : (D.regionLabs j).Nodup := by
  unfold regionLabs
  have k1 := kd_map (f := Lab.conn j) (k := 7) (fun _ => rfl) (D.m j + 1)
  have k2 := kd_flatMap (f := fun c => (List.range 3).map (Lab.slot j c)) (k := 8)
    (fun c => kd_map (f := Lab.slot j c) (fun _ => rfl) 3) (D.m j)
  have k3 : ∀ y ∈ (List.range D.N).flatMap (fun i => [true, false].flatMap fun b =>
      (List.range ((D.ps j i b).length + 1)).map (Lab.lane j i b)), kd y = 9 := by
    intro y hy
    simp only [List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_range] at hy
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hy; rfl
  have k0 : ∀ y ∈ [Lab.pre j, Lab.post j, Lab.ret j], kd y < 7 := by simp [kd]
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨by simp, nodup_map_range (fun a b h => by cases h; rfl) _,
      disj_kd 7 k0 (fun y hy => (k1 y hy).ge)⟩,
    nodup_flatMap_range _ sub (fun c _ => nodup_map_range (fun a b h => by cases h; rfl) _)
      (fun c _ y hy => ?_), disj_kd 8 ?_ (fun y hy => (k2 y hy).ge)⟩,
    nodup_flatMap_range _ sub (fun i _ => ?_) (fun i _ y hy => ?_),
      disj_kd 9 ?_ (fun y hy => (k3 y hy).ge)⟩
  · simp only [List.mem_map, List.mem_range] at hy; obtain ⟨_, _, rfl⟩ := hy; rfl
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · have := k0 x h; omega
    · have := k1 x h; omega
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.nodup_append.mpr ⟨nodup_map_range (fun a b h => by cases h; rfl) _,
      nodup_map_range (fun a b h => by cases h; rfl) _, disj_of pol ?_⟩
    rintro _ h₁ _ h₂
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₂
    simp [pol]
  · simp only [List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_range] at hy
    obtain ⟨b, _, _, _, rfl⟩ := hy; rfl
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h | h
      · have := k0 x h; omega
      · have := k1 x h; omega
    · have := k2 x h; omega

private theorem labs_nodup' : D.labs.Nodup := by
  unfold labs
  have hvu : ((List.range D.N).flatMap fun i => [Lab.startV i, Lab.startU i]).Nodup :=
    nodup_flatMap_range _ rg (fun _ _ => by simp) (fun i _ y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> rfl)
  have hvu' : ((List.range D.N).flatMap fun i => [Lab.endV i, Lab.endU i]).Nodup :=
    nodup_flatMap_range _ rg (fun _ _ => by simp) (fun i _ y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> rfl)
  have hrg : ((List.range D.R).flatMap D.regionLabs).Nodup :=
    nodup_flatMap_range _ rg (fun j _ => D.regionLabs_nodup j) (fun j _ y hy => by
      simp only [regionLabs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range, List.mem_flatMap] at hy
      rcases hy with ((( rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
        ⟨_, _, _, _, _, _, rfl⟩ <;> rfl)
  have kq : ∀ y ∈ (List.range D.R).flatMap D.regionLabs, 4 ≤ kd y ∧ kd y ≤ 9 := by
    intro y hy
    obtain ⟨j, _, h⟩ := List.mem_flatMap.mp hy
    exact D.kd_region j y h
  have ka : ∀ y ∈ (List.range 6).map Lab.startQ, kd y = 1 :=
    kd_map (f := Lab.startQ) (fun _ => rfl) 6
  have kb : ∀ y ∈ (List.range D.N).flatMap fun i => [Lab.startV i, Lab.startU i],
      2 ≤ kd y ∧ kd y ≤ 3 := by
    intro y hy
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain ⟨_, _, rfl | rfl⟩ := hy <;> simp [kd]
  have kc : ∀ y ∈ (List.range 3).map Lab.endP, kd y = 11 :=
    kd_map (f := Lab.endP) (fun _ => rfl) 3
  have ke : ∀ y ∈ (List.range D.N).flatMap fun i => [Lab.endV i, Lab.endU i],
      12 ≤ kd y := by
    intro y hy
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain ⟨_, _, rfl | rfl⟩ := hy <;> simp [kd]
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨by simp, nodup_map_range (fun a b h => by cases h; rfl) _,
      disj_kd 1 (by simp [kd]) (fun y hy => (ka y hy).ge)⟩,
    hvu, disj_kd 2 ?_ (fun y hy => (kb y hy).1)⟩, hrg, disj_kd 4 ?_ (fun y hy => (kq y hy).1)⟩,
    by simp, disj_kd 10 ?_ (by simp [kd])⟩,
    nodup_map_range (fun a b h => by cases h; rfl) _, disj_kd 11 ?_ (fun y hy => (kc y hy).ge)⟩,
    hvu', disj_kd 12 ?_ ke⟩
  all_goals
    intro x hx
    simp only [List.mem_append] at hx
  · rcases hx with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp [kd]
    · have := ka x h; omega
  · rcases hx with (h | h) | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp [kd]
    · have := ka x h; omega
    · have := kb x h; omega
  · rcases hx with ((h | h) | h) | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp [kd]
    · have := ka x h; omega
    · have := kb x h; omega
    · have := kq x h; omega
  · rcases hx with (((h | h) | h) | h) | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp [kd]
    · have := ka x h; omega
    · have := kb x h; omega
    · have := kq x h; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp [kd]
  · rcases hx with ((((h | h) | h) | h) | h) | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp [kd]
    · have := ka x h; omega
    · have := kb x h; omega
    · have := kq x h; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp [kd]
    · have := kc x h; omega

private theorem labs_nodup : D.labs.Nodup := D.labs_nodup'

private theorem length_labs_pos : 0 < D.labs.length := by simp [labs]

private def lab (e : Fin D.arcs.length) : Lab := D.labs.get (e.cast (by simp [arcs]))

private theorem lab_mem (e : Fin D.arcs.length) : D.lab e ∈ D.labs := List.get_mem _ _

private theorem arc_get (e : Fin D.arcs.length) : D.arcs.get e = D.arc (D.lab e) := by
  simp only [List.get_eq_getElem, lab, Fin.val_cast]
  simp [arcs]

private theorem arcTail_eq (e : Fin D.arcs.length) : arcTail D.arcs e = (D.tl (D.lab e)).id D := by
  simp only [arcTail, arc_get, arc]

private theorem arcHead_eq (e : Fin D.arcs.length) : arcHead D.arcs e = (D.hd (D.lab e)).id D := by
  simp only [arcHead, arc_get, arc]

private theorem arcFlow_eq (e : Fin D.arcs.length) : arcFlow D.arcs e = D.fl (D.lab e) := by
  simp only [arcFlow, arc_get, arc]

private def idx (l : Lab) : Fin D.arcs.length :=
  if h : l ∈ D.labs then ⟨D.labs.idxOf l, by simpa [arcs] using List.idxOf_lt_length_of_mem h⟩
  else ⟨0, by simpa [arcs] using D.length_labs_pos⟩

private theorem lab_idx {l : Lab} (hl : l ∈ D.labs) : D.lab (D.idx l) = l := by
  simp [lab, idx, hl, List.getElem_idxOf]

private theorem idx_lab (e : Fin D.arcs.length) : D.idx (D.lab e) = e := by
  apply Fin.ext
  simp only [idx, D.lab_mem e, ↓reduceDIte]
  simp only [lab, List.get_eq_getElem, Fin.val_cast]
  exact List.Nodup.idxOf_getElem D.labs_nodup _ _

private theorem lab_injective : Function.Injective D.lab := fun a b h => by
  rw [← D.idx_lab a, ← D.idx_lab b, h]

private theorem idx_eq_iff {l : Lab} (hl : l ∈ D.labs) (e : Fin D.arcs.length) :
    D.idx l = e ↔ l = D.lab e := by
  constructor
  · rintro rfl; exact (D.lab_idx hl).symm
  · rintro rfl; exact D.idx_lab e

private theorem count_map_idx {P : List Lab} (hP : ∀ l ∈ P, l ∈ D.labs) (e : Fin D.arcs.length) :
    (P.map D.idx).count e = P.count (D.lab e) := by
  rw [List.count_eq_countP, List.countP_map, List.count_eq_countP]
  apply List.countP_congr
  intro l hl
  simp only [Function.comp_apply, beq_iff_eq]
  exact D.idx_eq_iff (hP l hl) e

private theorem count_map_lab (p : List (Fin D.arcs.length)) (e : Fin D.arcs.length) :
    (p.map D.lab).count (D.lab e) = p.count e :=
  List.count_map_of_injective _ _ D.lab_injective _

private theorem isSTDag : IsSTDag (arcTail D.arcs) (arcHead D.arcs) 0 (Vert.snk.id D) := by
  have hv (e : Fin D.arcs.length) : D.ValidLab (D.lab e) := (D.mem_labs _).mp (D.lab_mem e)
  refine ⟨⟨id, fun e => ?_⟩, fun e => ?_, fun e => ?_, fun e he => ?_, fun e he => ?_⟩
  · rw [D.arcTail_eq, D.arcHead_eq]; exact D.id_lt (hv e)
  · rw [D.arcHead_eq]
    intro h
    exact D.hd_ne_src (D.id_inj (D.valid_hd (hv e)) trivial h)
  · rw [D.arcTail_eq]
    intro h
    exact D.tl_ne_snk (D.id_inj (D.valid_tl (hv e)) trivial h)
  · rw [D.arcTail_eq] at he ⊢
    have hs : D.tl (D.lab e) ≠ .src := fun h => he (by rw [h]; rfl)
    obtain ⟨l', hl', hh⟩ := D.exists_in (hv e) hs
    refine ⟨D.idx l', ?_⟩
    rw [D.arcHead_eq, D.lab_idx ((D.mem_labs _).mpr hl'), hh]
  · rw [D.arcHead_eq] at he ⊢
    have hs : D.hd (D.lab e) ≠ .snk := fun h => he (by rw [h])
    obtain ⟨l', hl', hh⟩ := D.exists_out (hv e) hs
    refine ⟨D.idx l', ?_⟩
    rw [D.arcTail_eq, D.lab_idx ((D.mem_labs _).mpr hl'), hh]

end Data

end OrComp

namespace OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork
open MetaMathlibExt.BitstringEncoding

namespace Data

variable (D : Data)

private theorem length_pids : D.pids.length = 3 * D.N + 8 := by
  simp [pids]; omega

private theorem length_wts : D.wts.length = 3 * D.N + 8 := by
  simp [wts, length_pids]

private theorem wt_pos (p : PId) : 0 < D.wt p := by
  have h (i : ℕ) : 2 ≤ D.A i :=
    le_trans (by omega) (Nat.le_mul_of_pos_right (D.N + 8) (Nat.pow_pos (by decide)))
  cases p with
  | vee i => have := h i; simp only [wt]; omega
  | nee i => have := h i; simp only [wt]; omega
  | _ => simp [wt]

/-- The composed instance is a yes-instance exactly when its arcs carry a flow decomposition
into walks with the weights `D.wts`. -/
private theorem kfr_iff : weightSetKfrParam D.inst (3 * D.N + 8) = true ↔
    ∃ p : Fin D.wts.length → List (Fin D.arcs.length),
      (∀ j, IsArcWalk (arcTail D.arcs) (arcHead D.arcs) 0 (Vert.snk.id D) (p j)) ∧
      ∀ e, D.fl (D.lab e) = ∑ j, D.wts.get j * (p j).count e := by
  classical
  simp only [weightSetKfrParam, inst, net, bitDecode_bitEncode, decide_eq_true_eq]
  have hw : ∀ j : Fin D.wts.length, 0 < D.wts.get j := by
    intro j
    have : D.wts.get j ∈ D.wts := List.get_mem _ _
    obtain ⟨p, _, hp⟩ := List.mem_map.mp this
    rw [← hp]
    exact D.wt_pos p
  constructor
  · rintro ⟨_, _, _, p, hp⟩
    obtain ⟨hwalk, _, hflow⟩ := isFlowDecomposition_iff.mp hp
    refine ⟨p, hwalk, fun e => ?_⟩
    rw [← D.arcFlow_eq, hflow e]
  · rintro ⟨p, hwalk, hflow⟩
    refine ⟨D.isSTDag, D.length_wts, fun u hu => hu, p, isFlowDecomposition_iff.mpr
      ⟨hwalk, fun j => hw j, fun e => ?_⟩⟩
    rw [D.arcFlow_eq, hflow e]

end Data

end OrComp

namespace OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork

private theorem walk_flatMap_range {V E : Type*} {tail head : E → V} {f : ℕ → List E} {v : ℕ → V}
    (n : ℕ) (h : ∀ x < n, IsArcWalk tail head (v x) (v (x + 1)) (f x)) :
    IsArcWalk tail head (v 0) (v n) ((List.range n).flatMap f) := by
  induction n with
  | zero => exact walk_nil
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact walk_append_mk (ih fun x hx => h x (by omega)) (h n (by omega))

private theorem walk_map_range {V E : Type*} {tail head : E → V} {f : ℕ → E} {v : ℕ → V}
    (n : ℕ) (h : ∀ x < n, tail (f x) = v x ∧ head (f x) = v (x + 1)) :
    IsArcWalk tail head (v 0) (v n) ((List.range n).map f) := by
  rw [← List.flatMap_pure_eq_map]
  exact walk_flatMap_range n fun x hx => walk_singleton (h x hx).1 (h x hx).2

namespace Data

variable (D : Data)

private def chainSeg (j : ℕ) (ch : ℕ → ℕ) : List Lab :=
  [.conn j 0] ++ (List.range (D.m j)).flatMap fun c => [.slot j c (ch c), .conn j (c + 1)]

private def laneSeg (j i : ℕ) (b : Bool) (sl : ℕ → ℕ → ℕ) : List Lab :=
  [.lane j i b 0] ++ (List.range (D.ps j i b).length).flatMap fun q =>
    [.slot j ((D.ps j i b).getD q 0) (sl ((D.ps j i b).getD q 0)
      (D.kpos j ((D.ps j i b).getD q 0) i b)), .lane j i b (q + 1)]

private theorem walk_chainSeg (j : ℕ) (ch : ℕ → ℕ) :
    IsArcWalk D.tl D.hd (.P j) (.Q (j + 1)) (D.chainSeg j ch) := by
  have hv : ∀ c, D.hd (.conn j c) = if c = D.m j then .Q (j + 1) else .X j c := fun c => rfl
  have h0 : IsArcWalk D.tl D.hd (.P j) (D.hd (.conn j 0)) [.conn j 0] :=
    walk_singleton (by simp [tl]) rfl
  have h1 := walk_flatMap_range (tail := D.tl) (head := D.hd) (v := fun c => D.hd (.conn j c))
    (f := fun c => [.slot j c (ch c), .conn j (c + 1)]) (D.m j) (fun c hc => by
      refine walk_cons ?_ (walk_singleton (by simp [tl, hd]) rfl) (by simp [tl, hd])
      simp [tl, hv, Nat.ne_of_lt hc])
  have he : D.hd (.conn j (D.m j)) = .Q (j + 1) := by simp [hd]
  rw [he] at h1
  exact walk_append_mk h0 h1

private theorem walk_laneSeg (j i : ℕ) (b : Bool) (sl : ℕ → ℕ → ℕ) :
    IsArcWalk D.tl D.hd (.B j i) (.B (j + 1) i) (D.laneSeg j i b sl) := by
  have h0 : IsArcWalk D.tl D.hd (.B j i) (D.hd (.lane j i b 0)) [.lane j i b 0] :=
    walk_singleton (by simp [tl]) rfl
  have h1 := walk_flatMap_range (tail := D.tl) (head := D.hd)
    (v := fun q => D.hd (.lane j i b q))
    (f := fun q => [.slot j ((D.ps j i b).getD q 0) (sl ((D.ps j i b).getD q 0)
      (D.kpos j ((D.ps j i b).getD q 0) i b)), .lane j i b (q + 1)])
    (D.ps j i b).length (fun q hq => by
      refine walk_cons ?_ (walk_singleton (by simp [tl, hd]) rfl) (by simp [tl, hd])
      simp [tl, hd, Nat.ne_of_lt hq])
  have he : D.hd (.lane j i b (D.ps j i b).length) = .B (j + 1) i := by simp [hd]
  rw [he] at h1
  exact walk_append_mk h0 h1

section Routes

variable (js : ℕ) (α : ℕ → Bool)

/-- Index of the first true literal of stage `c` of region `js`, or `(D.stage js c).length` if
none matches. -/
private def kstar (c : ℕ) : ℕ := (D.stage js c).findIdx fun l => α l.1 == l.2

private def e1 (c : ℕ) : ℕ := if D.kstar js α c = 0 then 1 else 0

private def e2 (c : ℕ) : ℕ := if D.kstar js α c = 2 then 1 else 2

private def gam (j i : ℕ) : Bool := if j = js then α i else false

private def detour (j c k : ℕ) : ℕ := if j = js ∧ k = D.kstar js α c then D.e2 js α c else k

private def route : PId → List Lab
  | .tau => [.startP] ++ (List.range js).map .pre ++ D.chainSeg js (D.kstar js α) ++
      (List.range (D.R - js - 1)).map (fun d => .post (js + 1 + d)) ++ [.endQ]
  | .tee a =>
      if a = 0 then
        [.startP] ++ (List.range js).map .pre ++ D.chainSeg js (D.e1 js α) ++
          (List.range (D.R - js - 1)).map (fun d => .post (js + 1 + d)) ++ [.endQ]
      else if a ≤ 3 then
        [.startQ (a - 1)] ++ (List.range (js + 1)).map .post ++
          (List.range (D.R - js - 1)).flatMap (fun d =>
            [.ret (js + 1 + d)] ++ D.chainSeg (js + 1 + d) (fun _ => a - 1)) ++ [.endQ]
      else
        [.startQ (a - 1)] ++ (List.range js).flatMap (fun j =>
            [.ret j] ++ D.chainSeg j (fun _ => a - 4)) ++ [.ret js] ++
          (List.range (D.R - js)).map (fun d => .pre (js + d)) ++ [.endP (a - 4)]
  | .vee i => [.startV i] ++ (List.range D.R).flatMap (fun j =>
      D.laneSeg j i (gam js α j i) (fun _ k => k)) ++ [.endV i]
  | .nee i => [.startV i] ++ (List.range D.R).flatMap (fun j =>
      D.laneSeg j i (!gam js α j i) (fun _ k => k)) ++ [.endV i]
  | .you i => [.startU i] ++ (List.range D.R).flatMap (fun j =>
      D.laneSeg j i (!gam js α j i) (D.detour js α j)) ++ [.endU i]

private theorem walk_route (hjs : js < D.R) (p : PId) :
    IsArcWalk D.tl D.hd .src .snk (D.route js α p) := by
  have pres (s n : ℕ) : IsArcWalk D.tl D.hd (.P s) (.P (s + n))
      ((List.range n).map fun d => Lab.pre (s + d)) :=
    walk_map_range (v := fun d => Vert.P (s + d)) n fun d _ => ⟨rfl, by simp [hd]; omega⟩
  have posts (s n : ℕ) : IsArcWalk D.tl D.hd (.Q s) (.Q (s + n))
      ((List.range n).map fun d => Lab.post (s + d)) :=
    walk_map_range (v := fun d => Vert.Q (s + d)) n fun d _ => ⟨rfl, by simp [hd]; omega⟩
  have chains (s n : ℕ) (ch : ℕ → ℕ → ℕ) : IsArcWalk D.tl D.hd (.Q s) (.Q (s + n))
      ((List.range n).flatMap fun d => [Lab.ret (s + d)] ++ D.chainSeg (s + d) (ch (s + d))) :=
    walk_flatMap_range (v := fun d => Vert.Q (s + d)) n fun d _ =>
      walk_append_mk (walk_singleton rfl rfl) (by
        have := D.walk_chainSeg (s + d) (ch (s + d))
        rwa [show s + d + 1 = s + (d + 1) by omega] at this)
  have hR : js + 1 + (D.R - js - 1) = D.R := by omega
  have tauLike (ch : ℕ → ℕ) : IsArcWalk D.tl D.hd .src .snk ([.startP] ++
      (List.range js).map .pre ++ D.chainSeg js ch ++
      (List.range (D.R - js - 1)).map (fun d => .post (js + 1 + d)) ++ [.endQ]) := by
    have a1 := pres 0 js
    simp only [Nat.zero_add] at a1
    have a3 := posts (js + 1) (D.R - js - 1)
    rw [hR] at a3
    exact walk_append_mk (walk_append_mk (walk_append_mk (walk_append_mk
      (walk_singleton rfl rfl) a1) (D.walk_chainSeg js ch)) a3) (walk_singleton rfl rfl)
  have lanes (i : ℕ) (bb : ℕ → Bool) (sl : ℕ → ℕ → ℕ → ℕ) :
      IsArcWalk D.tl D.hd (.B 0 i) (.B D.R i)
        ((List.range D.R).flatMap fun j => D.laneSeg j i (bb j) (sl j)) :=
    walk_flatMap_range (v := fun j => Vert.B j i) D.R fun j _ => D.walk_laneSeg j i _ _
  cases p with
  | tau => exact tauLike _
  | tee a =>
    simp only [route]
    split
    · exact tauLike _
    split
    · have a1 := posts 0 (js + 1)
      simp only [Nat.zero_add] at a1
      have a2 := chains (js + 1) (D.R - js - 1) (fun _ _ => a - 1)
      rw [hR] at a2
      exact walk_append_mk (walk_append_mk (walk_append_mk (walk_singleton rfl rfl) a1) a2)
        (walk_singleton rfl rfl)
    · have a1 := chains 0 js (fun _ _ => a - 4)
      simp only [Nat.zero_add] at a1
      have a2 := pres js (D.R - js)
      rw [show js + (D.R - js) = D.R by omega] at a2
      exact walk_append_mk (walk_append_mk (walk_append_mk (walk_append_mk
        (walk_singleton rfl rfl) a1) (walk_singleton rfl rfl)) a2) (walk_singleton rfl rfl)
  | vee i => exact walk_append_mk (walk_append_mk (walk_singleton rfl rfl)
      (lanes i _ (fun _ _ k => k))) (walk_singleton rfl rfl)
  | nee i => exact walk_append_mk (walk_append_mk (walk_singleton rfl rfl)
      (lanes i _ (fun _ _ k => k))) (walk_singleton rfl rfl)
  | you i => exact walk_append_mk (walk_append_mk (walk_singleton rfl rfl)
      (lanes i _ (D.detour js α))) (walk_singleton rfl rfl)

end Routes

end Data

end OrComp

namespace OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork

namespace Data

variable (D : Data)

private theorem mem_chainSeg {j : ℕ} {ch : ℕ → ℕ} {l : Lab} :
    l ∈ D.chainSeg j ch ↔ (∃ c ≤ D.m j, l = .conn j c) ∨ (∃ c < D.m j, l = .slot j c (ch c)) := by
  simp only [chainSeg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range]
  constructor
  · rintro (rfl | ⟨c, hc, rfl | rfl⟩)
    · exact Or.inl ⟨0, Nat.zero_le _, rfl⟩
    · exact Or.inr ⟨c, hc, rfl⟩
    · exact Or.inl ⟨c + 1, hc, rfl⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    · rcases Nat.eq_zero_or_pos c with rfl | h0
      · exact Or.inl rfl
      · exact Or.inr ⟨c - 1, by omega, Or.inr (by rw [Nat.sub_add_cancel h0])⟩
    · exact Or.inr ⟨c, hc, Or.inl rfl⟩

private theorem mem_laneSeg {j i : ℕ} {b : Bool} {sl : ℕ → ℕ → ℕ} {l : Lab} :
    l ∈ D.laneSeg j i b sl ↔ (∃ q ≤ (D.ps j i b).length, l = .lane j i b q) ∨
      (∃ c ∈ D.ps j i b, l = .slot j c (sl c (D.kpos j c i b))) := by
  simp only [laneSeg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range]
  constructor
  · rintro (rfl | ⟨q, hq, rfl | rfl⟩)
    · exact Or.inl ⟨0, Nat.zero_le _, rfl⟩
    · exact Or.inr ⟨_, D.ps_getD_mem hq, rfl⟩
    · exact Or.inl ⟨q + 1, hq, rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨c, hc, rfl⟩)
    · rcases Nat.eq_zero_or_pos q with rfl | h0
      · exact Or.inl rfl
      · exact Or.inr ⟨q - 1, by omega, Or.inr (by rw [Nat.sub_add_cancel h0])⟩
    · obtain ⟨q, hq, he⟩ := List.mem_iff_getElem.mp hc
      refine Or.inr ⟨q, hq, Or.inl ?_⟩
      rw [List.getD_eq_getElem _ _ hq, he]

end Data

end OrComp

namespace OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork

private theorem clean_nodup (N : ℕ) (c : List (ℕ × Bool)) : (clean N c).Nodup := by
  unfold clean; split
  · exact List.nodup_dedup c
  · exact List.nodup_nil

private theorem clean_length (N : ℕ) (c : List (ℕ × Bool)) : (clean N c).length ≤ 3 := by
  unfold clean; split
  · rename_i h; simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
  · simp

private theorem clean_var_lt {N : ℕ} {c : List (ℕ × Bool)} {l : ℕ × Bool} (h : l ∈ clean N c) :
    l.1 < N := by
  unfold clean at h; split at h
  · rename_i hg
    simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg
    exact hg.2 l (List.mem_dedup.mp h)
  · simp at h

private theorem clean_var_inj {N : ℕ} {c : List (ℕ × Bool)} {i : ℕ} {b b' : Bool}
    (h : (i, b) ∈ clean N c) (h' : (i, b') ∈ clean N c) : b = b' := by
  by_cases hg : good N c = true
  · simp only [clean, hg, ↓reduceIte] at h h'
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    exact (Prod.mk.inj (List.inj_on_of_nodup_map hg.1.1 h h' rfl)).2
  · simp [clean, hg] at h

namespace Data

variable (D : Data)

private theorem stage_nodup (j c : ℕ) : (D.stage j c).Nodup := clean_nodup _ _

private theorem stage_length (j c : ℕ) : (D.stage j c).length ≤ 3 := clean_length _ _

private theorem stage_var_lt {j c : ℕ} {l : ℕ × Bool} (h : l ∈ D.stage j c) : l.1 < D.N :=
  clean_var_lt h

private theorem stage_var_inj {j c i : ℕ} {b b' : Bool} (h : (i, b) ∈ D.stage j c)
    (h' : (i, b') ∈ D.stage j c) : b = b' := clean_var_inj h h'

private theorem kpos_lt {j c i : ℕ} {b : Bool} (h : (i, !b) ∈ D.stage j c) :
    D.kpos j c i b < (D.stage j c).length := List.idxOf_lt_length_of_mem h

private theorem getElem_kpos {j c i : ℕ} {b : Bool} (h : (i, !b) ∈ D.stage j c) :
    (D.stage j c)[D.kpos j c i b]'(D.kpos_lt h) = (i, !b) := List.getElem_idxOf _

/-- The slot `k` of stage `c` lies on lane `(i, β)` exactly when its literal is `(i, !β)`. -/
private theorem slot_on_lane {j c k i : ℕ} {β : Bool} (hc : c < D.m j)
    (hk : k < (D.stage j c).length) :
    (c ∈ D.ps j i β ∧ k = D.kpos j c i β) ↔ (D.stage j c)[k] = (i, !β) := by
  rw [D.mem_ps]
  constructor
  · rintro ⟨⟨_, hm⟩, rfl⟩
    exact D.getElem_kpos hm
  · intro he
    refine ⟨⟨hc, he ▸ List.getElem_mem hk⟩, ?_⟩
    unfold kpos
    rw [← he]
    exact (List.Nodup.idxOf_getElem (D.stage_nodup j c) k hk).symm

end Data

end OrComp

namespace OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork

namespace Data

variable (D : Data)

private theorem sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

private theorem sum_pids (g : PId → ℕ) : (D.pids.map g).sum = g .tau +
    ((List.range D.N).map fun i => g (.vee i) + g (.nee i)).sum +
    ((List.range D.N).map fun i => g (.you i)).sum +
    ((List.range 7).map fun a => g (.tee a)).sum := by
  simp [pids, sum_map_flatMap, Function.comp_def]
  omega

private theorem sum_range7 (g : ℕ → ℕ) :
    ((List.range 7).map g).sum = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 := by
  simp [List.range_succ]; omega

private theorem exists_add_eq {s n j : ℕ} : (∃ d < n, s + d = j) ↔ s ≤ j ∧ j < s + n :=
  ⟨fun ⟨d, hd, h⟩ => by omega, fun h => ⟨j - s, by omega, by omega⟩⟩

private theorem exists_add_eq' {s n j : ℕ} : (∃ d < n, j = s + d) ↔ s ≤ j ∧ j < s + n :=
  ⟨fun ⟨d, hd, h⟩ => by omega, fun h => ⟨j - s, by omega, by omega⟩⟩

private theorem exists_add_eq_and {s n j : ℕ} {P : ℕ → Prop} :
    (∃ d < n, P (s + d) ∧ j = s + d) ↔ s ≤ j ∧ j < s + n ∧ P j :=
  ⟨fun ⟨d, hd, h, he⟩ => ⟨by omega, by omega, he ▸ h⟩,
    fun ⟨h1, h2, h3⟩ => ⟨j - s, by omega, by rwa [Nat.add_sub_cancel' h1], by omega⟩⟩

private theorem exists_add_eq_and3 {s n j : ℕ} {P : ℕ → Prop} {Q : Prop} :
    (∃ d < n, P (s + d) ∧ j = s + d ∧ Q) ↔ s ≤ j ∧ j < s + n ∧ P j ∧ Q :=
  ⟨fun ⟨d, hd, h, he, hq⟩ => ⟨by omega, by omega, he ▸ h, hq⟩,
    fun ⟨h1, h2, h3, hq⟩ => ⟨j - s, by omega, by rwa [Nat.add_sub_cancel' h1], by omega, hq⟩⟩

section Routes

variable (js : ℕ) (α : ℕ → Bool)

private def ld (l : Lab)
    : ℕ := (D.pids.map fun p => D.wt p * if l ∈ D.route js α p then 1 else 0).sum

private theorem sum_range_single {n x : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, i ≠ x → f i = 0) :
    ((List.range n).map f).sum = if x < n then f x else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (fun i hi => hf i (by omega))]
    by_cases hx : x = n
    · subst hx; simp
    · simp [hf n (by omega) (Ne.symm hx)]
      split_ifs <;> omega

private theorem sum_range_zero {n : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i = 0) :
    ((List.range n).map f).sum = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (fun i hi => hf i (by omega))]
    simp [hf n (by omega)]

private theorem sum_ite_eq_range (n x : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map fun i => if x = i then f i else 0).sum = if x < n then f x else 0 := by
  rw [sum_range_single (x := x) _ fun i _ h => by simp [Ne.symm h]]
  simp

private theorem sum_ite_eq_range' (n x : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map fun i => if i = x then f i else 0).sum = if x < n then f x else 0 := by
  rw [sum_range_single (x := x) _ fun i _ h => by simp [h]]
  simp

private theorem A_ge (i : ℕ) : 8 ≤ D.A i :=
  le_trans (by omega) (Nat.le_mul_of_pos_right (D.N + 8) (Nat.pow_pos (by decide)))

private theorem ld_pre (j : ℕ) (hj : j < D.R) : D.ld js α (.pre j) = 3 := by
  simp only [ld, sum_pids, sum_range7]
  simp [route, mem_chainSeg, mem_laneSeg, wt, exists_add_eq]
  split_ifs <;> omega

private theorem ld_post (j : ℕ) (hj : j < D.R) : D.ld js α (.post j) = 3 := by
  simp only [ld, sum_pids, sum_range7]
  simp [route, mem_chainSeg, mem_laneSeg, wt, exists_add_eq]
  split_ifs <;> omega

private theorem ld_ret (j : ℕ) (hj : j < D.R) : D.ld js α (.ret j) = 3 := by
  simp only [ld, sum_pids, sum_range7]
  simp [route, mem_chainSeg, mem_laneSeg, wt, exists_add_eq']
  split_ifs <;> omega

private theorem ld_conn (j c : ℕ) (hj : j < D.R) (hc : c ≤ D.m j) :
    D.ld js α (.conn j c) = 3 := by
  simp only [ld, sum_pids, sum_range7]
  rcases lt_trichotomy j js with h | rfl | h
  · simp [route, mem_chainSeg, mem_laneSeg, wt, exists_add_eq_and (P := fun x => c ≤ D.m x), h,
      Nat.ne_of_lt h, hc]
    omega
  · simp [route, mem_chainSeg, mem_laneSeg, wt, exists_add_eq_and (P := fun x => c ≤ D.m x), hc]
  · simp [route, mem_chainSeg, mem_laneSeg, wt, exists_add_eq_and (P := fun x => c ≤ D.m x),
      Nat.ne_of_gt h, hc, Nat.not_lt_of_gt h]
    split_ifs <;> omega

private theorem ld_startP : D.ld js α .startP = 3 := by
  simp only [ld, sum_pids, sum_range7]
  simp [route, mem_chainSeg, mem_laneSeg, wt]

private theorem ld_endQ : D.ld js α .endQ = 6 := by
  simp only [ld, sum_pids, sum_range7]
  simp [route, mem_chainSeg, mem_laneSeg, wt]

private theorem ld_startQ (a : ℕ) (ha : a < 6) : D.ld js α (.startQ a) = 1 := by
  simp only [ld, sum_pids, sum_range7]
  simp [route, mem_chainSeg, mem_laneSeg, wt]
  split_ifs <;> omega

private theorem ld_endP (a : ℕ) (ha : a < 3) : D.ld js α (.endP a) = 1 := by
  simp only [ld, sum_pids, sum_range7]
  simp [route, mem_chainSeg, mem_laneSeg, wt]
  split_ifs <;> omega

private theorem ld_startV (i : ℕ) (hi : i < D.N) : D.ld js α (.startV i) = 2 * D.A i - 1 := by
  simp only [ld, sum_pids, sum_range7]
  simp [route, mem_chainSeg, mem_laneSeg, wt, sum_ite_eq_range, hi]
  have := D.A_ge i
  omega

private theorem ld_endV (i : ℕ) (hi : i < D.N) : D.ld js α (.endV i) = 2 * D.A i - 1 := by
  simp only [ld, sum_pids, sum_range7]
  simp [route, mem_chainSeg, mem_laneSeg, wt, sum_ite_eq_range, hi]
  have := D.A_ge i
  omega

private theorem ld_endU (i : ℕ) (hi : i < D.N) : D.ld js α (.endU i) = 1 := by
  simp only [ld, sum_pids, sum_range7]
  simp [route, mem_chainSeg, mem_laneSeg, wt, sum_ite_eq_range, hi]

private theorem ld_startU (i : ℕ) (hi : i < D.N) : D.ld js α (.startU i) = 1 := by
  simp only [ld, sum_pids, sum_range7]
  simp [route, mem_chainSeg, mem_laneSeg, wt, sum_ite_eq_range, hi]

private theorem ld_split (l : Lab) : D.ld js α l =
    2 * (if l ∈ D.route js α .tau then 1 else 0) +
    ((List.range D.N).map fun i => D.A i * (if l ∈ D.route js α (.vee i) then 1 else 0) +
      (D.A i - 1) * (if l ∈ D.route js α (.nee i) then 1 else 0)).sum +
    ((List.range D.N).map fun i => if l ∈ D.route js α (.you i) then 1 else 0).sum +
    ((List.range 7).map fun a => if l ∈ D.route js α (.tee a) then 1 else 0).sum := by
  simp only [ld, sum_pids, wt, one_mul]

private theorem ld_lane (j i : ℕ) (b : Bool) (q : ℕ) (hj : j < D.R) (hi : i < D.N)
    (hq : q ≤ (D.ps j i b).length) : D.ld js α (.lane j i b q) = D.A i := by
  rw [ld_split]
  have hv : ∀ i', i' ≠ i → Lab.lane j i b q ∉ D.route js α (.vee i') := by
    intro i' h; simp [route, mem_laneSeg, Ne.symm h]
  have hn : ∀ i', i' ≠ i → Lab.lane j i b q ∉ D.route js α (.nee i') := by
    intro i' h; simp [route, mem_laneSeg, Ne.symm h]
  have hu : ∀ i', i' ≠ i → Lab.lane j i b q ∉ D.route js α (.you i') := by
    intro i' h; simp [route, mem_laneSeg, Ne.symm h]
  rw [sum_range_single (x := i) _ (fun i' _ h => by simp [hv i' h, hn i' h]),
    sum_range_single (x := i) _ (fun i' _ h => by simp [hu i' h])]
  simp only [route, List.cons_append, List.nil_append, List.append_assoc, List.mem_cons,
    reduceCtorEq, List.mem_append, List.mem_map, List.mem_range, and_false, exists_const,
    mem_chainSeg, or_self, List.not_mem_nil, ↓reduceIte, mul_zero, hi, List.mem_flatMap,
    mem_laneSeg, Lab.lane.injEq, true_and, ↓existsAndEq, and_true, or_false, hj, false_or,
    mul_ite, mul_one, zero_add, sum_range7, one_ne_zero, Nat.one_le_ofNat, tsub_self, add_zero,
    OfNat.ofNat_ne_zero, Nat.reduceLeDiff, Nat.add_one_sub_one, Std.le_refl, Nat.reduceSub]
  clear hv hn hu
  have := D.A_ge i
  cases h : gam js α j i <;> cases b <;> simp_all <;> omega

private theorem slot_in_lanes {j c k i : ℕ} {β : ℕ → Bool} {sl : ℕ → ℕ → ℕ → ℕ} :
    Lab.slot j c k ∈ (List.range D.R).flatMap (fun j' => D.laneSeg j' i (β j') (sl j')) ↔
      j < D.R ∧ c ∈ D.ps j i (β j) ∧ k = sl j c (D.kpos j c i (β j)) := by
  simp only [List.mem_flatMap, List.mem_range, mem_laneSeg, reduceCtorEq, and_false,
    exists_false, false_or, Lab.slot.injEq]
  constructor
  · rintro ⟨j', hj', c', hc', rfl, rfl, rfl⟩; exact ⟨hj', hc', rfl⟩
  · rintro ⟨hj, hc, rfl⟩; exact ⟨j, hj, c, hc, rfl, rfl, rfl⟩

private theorem slot_vee {j c k i : ℕ} (hj : j < D.R) (hc : c < D.m j) :
    Lab.slot j c k ∈ D.route js α (.vee i) ↔
      ∃ h : k < (D.stage j c).length, (D.stage j c)[k] = (i, !gam js α j i) := by
  simp only [route, List.mem_append, List.mem_singleton, reduceCtorEq, false_or, or_false,
    slot_in_lanes, hj, true_and]
  constructor
  · rintro ⟨h1, rfl⟩
    refine ⟨D.kpos_lt ((D.mem_ps.mp h1).2), ?_⟩
    exact (D.slot_on_lane hc (D.kpos_lt ((D.mem_ps.mp h1).2))).mp ⟨h1, rfl⟩
  · rintro ⟨hk, he⟩; exact (D.slot_on_lane hc hk).mpr he

private theorem slot_nee {j c k i : ℕ} (hj : j < D.R) (hc : c < D.m j) :
    Lab.slot j c k ∈ D.route js α (.nee i) ↔
      ∃ h : k < (D.stage j c).length, (D.stage j c)[k] = (i, gam js α j i) := by
  simp only [route, List.mem_append, List.mem_singleton, reduceCtorEq, false_or, or_false,
    slot_in_lanes, hj, true_and]
  constructor
  · rintro ⟨h1, rfl⟩
    refine ⟨D.kpos_lt ((D.mem_ps.mp h1).2), ?_⟩
    have := (D.slot_on_lane hc (D.kpos_lt ((D.mem_ps.mp h1).2))).mp ⟨h1, rfl⟩
    simpa using this
  · rintro ⟨hk, he⟩
    exact (D.slot_on_lane (β := !gam js α j i) hc hk).mpr (by simpa using he)

private theorem slot_you {j c k i : ℕ} (hj : j < D.R) :
    Lab.slot j c k ∈ D.route js α (.you i) ↔
      c ∈ D.ps j i (!gam js α j i) ∧ k = D.detour js α j c (D.kpos j c i (!gam js α j i)) := by
  simp only [route, List.mem_append, List.mem_singleton, reduceCtorEq, false_or, or_false,
    slot_in_lanes, hj, true_and]

private theorem kstar_spec {c : ℕ} (h : ∃ l ∈ D.stage js c, α l.1 = l.2) :
    D.kstar js α c < (D.stage js c).length ∧
      α ((D.stage js c).getD (D.kstar js α c) (0, false)).1 =
        ((D.stage js c).getD (D.kstar js α c) (0, false)).2 := by
  have hlt : D.kstar js α c < (D.stage js c).length := by
    unfold kstar
    apply List.findIdx_lt_length_of_exists
    obtain ⟨l, hl, he⟩ := h
    exact ⟨l, hl, by simp [he]⟩
  refine ⟨hlt, ?_⟩
  rw [List.getD_eq_getElem _ _ hlt]
  have := List.findIdx_getElem (w := hlt) (p := fun l : ℕ × Bool => α l.1 == l.2)
  exact beq_iff_eq.mp this

private theorem e_cases {c k : ℕ} (hs : D.kstar js α c < 3) (hk : k < 3) :
    (k = D.kstar js α c ∧ k ≠ D.e1 js α c ∧ k ≠ D.e2 js α c) ∨
    (k ≠ D.kstar js α c ∧ k = D.e1 js α c ∧ k ≠ D.e2 js α c) ∨
    (k ≠ D.kstar js α c ∧ k ≠ D.e1 js α c ∧ k = D.e2 js α c) := by
  unfold e1 e2
  split_ifs <;> omega

private theorem slot_heavy {j c k : ℕ} (hj : j < D.R) (hc : c < D.m j) :
    ((List.range D.N).map fun i =>
      D.A i * (if Lab.slot j c k ∈ D.route js α (.vee i) then 1 else 0) +
      (D.A i - 1) * (if Lab.slot j c k ∈ D.route js α (.nee i) then 1 else 0)).sum =
    if k < (D.stage j c).length then
      (if ((D.stage j c).getD k (0, false)).2 = gam js α j ((D.stage j c).getD k (0, false)).1
        then D.A ((D.stage j c).getD k (0, false)).1 - 1
        else D.A ((D.stage j c).getD k (0, false)).1)
    else 0 := by
  by_cases hk : k < (D.stage j c).length
  · obtain ⟨i0, b0, he⟩ : ∃ i0 b0, (D.stage j c)[k] = (i0, b0) := ⟨_, _, rfl⟩
    have hi0 : i0 < D.N := by
      have := D.stage_var_lt (he ▸ List.getElem_mem hk)
      simpa using this
    rw [List.getD_eq_getElem _ _ hk, he]
    simp only [hk, ↓reduceIte]
    rw [sum_range_single (x := i0) _ (fun i _ hi => by
      simp [D.slot_vee js α hj hc, D.slot_nee js α hj hc, he, Ne.symm hi])]
    simp only [hi0, ↓reduceIte, D.slot_vee js α hj hc, D.slot_nee js α hj hc, he, hk,
      exists_true_left, Prod.mk.injEq, true_and]
    cases b0 <;> cases gam js α j i0 <;> simp
  · rw [sum_range_zero]
    · simp [hk]
    · intro i _
      simp [D.slot_vee js α hj hc, D.slot_nee js α hj hc, hk]

private theorem slot_you_ne {j c k : ℕ} (hj : j < D.R) (hc : c < D.m j) (hjs : j ≠ js) :
    ((List.range D.N).map fun i => if Lab.slot j c k ∈ D.route js α (.you i) then 1 else 0).sum =
    if k < (D.stage j c).length ∧ ((D.stage j c).getD k (0, false)).2 = false then 1 else 0 := by
  have hd (x : ℕ) : D.detour js α j c x = x := by simp [detour, hjs]
  have hg (i : ℕ) : gam js α j i = false := by simp [gam, hjs]
  have key (i : ℕ) : Lab.slot j c k ∈ D.route js α (.you i) ↔
      ∃ h : k < (D.stage j c).length, (D.stage j c)[k] = (i, false) := by
    rw [D.slot_you js α hj, hd, hg]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨D.kpos_lt ((D.mem_ps.mp h1).2),
        (D.slot_on_lane hc (D.kpos_lt ((D.mem_ps.mp h1).2))).mp ⟨h1, rfl⟩⟩
    · rintro ⟨hk, he⟩; exact (D.slot_on_lane (β := true) hc hk).mpr he
  by_cases hk : k < (D.stage j c).length
  · obtain ⟨i0, b0, he⟩ : ∃ i0 b0, (D.stage j c)[k] = (i0, b0) := ⟨_, _, rfl⟩
    have hi0 : i0 < D.N := by
      have := D.stage_var_lt (he ▸ List.getElem_mem hk)
      simpa using this
    rw [sum_range_single (x := i0) _ (fun i _ hi => by simp [key, he, Ne.symm hi])]
    simp [key, he, hk, hi0]
  · rw [sum_range_zero]
    · simp [hk]
    · intro i _; simp [key, hk]

private theorem slot_you_eq {c k : ℕ} (hj : js < D.R) (hc : c < D.m js)
    (hs : D.kstar js α c < (D.stage js c).length ∧
      α ((D.stage js c).getD (D.kstar js α c) (0, false)).1 =
        ((D.stage js c).getD (D.kstar js α c) (0, false)).2) :
    ((List.range D.N).map fun i => if Lab.slot js c k ∈ D.route js α (.you i) then 1 else 0).sum =
    (if k = D.e2 js α c then 1 else 0) +
    (if k < (D.stage js c).length ∧ k ≠ D.kstar js α c ∧
      ((D.stage js c).getD k (0, false)).2 = α ((D.stage js c).getD k (0, false)).1
      then 1 else 0) := by
  set st := D.stage js c with hst
  set ks := D.kstar js α c with hks
  obtain ⟨is, bs, hes⟩ : ∃ is bs, st[ks]'hs.1 = (is, bs) := ⟨_, _, rfl⟩
  have hsat : α is = bs := by
    have := hs.2; rw [List.getD_eq_getElem _ _ hs.1, hes] at this; exact this
  have his : is < D.N := by
    have := D.stage_var_lt (hes ▸ List.getElem_mem hs.1); simpa using this
  have hgam (i : ℕ) : gam js α js i = α i := by simp [gam]
  -- membership of `(i, α i)` and its position
  have hidx (i : ℕ) (hm : (i, α i) ∈ st) : st.idxOf (i, α i) = ks ↔ i = is := by
    constructor
    · intro h
      have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
      simp only [h] at this
      rw [hes] at this
      exact (Prod.mk.inj this).1.symm
    · rintro rfl
      rw [hsat, ← hes]
      exact List.Nodup.idxOf_getElem (D.stage_nodup js c) ks hs.1
  have mem_iff (i : ℕ) : Lab.slot js c k ∈ D.route js α (.you i) ↔
      (i, α i) ∈ st ∧ k = (if st.idxOf (i, α i) = ks then D.e2 js α c else st.idxOf (i, α i)) := by
    rw [D.slot_you js α hj, hgam, D.mem_ps]
    simp [hc, detour, kpos, hst, hks]
  have claim (i : ℕ) : ((i, α i) ∈ st ∧
      k = (if st.idxOf (i, α i) = ks then D.e2 js α c else st.idxOf (i, α i))) ↔
      ((i = is ∧ k = D.e2 js α c) ∨ (∃ h : k < st.length, st[k] = (i, α i) ∧ k ≠ ks)) := by
    constructor
    · rintro ⟨hm, hk⟩
      split_ifs at hk with h1
      · exact Or.inl ⟨(hidx i hm).mp h1, hk⟩
      · subst hk
        exact Or.inr ⟨List.idxOf_lt_length_of_mem hm,
          List.getElem_idxOf (List.idxOf_lt_length_of_mem hm), h1⟩
    · rintro (⟨rfl, rfl⟩ | ⟨h, he, hne⟩)
      · have hm : (i, α i) ∈ st := by rw [hsat, ← hes]; exact List.getElem_mem hs.1
        exact ⟨hm, by rw [ite_eq_left ((hidx i hm).mpr rfl)]⟩
      · have hm : (i, α i) ∈ st := he ▸ List.getElem_mem h
        have hix : st.idxOf (i, α i) = k := by
          rw [← he]; exact List.Nodup.idxOf_getElem (D.stage_nodup js c) k h
        exact ⟨hm, by rw [hix, ite_eq_right hne]⟩
  have disj (i : ℕ) : ¬ ((i = is ∧ k = D.e2 js α c) ∧
      (∃ h : k < st.length, st[k] = (i, α i) ∧ k ≠ ks)) := by
    rintro ⟨⟨rfl, rfl⟩, h, he, hne⟩
    have h1 : st.idxOf (i, α i) = ks := (hidx i (he ▸ List.getElem_mem h)).mpr rfl
    have := List.Nodup.idxOf_getElem (D.stage_nodup js c) _ h
    rw [he, h1] at this; exact hne this.symm
  have key (i : ℕ) : (if Lab.slot js c k ∈ D.route js α (.you i) then 1 else 0) =
      (if i = is ∧ k = D.e2 js α c then 1 else 0) +
      (if ∃ h : k < st.length, st[k] = (i, α i) ∧ k ≠ ks then 1 else 0) := by
    have h := (mem_iff i).trans (claim i)
    have hd := disj i
    by_cases hm : Lab.slot js c k ∈ D.route js α (.you i)
    · rw [ite_eq_left hm]
      rcases h.mp hm with hb | hb
      · rw [ite_eq_left hb, ite_eq_right (fun hb' => hd ⟨hb, hb'⟩)]
      · rw [ite_eq_right (fun hb' => hd ⟨hb', hb⟩), ite_eq_left hb]
    · rw [ite_eq_right hm, ite_eq_right (fun hb => hm (h.mpr (Or.inl hb))),
        ite_eq_right (fun hb => hm (h.mpr (Or.inr hb)))]
  simp only [key, List.sum_map_add]
  congr 1
  · rw [sum_range_single (x := is) _ (fun i _ hi => by simp [hi])]
    simp [his]
  · by_cases hk : k < st.length
    · obtain ⟨i0, b0, he⟩ : ∃ i0 b0, st[k] = (i0, b0) := ⟨_, _, rfl⟩
      have hi0 : i0 < D.N := by
        have := D.stage_var_lt (he ▸ List.getElem_mem hk); simpa using this
      rw [sum_range_single (x := i0) _ (fun i _ hi => by simp [he, Ne.symm hi])]
      simp only [hi0, ↓reduceIte, List.getD_eq_getElem _ _ hk, he, hk, exists_true_left,
        Prod.mk.injEq, true_and]
      by_cases h1 : b0 = α i0 <;> by_cases h2 : k = ks <;> simp [h1, h2]
    · rw [sum_range_zero _ (fun i _ => by simp [hk])]
      simp [hk]

private theorem ld_slot (j c k : ℕ) (hj : j < D.R) (hc : c < D.m j) (hk : k < 3) (hjs : js < D.R)
    (hα : ∀ c < D.m js, ∃ l ∈ D.stage js c, α l.1 = l.2) :
    D.ld js α (.slot j c k) = D.fl (.slot j c k) := by
  rw [ld_split, D.slot_heavy js α hj hc]
  have htau : Lab.slot j c k ∈ D.route js α .tau ↔ j = js ∧ k = D.kstar js α c := by
    simp only [route, List.mem_append, List.mem_singleton, reduceCtorEq, false_or, or_false,
      List.mem_map, List.mem_range, mem_chainSeg, Lab.slot.injEq, exists_false, and_false]
    constructor
    · rintro ⟨c', _, rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨c, hc, rfl, rfl, rfl⟩
  have htee : ((List.range 7).map fun a =>
      if Lab.slot j c k ∈ D.route js α (.tee a) then 1 else 0).sum =
      (if j = js ∧ k = D.e1 js α c then 1 else 0) + (if js < j then 1 else 0) +
      (if j < js then 1 else 0) := by
    simp only [sum_range7]
    have ex (s n : ℕ) (Q : Prop) : (∃ d < n, c < D.m (s + d) ∧ j = s + d ∧ Q) ↔
        s ≤ j ∧ j < s + n ∧ c < D.m j ∧ Q := exists_add_eq_and3 (P := fun x => c < D.m x)
    have ex2 (n : ℕ) (Q : Prop) : (∃ d < n, c < D.m d ∧ j = d ∧ Q) ↔ j < n ∧ c < D.m j ∧ Q :=
      ⟨fun ⟨d, hd, h, he, hq⟩ => ⟨he ▸ hd, he ▸ h, hq⟩, fun ⟨h1, h2, h3⟩ => ⟨j, h1, h2, rfl, h3⟩⟩
    simp only [route, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc,
      List.mem_cons, reduceCtorEq, List.mem_append, List.mem_map, List.mem_range, and_false,
      exists_const, mem_chainSeg, Lab.slot.injEq, ↓existsAndEq, true_and, false_or,
      List.not_mem_nil, or_self, or_false, one_ne_zero, Nat.one_le_ofNat, tsub_self,
      List.mem_flatMap, ex, hc, OfNat.ofNat_ne_zero, Nat.reduceLeDiff, Nat.add_one_sub_one,
      Std.le_refl, ex2, Nat.reduceSub]
    rcases lt_trichotomy j js with h | rfl | h
    · simp [h, Nat.ne_of_lt h, Nat.not_lt_of_gt h]
      split_ifs <;> omega
    · simp [hc]
    · simp [h, Nat.ne_of_gt h, Nat.not_lt_of_gt h]
      split_ifs <;> omega
  rw [htee]
  simp only [fl]
  have hA (i : ℕ) := D.A_ge i
  by_cases hjj : j = js
  · subst hjj
    have hs := D.kstar_spec j α (hα c hc)
    have hks3 : D.kstar j α c < 3 := lt_of_lt_of_le hs.1 (D.stage_length j c)
    rw [D.slot_you_eq j α hj hc hs]
    simp only [htau, true_and, gam, ↓reduceIte, lt_irrefl]
    have e1k : D.e1 j α c ≠ D.kstar j α c := by unfold e1; split_ifs <;> omega
    have e2k : D.e2 j α c ≠ D.kstar j α c := by unfold e2; split_ifs <;> omega
    have e12 : D.e1 j α c ≠ D.e2 j α c := by unfold e1 e2; split_ifs <;> omega
    rcases D.e_cases j α hks3 hk with ⟨h1, -, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3⟩
    · subst h1
      have := hs.2
      simp only [hs.1, ↓reduceIte, this, ne_eq, not_true_eq_false, and_false, false_and,
        Ne.symm e1k, Ne.symm e2k]
      have := hA ((D.stage j c).getD (D.kstar j α c) (0, false)).1
      omega
    all_goals
      first | subst h2 | subst h3
    · have hAk := hA ((D.stage j c).getD (D.e1 j α c) (0, false)).1
      by_cases hkl : D.e1 j α c < (D.stage j c).length <;>
        by_cases hb : ((D.stage j c).getD (D.e1 j α c) (0, false)).2 =
          α ((D.stage j c).getD (D.e1 j α c) (0, false)).1 <;>
      simp only [hkl, hb, e1k, e12, ↓reduceIte, ne_eq, not_false_eq_true,
        and_false, and_true, and_self] <;> omega
    · have hAk := hA ((D.stage j c).getD (D.e2 j α c) (0, false)).1
      by_cases hkl : D.e2 j α c < (D.stage j c).length <;>
        by_cases hb : ((D.stage j c).getD (D.e2 j α c) (0, false)).2 =
          α ((D.stage j c).getD (D.e2 j α c) (0, false)).1 <;>
      simp only [hkl, hb, e2k, Ne.symm e12, ↓reduceIte, ne_eq, not_false_eq_true,
        and_false, and_true, and_self] <;> omega
  · rw [D.slot_you_ne js α hj hc hjj]
    simp only [htau, hjj, false_and, ↓reduceIte, gam]
    have hAk := hA ((D.stage j c).getD k (0, false)).1
    rcases Nat.lt_or_gt_of_ne hjj with h | h <;>
    by_cases hkl : k < (D.stage j c).length <;>
      by_cases hb : ((D.stage j c).getD k (0, false)).2 = false <;>
    simp only [h, Nat.not_lt_of_gt h, hkl, hb, ↓reduceIte, and_true, and_false,
      Bool.true_eq_false] <;> omega

end Routes

end Data

end OrComp

namespace OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork

namespace Data

variable (D : Data)

section Routes

variable (js : ℕ) (α : ℕ → Bool)

private theorem valid_chainSeg {j : ℕ} {ch : ℕ → ℕ} (hj : j < D.R) (hch : ∀ c < D.m j, ch c < 3)
    {l : Lab} (hl : l ∈ D.chainSeg j ch) : D.ValidLab l := by
  rcases D.mem_chainSeg.mp hl with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · exact ⟨hj, hc⟩
  · exact ⟨hj, hc, hch c hc⟩

private theorem valid_laneSeg {j i : ℕ} {b : Bool} {sl : ℕ → ℕ → ℕ} (hj : j < D.R) (hi : i < D.N)
    (hsl : ∀ c, ∀ k < 3, sl c k < 3) {l : Lab} (hl : l ∈ D.laneSeg j i b sl) : D.ValidLab l := by
  rcases D.mem_laneSeg.mp hl with ⟨q, hq, rfl⟩ | ⟨c, hc, rfl⟩
  · exact ⟨hj, hi, hq⟩
  · refine ⟨hj, D.ps_lt hc, hsl _ _ ?_⟩
    exact lt_of_lt_of_le (D.kpos_lt (D.mem_ps.mp hc).2) (D.stage_length j c)

private theorem kstar_lt3 (hα : ∀ c < D.m js, ∃ l ∈ D.stage js c, α l.1 = l.2) :
    ∀ c < D.m js, D.kstar js α c < 3 := fun c hc =>
  lt_of_lt_of_le (D.kstar_spec js α (hα c hc)).1 (D.stage_length js c)

private theorem valid_route (hjs : js < D.R) (hα : ∀ c < D.m js, ∃ l ∈ D.stage js c, α l.1 = l.2)
    {p : PId} (hp : p ∈ D.pids) {l : Lab} (hl : l ∈ D.route js α p) : D.ValidLab l := by
  have hks := D.kstar_lt3 js α hα
  have he1 : ∀ c, D.e1 js α c < 3 := fun c => by unfold e1; split_ifs <;> omega
  have hdet : ∀ j c, ∀ k < 3, D.detour js α j c k < 3 := fun j c k hk => by
    unfold detour e2; split_ifs <;> omega
  simp only [pids, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hp
  rcases hp with ((rfl | ⟨i, hi, rfl | rfl⟩) | ⟨i, hi, rfl⟩) | ⟨a, ha, rfl⟩
  · simp only [route, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hl
    rcases hl with (((rfl | ⟨j, hj, rfl⟩) | hl) | ⟨d, hd, rfl⟩) | rfl
    · trivial
    · exact (show j < D.R by omega)
    · exact D.valid_chainSeg hjs hks hl
    · exact (show js + 1 + d < D.R by omega)
    · trivial
  · simp only [route, List.mem_append, List.mem_singleton, List.mem_flatMap,
      List.mem_range] at hl
    rcases hl with (rfl | ⟨j, hj, hl⟩) | rfl
    · exact hi
    · exact D.valid_laneSeg hj hi (fun _ k hk => hk) hl
    · exact hi
  · simp only [route, List.mem_append, List.mem_singleton, List.mem_flatMap,
      List.mem_range] at hl
    rcases hl with (rfl | ⟨j, hj, hl⟩) | rfl
    · exact hi
    · exact D.valid_laneSeg hj hi (fun _ k hk => hk) hl
    · exact hi
  · simp only [route, List.mem_append, List.mem_singleton, List.mem_flatMap,
      List.mem_range] at hl
    rcases hl with (rfl | ⟨j, hj, hl⟩) | rfl
    · exact hi
    · exact D.valid_laneSeg hj hi (hdet j) hl
    · exact hi
  · simp only [route] at hl
    split_ifs at hl with h0 h3
    · simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hl
      rcases hl with (((rfl | ⟨j, hj, rfl⟩) | hl) | ⟨d, hd, rfl⟩) | rfl
      · trivial
      · exact (show j < D.R by omega)
      · exact D.valid_chainSeg hjs (fun c _ => he1 c) hl
      · exact (show js + 1 + d < D.R by omega)
      · trivial
    · simp only [List.mem_append, List.mem_map, List.mem_range,
        List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with (((rfl | ⟨j, hj, rfl⟩) | ⟨d, hd, rfl | hl⟩)) | rfl
      · exact (show a - 1 < 6 by omega)
      · exact (show j < D.R by omega)
      · exact (show js + 1 + d < D.R by omega)
      · exact D.valid_chainSeg (show js + 1 + d < D.R by omega) (fun _ _ => by omega) hl
      · trivial
    · simp only [List.mem_append, List.mem_map, List.mem_range,
        List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with (((rfl | ⟨j, hj, rfl | hl⟩) | rfl) | ⟨d, hd, rfl⟩) | rfl
      · exact (show a - 1 < 6 by omega)
      · exact (show j < D.R by omega)
      · exact D.valid_chainSeg (show j < D.R by omega) (fun _ _ => by omega) hl
      · exact hjs
      · exact (show js + d < D.R by omega)
      · exact (show a - 4 < 3 by omega)

private theorem ld_eq_fl (hjs : js < D.R) (hα : ∀ c < D.m js, ∃ l ∈ D.stage js c, α l.1 = l.2)
    {l : Lab} (hl : D.ValidLab l) : D.ld js α l = D.fl l := by
  cases l with
  | startP => exact D.ld_startP js α
  | startQ a => exact D.ld_startQ js α a hl
  | startV i => exact D.ld_startV js α i hl
  | startU i => exact D.ld_startU js α i hl
  | pre j => exact D.ld_pre js α j hl
  | post j => exact D.ld_post js α j hl
  | ret j => exact D.ld_ret js α j hl
  | conn j c => exact D.ld_conn js α j c hl.1 hl.2
  | slot j c k => exact D.ld_slot js α j c k hl.1 hl.2.1 hl.2.2 hjs hα
  | lane j i b q => exact D.ld_lane js α j i b q hl.1 hl.2.1 hl.2.2
  | endQ => exact D.ld_endQ js α
  | endP a => exact D.ld_endP js α a hl
  | endV i => exact D.ld_endV js α i hl
  | endU i => exact D.ld_endU js α i hl

end Routes

private theorem sum_fin_wts (g : PId → ℕ) (F : Fin D.wts.length → ℕ)
    (hF : ∀ x : Fin D.wts.length, F x =
      D.wt (D.pids[x.1]'(by simpa [wts] using x.2)) * g (D.pids[x.1]'(by simpa [wts] using x.2))) :
    ∑ x, F x = (D.pids.map fun p => D.wt p * g p).sum := by
  rw [Finset.sum_congr rfl (fun x _ => hF x)]
  have hl : D.wts.length = D.pids.length := by simp [wts]
  rw [← Fin.sum_univ_fun_getElem D.pids (fun p => D.wt p * g p)]
  exact Fintype.sum_equiv (finCongr hl) _ _ (fun x => rfl)

/-- Completeness of the composition: a satisfiable region gives a yes-instance. -/
private theorem complete {j : ℕ} (hj : j < D.R) (h : D.RegionSat j) :
    weightSetKfrParam D.inst (3 * D.N + 8) = true := by
  obtain ⟨α, hα⟩ := h
  have hl : D.wts.length = D.pids.length := by simp [wts]
  let pid (x : Fin D.wts.length) : PId := D.pids[x.1]'(hl ▸ x.2)
  have hpid (x : Fin D.wts.length) : pid x ∈ D.pids := List.getElem_mem _
  have hmem (x : Fin D.wts.length) : ∀ l ∈ D.route j α (pid x), l ∈ D.labs := fun l h' =>
    (D.mem_labs l).mpr (D.valid_route j α hj hα (hpid x) h')
  have hwalk (x : Fin D.wts.length) : IsArcWalk (arcTail D.arcs) (arcHead D.arcs) 0
      (Vert.snk.id D) ((D.route j α (pid x)).map D.idx) := by
    rw [isArcWalk_map]
    have hw := isArcWalk_comp (Vert.id D) (D.walk_route j α hj (pid x))
    refine (isArcWalk_congr fun l h' => ?_).mp hw
    rw [D.arcTail_eq, D.arcHead_eq, D.lab_idx (hmem x l h')]
    exact ⟨rfl, rfl⟩
  have hnodup (x : Fin D.wts.length) : (D.route j α (pid x)).Nodup := by
    have hr : ∀ e : Fin D.arcs.length, (fun v : ℕ => v) (arcTail D.arcs e) <
        (fun v : ℕ => v) (arcHead D.arcs e) := fun e => by
      rw [D.arcTail_eq, D.arcHead_eq]
      exact D.id_lt ((D.mem_labs _).mp (D.lab_mem e))
    exact (IsArcWalk.nodup_of_rank (fun v : ℕ => v) hr (hwalk x)).of_map _
  refine (D.kfr_iff).mpr ⟨fun x => (D.route j α (pid x)).map D.idx, hwalk, fun e => ?_⟩
  have hv := (D.mem_labs _).mp (D.lab_mem e)
  rw [← D.ld_eq_fl j α hj hα hv]
  symm
  refine D.sum_fin_wts (fun p => if D.lab e ∈ D.route j α p then 1 else 0) _ (fun x => ?_)
  rw [D.count_map_idx (hmem x) e]
  have hw : D.wts.get x = D.wt (pid x) := by
    rw [List.get_eq_getElem]; simp [wts, pid]
  rw [hw]
  congr 1
  split_ifs with h'
  · exact List.count_eq_one_of_mem (hnodup x) h'
  · exact List.count_eq_zero_of_not_mem h'

end Data

end OrComp

namespace OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork

/-! ## General walk and sum lemmas -/

private theorem sndSucc {V E : Type*} {tail head : E → V} {o d : V} {L : List E}
    (hw : IsArcWalk tail head o d L) {a : E} (ha : a ∈ L) (hd : head a ≠ d) :
    ∃ a' ∈ L, tail a' = head a := by
  induction L generalizing o with
  | nil => simp at ha
  | cons x L ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · cases L with
      | nil => exact absurd (arcWalk_single_head hw) hd
      | cons y L' =>
        exact ⟨y, by simp, (walk_tail hw).2.1 y (by simp)⟩
    · obtain ⟨a', h1, h2⟩ := ih (walk_tail hw) ha'
      exact ⟨a', List.mem_cons_of_mem _ h1, h2⟩

private theorem sndFirst {V E : Type*} {tail head : E → V} {o d : V} {L : List E}
    (hw : IsArcWalk tail head o d L) (hne : o ≠ d) : ∃ a ∈ L, tail a = o := by
  cases L with
  | nil => exact absurd (hw.1 rfl) hne
  | cons a L => exact ⟨a, by simp, arcWalk_tail_head hw⟩

private theorem sndListRange (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private theorem sndSumGetD {α : Type*} (F : α → ℕ) (d : α) (L : List α) :
    ∑ j ∈ Finset.range L.length, F (L.getD j d) = (L.map F).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih, Nat.add_comm]

private theorem sndPowBound (a : ℕ → ℕ) (n : ℕ) (ha : ∀ i < n, a i ≤ 2) :
    ∑ i ∈ Finset.range n, a i * 3 ^ i < 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih fun i hi => ha i (by omega)
    have h2 : a n * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (ha n (by omega))
    omega

private theorem sndDigits (a b : ℕ → ℕ) (n : ℕ) (ha : ∀ i < n, a i ≤ 2) (hb : ∀ i < n, b i ≤ 2)
    (h : ∑ i ∈ Finset.range n, a i * 3 ^ i = ∑ i ∈ Finset.range n, b i * 3 ^ i) :
    ∀ i < n, a i = b i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
    have hA := sndPowBound a n fun i hi => ha i (by omega)
    have hB := sndPowBound b n fun i hi => hb i (by omega)
    have hp : 0 < 3 ^ n := Nat.pow_pos (by omega)
    have hn : a n = b n := by
      have e1 : (∑ i ∈ Finset.range n, a i * 3 ^ i + a n * 3 ^ n) / 3 ^ n = a n := by
        rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hA, Nat.zero_add]
      have e2 : (∑ i ∈ Finset.range n, b i * 3 ^ i + b n * 3 ^ n) / 3 ^ n = b n := by
        rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hB, Nat.zero_add]
      rw [← e1, ← e2, h]
    rw [hn] at h
    have h' := Nat.add_right_cancel h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega)) h' i hi
    · exact hn

namespace Data

variable (D : Data)

/-! ## Label walks, ranks and cuts -/

private def sndT (l : Lab) : ℕ := if l ∈ D.labs then (D.tl l).id D else 0

private def sndH (l : Lab) : ℕ := if l ∈ D.labs then (D.hd l).id D else 1

private theorem sndT_lt (l : Lab) : D.sndT l < D.sndH l := by
  unfold sndT sndH
  split
  · rename_i h; exact D.id_lt ((D.mem_labs l).mp h)
  · omega

private theorem sndIdWalk {L : List Lab} (hw : IsArcWalk D.tl D.hd .src .snk L)
    (hL : ∀ l ∈ L, l ∈ D.labs) : IsArcWalk D.sndT D.sndH 0 (Vert.snk.id D) L := by
  have h := isArcWalk_comp (fun v => v.id D) hw
  refine (isArcWalk_congr fun x hx => ?_).mp h
  simp [sndT, sndH, hL x hx]

private theorem sndNodup {L : List Lab} (hw : IsArcWalk D.tl D.hd .src .snk L)
    (hL : ∀ l ∈ L, l ∈ D.labs) : L.Nodup :=
  (D.sndIdWalk hw hL).nodup_of_rank (fun v => v) D.sndT_lt

/-- The label `l` crosses the cut at `κ`. -/
private def sndCr (κ : ℕ) (l : Lab) : Prop := (D.tl l).id D < κ ∧ κ ≤ (D.hd l).id D

private instance (κ : ℕ) (l : Lab) : Decidable (D.sndCr κ l) := by unfold sndCr; infer_instance

private theorem sndCross {κ : ℕ} (h0 : 0 < κ) (h1 : κ ≤ Vert.snk.id D) {L : List Lab}
    (hw : IsArcWalk D.tl D.hd .src .snk L) (hL : ∀ l ∈ L, l ∈ D.labs) :
    L.countP (fun l => decide (D.sndCr κ l)) = 1 := by
  have h := countP_cross_eq_one (ord := fun v => v) D.sndT_lt (D.sndIdWalk hw hL) h0 h1
  rw [← h]
  refine List.countP_congr fun x hx => ?_
  simp [sndCr, sndT, sndH, hL x hx]

/-- Valid labels crossing the cut at `κ`. -/
private def sndC (κ : ℕ) : Finset Lab := D.labs.toFinset.filter fun l => D.sndCr κ l

private theorem sndSumC {κ : ℕ} (h0 : 0 < κ) (h1 : κ ≤ Vert.snk.id D) {L : List Lab}
    (hw : IsArcWalk D.tl D.hd .src .snk L) (hL : ∀ l ∈ L, l ∈ D.labs) :
    ∑ x ∈ D.sndC κ, (if x ∈ L then 1 else 0) = 1 := by
  rw [Finset.sum_boole, Nat.cast_id]
  have he : (D.sndC κ).filter (fun x => x ∈ L) = L.toFinset.filter fun l => D.sndCr κ l := by
    ext x
    simp only [sndC, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨⟨hL x h', h⟩, h'⟩
  rw [he, List.Nodup.card_eq_countP (D.sndNodup hw hL)]
  have := D.sndCross h0 h1 hw hL
  rw [← this]

private theorem sndCr_self {l : Lab} (hl : l ∈ D.labs) :
    0 < (D.hd l).id D ∧ (D.hd l).id D ≤ Vert.snk.id D ∧ l ∈ D.sndC ((D.hd l).id D) := by
  have hv := (D.mem_labs l).mp hl
  have h := D.id_lt hv
  refine ⟨by omega, ?_, ?_⟩
  · by_cases hs : D.hd l = .snk
    · rw [hs]
    · exact (D.id_lt_snk (D.valid_hd hv) hs).le
  · simp only [sndC, Finset.mem_filter, List.mem_toFinset]
    exact ⟨hl, h, le_rfl⟩

end Data

end OrComp

namespace OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork

namespace Data

variable (D : Data)

/-! ## Stages -/

private theorem sndStage_prop (j c : ℕ) : (D.stage j c).Nodup ∧ ((D.stage j c).map Prod.fst).Nodup ∧
    (D.stage j c).length ≤ 3 ∧ ∀ l ∈ D.stage j c, l.1 < D.N := by
  unfold stage clean
  split
  · rename_i h
    simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨List.nodup_dedup _, h.1.1, h.1.2, fun l hl => h.2 l (List.mem_dedup.mp hl)⟩
  · simp

private theorem sndStageVar {j c i : ℕ} {x y : Bool} (hx : (i, x) ∈ D.stage j c)
    (hy : (i, y) ∈ D.stage j c) : x = y := by
  have := List.inj_on_of_nodup_map (D.sndStage_prop j c).2.1 hx hy rfl
  simpa using this

private theorem sndGetD_mem {j c k : ℕ} (hk : k < (D.stage j c).length) :
    (D.stage j c).getD k (0, false) ∈ D.stage j c := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

private theorem sndGetD_lt {j c k : ℕ} (hk : k < (D.stage j c).length) :
    ((D.stage j c).getD k (0, false)).1 < D.N :=
  (D.sndStage_prop j c).2.2.2 _ (D.sndGetD_mem hk)

private theorem sndKpos {j c k i : ℕ} {b : Bool} (hk : k < (D.stage j c).length)
    (h : (D.stage j c).getD k (0, false) = (i, !b)) : D.kpos j c i b = k := by
  unfold kpos
  rw [← h, List.getD_eq_getElem _ _ hk]
  exact List.Nodup.idxOf_getElem (D.sndStage_prop j c).1 _ _

private theorem sndKpos_lt {j c i : ℕ} {b : Bool} (h : (i, !b) ∈ D.stage j c) :
    D.kpos j c i b < (D.stage j c).length :=
  List.idxOf_lt_length_of_mem h

/-- If stage `c` contains the literal with variable `i` that sits at slot `k`, it is
`(i, !b)` whenever `c` is on lane `(i, b)`. -/
private theorem sndSlotLit {j c k i : ℕ} {b : Bool} (hk : k < (D.stage j c).length)
    (hv : ((D.stage j c).getD k (0, false)).1 = i) (hc : (i, !b) ∈ D.stage j c) :
    (D.stage j c).getD k (0, false) = (i, !b) := by
  have hm := D.sndGetD_mem hk
  have e : (D.stage j c).getD k (0, false) = (i, ((D.stage j c).getD k (0, false)).2) :=
    Prod.ext hv rfl
  rw [e] at hm ⊢
  rw [D.sndStageVar hm hc]

/-! ## Tokens -/

private def sndTok (l : Lab) (i : ℕ) (β : Bool) : Bool :=
  match l with
  | .startV i' | .endV i' => decide (i' = i)
  | .lane _ i' b _ => decide (i' = i ∧ b = β)
  | .slot j c k =>
      decide (k < (D.stage j c).length ∧ (D.stage j c).getD k (0, false) = (i, !β))
  | _ => false

private def sndDig (l : Lab) (i : ℕ) : ℕ :=
  (if D.sndTok l i true then 1 else 0) + (if D.sndTok l i false then 1 else 0)

private theorem sndDig_le (l : Lab) (i : ℕ) : D.sndDig l i ≤ 2 := by
  unfold sndDig; split <;> split <;> omega

/-- The walk of variable `i` along lane `β` in every region. -/
private def sndW (i : ℕ) (β : Bool) : List Lab :=
  [.startV i] ++ (List.range D.R).flatMap (fun j => D.laneSeg j i β fun _ k => k) ++ [.endV i]

private theorem sndW_walk (i : ℕ) (β : Bool) : IsArcWalk D.tl D.hd .src .snk (D.sndW i β) := by
  have lanes : IsArcWalk D.tl D.hd (.B 0 i) (.B D.R i)
      ((List.range D.R).flatMap fun j => D.laneSeg j i β fun _ k => k) :=
    walk_flatMap_range (v := fun j => Vert.B j i) D.R fun j _ => D.walk_laneSeg j i _ _
  exact walk_append_mk (walk_append_mk (walk_singleton rfl rfl) lanes) (walk_singleton rfl rfl)

private theorem sndW_valid {i : ℕ} (hi : i < D.N) (β : Bool) : ∀ l ∈ D.sndW i β, l ∈ D.labs := by
  intro l hl
  rw [D.mem_labs]
  simp only [sndW, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range] at hl
  rcases hl with (rfl | ⟨j, hj, hl⟩) | rfl
  · exact hi
  · rcases D.mem_laneSeg.mp hl with ⟨q, hq, rfl⟩ | ⟨c, hc, rfl⟩
    · exact ⟨hj, hi, hq⟩
    · have h2 := (D.mem_ps.mp hc)
      have := D.sndKpos_lt h2.2
      have := (D.sndStage_prop j c).2.2.1
      exact ⟨hj, h2.1, by omega⟩
  · exact hi

private theorem sndTok_mem {l : Lab} (hl : D.ValidLab l) {i : ℕ} {β : Bool}
    (h : D.sndTok l i β = true) : l ∈ D.sndW i β := by
  cases l with
  | startV i' =>
    simp only [sndTok, decide_eq_true_eq] at h; subst h; simp [sndW]
  | endV i' =>
    simp only [sndTok, decide_eq_true_eq] at h; subst h; simp [sndW]
  | lane j i' b q =>
    simp only [sndTok, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [ValidLab] at hl
    simp only [sndW, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inr ⟨j, hl.1, D.mem_laneSeg.mpr (Or.inl ⟨q, hl.2.2, rfl⟩)⟩)
  | slot j c k =>
    simp only [sndTok, decide_eq_true_eq] at h
    simp only [ValidLab] at hl
    simp only [sndW, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range]
    refine Or.inl (Or.inr ⟨j, hl.1, D.mem_laneSeg.mpr (Or.inr ⟨c, ?_, ?_⟩)⟩)
    · rw [D.mem_ps]
      refine ⟨hl.2.1, ?_⟩
      rw [← h.2]
      exact D.sndGetD_mem h.1
    · rw [D.sndKpos h.1 h.2]
  | _ => simp [sndTok] at h

/-- Labels with a variable-`i` token. -/
private def sndVarOk (i : ℕ) (l : Lab) : Prop :=
  l = .startV i ∨ l = .endV i ∨ (∃ j b q, l = .lane j i b q) ∨
    (∃ j c k, l = .slot j c k ∧ k < (D.stage j c).length ∧
      ((D.stage j c).getD k (0, false)).1 = i)

private theorem sndVarOk_of {l : Lab} {i : ℕ} (h : 1 ≤ D.sndDig l i) : D.sndVarOk i l := by
  unfold sndDig at h
  have h' : D.sndTok l i true = true ∨ D.sndTok l i false = true := by
    by_contra hc
    simp only [not_or, Bool.not_eq_true] at hc
    simp [hc.1, hc.2] at h
  unfold sndVarOk
  cases l with
  | startV i' => rcases h' with h' | h' <;> simp_all [sndTok]
  | endV i' => rcases h' with h' | h' <;> simp_all [sndTok]
  | lane j i' b q =>
    rcases h' with h' | h' <;> simp only [sndTok, decide_eq_true_eq] at h' <;>
      exact Or.inr (Or.inr (Or.inl ⟨j, b, q, by rw [h'.1]⟩))
  | slot j c k =>
    rcases h' with h' | h' <;> simp only [sndTok, decide_eq_true_eq] at h' <;>
      exact Or.inr (Or.inr (Or.inr ⟨j, c, k, rfl, h'.1, by rw [h'.2]⟩))
  | _ => simp [sndTok] at h'

/-! ## Arcs by tail -/

private theorem sndTlX {l : Lab} {j c : ℕ} (h : D.tl l = .X j c) : ∃ k, l = .slot j c k := by
  cases l with
  | slot j' c' k => simp only [tl, Vert.X.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨k, rfl⟩
  | conn j' c' => simp only [tl] at h; split at h <;> simp at h
  | lane j' i b q => simp only [tl] at h; split at h <;> simp at h
  | _ => simp [tl] at h

private theorem sndTlY {l : Lab} {j c : ℕ} (h : D.tl l = .Y j c) :
    l = .conn j (c + 1) ∨ ∃ i b q, 0 < q ∧ l = .lane j i b q ∧ (D.ps j i b).getD (q - 1) 0 = c := by
  cases l with
  | conn j' c' =>
    simp only [tl] at h
    split at h
    · simp at h
    · simp only [Vert.Y.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      left; congr 1; omega
  | lane j' i b q =>
    simp only [tl] at h
    split at h
    · simp at h
    · simp only [Vert.Y.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      exact Or.inr ⟨i, b, q, by omega, rfl, h2⟩
  | _ => simp [tl] at h

private theorem sndTlB {l : Lab} {j i : ℕ} (h : D.tl l = .B j i) :
    (∃ b, l = .lane j i b 0) ∨ (j = D.R ∧ (l = .endV i ∨ l = .endU i)) := by
  cases l with
  | conn j' c' => simp only [tl] at h; split at h <;> simp at h
  | lane j' i' b q =>
    simp only [tl] at h
    split at h
    · rename_i hq
      simp only [Vert.B.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst hq
      exact Or.inl ⟨b, rfl⟩
    · simp at h
  | endV i' => simp only [tl, Vert.B.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | endU i' => simp only [tl, Vert.B.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | _ => simp [tl] at h

end Data

end OrComp

namespace OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork

private theorem sndSumPairs {α : Type*} (F : α → ℕ) (f g : ℕ → α) (n : ℕ) :
    (((List.range n).flatMap fun i => [f i, g i]).map F).sum =
      ∑ i ∈ Finset.range n, (F (f i) + F (g i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

namespace Data

variable (D : Data)

private theorem sndPids_nodup : D.pids.Nodup := by
  unfold pids
  have hA : ((List.range D.N).flatMap fun i => [PId.vee i, PId.nee i]).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ => by simp, ?_⟩
    refine List.Pairwise.imp_of_mem (fun {a b} _ _ hab => ?_) List.nodup_range
    intro x hx hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> simp_all
  have hC : (List.map PId.you (List.range D.N)).Nodup :=
    List.nodup_range.map fun a b h => by cases h; rfl
  have hD : (List.map PId.tee (List.range 7)).Nodup :=
    List.nodup_range.map fun a b h => by cases h; rfl
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨by simp, hA, ?_⟩, hC, ?_⟩, hD, ?_⟩
  · intro a ha b hb; simp only [List.mem_singleton] at ha; subst ha
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hb
    obtain ⟨_, _, rfl | rfl⟩ := hb <;> simp
  · intro a ha b hb
    simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨_, _, rfl⟩ := hb
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with rfl | ⟨_, _, rfl | rfl⟩ <;> simp
  · intro a ha b hb
    simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨_, _, rfl⟩ := hb
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map, List.mem_range] at ha
    rcases ha with (rfl | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl⟩ <;> simp

private theorem sndVertWalk {L : List Lab} (hL : ∀ l ∈ L, l ∈ D.labs)
    (hw : IsArcWalk (fun l => (D.tl l).id D) (fun l => (D.hd l).id D) 0 (Vert.snk.id D) L) :
    IsArcWalk D.tl D.hd .src .snk L := by
  obtain ⟨h0, h1, h2, h3⟩ := hw
  have hv : ∀ l ∈ L, D.ValidLab l := fun l hl => (D.mem_labs l).mp (hL l hl)
  refine ⟨fun hn => absurd (h0 hn) (by simp only [Vert.id]; omega), fun e he => ?_, ?_,
    fun e he => ?_⟩
  · exact D.id_inj (D.valid_tl (hv e (List.mem_of_mem_head? he))) trivial (h1 e he)
  · exact h2.imp_of_mem_imp fun a b ha hb hab =>
      D.id_inj (D.valid_hd (hv a ha)) (D.valid_tl (hv b hb)) hab
  · exact D.id_inj (D.valid_hd (hv e (List.mem_of_mem_getLast? he))) trivial (h3 e he)

/-- Label walks of the token and heavy paths satisfying the per-arc load bound `≤ D.fl l`. -/
private structure SndSol (D : Data) where
  W : PId → List Lab
  walk : ∀ π ∈ D.pids, IsArcWalk D.tl D.hd .src .snk (W π)
  valid : ∀ π, ∀ l ∈ W π, l ∈ D.labs
  load : ∀ l ∈ D.labs, 2 * (if l ∈ W .tau then 1 else 0) +
    ∑ i ∈ Finset.range D.N, (D.A i * (if l ∈ W (.vee i) then 1 else 0) +
      (D.A i - 1) * (if l ∈ W (.nee i) then 1 else 0)) ≤ D.fl l

private theorem sndSol_exists (h : weightSetKfrParam D.inst (3 * D.N + 8) = true) :
    Nonempty D.SndSol := by
  obtain ⟨p, hwalk, hflow⟩ := D.kfr_iff.mp h
  let pp : ℕ → List Lab := fun j =>
    if hj : j < D.wts.length then (p ⟨j, hj⟩).map D.lab else []
  have hlen : D.wts.length = D.pids.length := List.length_map _
  have hpp_valid : ∀ j, ∀ l ∈ pp j, l ∈ D.labs := by
    intro j l hl
    simp only [pp] at hl
    split at hl
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hl; exact D.lab_mem e
    · simp at hl
  have hpp_walk : ∀ j, j < D.wts.length → IsArcWalk D.tl D.hd .src .snk (pp j) := by
    intro j hj
    simp only [pp, hj, ↓reduceDIte]
    refine D.sndVertWalk (fun l hl => ?_) ?_
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hl; exact D.lab_mem e
    · refine isArcWalk_map.mpr ((isArcWalk_congr fun x _ => ?_).mp (hwalk ⟨j, hj⟩))
      exact ⟨D.arcTail_eq x, D.arcHead_eq x⟩
  have hpp_nodup : ∀ j, (pp j).Nodup := by
    intro j
    by_cases hj : j < D.wts.length
    · exact D.sndNodup (hpp_walk j hj) (hpp_valid j)
    · simp [pp, hj]
  let W : PId → List Lab := fun π => pp (D.pids.idxOf π)
  refine ⟨⟨W, fun π hπ => hpp_walk _ ?_, fun π => hpp_valid _, fun l hl => ?_⟩⟩
  · rw [hlen]; exact List.idxOf_lt_length_of_mem hπ
  have hcount : ∀ π, (W π).count l = if l ∈ W π then 1 else 0 := by
    intro π
    split
    · exact List.count_eq_one_of_mem (hpp_nodup _) ‹_›
    · exact List.count_eq_zero_of_not_mem ‹_›
  have hf := hflow (D.idx l)
  rw [D.lab_idx hl] at hf
  have e1 : ∑ j : Fin D.wts.length, D.wts.get j * (p j).count (D.idx l) =
      ∑ j ∈ Finset.range D.wts.length, D.wts.getD j 0 * (pp j).count l := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => D.wts.getD j 0 * (pp j).count l)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) < D.wts.length := j.2
    simp only [pp, hj, ↓reduceDIte, Fin.eta]
    rw [List.getD_eq_getElem _ _ hj, List.get_eq_getElem]
    congr 1
    rw [← D.count_map_lab (p j) (D.idx l), D.lab_idx hl]
  have e2 : ∑ j ∈ Finset.range D.wts.length, D.wts.getD j 0 * (pp j).count l =
      (D.pids.map fun π => D.wt π * (W π).count l).sum := by
    rw [← sndSumGetD _ .tau, hlen]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : j < D.pids.length := Finset.mem_range.mp hj
    have hw : D.wts.getD j 0 = D.wt (D.pids.getD j .tau) := by
      rw [List.getD_eq_getElem _ _ (hlen ▸ hj), List.getD_eq_getElem _ _ hj]
      simp [wts]
    rw [hw]
    congr 2
    simp only [W]
    rw [List.getD_eq_getElem _ _ hj, List.Nodup.idxOf_getElem D.sndPids_nodup]
  rw [e1, e2] at hf
  rw [hf]
  simp only [pids, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [sndSumPairs]
  simp only [hcount, wt]
  omega

end Data

end OrComp

namespace OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork

namespace Data

variable (D : Data)

/-- Weighted token count of a label. -/
private def sndDd (l : Lab) : ℕ := ∑ i ∈ Finset.range D.N, D.sndDig l i * 3 ^ i

private theorem sndDd_ge {l : Lab} {v : ℕ} (hv : v < D.N) : D.sndDig l v * 3 ^ v ≤ D.sndDd l :=
  Finset.single_le_sum (f := fun i => D.sndDig l i * 3 ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hv)

private theorem sndFl_le {l : Lab} (hl : l ∈ D.labs) : D.fl l ≤ (D.N + 8) * D.sndDd l + 7 := by
  have hv := (D.mem_labs l).mp hl
  cases l with
  | startV i =>
    simp only [ValidLab] at hv
    have h := D.sndDd_ge (l := .startV i) hv
    simp only [sndDig, sndTok, decide_true, ↓reduceIte] at h
    simp only [fl, A]
    have := Nat.mul_le_mul_left (D.N + 8) h
    have e : (D.N + 8) * ((1 + 1) * 3 ^ i) = 2 * ((D.N + 8) * 3 ^ i) := by ring
    omega
  | endV i =>
    simp only [ValidLab] at hv
    have h := D.sndDd_ge (l := .endV i) hv
    simp only [sndDig, sndTok, decide_true, ↓reduceIte] at h
    simp only [fl, A]
    have := Nat.mul_le_mul_left (D.N + 8) h
    have e : (D.N + 8) * ((1 + 1) * 3 ^ i) = 2 * ((D.N + 8) * 3 ^ i) := by ring
    omega
  | lane j i b q =>
    simp only [ValidLab] at hv
    have h := D.sndDd_ge (l := .lane j i b q) hv.2.1
    have h1 : D.sndDig (.lane j i b q) i = 1 := by cases b <;> simp [sndDig, sndTok]
    rw [h1, Nat.one_mul] at h
    simp only [fl, A]
    have := Nat.mul_le_mul_left (D.N + 8) h
    omega
  | slot j c k =>
    simp only [fl]
    split
    · rename_i hk
      have hvN := D.sndGetD_lt hk
      have h := D.sndDd_ge (l := .slot j c k) hvN
      have h1 : D.sndDig (.slot j c k) ((D.stage j c).getD k (0, false)).1 = 1 := by
        simp only [sndDig, sndTok, hk, true_and]
        generalize (D.stage j c).getD k (0, false) = x
        obtain ⟨v, p⟩ := x
        cases p <;> simp
      rw [h1, Nat.one_mul] at h
      simp only [A]
      have := Nat.mul_le_mul_left (D.N + 8) h
      omega
    · omega
  | _ => simp [fl]

namespace SndSol

variable {D : Data} (H : D.SndSol)

/-- Number of heavy paths of variable `i` through `l`. -/
private def cnt (l : Lab) (i : ℕ) : ℕ :=
  (if l ∈ H.W (.vee i) then 1 else 0) + (if l ∈ H.W (.nee i) then 1 else 0)

private def sS (l : Lab) : ℕ := ∑ i ∈ Finset.range D.N, H.cnt l i * 3 ^ i

private theorem cnt_le (l : Lab) (i : ℕ) : H.cnt l i ≤ 2 := by
  unfold cnt; split <;> split <;> omega

private theorem term_eq (i a b : ℕ) (hb : b ≤ 1) :
    (D.N + 8) * ((a + b) * 3 ^ i) = D.A i * a + (D.A i - 1) * b + b := by
  have hA : 1 ≤ D.A i := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have e : (D.N + 8) * ((a + b) * 3 ^ i) = D.A i * a + D.A i * b := by simp only [A]; ring
  rw [e]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · simp
  · simp only [Nat.mul_one]; omega

private theorem sS_mul_le {l : Lab} (hl : l ∈ D.labs) : (D.N + 8) * H.sS l ≤ D.fl l + D.N := by
  have hload := H.load l hl
  have e : (D.N + 8) * H.sS l =
      ∑ i ∈ Finset.range D.N, (D.A i * (if l ∈ H.W (.vee i) then 1 else 0) +
        (D.A i - 1) * (if l ∈ H.W (.nee i) then 1 else 0)) +
      ∑ i ∈ Finset.range D.N, (if l ∈ H.W (.nee i) then 1 else 0) := by
    rw [sS, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact term_eq i _ _ (by split <;> omega)
  have hn : ∑ i ∈ Finset.range D.N, (if l ∈ H.W (.nee i) then 1 else 0) ≤ D.N := by
    have := Finset.sum_le_sum (s := Finset.range D.N)
      (f := fun i => if l ∈ H.W (.nee i) then 1 else 0) (g := fun _ => 1)
      (fun i _ => by split <;> omega)
    simpa using this
  omega

private theorem sS_le {l : Lab} (hl : l ∈ D.labs) : H.sS l ≤ D.sndDd l := by
  have h1 := H.sS_mul_le hl
  have h2 := D.sndFl_le hl
  by_contra hc
  have h3 := Nat.mul_le_mul_left (D.N + 8) (show D.sndDd l + 1 ≤ H.sS l by omega)
  rw [Nat.mul_add, Nat.mul_one] at h3
  omega

private theorem mem_C {κ : ℕ} {x : Lab} (hx : x ∈ D.sndC κ) : x ∈ D.labs := by
  simp only [sndC, Finset.mem_filter, List.mem_toFinset] at hx
  exact hx.1

private theorem sum_cnt {κ : ℕ} (h0 : 0 < κ) (h1 : κ ≤ Vert.snk.id D) {i : ℕ} (hi : i < D.N) :
    ∑ x ∈ D.sndC κ, H.cnt x i = 2 := by
  unfold cnt
  rw [Finset.sum_add_distrib,
    D.sndSumC h0 h1 (H.walk _ (by simp [pids]; omega)) (H.valid _),
    D.sndSumC h0 h1 (H.walk _ (by simp [pids]; omega)) (H.valid _)]

private theorem sum_dig {κ : ℕ} (h0 : 0 < κ) (h1 : κ ≤ Vert.snk.id D) {i : ℕ} (hi : i < D.N) :
    ∑ x ∈ D.sndC κ, D.sndDig x i ≤ 2 := by
  have hb (β : Bool) : ∑ x ∈ D.sndC κ, (if D.sndTok x i β then 1 else 0) ≤ 1 := by
    refine (Finset.sum_le_sum fun x hx => ?_).trans_eq
      (D.sndSumC h0 h1 (D.sndW_walk i β) (D.sndW_valid hi β))
    split
    · rename_i h
      simp [D.sndTok_mem ((D.mem_labs x).mp (mem_C hx)) h]
    · exact Nat.zero_le _
  unfold sndDig
  rw [Finset.sum_add_distrib]
  have := hb true
  have := hb false
  omega

private theorem sum_sS {κ : ℕ} (h0 : 0 < κ) (h1 : κ ≤ Vert.snk.id D) :
    ∑ x ∈ D.sndC κ, H.sS x = ∑ i ∈ Finset.range D.N, 2 * 3 ^ i := by
  unfold sS
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_mul, H.sum_cnt h0 h1 (Finset.mem_range.mp hi)]

private theorem sum_Dd_le {κ : ℕ} (h0 : 0 < κ) (h1 : κ ≤ Vert.snk.id D) :
    ∑ x ∈ D.sndC κ, D.sndDd x ≤ ∑ i ∈ Finset.range D.N, 2 * 3 ^ i := by
  unfold sndDd
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (sum_dig (D := D) h0 h1 (Finset.mem_range.mp hi))

/-- **Digit lemma.** On every arc, the heavy paths of variable `i` match its tokens. -/
private theorem digit {l : Lab} (hl : l ∈ D.labs) {i : ℕ} (hi : i < D.N) :
    H.cnt l i = D.sndDig l i := by
  obtain ⟨h0, h1, hlC⟩ := D.sndCr_self hl
  have hle : ∀ x ∈ D.sndC ((D.hd l).id D), H.sS x ≤ D.sndDd x := fun x hx => H.sS_le (mem_C hx)
  have hsum : ∑ x ∈ D.sndC ((D.hd l).id D), H.sS x = ∑ x ∈ D.sndC ((D.hd l).id D), D.sndDd x :=
    le_antisymm (Finset.sum_le_sum hle) ((sum_Dd_le (D := D) h0 h1).trans (H.sum_sS h0 h1).symm.le)
  have he := (Finset.sum_eq_sum_iff_of_le hle).mp hsum l hlC
  exact sndDigits _ _ D.N (fun i _ => H.cnt_le l i) (fun i _ => D.sndDig_le l i) he i hi

end SndSol

end Data

end OrComp

namespace OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork

namespace Data

variable (D : Data)

private theorem sndDig_slot {j c k : ℕ} (hk : k < (D.stage j c).length) :
    D.sndDig (.slot j c k) ((D.stage j c).getD k (0, false)).1 = 1 := by
  simp only [sndDig, sndTok, hk, true_and]
  generalize (D.stage j c).getD k (0, false) = x
  obtain ⟨v, p⟩ := x
  cases p <;> simp

private theorem sndDig_lane (j i : ℕ) (b : Bool) (q : ℕ) : D.sndDig (.lane j i b q) i = 1 := by
  cases b <;> simp [sndDig, sndTok]

private theorem sndPs_inj {j i : ℕ} {b : Bool} {q q' : ℕ} (hq : q < (D.ps j i b).length)
    (hq' : q' < (D.ps j i b).length) (h : (D.ps j i b).getD q 0 = (D.ps j i b).getD q' 0) :
    q = q' := by
  rw [List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ hq'] at h
  exact (List.Nodup.getElem_inj_iff ((D.ps_pairwise j i b).imp Nat.ne_of_lt)).mp h

namespace SndSol

variable {D : Data} (H : D.SndSol)

/-! ## The token -/

/-- Shapes of arcs that the token `tau` can use. -/
private def TauOk (l : Lab) : Prop :=
  l = .startP ∨ (∃ j, l = .pre j) ∨ (∃ j, l = .post j) ∨ (∃ j, l = .ret j) ∨
    (∃ j c, l = .conn j c) ∨ l = .endQ ∨
    (∃ j c k, l = .slot j c k ∧ k < (D.stage j c).length ∧
      l ∉ H.W (.vee ((D.stage j c).getD k (0, false)).1))

private theorem room {l : Lab} (hl : l ∈ H.W .tau) {i : ℕ} (hi : i < D.N) :
    2 + (D.A i * (if l ∈ H.W (.vee i) then 1 else 0) +
      (D.A i - 1) * (if l ∈ H.W (.nee i) then 1 else 0)) ≤ D.fl l := by
  have hload := H.load l (H.valid _ l hl)
  simp only [hl, ite_true] at hload
  have := Finset.single_le_sum (s := Finset.range D.N)
    (f := fun i => D.A i * (if l ∈ H.W (.vee i) then 1 else 0) +
      (D.A i - 1) * (if l ∈ H.W (.nee i) then 1 else 0)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hi)
  omega

private theorem A_pos (i : ℕ) : 1 ≤ D.A i := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))

private theorem tauOk {l : Lab} (hl : l ∈ H.W .tau) : H.TauOk l := by
  have hlab := H.valid _ l hl
  have hv := (D.mem_labs l).mp hlab
  have hload := H.load l hlab
  simp only [hl, ite_true] at hload
  unfold TauOk
  cases l with
  | startP => simp
  | pre j => simp
  | post j => simp
  | ret j => simp
  | conn j c => simp
  | endQ => simp
  | startQ a => exfalso; simp only [fl] at hload; omega
  | startU a => exfalso; simp only [fl] at hload; omega
  | endP a => exfalso; simp only [fl] at hload; omega
  | endU a => exfalso; simp only [fl] at hload; omega
  | startV i =>
    exfalso
    simp only [ValidLab] at hv
    have hd := H.digit hlab hv
    have r := H.room hl hv
    have := A_pos (D := D) i
    unfold cnt at hd
    simp only [fl] at r
    by_cases h1 : Lab.startV i ∈ H.W (.vee i) <;> by_cases h2 : Lab.startV i ∈ H.W (.nee i) <;>
      simp [h1, h2, sndDig, sndTok] at hd r
    omega
  | endV i =>
    exfalso
    simp only [ValidLab] at hv
    have hd := H.digit hlab hv
    have r := H.room hl hv
    have := A_pos (D := D) i
    unfold cnt at hd
    simp only [fl] at r
    by_cases h1 : Lab.endV i ∈ H.W (.vee i) <;> by_cases h2 : Lab.endV i ∈ H.W (.nee i) <;>
      simp [h1, h2, sndDig, sndTok] at hd r
    omega
  | lane j i b q =>
    exfalso
    simp only [ValidLab] at hv
    have hd := H.digit hlab hv.2.1
    have r := H.room hl hv.2.1
    have := A_pos (D := D) i
    rw [D.sndDig_lane] at hd
    unfold cnt at hd
    simp only [fl] at r
    by_cases h1 : Lab.lane j i b q ∈ H.W (.vee i) <;>
      by_cases h2 : Lab.lane j i b q ∈ H.W (.nee i) <;>
      simp [h1, h2] at hd r
    omega
  | slot j c k =>
    by_cases hk : k < (D.stage j c).length
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, c, k, rfl, hk, ?_⟩)))))
      intro hvee
      have r := H.room hl (D.sndGetD_lt hk)
      have hfl : D.fl (.slot j c k) = D.A ((D.stage j c).getD k (0, false)).1 + 1 := by
        simp only [fl, hk, ite_true]
      rw [hfl] at r
      simp only [hvee, ite_true, Nat.mul_one] at r
      omega
    · exfalso; simp only [fl, hk, ite_false] at hload; omega

private theorem tauOk_slot {j c k : ℕ} (h : H.TauOk (.slot j c k)) :
    k < (D.stage j c).length ∧ Lab.slot j c k ∉ H.W (.vee ((D.stage j c).getD k (0, false)).1) := by
  rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h | ⟨j', c', k', h, h1, h2⟩
  all_goals first
    | (simp at h; done)
    | (simp only [Lab.slot.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨h1, h2⟩)

private theorem tauOk_lane {j i : ℕ} {b : Bool} {q : ℕ} : ¬ H.TauOk (.lane j i b q) := by
  rintro (h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h | ⟨_, _, _, h, _⟩) <;> simp at h

private theorem tau_walk : IsArcWalk D.tl D.hd .src .snk (H.W .tau) := H.walk _ (by simp [pids])

/-- The token leaves `src ∪ {P j}` through some `conn j 0`. -/
private theorem closure : ∀ (L : List Lab) (v : Vert), IsArcWalk D.tl D.hd v .snk L →
    (v = .src ∨ ∃ j, v = .P j) → (∀ l ∈ L, H.TauOk l) → ∃ j, Lab.conn j 0 ∈ L := by
  intro L
  induction L with
  | nil =>
    intro v hw hv _
    have := hw.1 rfl
    subst this
    simp at hv
  | cons a L ih =>
    intro v hw hv hok
    have hta : D.tl a = v := arcWalk_tail_head hw
    have hw' := walk_tail hw
    have hok' : ∀ l ∈ L, H.TauOk l := fun l hl => hok l (List.mem_cons_of_mem _ hl)
    have lift : (∃ j, Lab.conn j 0 ∈ L) → ∃ j, Lab.conn j 0 ∈ a :: L := fun ⟨j, hj⟩ =>
      ⟨j, List.mem_cons_of_mem _ hj⟩
    rcases hok a (by simp) with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, c, rfl⟩ | rfl |
      ⟨j, c, k, rfl, _⟩
    · exact lift (ih _ hw' (Or.inr ⟨0, rfl⟩) hok')
    · exact lift (ih _ hw' (Or.inr ⟨j + 1, rfl⟩) hok')
    · subst hta; simp [tl] at hv
    · subst hta; simp [tl] at hv
    · by_cases hc : c = 0
      · subst hc; exact ⟨j, by simp⟩
      · subst hta; simp [tl, hc] at hv
    · subst hta; simp [tl] at hv
    · subst hta; simp [tl] at hv

private theorem chain {j : ℕ} (h0 : Lab.conn j 0 ∈ H.W .tau) :
    ∀ c ≤ D.m j, Lab.conn j c ∈ H.W .tau := by
  intro c
  induction c with
  | zero => intro _; exact h0
  | succ c ih =>
    intro hc
    have h := ih (by omega)
    have hhd : D.hd (.conn j c) = .X j c := by simp [hd, show c ≠ D.m j by omega]
    obtain ⟨a, ha, hta⟩ := sndSucc H.tau_walk h (by rw [hhd]; simp)
    rw [hhd] at hta
    obtain ⟨k, rfl⟩ := D.sndTlX hta
    obtain ⟨a', ha', hta'⟩ := sndSucc H.tau_walk ha (by simp [hd])
    simp only [hd] at hta'
    rcases D.sndTlY hta' with rfl | ⟨_, _, _, _, rfl, _⟩
    · exact ha'
    · exact absurd (H.tauOk ha') H.tauOk_lane

private theorem tauSlot {j : ℕ} (h0 : Lab.conn j 0 ∈ H.W .tau) {c : ℕ} (hc : c < D.m j) :
    ∃ k, Lab.slot j c k ∈ H.W .tau ∧ k < (D.stage j c).length ∧
      Lab.slot j c k ∉ H.W (.vee ((D.stage j c).getD k (0, false)).1) := by
  have h := H.chain h0 c hc.le
  have hhd : D.hd (.conn j c) = .X j c := by simp [hd, Nat.ne_of_lt hc]
  obtain ⟨a, ha, hta⟩ := sndSucc H.tau_walk h (by rw [hhd]; simp)
  rw [hhd] at hta
  obtain ⟨k, rfl⟩ := D.sndTlX hta
  exact ⟨k, ha, H.tauOk_slot (H.tauOk ha)⟩

/-! ## Heavy paths of a variable -/

private theorem vee_walk {i : ℕ} (hi : i < D.N) : IsArcWalk D.tl D.hd .src .snk (H.W (.vee i)) :=
  H.walk _ (by simp [pids]; omega)

private theorem varOk {i : ℕ} (hi : i < D.N) {l : Lab} (hl : l ∈ H.W (.vee i))
    : D.sndVarOk i l := by
  apply D.sndVarOk_of
  rw [← H.digit (H.valid _ l hl) hi]
  unfold cnt
  simp [hl]

private theorem laneStep {i j : ℕ} {b : Bool} (hi : i < D.N) {q : ℕ} (hq : q < (D.ps j i b).length)
    (h : Lab.lane j i b q ∈ H.W (.vee i)) :
    Lab.slot j ((D.ps j i b).getD q 0) (D.kpos j ((D.ps j i b).getD q 0) i b) ∈ H.W (.vee i) ∧
      Lab.lane j i b (q + 1) ∈ H.W (.vee i) := by
  have hw := H.vee_walk hi
  have hcm : (D.ps j i b).getD q 0 ∈ D.ps j i b := D.ps_getD_mem hq
  have hlit := (D.mem_ps.mp hcm).2
  have hhd : D.hd (.lane j i b q) = .X j ((D.ps j i b).getD q 0) := by
    simp [hd, Nat.ne_of_lt hq]
  obtain ⟨a, ha, hta⟩ := sndSucc hw h (by rw [hhd]; simp)
  rw [hhd] at hta
  obtain ⟨k, rfl⟩ := D.sndTlX hta
  have hk : k < (D.stage j ((D.ps j i b).getD q 0)).length ∧
      ((D.stage j ((D.ps j i b).getD q 0)).getD k (0, false)).1 = i := by
    rcases H.varOk hi ha with h | h | ⟨_, _, _, h⟩ | ⟨j', c', k', h, h1, h2⟩
    all_goals first
      | (simp at h; done)
      | (simp only [Lab.slot.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨h1, h2⟩)
  rw [D.sndKpos hk.1 (D.sndSlotLit hk.1 hk.2 hlit)]
  refine ⟨ha, ?_⟩
  obtain ⟨a', ha', hta'⟩ := sndSucc hw ha (by simp [hd])
  simp only [hd] at hta'
  rcases D.sndTlY hta' with rfl | ⟨i', b', q', hq', rfl, hps⟩
  · exfalso
    rcases H.varOk hi ha' with h | h | ⟨_, _, _, h⟩ | ⟨_, _, _, h, _⟩ <;> simp at h
  · have hi' : i' = i := by
      rcases H.varOk hi ha' with h | h | ⟨_, _, _, h⟩ | ⟨_, _, _, h, _⟩
      all_goals first
        | (simp at h; done)
        | (simp only [Lab.lane.injEq] at h; exact h.2.1)
    subst hi'
    have hv := (D.mem_labs _).mp (H.valid _ _ ha')
    simp only [ValidLab] at hv
    have hq1 : q' - 1 < (D.ps j i' b').length := by omega
    have hm := D.ps_getD_mem hq1
    rw [hps] at hm
    have hb : b' = b := by
      have := D.sndStageVar (D.mem_ps.mp hm).2 hlit
      simpa using this
    subst hb
    have := D.sndPs_inj hq1 hq hps
    rw [show q + 1 = q' by omega]
    exact ha'

private theorem laneAll {i j : ℕ} {b : Bool} (hi : i < D.N) (h0 : Lab.lane j i b 0 ∈ H.W (.vee i)) :
    ∀ q ≤ (D.ps j i b).length, Lab.lane j i b q ∈ H.W (.vee i) := by
  intro q
  induction q with
  | zero => intro _; exact h0
  | succ q ih =>
    intro hq
    exact (H.laneStep hi (by omega) (ih (by omega))).2

private theorem laneSlots {i j : ℕ} {b : Bool} (hi : i < D.N) (h0 : Lab.lane j i b 0 ∈ H.W (.vee i))
    {c : ℕ} (hc : c ∈ D.ps j i b) : Lab.slot j c (D.kpos j c i b) ∈ H.W (.vee i) := by
  obtain ⟨q, hq, he⟩ := List.mem_iff_getElem.mp hc
  have := (H.laneStep hi hq (H.laneAll hi h0 q hq.le)).1
  rwa [List.getD_eq_getElem _ _ hq, he] at this

private theorem laneStart {i : ℕ} (hi : i < D.N) :
    ∀ j < D.R, ∃ b, Lab.lane j i b 0 ∈ H.W (.vee i) := by
  have hw := H.vee_walk hi
  intro j
  induction j with
  | zero =>
    intro hR
    obtain ⟨a, ha, hta⟩ := sndFirst hw (by simp)
    have ha' : a = .startV i := by
      rcases H.varOk hi ha with rfl | rfl | ⟨j, b, q, rfl⟩ | ⟨j, c, k, rfl, _⟩
      · rfl
      · simp [tl] at hta
      · simp only [tl] at hta; split at hta <;> simp at hta
      · simp [tl] at hta
    subst ha'
    obtain ⟨a', ha', hta'⟩ := sndSucc hw ha (by simp [hd])
    simp only [hd] at hta'
    rcases D.sndTlB hta' with ⟨b, rfl⟩ | ⟨h, _⟩
    · exact ⟨b, ha'⟩
    · omega
  | succ j ih =>
    intro hR
    obtain ⟨b, hb⟩ := ih (by omega)
    have h := H.laneAll hi hb _ le_rfl
    obtain ⟨a', ha', hta'⟩ := sndSucc hw h (by simp [hd])
    simp only [hd, ↓reduceIte] at hta'
    rcases D.sndTlB hta' with ⟨b', rfl⟩ | ⟨h, _⟩
    · exact ⟨b', ha'⟩
    · omega

end SndSol

end Data

end OrComp

namespace OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork

namespace Data

variable (D : Data)

/-- Soundness of the composition: a yes-instance has a satisfiable region. -/
private theorem sound (h : weightSetKfrParam D.inst (3 * D.N + 8) = true)
    : ∃ j < D.R, D.RegionSat j := by
  classical
  obtain ⟨H⟩ := D.sndSol_exists h
  obtain ⟨j, hj0⟩ := H.closure _ _ H.tau_walk (Or.inl rfl) (fun l hl => H.tauOk hl)
  have hjR : j < D.R := ((D.mem_labs _).mp (H.valid _ _ hj0)).1
  refine ⟨j, hjR, fun i => decide (Lab.lane j i true 0 ∈ H.W (.vee i)), fun c hc => ?_⟩
  obtain ⟨k, -, hklen, hnv⟩ := H.tauSlot hj0 hc
  have hmem := D.sndGetD_mem hklen
  have hlt := D.sndGetD_lt hklen
  have hkp : ∀ i b, (D.stage j c).getD k (0, false) = (i, !b) → D.kpos j c i b = k :=
    fun _ _ h => D.sndKpos hklen h
  generalize hx : (D.stage j c).getD k (0, false) = x at hnv hmem hlt hkp
  obtain ⟨v, pol⟩ := x
  simp only at hnv hlt
  refine ⟨(v, pol), hmem, ?_⟩
  simp only
  have hlane : Lab.lane j v (decide (Lab.lane j v true 0 ∈ H.W (.vee v))) 0 ∈ H.W (.vee v) := by
    obtain ⟨β, hβ⟩ := H.laneStart hlt j hjR
    by_cases ht : Lab.lane j v true 0 ∈ H.W (.vee v)
    · simp [ht]
    · cases β
      · simpa [ht] using hβ
      · exact absurd hβ ht
  by_contra hne
  have hb : decide (Lab.lane j v true 0 ∈ H.W (.vee v)) = !pol := by
    revert hne; cases decide (Lab.lane j v true 0 ∈ H.W (.vee v)) <;> cases pol <;> simp
  rw [hb] at hlane
  have hc' : c ∈ D.ps j v (!pol) := D.mem_ps.mpr ⟨hc, by simpa using hmem⟩
  have := H.laneSlots hlt hlane hc'
  rw [hkp v (!pol) (by simp)] at this
  exact hnv this

end Data

end OrComp

namespace OrComp

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt BitstringEncoding

/-- The input of the composition: the number of variables in unary, and the rows. -/
private abbrev PlyIn := List Bool × List (List (List (ℕ × Bool)))

variable {α : Type} [BitstringEncoding α]

private def plyS (a : PlyIn) : ℕ := a.1.length + 2 + 2 * (a.2.map List.length).sum

private def plyM (a : PlyIn) (j : ℕ) : ℕ := (a.2.getD j []).length

private def plyStage (a : PlyIn) (j c : ℕ) : List (ℕ × Bool)
    := clean a.1.length ((a.2.getD j []).getD c [])

private def plyPs (a : PlyIn) (j i : ℕ) (b : Bool) : List ℕ :=
  (List.range (a.2.getD j []).length).filter fun c => decide ((i, !b) ∈ plyStage a j c)

/-- `(N + 8) * 3 ^ min i N`, computed with `min i N` factors `3`. -/
private def plyA (a : PlyIn) (i : ℕ) : ℕ := (a.1.length + 8) * ((a.1.take i).map fun _ => 3).prod

/-! ### Vertex ids -/

private def plyQ (a : PlyIn) (j : ℕ) : ℕ := 1 + j * plyS a
private def plyB (a : PlyIn) (j i : ℕ) : ℕ := 2 + j * plyS a + i
private def plyP (a : PlyIn) (j : ℕ) : ℕ := 2 + j * plyS a + a.1.length
private def plyX (a : PlyIn) (j c : ℕ) : ℕ := 3 + j * plyS a + a.1.length + 2 * c
private def plyY (a : PlyIn) (j c : ℕ) : ℕ := 4 + j * plyS a + a.1.length + 2 * c
private def plySnk (a : PlyIn) : ℕ := 3 + a.2.length * plyS a + a.1.length

/-! ### Arcs -/

private def plyStartP (a : PlyIn) : (ℕ × ℕ) × ℕ := ((0, plyP a 0), 3)
private def plyStartQ (a : PlyIn) : (ℕ × ℕ) × ℕ := ((0, plyQ a 0), 1)
private def plyStartV (a : PlyIn) (i : ℕ) : (ℕ × ℕ) × ℕ := ((0, plyB a 0 i), 2 * plyA a i - 1)
private def plyStartU (a : PlyIn) (i : ℕ) : (ℕ × ℕ) × ℕ := ((0, plyB a 0 i), 1)
private def plyPre (a : PlyIn) (j : ℕ) : (ℕ × ℕ) × ℕ := ((plyP a j, plyP a (j + 1)), 3)
private def plyPost (a : PlyIn) (j : ℕ) : (ℕ × ℕ) × ℕ := ((plyQ a j, plyQ a (j + 1)), 3)
private def plyRet (a : PlyIn) (j : ℕ) : (ℕ × ℕ) × ℕ := ((plyQ a j, plyP a j), 3)
private def plyConn (a : PlyIn) (j c : ℕ) : (ℕ × ℕ) × ℕ :=
  ((if c = 0 then plyP a j else plyY a j (c - 1),
    if c = (a.2.getD j []).length then plyQ a (j + 1) else plyX a j c), 3)
private def plySlot (a : PlyIn) (j c k : ℕ) : (ℕ × ℕ) × ℕ :=
  ((plyX a j c, plyY a j c),
    if k < (plyStage a j c).length then plyA a ((plyStage a j c).getD k (0, false)).1 + 1 else 1)
private def plyLane (a : PlyIn) (j i : ℕ) (b : Bool) (q : ℕ) : (ℕ × ℕ) × ℕ :=
  ((if q = 0 then plyB a j i else plyY a j ((plyPs a j i b).getD (q - 1) 0),
    if q = (plyPs a j i b).length then plyB a (j + 1) i else plyX a j ((plyPs a j i b).getD q 0)),
    plyA a i)
private def plyEndQ (a : PlyIn) : (ℕ × ℕ) × ℕ := ((plyQ a a.2.length, plySnk a), 6)
private def plyEndP (a : PlyIn) : (ℕ × ℕ) × ℕ := ((plyP a a.2.length, plySnk a), 1)
private def plyEndV (a : PlyIn) (i : ℕ) : (ℕ × ℕ)
    × ℕ := ((plyB a a.2.length i, plySnk a), 2 * plyA a i - 1)
private def plyEndU (a : PlyIn) (i : ℕ) : (ℕ × ℕ) × ℕ := ((plyB a a.2.length i, plySnk a), 1)

/-! ### Polynomial time of the pieces -/

@[fun_prop]
private theorem plyS_comp {c : α → PlyIn} (hc : PolyRaw c) : PolyRaw (fun x => plyS (c x)) := by
  unfold plyS
  have : PolyRaw (fun x => ((c x).2.map List.length).sum) :=
    PolyRaw.listSum (by fun_prop)
  fun_prop

@[fun_prop]
private theorem plyM_comp {c : α → PlyIn} {j : α → ℕ} (hc : PolyRaw c) (hj : PolyRaw j) :
    PolyRaw (fun x => plyM (c x) (j x)) := by
  unfold plyM
  fun_prop

@[fun_prop]
private theorem plyClean_comp {n : α → ℕ} {l : α → List (ℕ × Bool)} (hn : PolyRaw n)
    (hl : PolyRaw l) :
    PolyRaw (fun x => clean (n x) (l x)) := by
  unfold clean good
  have hnd : ∀ t : List ℕ, decide t.Nodup = decide (t.dedup = t) := by
    intro t; simp [List.dedup_eq_self]
  have h3 : ∀ t : ℕ, decide (t ≤ 3) = decide (t < 4) := by
    intro t; simp only [decide_eq_decide]; omega
  simp only [hnd, h3]
  fun_prop

@[fun_prop]
private theorem plyStage_comp {c : α → PlyIn} {j k : α → ℕ} (hc : PolyRaw c) (hj : PolyRaw j)
    (hk : PolyRaw k) : PolyRaw (fun x => plyStage (c x) (j x) (k x)) := by
  unfold plyStage
  exact plyClean_comp (by fun_prop) (by fun_prop)

@[fun_prop]
private theorem plyPs_comp {c : α → PlyIn} {j i : α → ℕ} {b : α → Bool} (hc : PolyRaw c)
    (hj : PolyRaw j)
    (hi : PolyRaw i) (hb : PolyRaw b) : PolyRaw (fun x => plyPs (c x) (j x) (i x) (b x)) := by
  unfold plyPs
  fun_prop

@[fun_prop]
private theorem plyA_comp {c : α → PlyIn} {i : α → ℕ} (hc : PolyRaw c) (hi : PolyRaw i) :
    PolyRaw (fun x => plyA (c x) (i x)) := by
  unfold plyA
  have : PolyRaw (fun x => (((c x).1.take (i x)).map fun _ => 3).prod) :=
    PolyRaw.listProd (by fun_prop)
  fun_prop

section ids
variable {c : α → PlyIn} {j i : α → ℕ} (hc : PolyRaw c) (hj : PolyRaw j) (hi : PolyRaw i)
include hc hj

@[fun_prop] private theorem plyQ_comp : PolyRaw (fun x => plyQ (c x) (j x))
    := by unfold plyQ; fun_prop
@[fun_prop] private theorem plyP_comp : PolyRaw (fun x => plyP (c x) (j x))
    := by unfold plyP; fun_prop
include hi
@[fun_prop] private theorem plyB_comp : PolyRaw (fun x => plyB (c x) (j x) (i x)) := by
  unfold plyB; fun_prop
@[fun_prop] private theorem plyX_comp : PolyRaw (fun x => plyX (c x) (j x) (i x)) := by
  unfold plyX; fun_prop
@[fun_prop] private theorem plyY_comp : PolyRaw (fun x => plyY (c x) (j x) (i x)) := by
  unfold plyY; fun_prop
end ids

@[fun_prop]
private theorem plySnk_comp {c : α → PlyIn} (hc : PolyRaw c) : PolyRaw (fun x => plySnk (c x)) := by
  unfold plySnk; fun_prop

section arcs
variable {c : α → PlyIn} {j i k : α → ℕ} {b : α → Bool} (hc : PolyRaw c) (hj : PolyRaw j)
  (hi : PolyRaw i) (hk : PolyRaw k) (hb : PolyRaw b)
include hc

@[fun_prop] private theorem plyStartP_comp : PolyRaw (fun x => plyStartP (c x)) := by
  unfold plyStartP; fun_prop
@[fun_prop] private theorem plyStartQ_comp : PolyRaw (fun x => plyStartQ (c x)) := by
  unfold plyStartQ; fun_prop
@[fun_prop] private theorem plyEndQ_comp : PolyRaw (fun x => plyEndQ (c x)) := by
  unfold plyEndQ; fun_prop
@[fun_prop] private theorem plyEndP_comp : PolyRaw (fun x => plyEndP (c x)) := by
  unfold plyEndP; fun_prop
include hi
@[fun_prop] private theorem plyStartV_comp : PolyRaw (fun x => plyStartV (c x) (i x)) := by
  unfold plyStartV; fun_prop
@[fun_prop] private theorem plyStartU_comp : PolyRaw (fun x => plyStartU (c x) (i x)) := by
  unfold plyStartU; fun_prop
@[fun_prop] private theorem plyEndV_comp : PolyRaw (fun x => plyEndV (c x) (i x)) := by
  unfold plyEndV; fun_prop
@[fun_prop] private theorem plyEndU_comp : PolyRaw (fun x => plyEndU (c x) (i x)) := by
  unfold plyEndU; fun_prop
omit hi
include hj
@[fun_prop] private theorem plyPre_comp : PolyRaw (fun x => plyPre (c x) (j x)) := by
  unfold plyPre; fun_prop
@[fun_prop] private theorem plyPost_comp : PolyRaw (fun x => plyPost (c x) (j x)) := by
  unfold plyPost; fun_prop
@[fun_prop] private theorem plyRet_comp : PolyRaw (fun x => plyRet (c x) (j x)) := by
  unfold plyRet; fun_prop
include hk
@[fun_prop] private theorem plyConn_comp : PolyRaw (fun x => plyConn (c x) (j x) (k x)) := by
  unfold plyConn; fun_prop
include hi
@[fun_prop] private theorem plySlot_comp : PolyRaw (fun x => plySlot (c x) (j x) (i x) (k x)) := by
  unfold plySlot; fun_prop
include hb
@[fun_prop] private theorem plyLane_comp : PolyRaw (fun x => plyLane (c x) (j x) (i x) (b x) (k x))
    := by
  unfold plyLane; fun_prop
end arcs

end OrComp

namespace OrComp

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt BitstringEncoding

/-! ### The arc list and the weights as programs over ℕ-data -/

private def plyRegion (a : PlyIn) (j : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  [plyPre a j, plyPost a j, plyRet a j] ++
    ((List.range (a.2.getD j []).length).map (plyConn a j) ++
      [plyConn a j (a.2.getD j []).length]) ++
    (List.range (a.2.getD j []).length).flatMap (fun c => (List.range 3).map (plySlot a j c)) ++
    (List.range a.1.length).flatMap (fun i => [true, false].flatMap fun b =>
      (List.range (plyPs a j i b).length).map (plyLane a j i b) ++
        [plyLane a j i b (plyPs a j i b).length])

private def plyArcs (a : PlyIn) : List ((ℕ × ℕ) × ℕ) :=
  [plyStartP a] ++ (List.range 6).map (fun _ => plyStartQ a) ++
    (List.range a.1.length).flatMap (fun i => [plyStartV a i, plyStartU a i]) ++
    (List.range a.2.length).flatMap (plyRegion a) ++ [plyEndQ a] ++
    (List.range 3).map (fun _ => plyEndP a) ++
    (List.range a.1.length).flatMap (fun i => [plyEndV a i, plyEndU a i])

private def plyWts (a : PlyIn) : List ℕ :=
  [2] ++ (List.range a.1.length).flatMap (fun i => [plyA a i, plyA a i - 1]) ++
    (List.range a.1.length).map (fun _ => 1) ++ (List.range 7).map (fun _ => 1)

variable {α : Type} [BitstringEncoding α]

@[fun_prop]
private theorem plyRegion_comp {c : α → PlyIn} {j : α → ℕ} (hc : PolyRaw c) (hj : PolyRaw j) :
    PolyRaw (fun x => plyRegion (c x) (j x)) := by
  unfold plyRegion
  fun_prop

private theorem plyArcs_poly : PolyRaw plyArcs := by
  unfold plyArcs
  fun_prop

private theorem plyWts_poly : PolyRaw plyWts := by
  unfold plyWts
  fun_prop

/-! ### The programs compute the network -/

private def plyD (a : PlyIn) : Data := ⟨a.1.length, a.2⟩

private theorem plyA_eq {a : PlyIn} {i : ℕ} (h : i ≤ a.1.length) : plyA a i = (plyD a).A i := by
  unfold plyA Data.A plyD
  simp [List.map_const', h]

private theorem ply_clean_lt {N : ℕ} {c : List (ℕ × Bool)} {l : ℕ × Bool} (h : l ∈ clean N c) :
    l.1 < N := by
  unfold clean at h
  split at h
  · rename_i hg
    unfold good at hg
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
    exact hg.2 l (List.mem_dedup.1 h)
  · simp at h

section eqs
variable (a : PlyIn) (j c k i q : ℕ) (b : Bool)

private theorem plyStartP_eq : plyStartP a = (plyD a).arc .startP := rfl
private theorem plyStartQ_eq : plyStartQ a = (plyD a).arc (.startQ k) := rfl
private theorem plyStartU_eq : plyStartU a i = (plyD a).arc (.startU i) := rfl
private theorem plyEndQ_eq : plyEndQ a = (plyD a).arc .endQ := rfl
private theorem plyEndP_eq : plyEndP a = (plyD a).arc (.endP k) := rfl
private theorem plyEndU_eq : plyEndU a i = (plyD a).arc (.endU i) := rfl
private theorem plyPre_eq : plyPre a j = (plyD a).arc (.pre j) := rfl
private theorem plyPost_eq : plyPost a j = (plyD a).arc (.post j) := rfl
private theorem plyRet_eq : plyRet a j = (plyD a).arc (.ret j) := rfl
private theorem plyPs_eq : plyPs a j i b = (plyD a).ps j i b := rfl
private theorem plyM_eq : (a.2.getD j []).length = (plyD a).m j := rfl
private theorem plyStage_eq : plyStage a j c = (plyD a).stage j c := rfl

private theorem plyConn_eq : plyConn a j c = (plyD a).arc (.conn j c) := by
  unfold plyConn
  simp only [Data.arc, Data.tl, Data.hd, Data.fl, plyM_eq, apply_ite (Vert.id (plyD a))]
  rfl

private theorem plySlot_eq : plySlot a j c k = (plyD a).arc (.slot j c k) := by
  unfold plySlot
  simp only [Data.arc, Data.tl, Data.hd, Data.fl]
  by_cases h : k < (plyStage a j c).length
  · have h' : k < ((plyD a).stage j c).length := h
    simp only [h, h', ↓reduceIte]
    have hm : (plyStage a j c).getD k (0, false) ∈ clean a.1.length
        ((a.2.getD j []).getD c []) := by
      rw [List.getD_eq_getElem _ _ h]
      exact List.getElem_mem h
    rw [plyA_eq (Nat.le_of_lt (ply_clean_lt hm))]
    rfl
  · have h' : ¬k < ((plyD a).stage j c).length := h
    simp only [h, h', ↓reduceIte]
    rfl

variable {i}

private theorem plyStartV_eq (h : i < a.1.length) : plyStartV a i = (plyD a).arc (.startV i) := by
  unfold plyStartV
  rw [plyA_eq (Nat.le_of_lt h)]
  rfl

private theorem plyEndV_eq (h : i < a.1.length) : plyEndV a i = (plyD a).arc (.endV i) := by
  unfold plyEndV
  rw [plyA_eq (Nat.le_of_lt h)]
  rfl

private theorem plyLane_eq (h : i < a.1.length) : plyLane a j i b q = (plyD a).arc (.lane j i b q)
    := by
  unfold plyLane
  simp only [Data.arc, Data.tl, Data.hd, Data.fl, plyPs_eq, apply_ite (Vert.id (plyD a))]
  rw [plyA_eq (Nat.le_of_lt h)]
  rfl

private theorem plyConn_fun : plyConn a j = (plyD a).arc ∘ Lab.conn j := by
  funext c
  exact plyConn_eq a j c

private theorem plyLane_fun (h : i < a.1.length)
    : plyLane a j i b = (plyD a).arc ∘ Lab.lane j i b := by
  funext q
  exact plyLane_eq (h := h) (q := q) (j := j) (b := b) (a := a)

end eqs

private theorem plyRegion_eq (a : PlyIn) (j : ℕ) :
    plyRegion a j = ((plyD a).regionLabs j).map (plyD a).arc := by
  unfold plyRegion Data.regionLabs
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap, List.map_map,
    List.range_succ]
  simp only [plyPre_eq, plyPost_eq, plyRet_eq, plyM_eq, plyPs_eq, plySlot_eq, plyConn_fun]
  congr 1
  refine List.flatMap_congr fun i hi => ?_
  have hi : i < a.1.length := List.mem_range.1 hi
  simp only [plyLane_fun (h := hi), Function.comp_apply]

private theorem plyArcs_eq (a : PlyIn) : plyArcs a = (plyD a).arcs := by
  have hV : (List.range a.1.length).flatMap (fun i => [plyStartV a i, plyStartU a i]) =
      (List.range (plyD a).N).flatMap
        (fun i => [(plyD a).arc (.startV i), (plyD a).arc (.startU i)]) :=
    List.flatMap_congr fun i hi => by rw [plyStartV_eq a (List.mem_range.1 hi)]; rfl
  have hE : (List.range a.1.length).flatMap (fun i => [plyEndV a i, plyEndU a i]) =
      (List.range (plyD a).N).flatMap
        (fun i => [(plyD a).arc (.endV i), (plyD a).arc (.endU i)]) :=
    List.flatMap_congr fun i hi => by rw [plyEndV_eq a (List.mem_range.1 hi)]; rfl
  have hQ : (plyD a).arc ∘ Lab.startQ = fun _ => plyStartQ a := by
    funext k; exact (plyStartQ_eq a k).symm
  have hP : (plyD a).arc ∘ Lab.endP = fun _ => plyEndP a := by
    funext k; exact (plyEndP_eq a k).symm
  unfold plyArcs
  rw [hV, hE]
  unfold Data.arcs Data.labs
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap, List.map_map,
    ← plyRegion_eq, hQ, hP]
  rfl

private theorem plyWts_eq (a : PlyIn) : plyWts a = (plyD a).wts := by
  have h1 : (List.range a.1.length).flatMap (fun i => [plyA a i, plyA a i - 1]) =
      (List.range (plyD a).N).flatMap (fun i => [(plyD a).wt (.vee i), (plyD a).wt (.nee i)]) :=
    List.flatMap_congr fun i hi => by rw [plyA_eq (Nat.le_of_lt (List.mem_range.1 hi))]; rfl
  unfold plyWts
  rw [h1]
  unfold Data.wts Data.pids
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap, List.map_map]
  rfl

end OrComp

namespace OrComp

open Cslib.Complexity.PolynomialEncoding

/-- The composed instance is computable in polynomial time from the number of variables, given in
unary, and the rows. -/
private theorem polyRaw_inst :
    PolyRaw (fun p : List Bool × List (List (List (ℕ × Bool))) =>
      (Data.mk p.1.length p.2).inst) := by
  have hnet : PolyRaw (fun p : PlyIn => (((0 : ℕ), plySnk p, plyArcs p), plyWts p, plyWts p)) := by
    have := plyArcs_poly
    have := plyWts_poly
    fun_prop
  have henc : PolyRaw (fun y : (ℕ × ℕ × List ((ℕ × ℕ) × ℕ)) × List ℕ × List ℕ =>
      MetaMathlibExt.BitstringEncoding.bitEncode y) :=
    ⟨MetaMathlibExt.BitstringEncoding.bitEncode,
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
  refine (PolyRaw.comp hnet henc).congr fun p => ?_
  change MetaMathlibExt.BitstringEncoding.bitEncode _ =
    MetaMathlibExt.BitstringEncoding.bitEncode ((plyD p).net, (plyD p).wts, (plyD p).wts)
  rw [Data.net, ← plyArcs_eq, ← plyWts_eq]
  rfl

end OrComp

namespace OrComp

/-! ## Counting kernel outputs -/

/-- Output `y` covers `x` when `x` occurs in some `r`-tuple over `s` with image `y`. (The
counting-lemma proof below adapts sibling `Domains.Biology.ComputationalBiology` module
`KFlowDecompositionNpSubsetCoNPPolyOfHasPolyKernelWeightSetKfdParam`.) -/
private def mnCovered {α β : Type} {r : ℕ} (f : (Fin r → α) → β) (s : Finset α)
    (y : β) (x : α) : Prop :=
  ∃ z : Fin r → α, (∀ i, z i ∈ s) ∧ f z = y ∧ ∃ i, z i = x

private theorem mn_exists_large_cover {α β : Type} [Fintype β] {r : ℕ}
    (f : (Fin r → α) → β) (s : Finset α) (hs : s.Nonempty)
    (hr : Fintype.card β < 2 ^ r) :
    ∃ y, ∃ a : Finset α, a ⊆ s ∧ s.card < 2 * a.card ∧ ∀ x ∈ a, mnCovered f s y x := by
  classical
  let a (y : β) := s.filter (mnCovered f s y)
  by_contra! h
  have hsmall (y : β) : (a y).card ≤ s.card / 2 := by
    have hn : ¬ s.card < 2 * (a y).card := by
      intro hlarge
      obtain ⟨x, hx, hn⟩ := h y (a y) (Finset.filter_subset _ _) hlarge
      exact hn (Finset.mem_filter.mp hx).2
    omega
  let word (z : Fin r → ↥s) (i : Fin r) : α := z i
  have occurs (z : Fin r → ↥s) (i : Fin r) : (z i).val ∈ a (f (word z)) :=
    Finset.mem_filter.mpr ⟨(z i).property, word z, fun j => (z j).property, rfl, i, rfl⟩
  let pos (y : β) := Fintype.equivFin (↥(a y))
  let index (y : β) (x : ↥(a y)) : Fin (s.card / 2) :=
    (pos y x).castLE (by simpa only [Fintype.card_coe] using hsmall y)
  let code (z : Fin r → ↥s) : β × (Fin r → Fin (s.card / 2)) :=
    (f (word z), fun i => index _ ⟨(z i).val, occurs z i⟩)
  have unique {y v : β} (x : ↥(a y)) (w : ↥(a v)) (h : y = v)
      (he : index y x = index v w) : x.val = w.val := by
    subst v
    apply congrArg Subtype.val
    apply (pos y).injective
    apply Fin.ext
    exact congrArg (fun i : Fin (s.card / 2) => i.val) he
  have hi : Function.Injective code := by
    intro z w he
    funext i
    apply Subtype.ext
    exact unique ⟨_, occurs z i⟩ ⟨_, occurs w i⟩ (congrArg Prod.fst he)
      (congrFun (congrArg Prod.snd he) i)
  have hc := Fintype.card_le_of_injective code hi
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hc
  have hmul : 2 ^ r * s.card ^ r ≤ Fintype.card β * s.card ^ r := calc
    _ ≤ 2 ^ r * (Fintype.card β * (s.card / 2) ^ r) := Nat.mul_le_mul_left _ hc
    _ = Fintype.card β * (2 * (s.card / 2)) ^ r := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  exact hr.not_ge (Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (Finset.card_pos.mpr hs)))

/-- Iteratively choosing a large covered subset covers `s` by at most `d` outputs when
`s.card < 2 ^ d`. -/
private theorem mn_short_cover {α β : Type} [Fintype β] {r : ℕ} (f : (Fin r → α) → β)
    (hr : Fintype.card β < 2 ^ r) (s : Finset α) (d : ℕ) (hd : s.card < 2 ^ d) :
    ∃ ys : List β, ys.length ≤ d ∧
      (∀ y ∈ ys, ∃ z : Fin r → α, (∀ i, z i ∈ s) ∧ f z = y) ∧
      ∀ x ∈ s, ∃ y ∈ ys, mnCovered f s y x := by
  classical
  induction d generalizing s with
  | zero =>
    have he : s = ∅ := Finset.card_eq_zero.mp (by simpa using hd)
    subst s
    exact ⟨[], by simp⟩
  | succ d ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨[], by simp⟩
    obtain ⟨y, a, ha, hsize, hc⟩ := mn_exists_large_cover f s hs hr
    have hrem : (s \ a).card < 2 ^ d := by
      rw [Finset.card_sdiff_of_subset ha]
      rw [pow_succ] at hd
      omega
    obtain ⟨ys, hlen, hys, hcov⟩ := ih (s \ a) hrem
    have liftMem {x : α} (h : x ∈ s \ a) := (Finset.mem_sdiff.mp h).1
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (show 0 < a.card by omega)
    obtain ⟨z, hz, he, _⟩ := hc x₀ hx₀
    refine ⟨y :: ys, by simpa using hlen, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨z, hz, he⟩
      · obtain ⟨w, hw, he⟩ := hys v hv
        exact ⟨w, fun i => liftMem (hw i), he⟩
    · intro x hx
      by_cases hxa : x ∈ a
      · exact ⟨y, by simp, hc x hxa⟩
      · obtain ⟨v, hv, w, hw, he, hocc⟩ := hcov x (Finset.mem_sdiff.mpr ⟨hx, hxa⟩)
        exact ⟨v, List.mem_cons_of_mem _ hv, w, fun i => liftMem (hw i), he, hocc⟩

private theorem mn_kernelRange_lt (B : ℕ) : 3 ^ B * (B + 1) < 2 ^ (3 * B + 1) := by
  have hpow : B + 1 ≤ 2 ^ B := by
    induction B with
    | zero => decide
    | succ B ih =>
      rw [pow_succ]
      omega
  calc
    _ ≤ 4 ^ B * 2 ^ B := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hpow
    _ = 2 ^ (3 * B) := by
      rw [show 4 = (2 : ℕ) ^ 2 by decide, ← pow_mul, ← pow_add]
      congr 1
      omega
    _ < 2 ^ (3 * B + 1) := by
      rw [pow_succ]
      have h := Nat.pow_pos (n := 3 * B) (by decide : 0 < (2 : ℕ))
      omega

private abbrev MnKernelOutput (B : ℕ) :=
  {p : List Bool × ℕ // p.1.length ≤ B ∧ p.2 ≤ B}

private def mnOutputCode {B : ℕ} (p : MnKernelOutput B) : (Fin B → Option Bool) × Fin (B + 1) :=
  (fun i => p.val.1[i.val]?, ⟨p.val.2, Nat.lt_succ_of_le p.property.2⟩)

private theorem mn_outputCode_injective (B : ℕ) : Function.Injective (@mnOutputCode B) := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · apply List.ext_getElem?
    intro i
    by_cases hi : i < B
    · exact congrFun (congrArg Prod.fst h) ⟨i, hi⟩
    · rw [List.getElem?_eq_none (a.property.1.trans (by omega)),
        List.getElem?_eq_none (b.property.1.trans (by omega))]
  · exact congrArg Fin.val (congrArg Prod.snd h)

private noncomputable instance mnInstFintypeKernelOutput (B : ℕ) : Fintype (MnKernelOutput B) :=
  Fintype.ofInjective _ (mn_outputCode_injective B)

private theorem mn_card_kernelOutput (B : ℕ) :
    Fintype.card (MnKernelOutput B) < 2 ^ (3 * B + 1) := by
  apply lt_of_le_of_lt (Fintype.card_le_of_injective _ (mn_outputCode_injective B))
  simpa using mn_kernelRange_lt B

/-- A short list of rejecting kernel outputs covers every no-input: generic form. -/
private theorem mn_rejecting {α : Type} [Fintype α] {d : ℕ} (hd : Fintype.card α < 2 ^ d)
    (Pr : α → Prop) (B : ℕ) (inp : (Fin (3 * B + 1) → α) → List Bool)
    (W : List Bool → ℕ → Bool) (k : ℕ) (K : List Bool × List Bool → List Bool × ℕ)
    (hk : ∀ u, (K (u, List.replicate k true)).1.length ≤ B ∧
      (K (u, List.replicate k true)).2 ≤ B ∧
      W u k = W (K (u, List.replicate k true)).1 (K (u, List.replicate k true)).2)
    (hgad : ∀ z, W (inp z) k = true → ∃ i, Pr (z i)) :
    ∃ advice : List (MnKernelOutput B), advice.length ≤ d ∧
      (∀ y ∈ advice, W y.val.1 y.val.2 = false) ∧
      ∀ x, ¬ Pr x → ∃ z : Fin (3 * B + 1) → α,
        (∃ i, z i = x) ∧ ∃ y ∈ advice, K (inp z, List.replicate k true) = y.val := by
  classical
  let s := Finset.univ.filter fun x => ¬ Pr x
  let f (z : Fin (3 * B + 1) → α) : MnKernelOutput B :=
    ⟨K (inp z, List.replicate k true), (hk (inp z)).1, (hk (inp z)).2.1⟩
  obtain ⟨ys, hlen, hout, hcov⟩ := mn_short_cover f (mn_card_kernelOutput B) s d
    ((Finset.card_le_univ _).trans_lt hd)
  refine ⟨ys, hlen, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hout y hy
    apply Bool.eq_false_iff.mpr
    intro he
    have hyes := (hk (inp z)).2.2.trans he
    obtain ⟨i, hi⟩ := hgad z hyes
    exact (Finset.mem_filter.mp (hz i)).2 hi
  · intro x hx
    obtain ⟨y, hy, z, _, he, hocc⟩ := hcov x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    exact ⟨z, hocc, y, hy, congrArg Subtype.val he⟩

end OrComp

namespace OrComp

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat

/-! ## Rows: a MONOTONE 3-SAT input as a CNF row with small variables -/

private abbrev MnCNF := List (List (ℕ × Bool))

/-- The variables occurring in a formula, without repetitions. -/
private def mnVars (φ : MnCNF) : List ℕ := (φ.flatten.map Prod.fst).dedup

/-- Renumber the variables of a formula by their position in `mnVars`. -/
private def mnRename (φ : MnCNF) : MnCNF :=
  φ.map fun c => c.map fun l => ((mnVars φ).idxOf l.1, l.2)

/-- Boolean test of `WellFormed`. -/
private def mnWf (i : ℕ × MnCNF) : Bool :=
  i.2.all fun c => decide (c.length = 3) && c.all (fun l => decide (l.1 < i.1)) &&
    (c.all (fun l => l.2) || c.all (fun l => !l.2))

private def mnRowOf (i : ℕ × MnCNF) : MnCNF := if mnWf i then mnRename i.2 else [[]]

/-- The row of a MONOTONE 3-SAT bit string. -/
private def mnRowBits (s : List Bool) : MnCNF := (bitDecode (α := ℕ × MnCNF) s).elim [[]] mnRowOf

private theorem mn_wf_iff (i : ℕ × MnCNF) : mnWf i = true ↔ WellFormed i := by
  simp only [mnWf, WellFormed, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', and_assoc]

private theorem mn_regionSat_iff_of_good (D : Data) (j : ℕ)
    (hgood : ∀ c ∈ D.rows.getD j [], good D.N c = true) :
    D.RegionSat j ↔ ∃ α : ℕ → Bool, ∀ c ∈ D.rows.getD j [], ∃ l ∈ c, α l.1 = l.2 := by
  unfold Data.RegionSat Data.m Data.stage
  have hc (c : ℕ) (hc : c < (D.rows.getD j []).length) :
      clean D.N ((D.rows.getD j []).getD c []) = ((D.rows.getD j []).getD c []).dedup := by
    rw [List.getD_eq_getElem _ _ hc, clean, ite_eq_left (hgood _ (List.getElem_mem hc))]
  constructor
  · rintro ⟨α, h⟩
    refine ⟨α, fun c hm => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    obtain ⟨l, hl, hα⟩ := h i hi
    rw [hc i hi, List.getD_eq_getElem _ _ hi] at hl
    exact ⟨l, List.mem_dedup.mp hl, hα⟩
  · rintro ⟨α, h⟩
    refine ⟨α, fun i hi => ?_⟩
    obtain ⟨l, hl, hα⟩ := h _ (List.getElem_mem hi)
    refine ⟨l, ?_, hα⟩
    rw [hc i hi, List.getD_eq_getElem _ _ hi]
    exact List.mem_dedup.mpr hl

private theorem mn_mem_vars {φ : MnCNF} {c : List (ℕ × Bool)} (hc : c ∈ φ) {l : ℕ × Bool}
    (hl : l ∈ c) :
    l.1 ∈ mnVars φ :=
  List.mem_dedup.mpr (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩)

private theorem mn_exists_mem_map {α β : Type} {l : List α} {f : α → β} {p : β → Prop} :
    (∃ b ∈ l.map f, p b) ↔ ∃ a ∈ l, p (f a) :=
  ⟨fun ⟨_, hb, hp⟩ => let ⟨a, ha, e⟩ := List.mem_map.1 hb; ⟨a, ha, e ▸ hp⟩,
    fun ⟨a, ha, hp⟩ => ⟨f a, List.mem_map_of_mem ha, hp⟩⟩

private theorem mn_rename_sat_iff (i : ℕ × MnCNF) (hw : WellFormed i) :
    (∃ α : ℕ → Bool, ∀ c ∈ mnRename i.2, ∃ l ∈ c, α l.1 = l.2) ↔
      MonotoneThreeSatFeasible i := by
  obtain ⟨n, φ⟩ := i
  simp only [mnRename, List.forall_mem_map, mn_exists_mem_map, MonotoneThreeSatFeasible,
    Cslib.Logic.LegacyPL.CNF.satisfies_def, Cslib.Logic.LegacyPL.CNFClause.satisfies_def]
  constructor
  · rintro ⟨α, h⟩
    refine ⟨(List.range n).map fun t => α ((mnVars φ).idxOf t), by simp, fun c hc => ?_⟩
    obtain ⟨l, hl, hα⟩ := h c hc
    refine ⟨l, hl, ?_⟩
    have hlt : l.1 < n := ((hw c hc).2.1 l hl)
    simp [List.getD_eq_getElem?_getD, hlt, hα]
  · rintro ⟨a, _, h⟩
    refine ⟨fun t => a.getD ((mnVars φ).getD t 0) false, fun c hc => ?_⟩
    obtain ⟨l, hl, hα⟩ := h c hc
    refine ⟨l, hl, ?_⟩
    have hv := mn_mem_vars hc hl
    have hlt := List.idxOf_lt_length_of_mem hv
    simp only
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
    exact hα

private theorem mn_good_rename (N : ℕ) (i : ℕ × MnCNF) (hw : WellFormed i)
    (hN : ∀ c ∈ mnRename i.2, ∀ l ∈ c, l.1 < N) : ∀ c ∈ mnRename i.2, good N c = true := by
  intro c' hc'
  have hN' := hN c' hc'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  obtain ⟨hlen, _, hpol⟩ := hw c hc
  set G := fun l : ℕ × Bool => ((mnVars i.2).idxOf l.1, l.2)
  have hsame : ∃ b, ∀ l ∈ c.map G, l.2 = b := by
    rcases hpol with h | h
    · exact ⟨true, fun l hl => by
        obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
        exact h l0 hl0⟩
    · exact ⟨false, fun l hl => by
        obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
        exact h l0 hl0⟩
  obtain ⟨b, hb⟩ := hsame
  have hnd : ((c.map G).dedup.map Prod.fst).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (List.nodup_dedup _)
    exact Prod.ext hxy ((hb x (List.mem_dedup.mp hx)).trans (hb y (List.mem_dedup.mp hy)).symm)
  have hl3 : (c.map G).dedup.length ≤ 3 := by
    have := (List.dedup_sublist (c.map G)).length_le
    simp only [List.length_map] at this
    omega
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨hnd, hl3⟩, hN'⟩

private theorem mn_regionSat_iff (D : Data) (j : ℕ) (s : List Bool)
    (hrow : D.rows.getD j [] = mnRowBits s)
    (hN : ∀ c ∈ mnRowBits s, ∀ l ∈ c, l.1 < D.N) :
    D.RegionSat j ↔ monotoneThreeSatDec s = true := by
  have hempty (h : D.rows.getD j [] = [[]]) : ¬ D.RegionSat j := by
    rw [mn_regionSat_iff_of_good D j (by rw [h]; simp [good]), h]
    simp
  unfold mnRowBits at hrow hN
  unfold monotoneThreeSatDec
  cases hd : bitDecode (α := ℕ × MnCNF) s with
  | none =>
    simp only [hd, Option.elim] at hrow
    simp only [hempty hrow, false_iff]
    simp
  | some i =>
    simp only [hd, Option.elim, mnRowOf] at hrow hN
    by_cases hw : mnWf i = true
    · rw [ite_eq_left hw] at hrow hN
      have hw' := (mn_wf_iff i).mp hw
      rw [mn_regionSat_iff_of_good D j (hrow ▸ mn_good_rename D.N i hw' hN), hrow,
        mn_rename_sat_iff i hw']
      simp [hw']
    · rw [ite_eq_right hw] at hrow
      have hw' : ¬ WellFormed i := fun h => hw ((mn_wf_iff i).mpr h)
      simp only [hempty hrow, false_iff]
      simp [hw']

private theorem mn_length_flatten_le {β : Type} [MetaMathlibExt.BitstringEncoding β]
    (L : List (List β)) : L.flatten.length ≤ (bitEncode L).length := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.flatten_cons, List.length_append,
      Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_cons, List.length_append,
      MetaMathlibExt.BitstringEncoding.length_delimit]
    have := Cslib.Complexity.PolynomialEncoding.PolyRaw.length_le_encode_list c
    omega

private theorem mn_var_lt (s : List Bool) :
    ∀ c ∈ mnRowBits s, ∀ l ∈ c, l.1 < (bitEncode (mnRowBits s)).length := by
  intro c hc l hl
  unfold mnRowBits at hc ⊢
  cases hd : bitDecode (α := ℕ × MnCNF) s with
  | none =>
    simp only [hd, Option.elim, List.mem_singleton] at hc
    subst hc
    simp at hl
  | some i =>
    simp only [hd, Option.elim, mnRowOf] at hc ⊢
    by_cases hw : mnWf i = true
    · rw [ite_eq_left hw] at hc ⊢
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
      have h1 := List.idxOf_lt_length_of_mem (mn_mem_vars hc0 hl0)
      have h2 : (mnVars i.2).length ≤ (mnRename i.2).flatten.length := by
        have := (List.dedup_sublist (i.2.flatten.map Prod.fst)).length_le
        simp only [mnVars, mnRename, List.length_map] at this ⊢
        simpa [List.length_flatten, Function.comp_def] using this
      have h3 := mn_length_flatten_le (mnRename i.2)
      simp only
      omega
    · rw [ite_eq_right hw] at hc
      simp only [List.mem_singleton] at hc
      subst hc
      simp at hl

end OrComp

namespace OrComp

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ## The verifier and its polynomial running time -/

private theorem mn_polyRaw_wf : PolyRaw mnWf := by
  unfold mnWf
  fun_prop

private theorem mn_polyRaw_vars {α : Type} [BitstringEncoding α] {f : α → MnCNF} (hf : PolyRaw f) :
    PolyRaw (fun a => mnVars (f a)) := by
  unfold mnVars
  fun_prop

private theorem mn_polyRaw_rename : PolyRaw mnRename := by
  unfold mnRename
  have := mn_polyRaw_vars (f := fun p : (MnCNF × List (ℕ × Bool)) × (ℕ × Bool) => p.1.1)
    (by fun_prop)
  fun_prop

private theorem mn_polyRaw_rowOf : PolyRaw mnRowOf := by
  unfold mnRowOf
  exact PolyRaw.ite mn_polyRaw_wf (PolyRaw.comp PolyRaw.snd mn_polyRaw_rename)
    (PolyRaw.const _)

private theorem mn_polyCanonical_cnf : PolyCanonical (ℕ × MnCNF) :=
  polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      polyCanonical_bool)))

private theorem mn_polyDecodable_cnf : PolyDecodable (ℕ × MnCNF) :=
  polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_bool)))

private theorem mn_isPolyTime_rowBits : IsPolyTime mnRowBits :=
  PolyRaw.decodeElim mn_polyCanonical_cnf mn_polyDecodable_cnf mn_polyRaw_rowOf [[]]

/-- The composed instance of a list of inputs, with `u.length` variables. -/
private def mnInp (g : List Bool → List Bool) (u : List Bool) (ws : List (List Bool)) : List Bool :=
  (Data.mk u.length (ws.map fun y => mnRowBits (g y))).inst

private abbrev MnAdv := List Bool × List (List Bool × ℕ)

private def mnCheck (K : List Bool × List Bool → List Bool × ℕ) (g : List Bool → List Bool)
    (t : List Bool × MnAdv × List (List Bool)) : Bool :=
  decide (t.1 ∈ t.2.2) &&
    decide (K (mnInp g t.2.1.1 t.2.2, List.replicate (3 * t.2.1.1.length + 8) true) ∈ t.2.1.2)

private def mnVerifier (K : List Bool × List Bool → List Bool × ℕ) (g : List Bool → List Bool)
    (z : (List Bool × List Bool) × List Bool) : Bool :=
  mnCheck K g (z.1.1, (bitDecode (α := MnAdv) z.1.2).elim ([], []) (fun a => a),
    (bitDecode (α := List (List Bool)) z.2).elim [] (fun a => a))

private theorem mn_polyRaw_check {K : List Bool × List Bool → List Bool × ℕ} (hK : IsPolyTime K)
    {g : List Bool → List Bool} (hg : IsPolyTime g) : PolyRaw (mnCheck K g) := by
  have hrow : PolyRaw (fun y : List Bool => mnRowBits (g y)) :=
    PolyRaw.of_bits (hg.comp mn_isPolyTime_rowBits)
  have hrows : PolyRaw (fun t : List Bool × MnAdv × List (List Bool) =>
      t.2.2.map fun y => mnRowBits (g y)) :=
    PolyRaw.listMap (h := fun t : List Bool × MnAdv × List (List Bool) => t.2.2)
      (f := fun _ y => mnRowBits (g y)) (by fun_prop)
      (PolyRaw.comp (g := fun y => mnRowBits (g y)) PolyRaw.snd hrow)
  have hinp0 : PolyRaw (fun t : List Bool × MnAdv × List (List Bool) =>
      (fun p : List Bool × List MnCNF => (Data.mk p.1.length p.2).inst)
        (t.2.1.1, t.2.2.map fun y => mnRowBits (g y))) :=
    PolyRaw.comp (g := fun p : List Bool × List MnCNF => (Data.mk p.1.length p.2).inst)
      (f := fun t : List Bool × MnAdv × List (List Bool) =>
        (t.2.1.1, t.2.2.map fun y => mnRowBits (g y)))
      (PolyRaw.pair (f := fun t : List Bool × MnAdv × List (List Bool) => t.2.1.1)
      (by fun_prop) hrows) polyRaw_inst
  have hinp : PolyRaw (fun t : List Bool × MnAdv × List (List Bool) => mnInp g t.2.1.1 t.2.2) :=
    hinp0.congr fun t => rfl
  have hrep0 : PolyRaw (fun u : List Bool => List.replicate (3 * u.length + 8) true) :=
    (PolyRaw.of_bits (polyReplicate (Polynomial.C 3 * Polynomial.X + Polynomial.C 8))).congr
      fun u => by simp
  have hrep : PolyRaw (fun t : List Bool × MnAdv × List (List Bool) =>
      List.replicate (3 * t.2.1.1.length + 8) true) :=
    PolyRaw.comp (f := fun t : List Bool × MnAdv × List (List Bool) => t.2.1.1) (by fun_prop)
      hrep0
  have hKr : PolyRaw K := PolyRaw.of_bitsPair hK
  have hk : PolyRaw (fun t : List Bool × MnAdv × List (List Bool) =>
      K (mnInp g t.2.1.1 t.2.2, List.replicate (3 * t.2.1.1.length + 8) true)) :=
    PolyRaw.comp (PolyRaw.pair hinp hrep) hKr
  exact PolyRaw.and_comp
    (PolyRaw.decide_mem (f := fun t : List Bool × MnAdv × List (List Bool) => t.1)
      (l := fun t => t.2.2) (by fun_prop) (by fun_prop))
    (PolyRaw.decide_mem hk (l := fun t : List Bool × MnAdv × List (List Bool) => t.2.1.2)
      (by fun_prop))

private theorem mn_isPolyTime_verifier {K : List Bool × List Bool → List Bool × ℕ}
    (hK : IsPolyTime K)
    {g : List Bool → List Bool} (hg : IsPolyTime g) : IsPolyTime (mnVerifier K g) := by
  have hA : PolyRaw (fun s : List Bool =>
      (bitDecode (α := MnAdv) s).elim ([], []) (fun a => a)) :=
    PolyRaw.of_bits (PolyRaw.decodeElim
      (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
        (polyCanonical_list (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
          polyCanonical_nat)))
      (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
        (polyDecodable_list (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
          polyDecodable_nat)))
      PolyRaw.id ([], []))
  have hW : PolyRaw (fun s : List Bool =>
      (bitDecode (α := List (List Bool)) s).elim [] (fun a => a)) :=
    PolyRaw.of_bits (PolyRaw.decodeElim
      (polyCanonical_list (polyCanonical_list polyCanonical_bool))
      (polyDecodable_list (polyDecodable_list polyDecodable_bool)) PolyRaw.id [])
  have hc := mn_polyRaw_check hK hg
  have h1 : PolyRaw (fun z : (List Bool × List Bool) × List Bool =>
      (bitDecode (α := MnAdv) z.1.2).elim ([], []) (fun a => a)) :=
    PolyRaw.comp (f := fun z : (List Bool × List Bool) × List Bool => z.1.2) (by fun_prop) hA
  have h2 : PolyRaw (fun z : (List Bool × List Bool) × List Bool =>
      (bitDecode (α := List (List Bool)) z.2).elim [] (fun a => a)) :=
    PolyRaw.comp (f := fun z : (List Bool × List Bool) × List Bool => z.2) PolyRaw.snd hW
  exact PolyRaw.isPolyTime (PolyRaw.comp (g := mnCheck K g) (PolyRaw.pair
    (f := fun z : (List Bool × List Bool) × List Bool => z.1.1) (by fun_prop)
    (PolyRaw.pair h1 h2)) hc)

end OrComp

namespace OrComp

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Domains.Biology.ComputationalBiology.FlowDecomposition
open MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat

/-! ## Advice for one input length -/

private theorem mn_encode_list_le {β : Type} [BitstringEncoding β] (l : List β) (b : ℕ)
    (h : ∀ x ∈ l, (bitEncode x).length ≤ b) : (bitEncode l).length ≤ l.length * (2 * b + 1) := by
  induction l with
  | nil => simp [PolyRaw.encode_nil]
  | cons a l ih =>
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

private theorem mn_adv_len (N B : ℕ) (ys : List (MnKernelOutput B)) :
    (bitEncode (List.replicate N true, ys.map Subtype.val)).length ≤
      6 * N + 1 + ys.length * (14 * B + 3) := by
  rw [PolyRaw.encode_pair, List.length_append, length_delimit, length_bitEncode_bits,
    List.length_replicate]
  have h := mn_encode_list_le (ys.map Subtype.val) (7 * B + 1) (fun p hp => by
    obtain ⟨⟨⟨s, m⟩, hs, hm⟩, _, rfl⟩ := List.mem_map.mp hp
    rw [PolyRaw.encode_pair, List.length_append, length_delimit, length_bitEncode_bits,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le.mpr (Nat.lt_two_pow_self : m < 2 ^ m)
    change s.length ≤ B at hs
    change m ≤ B at hm
    omega)
  rw [List.length_map] at h
  have : ys.length * (2 * (7 * B + 1) + 1) = ys.length * (14 * B + 3) := by ring_nf
  omega

private theorem mn_wit_len {n r : ℕ} (z : Fin r → Fin n → Bool) :
    (bitEncode (List.ofFn fun i => List.ofFn (z i))).length ≤ r * (6 * n + 1) := by
  have h := mn_encode_list_le (List.ofFn fun i => List.ofFn (z i)) (3 * n) (fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rw [length_bitEncode_bits, List.length_ofFn])
  rw [List.length_ofFn] at h
  have : r * (2 * (3 * n) + 1) = r * (6 * n + 1) := by ring_nf
  omega

private theorem mn_fixed {L : List Bool → Bool} {g : List Bool → List Bool}
    (hLg : ∀ x, L x = monotoneThreeSatDec (g x)) (n N B : ℕ)
    (hN : ∀ y : List Bool, y.length = n → ∀ c ∈ mnRowBits (g y), ∀ l ∈ c, l.1 < N)
    (K : List Bool × List Bool → List Bool × ℕ)
    (hk : ∀ u, (K (u, List.replicate (3 * N + 8) true)).1.length ≤ B ∧
      (K (u, List.replicate (3 * N + 8) true)).2 ≤ B ∧
      weightSetKfrParam u (3 * N + 8) = weightSetKfrParam (K (u, List.replicate (3 * N + 8) true)).1
        (K (u, List.replicate (3 * N + 8) true)).2) :
    ∃ ys : List (MnKernelOutput B), ys.length ≤ n + 1 ∧
      ∀ x : List Bool, x.length = n → (L x = false ↔ ∃ w : List Bool,
        w.length ≤ (3 * B + 1) * (6 * n + 1) ∧
        mnVerifier K g ((x, bitEncode (List.replicate N true, ys.map Subtype.val)), w) = true) := by
  classical
  let inp (z : Fin (3 * B + 1) → (Fin n → Bool)) : List Bool :=
    mnInp g (List.replicate N true) (List.ofFn fun i => List.ofFn (z i))
  have hcard : Fintype.card (Fin n → Bool) < 2 ^ (n + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
  have hgad : ∀ z, weightSetKfrParam (inp z) (3 * N + 8) = true →
      ∃ i, L (List.ofFn (z i)) = true := by
    intro z h
    let D : Data := ⟨(List.replicate N true).length,
      (List.ofFn fun i => List.ofFn (z i)).map fun y => mnRowBits (g y)⟩
    have hDN : D.N = N := List.length_replicate
    have h' : weightSetKfrParam D.inst (3 * D.N + 8) = true := by rw [hDN]; exact h
    obtain ⟨j, hj, hreg⟩ := D.sound h'
    have hjR : j < 3 * B + 1 := by simpa [D, Data.R] using hj
    refine ⟨⟨j, hjR⟩, ?_⟩
    have hrow : D.rows.getD j [] = mnRowBits (g (List.ofFn (z ⟨j, hjR⟩))) := by
      change ((List.ofFn fun i => List.ofFn (z i)).map fun y => mnRowBits (g y)).getD j [] = _
      rw [List.getD_eq_getElem _ _ (by simpa using hjR), List.getElem_map, List.getElem_ofFn]
    rw [hLg]
    exact (mn_regionSat_iff D j _ hrow (by rw [hDN]; exact hN _ List.length_ofFn)).mp hreg
  obtain ⟨ys, hlen, hno, hcov⟩ := mn_rejecting hcard (fun x => L (List.ofFn x) = true) B inp
    weightSetKfrParam (3 * N + 8) K hk hgad
  refine ⟨ys, hlen, fun x hx => ?_⟩
  subst hx
  constructor
  · intro hLx
    have hnot : ¬ L (List.ofFn x.get) = true := by rw [List.ofFn_get, hLx]; decide
    obtain ⟨z, ⟨i, hi⟩, y, hy, hK⟩ := hcov x.get hnot
    refine ⟨bitEncode (List.ofFn fun i => List.ofFn (z i)), mn_wit_len z, ?_⟩
    simp only [mnVerifier, bitDecode_bitEncode, Option.elim_some, mnCheck, List.length_replicate,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨List.mem_ofFn.mpr ⟨i, by rw [hi, List.ofFn_get]⟩, List.mem_map.mpr ⟨y, hy, hK.symm⟩⟩
  · rintro ⟨w, _, hw⟩
    simp only [mnVerifier, bitDecode_bitEncode, Option.elim_some, mnCheck, List.length_replicate,
      Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨hxw, hkw⟩ := hw
    generalize (bitDecode (α := List (List Bool)) w).elim [] (fun a => a) = ws at hxw hkw
    by_contra hLx
    have hLx' : L x = true := by simpa using hLx
    let D : Data := ⟨(List.replicate N true).length, ws.map fun y => mnRowBits (g y)⟩
    have hDN : D.N = N := List.length_replicate
    have hj : ws.idxOf x < ws.length := List.idxOf_lt_length_of_mem hxw
    have hrow : D.rows.getD (ws.idxOf x) [] = mnRowBits (g x) := by
      change (ws.map fun y => mnRowBits (g y)).getD (ws.idxOf x) [] = _
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_idxOf hj]
    have hreg : D.RegionSat (ws.idxOf x) :=
      (mn_regionSat_iff D _ (g x) hrow (by rw [hDN]; exact hN x rfl)).mpr
        (by rw [← hLg]; exact hLx')
    have hyes := D.complete (j := ws.idxOf x) (by simpa [D, Data.R] using hj) hreg
    rw [hDN] at hyes
    obtain ⟨y, hy, hyK⟩ := List.mem_map.mp hkw
    have h1 := (hk D.inst).2.2
    rw [hyes] at h1
    have h2 := hno y hy
    rw [hyK] at h2
    exact absurd (h1.trans h2) (by decide)

end OrComp

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MetaMathlibExt.ComplexityTheory

/-- **No polynomial kernel for U-k-Flow Routing unless NP ⊆ coNP/poly.** If the U-k-Flow Routing
problem `weightSetKfrParam`, parameterized by the number `k` of prescribed weights, has a
polynomial kernel, then NP ⊆ coNP/poly.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Corollary 15. -/
public theorem np_subset_coNPPoly_of_hasPolyKernel_weightSetKfrParam :
    HasPolyKernel weightSetKfrParam → Cslib.Complexity.NP ⊆ coNPPoly := by
  rintro ⟨q, K, hK, hcorrect⟩ L hL
  obtain ⟨g, hg, hLg⟩ :=
    MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat.monotoneThreeSat_npComplete.2 L hL
  have hrow : Cslib.Complexity.PolynomialEncoding.PolyRaw
      (fun y : List Bool => OrComp.mnRowBits (g y)) :=
    Cslib.Complexity.PolynomialEncoding.PolyRaw.of_bits (hg.comp OrComp.mn_isPolyTime_rowBits)
  obtain ⟨pr, hpr⟩ := Cslib.Complexity.PolynomialEncoding.PolyRaw.length_bound hrow
  let Np : Polynomial ℕ := pr.comp (Polynomial.C 3 * Polynomial.X)
  let Bp : Polynomial ℕ := q.comp (Polynomial.C 3 * Np + Polynomial.C 8)
  have hNe (n : ℕ) : Np.eval n = pr.eval (3 * n) := by simp [Np, Polynomial.eval_comp]
  have hBe (n : ℕ) : Bp.eval n = q.eval (3 * Np.eval n + 8) := by
    simp [Bp, Polynomial.eval_comp]
  have hN (n : ℕ) (y : List Bool) (hy : y.length = n) :
      ∀ c ∈ OrComp.mnRowBits (g y), ∀ l ∈ c, l.1 < Np.eval n := by
    intro c hc l hl
    have h1 := OrComp.mn_var_lt (g y) c hc l hl
    have h2 := hpr y
    rw [Cslib.Complexity.PolynomialEncoding.FrameLoop.length_bitEncode_bits, hy] at h2
    rw [hNe]
    omega
  have hfixed (n : ℕ) := OrComp.mn_fixed hLg n (Np.eval n) (Bp.eval n) (hN n) K
    (fun u => by rw [hBe]; exact hcorrect u _)
  choose ys hlen hver using hfixed
  refine ⟨Polynomial.C 6 * Np + 1 + (Polynomial.X + 1) * (Polynomial.C 14 * Bp + Polynomial.C 3),
    fun n => MetaMathlibExt.BitstringEncoding.bitEncode
      (List.replicate (Np.eval n) true, (ys n).map Subtype.val), fun n => ?_,
    (Polynomial.C 3 * Bp + 1) * (Polynomial.C 6 * Polynomial.X + 1), OrComp.mnVerifier K g,
    OrComp.mn_isPolyTime_verifier hK hg, fun x => ?_⟩
  · have h1 := OrComp.mn_adv_len (Np.eval n) (Bp.eval n) (ys n)
    have h2 := Nat.mul_le_mul_right (14 * Bp.eval n + 3) (hlen n)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_X]
    omega
  · have h := hver x.length x rfl
    change Lᶜ x = true ↔ _
    simp only [Pi.compl_apply, Bool.compl_eq_bnot, Bool.not_eq_true', h, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X]

end WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted
