/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.Basic
import Mathlib.Tactic.FinCases

/-!
# 3-COLOR reduces to ANOTHER 3-COLORING

`col3Dec_polyManyOneRed_anotherThreeColoring` uses a connected graph with four copies
of each vertex. The first three copies either repeat a color or force a common palette
throughout the graph. The fourth makes each vertex address a two-bit extension.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AnotherThreeColoring

/-- An instance: vertex count `n` (vertices `Fin n`), edge list, and the colors
`c(0), …, c(n - 1)` of the given coloring. -/
abbrev AnotherThreeColoringInstance := ℕ × List (ℕ × ℕ) × List ℕ

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : AnotherThreeColoringInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- The given coloring: vertex `v` gets the color `c(v)`, read in `Fin 3` (`Fin.ofNat` reduces
modulo `3`, which is exact because `WellFormed` requires every listed color to be below `3`). -/
def given (i : AnotherThreeColoringInstance) (v : Fin i.1) : Fin 3 :=
  Fin.ofNat 3 (i.2.2.getD v 0)

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), the coloring lists
one color below `3` per vertex, and it is proper. -/
def WellFormed (i : AnotherThreeColoringInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    i.2.2.length = i.1 ∧ (∀ x ∈ i.2.2, x < 3) ∧
      ∀ u v, (Graph i).Adj u v → given i u ≠ given i v

/-- The graph has a proper 3-coloring that is not the given one up to a permutation of the
colors. -/
def AnotherThreeColoringFeasible (i : AnotherThreeColoringInstance) : Prop :=
  ∃ f : (Graph i).Coloring (Fin 3), ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ v, f v = σ (given i v)

open Classical in
/-- ANOTHER 3-COLORING as a decision problem over bitstrings. -/
noncomputable def anotherThreeColoringDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := AnotherThreeColoringInstance) x with
  | some i => decide (WellFormed i ∧ AnotherThreeColoringFeasible i)
  | none => false

section Helpers

open Cslib.Complexity.Karp Cslib.Complexity Cslib.CookLevin
open GraphColoring.Hardness GraphColoring.Transducer
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap

private abbrev Edges := List (ℕ × ℕ)

-- Connectivity expressed by propagation of arbitrary predicates along edges.
private def Stable (P : ℕ → Prop) (es : Edges) :=
  ∀ e ∈ es, P e.1 ↔ P e.2

private def Joined (n : ℕ) (es : Edges) :=
  ∀ P, Stable P es → ∀ v < n, P v ↔ P 0

private def Linked (s : ColSt) := 3 ≤ s.next ∧ Joined s.next s.em

private lemma occ_link (s : ColSt) (l : ℕ × Bool) (h : Linked s) :
    Linked (colOcc l s).1 := by
  obtain ⟨hn, hj⟩ := h
  unfold Linked colOcc
  dsimp only
  refine ⟨by omega, fun P hp v hv => ?_⟩
  have old := hj P (fun e he => hp e (by simp [he]))
  have hx := hp (s.next, 2) (by simp)
  have hy := hp (s.next + 1, 2) (by simp)
  rcases (show v < s.next ∨ v = s.next ∨ v = s.next + 1 by omega) with h | rfl | rfl
  · exact old _ h
  · exact hx.trans (old 2 (by omega))
  · exact hy.trans (old 2 (by omega))

private lemma or_link (s : ColSt) (a o : ℕ) (h : Linked s) :
    Linked (colOr a o s).1 := by
  obtain ⟨hn, hj⟩ := h
  unfold Linked colOr
  dsimp only
  refine ⟨by omega, fun P hp v hv => ?_⟩
  have old := hj P (fun e he => hp e (by simp [he]))
  have hw : P (s.next + 2) ↔ P 0 := (hp (s.next + 2, 2) (by simp)).trans (old 2 (by omega))
  rcases (show v < s.next ∨ v = s.next ∨ v = s.next + 1 ∨ v = s.next + 2 by omega)
    with h | rfl | rfl | rfl
  · exact old _ h
  · exact (hp (s.next, s.next + 2) (by simp)).trans hw
  · exact (hp (s.next + 1, s.next + 2) (by simp)).trans hw
  · exact hw

private lemma lits_link (ls : List (ℕ × Bool)) (o : ℕ) (s : ColSt) (h : Linked s) :
    Linked (colLits ls o s) := by
  induction ls generalizing o s with
  | nil =>
    rw [colLits]
    exact ⟨h.1, fun P hp => h.2 P (fun e he => hp e (List.mem_append_left _ he))⟩
  | cons l ls ih =>
    rw [colLits]
    exact ih _ _ (or_link _ _ _ (occ_link s l h))

private lemma clause_link (ls : List (ℕ × Bool)) (s : ColSt) (h : Linked s) :
    Linked (colClause ls s) := by
  unfold colClause
  split
  · obtain ⟨hn, hj⟩ := h
    unfold Linked
    dsimp only
    refine ⟨by omega, fun P hp v hv => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h | rfl
    · exact hj P (fun e he => hp e (by simp [he])) _ h
    · exact hp (s.next, 0) (by simp)
  · exact lits_link _ _ _ (occ_link _ _ h)

private lemma palette_joined (n : ℕ) (es : Edges)
    (h : ∀ v, 0 < v → v < n → (0, v) ∈ es) : Joined n es := by
  intro P hp v hv
  rcases Nat.eq_zero_or_pos v with rfl | h'
  · rfl
  · exact (hp (0, v) (h v h' hv)).symm

private lemma source_range (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ 3 ≤ n ∧ Joined n es ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  split
  · rename_i φ _
    have aux : ∀ (cs : Cslib.Logic.LegacyPL.CNF) (s : ColSt), Linked s →
        Linked (cs.foldl (fun t c => colClause c t) s) := by
      intro cs
      induction cs with
      | nil => exact fun _ h => h
      | cons c cs ih => exact fun s h => ih _ (clause_link c s h)
    have h : Linked (colSt φ) :=
      aux φ.reverse _ ⟨le_rfl, palette_joined _ _ (by
        intro v hv hv'; change v < 3 at hv'; simp; omega)⟩
    refine ⟨_, _, rfl, h.1, fun P hp => h.2 P (fun e he => hp e (List.mem_reverse.mpr he)), ?_⟩
    exact fun e he => (colGood_colSt φ).em_lt e (List.mem_reverse.mp he)
  · refine ⟨_, _, rfl, by decide, palette_joined _ _ ?_, by decide⟩
    intro v hv hv'
    simp
    omega

private lemma gad_stable (P : ℕ → Prop) (es : Edges) (c : ℕ)
    (h : Stable P (gad c es)) : Stable P es ∧
      ((∀ v < c, P v ↔ P 0) → (∀ e ∈ es, e.1 < c) →
        ∀ v < c + 3 * es.length, P v ↔ P 0) := by
  induction es generalizing c with
  | nil => exact ⟨fun _ he => by simp at he, by simp⟩
  | cons e es ih =>
    obtain ⟨u, w⟩ := e
    rw [gad] at h
    have a : P u ↔ P c := h (u, c) (by simp [gadget])
    have b : P u ↔ P (c + 1) := h (u, c + 1) (by simp [gadget])
    have d : P (c + 2) ↔ P c := h (c + 2, c) (by simp [gadget])
    have f : P (c + 2) ↔ P w := h (c + 2, w) (by simp [gadget])
    obtain ⟨ht, hi⟩ := ih (c + 3) (fun e he => h e (List.mem_append_right _ he))
    constructor
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact a.trans (d.symm.trans f)
      · exact ht _ he
    · intro old hb v hv
      have hu := old u (hb (u, w) (by simp))
      apply hi _ (fun e he => Nat.lt_trans (hb e (by simp [he])) (by omega)) v
        (by simp only [List.length_cons] at hv; omega)
      intro i hi'
      rcases (show i < c ∨ i = c ∨ i = c + 1 ∨ i = c + 2 by omega) with hh | rfl | rfl | rfl
      · exact old _ hh
      · exact a.symm.trans hu
      · exact b.symm.trans hu
      · exact d.trans (a.symm.trans hu)

private abbrev Slot := Fin 4
private abbrev Pair := Slot × Slot

private def shade (i : Slot) : Fin 3 := Fin.ofNat 3 i.val

private def pairs : List Pair :=
  [(0, 1), (0, 2), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (3, 1), (3, 2)]

private lemma pairs_spec : ∀ i j : Slot, (i, j) ∈ pairs ↔ shade i ≠ shade j := by decide

private def addr (v : ℕ) (i : Slot) := 4 * v + i.val

private lemma addr_inj {u v : ℕ} {i j : Slot} (h : addr u i = addr v j) :
    u = v ∧ i = j := by
  have hi : i.val < 4 := i.isLt
  have hj : j.val < 4 := j.isLt
  unfold addr at h
  refine ⟨by omega, Fin.ext ?_⟩
  omega

private def liftEdge (p : Pair) (e : ℕ × ℕ) := (addr e.1 p.1, addr e.2 p.2)

private lemma lift_inj {p q : Pair} {e d : ℕ × ℕ} (h : liftEdge p e = liftEdge q d) :
    p = q ∧ e = d := by
  obtain ⟨hu, hi⟩ := addr_inj (congrArg Prod.fst h)
  obtain ⟨hv, hj⟩ := addr_inj (congrArg Prod.snd h)
  exact ⟨Prod.ext hi hj, Prod.ext hu hv⟩

private def expand (es : Edges) (ps : List Pair) :=
  ps.flatMap fun p => es.map (liftEdge p)

private lemma expand_nodup (es : Edges) (he : es.Nodup) (ps : List Pair) (hp : ps.Nodup) :
    (expand es ps).Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hp
    rw [expand, List.flatMap_cons, List.nodup_append]
    refine ⟨he.map (fun _ _ h => (lift_inj h).2), ih ht, ?_⟩
    intro a ha b hb hab
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, hq, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hb
    exact hn ((lift_inj hab).1.symm ▸ hq)

private lemma mem_expand {es : Edges} {e : ℕ × ℕ} :
    e ∈ expand es pairs ↔ ∃ i j : Slot, shade i ≠ shade j ∧
      ∃ d ∈ es, liftEdge (i, j) d = e := by
  simp only [expand, List.mem_flatMap, List.mem_map, Prod.exists, pairs_spec]

private def Simple (n : ℕ) (es : Edges) :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es

private lemma expand_simple {n : ℕ} {es : Edges} (h : Simple n es) :
    Simple (4 * n) (expand es pairs) := by
  refine ⟨expand_nodup _ h.1 _ (by decide), fun e he => ?_⟩
  obtain ⟨i, j, _, d, hd, rfl⟩ := mem_expand.mp he
  obtain ⟨ha, hb, hc, hr⟩ := h.2 d hd
  dsimp only [liftEdge, addr]
  refine ⟨by omega, by omega, by omega, fun hrev => ?_⟩
  obtain ⟨k, l, _, a, ha', heq⟩ := mem_expand.mp hrev
  have eq : a = (d.2, d.1) :=
    (lift_inj (show liftEdge (k, l) a = liftEdge (j, i) (d.2, d.1) from heq)).2
  exact hr (eq ▸ ha')

private def colors : ℕ → List ℕ
  | 0 => []
  | n + 1 => 0 :: 1 :: 2 :: 0 :: colors n

private lemma colors_good (n : ℕ) :
    (colors n).length = 4 * n ∧ ∀ x ∈ colors n, x < 3 := by
  induction n with
  | zero => simp [colors]
  | succ n ih => simpa [colors, ih.1, Nat.mul_succ] using ih.2

private def build (n : ℕ) (es : Edges) : AnotherThreeColoringInstance :=
  (4 * n, expand es pairs, colors n)

private lemma color_at (n v : ℕ) (i : Slot) (hv : v < n) :
    Fin.ofNat 3 ((colors n).getD (addr v i) 0) = shade i := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    cases v with
    | zero => rw [colors]; fin_cases i <;> simp [addr, shade, List.getD]
    | succ v =>
      rw [show addr (v + 1) i = addr v i + 4 by unfold addr; omega]
      exact ih v (by omega)

private lemma well_formed {n : ℕ} {es : Edges} (h : Simple n es) :
    WellFormed (build n es) := by
  have proper : ∀ a b : Fin (4 * n), (a.val, b.val) ∈ expand es pairs →
      given (build n es) a ≠ given (build n es) b := by
    intro a b hm
    obtain ⟨i, j, hn, d, hd, he⟩ := mem_expand.mp hm
    obtain ⟨ha, hb⟩ := Prod.mk.inj he
    unfold given
    dsimp only [build]
    rw [← ha, ← hb, color_at _ _ _ (h.2 d hd).1, color_at _ _ _ (h.2 d hd).2.1]
    exact hn
  refine ⟨expand_simple h, (colors_good n).1, (colors_good n).2, fun u v huv => ?_⟩
  obtain ⟨-, he | he⟩ := (SimpleGraph.fromRel_adj _ _ _).mp huv
  · exact proper _ _ he
  · exact (proper _ _ he).symm

private lemma forward {n : ℕ} {es : Edges} (hn : 3 ≤ n)
    (c : ℕ → Fin 3) (hc : ColProper c es) : AnotherThreeColoringFeasible (build n es) := by
  have hp : ColProper (fun v => c (v / 4)) (expand es pairs) := by
    intro e he
    obtain ⟨i, j, _, d, hd, rfl⟩ := mem_expand.mp he
    dsimp only [liftEdge, addr]
    rw [show (4 * d.1 + i.val) / 4 = d.1 by omega, show (4 * d.2 + j.val) / 4 = d.2 by omega]
    exact hc _ hd
  refine ⟨SimpleGraph.Coloring.mk (fun i => c (i.val / 4)) ?_, ?_⟩
  · intro i j h
    obtain ⟨-, he | he⟩ := (SimpleGraph.fromRel_adj _ _ _).mp h
    · exact hp _ he
    · exact (hp _ he).symm
  · rintro ⟨σ, hσ⟩
    have h (i : Slot) : c 0 = σ (shade i) := by
      have hv : addr 0 i < 4 * n := by unfold addr; omega
      have a := hσ ⟨addr 0 i, hv⟩
      change c (addr 0 i / 4) = σ (Fin.ofNat 3 ((colors n).getD (addr 0 i) 0)) at a
      rwa [color_at _ _ _ (by omega), show addr 0 i / 4 = 0 by unfold addr; omega] at a
    exact (by decide : shade 0 ≠ shade 1) (σ.injective ((h 0).symm.trans (h 1)))

private lemma shade_cast (i : Fin 3) : shade i.castSucc = i := by fin_cases i <;> rfl

-- A rainbow on one row forces all four entries of an adjacent row.
private lemma force_row (a b : Slot → Fin 3) (σ : Equiv.Perm (Fin 3))
    (ha : ∀ i : Fin 3, a i.castSucc = σ i)
    (hab : ∀ i j, shade i ≠ shade j → a i ≠ b j) (j : Slot) : b j = σ (shade j) := by
  obtain ⟨i, hi⟩ := σ.surjective (b j)
  by_cases h : i = shade j
  · rw [← h, hi]
  · exact (hab i.castSucc j (by rwa [shade_cast]) ((ha i).trans hi)).elim

private lemma all_rows {n : ℕ} {es : Edges} (hn : 3 ≤ n) (hj : Joined n es)
    (hsim : Simple n es)
    (r : ℕ → Slot → Fin 3)
    (hr : ∀ e ∈ es, ∀ i j, shade i ≠ shade j → r e.1 i ≠ r e.2 j)
    (v : ℕ) (hv : v < n) (hi : Function.Injective (fun i : Fin 3 => r v i.castSucc)) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ u < n, ∀ i, r u i = σ (shade i) := by
  let σ := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)
  let P := fun u => ∀ i : Fin 3, r u i.castSucc = σ i
  have hs : Stable P es := by
    intro e he
    constructor
    · intro h i
      rw [force_row _ _ σ h (hr e he), shade_cast]
    · intro h i
      have rev := fun i j (hij : shade i ≠ shade j) => (hr e he j i hij.symm).symm
      rw [force_row _ _ σ h rev, shade_cast]
  have hp (u : ℕ) (hu : u < n) : P u :=
    (hj P hs u hu).mpr ((hj P hs v hv).mp (fun _ => rfl))
  refine ⟨σ, fun u hu i => ?_⟩
  by_contra h
  have avoid : Stable (fun w => w ≠ u) es := by
    intro e he
    constructor
    · intro _ heq
      subst u
      apply h
      apply force_row _ _ σ _ (hr e he)
      exact hp _ (hsim.2 e he).1
    · intro _ heq
      subst u
      apply h
      apply force_row _ _ σ _ (fun i j hij => (hr e he j i hij.symm).symm)
      exact hp _ (hsim.2 e he).2.1
  have hu0 : u = 0 := by simpa [eq_comm] using (hj _ avoid u hu)
  exact (hj _ avoid 1 (by omega)).mp (by simp [hu0]) hu0.symm

private lemma backward {n : ℕ} {es : Edges} (hn : 3 ≤ n) (hj : Joined n es)
    (hs : Simple n es) (h : AnotherThreeColoringFeasible (build n es)) :
    ∃ c, ColProper c es := by
  classical
  obtain ⟨f, hf⟩ := h
  let g (k : ℕ) := if h : k < 4 * n then f ⟨k, h⟩ else 0
  let r (u : ℕ) (i : Slot) := g (addr u i)
  have hg : ColProper g (expand es pairs) := by
    intro e he
    obtain ⟨ha, hb, hd, -⟩ := (expand_simple hs).2 e he
    simp only [g, ha, hb, dite_true]
    exact f.valid ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun h => hd (congrArg Fin.val h), Or.inl he⟩)
  have hr : ∀ e ∈ es, ∀ i j, shade i ≠ shade j → r e.1 i ≠ r e.2 j :=
    fun e he i j hij => hg (liftEdge (i, j) e) (mem_expand.mpr ⟨i, j, hij, e, he, rfl⟩)
  have rep (v : ℕ) (hv : v < n) : ∃ i j : Fin 3,
      r v i.castSucc = r v j.castSucc ∧ i ≠ j := by
    by_contra! h
    obtain ⟨σ, hσ⟩ := all_rows hn hj hs r hr v hv (fun {i j} => h i j)
    apply hf
    refine ⟨σ, fun u => ?_⟩
    have hu : u.val < 4 * n := u.isLt
    let i : Slot := ⟨u.val % 4, by omega⟩
    have hu' : u.val / 4 < n := by omega
    have he : addr (u.val / 4) i = u.val := by dsimp only [addr, i]; omega
    have eq := hσ _ hu' i
    unfold r g at eq
    rw [he, dite_eq_left hu] at eq
    change f u = σ (Fin.ofNat 3 ((colors n).getD u.val 0))
    rw [eq, ← color_at _ _ i hu', he]
  choose a b hab using rep
  let c (v : ℕ) := if h : v < n then r v (a v h).castSucc else 0
  refine ⟨c, fun e he => ?_⟩
  obtain ⟨hu, hv, -⟩ := hs.2 e he
  simp only [c, hu, hv, dite_true]
  by_cases h : a e.1 hu = a e.2 hv
  · rw [(hab _ hu).1]
    exact hr e he _ _ (by rw [shade_cast, shade_cast, ← h]; exact (hab _ hu).2.symm)
  · exact hr e he _ _ (by rwa [shade_cast, shade_cast])

private lemma build_correct {n : ℕ} {es : Edges} (hn : 3 ≤ n) (hj : Joined n es)
    (hs : Simple n es) :
    anotherThreeColoringDec (bitEncode (build n es)) = true ↔
      (edgeGraph n es).Colorable 3 := by
  simp only [anotherThreeColoringDec, bitDecode_bitEncode, decide_eq_true_eq,
    well_formed hs, true_and]
  rw [colorable_iff_exists_colProper (fun e he =>
    ⟨(hs.2 e he).1, (hs.2 e he).2.1, (hs.2 e he).2.2.1⟩)]
  exact ⟨backward hn hj hs, fun ⟨c, hc⟩ => forward hn c hc⟩

-- Each nonzero vertex number acquires two low bits. Zero has empty encoding,
-- so its copies use the ordinary encodings of the slot numbers.
private abbrev Word := List Bool

private def low (i : Slot) : Word := [decide (i.val % 2 = 1), decide (i.val / 2 = 1)]

private def tag (i : Slot) : Word → Word
  | [] => bitEncode i.val
  | b :: bs => low i ++ b :: bs

private lemma tag_eq (i : Slot) (v : ℕ) : tag i (bitEncode v) = bitEncode (addr v i) := by
  by_cases hv : v = 0
  · subst v
    rw [show addr 0 i = i.val by simp [addr]]
    rfl
  have hi : i.val < 4 := i.isLt
  have h : addr v i ≠ 0 := by unfold addr; omega
  have h' : addr v i / 2 ≠ 0 := by unfold addr; omega
  have ha : addr v i % 2 = i.val % 2 := by unfold addr; omega
  have hb : addr v i / 2 % 2 = i.val / 2 := by unfold addr; omega
  have hc : addr v i / 2 / 2 = v := by unfold addr; omega
  rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat,
    TM2Recursive.encodeNat_eq_cons h, TM2Recursive.encodeNat_eq_cons h', ha, hb, hc,
    TM2Recursive.encodeNat_eq_cons hv]
  rfl

-- States 0, 1 and 2 read the first endpoint (start, payload, delimiter).
-- States 3 and 4 read the second endpoint (start, payload).
private def edgeStep (p : Pair) (q : Fin 5) (b : Bool) : Fin 5 × Word :=
  if q = 0 then
    if b then (1, (low p.1).flatMap (fun a => [true, a]) ++ [true])
    else (3, delimit (bitEncode p.1.val))
  else if q = 1 then (2, [b])
  else if q = 2 then (if b then 1 else 3, [b])
  else if q = 3 then (4, low p.2 ++ [b])
  else (4, [b])

private def edgeEnd (p : Pair) (q : Fin 5) : Word :=
  if q = 3 then bitEncode p.2.val else []

private lemma edge_scan (p : Pair) (x y : Word) :
    scan (edgeStep p) (edgeEnd p) 0 (delimit x ++ y) =
      delimit (tag p.1 x) ++ tag p.2 y := by
  have copy (z : Word) : scan (edgeStep p) (edgeEnd p) 4 z = z := by
    induction z with
    | nil => rfl
    | cons b bs ih => exact congrArg (b :: ·) ih
  have snd : scan (edgeStep p) (edgeEnd p) 3 y = tag p.2 y := by
    cases y with
    | nil => rfl
    | cons b bs => exact congrArg (fun t => low p.2 ++ b :: t) (copy bs)
  have fst (z : Word) : scan (edgeStep p) (edgeEnd p) 2 (delimit z ++ y) =
      delimit z ++ tag p.2 y := by
    induction z with
    | nil => exact congrArg (false :: ·) snd
    | cons b bs ih => exact congrArg (fun t => true :: b :: t) ih
  cases x with
  | nil => exact congrArg (delimit (bitEncode p.1.val) ++ ·) snd
  | cons b bs =>
    rw [tag, delimit_append]
    exact congrArg (fun t => (low p.1).flatMap (fun a => [true, a]) ++ true :: b :: t) (fst bs)

private def pass (p : Pair) := frameMap (edgeStep p) (edgeEnd p) 0

private lemma pass_eq (p : Pair) (es : Edges) :
    pass p (bitEncode es) = bitEncode (es.map (liftEdge p)) := by
  have aux (e : ℕ × ℕ) :
      scan (edgeStep p) (edgeEnd p) 0 (bitEncode e) = bitEncode (liftEdge p e) := by
    change scan _ _ _ (delimit (bitEncode e.1) ++ bitEncode e.2) =
      delimit (bitEncode (addr e.1 p.1)) ++ bitEncode (addr e.2 p.2)
    rw [edge_scan, tag_eq, tag_eq]
  change frameMap _ _ _ ((es.map bitEncode).map delimit).flatten =
    (((es.map (liftEdge p)).map bitEncode).map delimit).flatten
  rw [frameMap_frames]
  simp only [List.map_map, Function.comp_def, aux]

private def passes (ps : List Pair) (x : Word) := ps.flatMap (fun p => pass p x)

private lemma poly_passes (ps : List Pair) : IsPolyTime (passes ps) := by
  induction ps with
  | nil =>
    have h : scan (fun (_ : Unit) (_ : Bool) => ((), [])) (fun _ => []) () =
        fun _ => [] := by
      funext x
      induction x with
      | nil => rfl
      | cons _ _ ih => exact ih
    rw [show passes [] = fun _ => [] from rfl, ← h]
    exact polyScan _ _ _
  | cons p ps ih => exact polyAppend (polyFrameMap (edgeStep p) (edgeEnd p) 0) ih

private lemma encode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change (((xs ++ ys).map bitEncode).map delimit).flatten =
    ((xs.map bitEncode).map delimit).flatten ++ ((ys.map bitEncode).map delimit).flatten
  simp

private lemma passes_eq (ps : List Pair) (es : Edges) :
    passes ps (bitEncode es) = bitEncode (expand es ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change pass p (bitEncode es) ++ passes ps (bitEncode es) =
      bitEncode (es.map (liftEdge p) ++ expand es ps)
    rw [encode_append, pass_eq, ih]

private lemma colors_add (m n : ℕ) : colors (m + n) = colors m ++ colors n := by
  induction m with
  | zero => simp [colors]
  | succ m ih => simp [Nat.succ_add, colors, ih]

-- The initial run of ones counts vertices. Each pair of terminating zeros
-- after that describes one edge, hence three fresh gadget vertices.
private def colorStep (q : Option Bool) (b : Bool) : Option Bool × Word :=
  match q, b with
  | none, true => (none, bitEncode (colors 1))
  | none, false => (some false, [])
  | some a, true => (some a, [])
  | some false, false => (some true, [])
  | some true, false => (some false, bitEncode (colors 3))

private def paint := scan colorStep (fun _ => []) none

private lemma paint_eq (n : ℕ) (es : Edges) :
    paint (encodeE n es) = bitEncode (colors (n + 3 * es.length)) := by
  have skip (a : Bool) (k : ℕ) (z : Word) :
      scan colorStep (fun _ => []) (some a) (List.replicate k true ++ z) =
        scan colorStep (fun _ => []) (some a) z := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ]; exact ih
  have tail : scan colorStep (fun _ => []) (some false) (edgeBits es) =
      bitEncode (colors (3 * es.length)) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [show edgeBits (e :: es) = List.replicate e.1 true ++ false ::
          (List.replicate e.2 true ++ false :: edgeBits es) by simp [edgeBits],
        skip, scan]
      change scan colorStep (fun _ => []) (some true)
        (List.replicate e.2 true ++ false :: edgeBits es) = _
      rw [skip, scan, List.length_cons,
        show 3 * (es.length + 1) = 3 + 3 * es.length by omega, colors_add, encode_append]
      exact congrArg (bitEncode (colors 3) ++ ·) ih
  rw [encodeE_eq, paint]
  induction n with
  | zero => rw [Nat.zero_add]; exact tail
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan,
      show n + 1 + 3 * es.length = 1 + (n + 3 * es.length) by omega, colors_add, encode_append]
    exact congrArg (bitEncode (colors 1) ++ ·) ih

private def transform (x : Word) : Word :=
  delimit (low 0 ++ field true false (convF x)) ++
    (delimit (passes pairs (field true false (field false true (convF x)))) ++ paint x)

private lemma poly_transform : IsPolyTime transform := by
  have h : IsPolyTime (fun _ : Word => low 0) := by
    have he : scan (fun (_ : Unit) (_ : Bool) => ((), [])) (fun _ => low 0) () =
        fun _ => low 0 := by
      funext x
      induction x with
      | nil => rfl
      | cons _ _ ih => exact ih
    rw [← he]
    exact polyScan _ _ _
  have hv := isPolyTime_convF.comp (polyField true false)
  have he := ((isPolyTime_convF.comp (polyField false true)).comp (polyField true false)).comp
    (poly_passes pairs)
  exact polyAppend ((polyAppend h hv).comp polyDelimit)
    (polyAppend (he.comp polyDelimit) (polyScan colorStep (fun _ => []) none))

private lemma transform_eq (n : ℕ) (es : Edges) (hn : 3 ≤ n) :
    transform (encodeE n es) = bitEncode (build (n + 3 * es.length) (gad n es)) := by
  let m := n + 3 * es.length
  have hc : bitEncode (target n es) =
      delimit (bitEncode m) ++ (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)) := rfl
  have hm : low 0 ++ bitEncode m = bitEncode (4 * m) := by
    have h := tag_eq 0 m
    rw [BinaryNatEncoding.bitEncode_nat, TM2Recursive.encodeNat_eq_cons
      (show m ≠ 0 by unfold m; omega)] at h
    rw [BinaryNatEncoding.bitEncode_nat, TM2Recursive.encodeNat_eq_cons
      (show m ≠ 0 by unfold m; omega)]
    exact h
  rw [transform, convF_encodeE, hc, paint_eq]
  simp only [field_delimit, ite_true, Bool.false_eq_true, ite_false, List.append_nil,
    List.nil_append, passes_eq, hm]
  rfl

private lemma via_sat : Cslib.Complexity.PolyManyOneRed satDec anotherThreeColoringDec := by
  refine ⟨transform ∘ reduceCol, isPolyTime_reduceCol.comp poly_transform, fun x => ?_⟩
  obtain ⟨n, es, he, hn, hj, hb⟩ := source_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, transform_eq n es hn]
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n :=
    fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have hs : Simple (n + 3 * es.length) (gad n es) := by
    obtain ⟨hd, hm⟩ := gad_good n es n le_rfl hb'
    exact ⟨hd, fun e h => (hm e h).2⟩
  have hg : Joined (n + 3 * es.length) (gad n es) := by
    intro P hp
    obtain ⟨ht, hw⟩ := gad_stable P es n hp
    exact hw (hj P ht) (fun e h => (hb e h).1)
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, build_correct (by omega) hg hs, and_iff_right hb']
  exact (colorable_target_iff hb).symm

end Helpers

/-- **3-COLOR reduces to ANOTHER 3-COLORING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Dailey (1980), as recorded by Shalu and Antony (2024). -/
public theorem col3Dec_polyManyOneRed_anotherThreeColoring :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.col3Dec anotherThreeColoringDec
    := by
  exact (Cslib.Complexity.CookLevin.Hardness.satDec_npHard _
    Cslib.Complexity.Karp.col3Dec_mem_NP).trans via_sat

end MetaMathlibExt.Complexity.NPComplete.AnotherThreeColoring
