/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CUT INTO ACYCLIC SUBGRAPHS is NP-complete

Source:
D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 3 (1982), 182-195,
doi:10.1016/0196-6774(82)90018-9, problem [7] CUT INTO ACYCLIC SUBGRAPHS (reference: P. Gács,
"Partitioning a directed graph into two acyclic subgraphs is NP-complete", manuscript (1981);
transformation from 3SAT);
D. Bokal, G. Fijavž, M. Juvan, P. M. Kayll and B. Mohar, "The circular chromatic number of a
digraph", J. Graph Theory 46 (2004), 227-240, doi:10.1002/jgt.20003.
-/
module

public import CSLibExt.Complexity.NPComplete.CutIntoAcyclicSubgraphsMemNP
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sigma
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# 3SAT reduces to CUT INTO ACYCLIC SUBGRAPHS

Together with `cutIntoAcyclicSubgraphs_mem_NP` this gives NP-completeness. The reduction here
uses MONOTONE 3-SAT, in which the three literals of a clause have a common polarity.

Vertices `0` and `1` are the false and true anchors. Opposite arcs (a digon) force their colours
to differ. Vertex `x + 2` represents variable `x`. Each clause gets three fresh occurrence
vertices, each joined by a digon to its variable, hence coloured oppositely. A directed cycle
passes through the anchor for the clause polarity and the three occurrences in order. The cycle
is monochromatic exactly when the clause is false. Conversely, from a satisfying assignment we
give a global rank increasing along every monochromatic arc, even at shared anchors.

The construction writes only two arcs plus ten per well-formed clause. In particular it never
enumerates the possibly exponentially many variables specified by the binary variable count.
Decoding failures and ill-formed instances both map to a fixed malformed graph.

The reduction is derived here. The last step of the rank argument follows
`CutIntoAcyclicSubgraphsMemNP`; the encoding proof uses the `PolyRaw` approach of
`CircuitSatHardness` and checks the clause conditions of `Karp.MonotoneThreeSat`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CutIntoAcyclicSubgraphs

open BitstringEncoding ComplexityTheory
open Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MonotoneThreeSat (MonotoneThreeSatInstance MonotoneThreeSatFeasible monotoneThreeSatDec)

/-! ### The construction -/

private def base (n j : ℕ) : ℕ := n + 2 + 3 * j

private def block (n : ℕ) (t : CNFClause × ℕ) : List (ℕ × ℕ) :=
  let a := if t.1.all Prod.snd then 1 else 0
  let b := base n t.2
  [(a, b), (b, b + 1), (b + 1, b + 2), (b + 2, a)] ++
    t.1.zipIdx.flatMap fun l => [(b + l.2, l.1.1 + 2), (l.1.1 + 2, b + l.2)]

private def graph (i : MonotoneThreeSatInstance) : CutIntoAcyclicSubgraphsInstance :=
  (base i.1 i.2.length, (0, 1) :: (1, 0) :: i.2.zipIdx.flatMap (block i.1))

private theorem triple {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i)
    {c : CNFClause} (hc : c ∈ i.2) :
    ∃ (x y z : ℕ) (p : Bool), c = [(x, p), (y, p), (z, p)] ∧ x < i.1 ∧ y < i.1 ∧ z < i.1 := by
  obtain ⟨hl, hb, hp⟩ := hw c hc
  obtain ⟨⟨x, p⟩, ⟨y, q⟩, ⟨z, r⟩, rfl⟩ := List.length_eq_three.mp hl
  simp only [List.forall_mem_cons] at hb hp
  obtain ⟨hx, hy, hz, -⟩ := hb
  rcases hp with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ <;>
    exact ⟨x, y, z, _, rfl, hx, hy, hz⟩

private theorem block_triple (n j x y z : ℕ) (p : Bool) :
    block n ([(x, p), (y, p), (z, p)], j) =
      let b := base n j
      [(p.toNat, b), (b, b + 1), (b + 1, b + 2), (b + 2, p.toNat),
       (b, x + 2), (x + 2, b), (b + 1, y + 2), (y + 2, b + 1),
       (b + 2, z + 2), (z + 2, b + 2)] := by
  cases p <;> rfl

/-! ### Arc bounds and uniqueness -/

-- The larger endpoint identifies the clause, even with repeated literals or clauses.
private theorem block_spec {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i)
    (t : CNFClause × ℕ) (ht : t ∈ i.2.zipIdx) :
    (block i.1 t).Nodup ∧ ∀ e ∈ block i.1 t,
      base i.1 t.2 ≤ max e.1 e.2 ∧ max e.1 e.2 < base i.1 t.2 + 3 ∧ e.1 ≠ e.2 := by
  obtain ⟨c, j⟩ := t
  obtain ⟨x, y, z, p, rfl, hx, hy, hz⟩ := triple hw
    (List.mem_iff_getElem?.mpr ⟨j, List.mem_zipIdx_iff_getElem?.mp ht⟩)
  have hp := p.toNat_le
  rw [block_triple]
  dsimp only [base]
  constructor
  · simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      List.nodup_nil, or_false, and_true, not_or, not_false_eq_true]
    repeat' first | constructor | omega
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> omega

private theorem graph_wf {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i) :
    WellFormed (graph i) := by
  have bounds : ∀ e ∈ i.2.zipIdx.flatMap (block i.1),
      2 ≤ max e.1 e.2 ∧ max e.1 e.2 < base i.1 i.2.length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨t, ht, he⟩ := List.mem_flatMap.mp he
    obtain ⟨hl, hu, hn⟩ := (block_spec hw t ht).2 e he
    obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp ht)
    unfold base at *
    omega
  constructor
  · have hd : (i.2.zipIdx.flatMap (block i.1)).Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun t ht => (block_spec hw t ht).1, ?_⟩
      have hp := List.pairwise_map.mp (List.nodup_zipIdx_map_snd i.2)
      refine hp.imp_of_mem fun {s t} hs ht hne => List.disjoint_left.mpr fun {e} he he' => ?_
      obtain ⟨hs₁, hs₂, -⟩ := (block_spec hw s hs).2 e he
      obtain ⟨ht₁, ht₂, -⟩ := (block_spec hw t ht).2 e he'
      change s.2 ≠ t.2 at hne
      unfold base at *
      omega
    have h₀ : (0, 1) ∉ i.2.zipIdx.flatMap (block i.1) := fun h => by
      have := (bounds _ h).1
      contradiction
    have h₁ : (1, 0) ∉ i.2.zipIdx.flatMap (block i.1) := fun h => by
      have := (bounds _ h).1
      contradiction
    simp [graph, h₀, h₁, hd]
  · intro e he
    simp only [graph, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · simp [graph, base]; omega
    · simp [graph, base]; omega
    obtain ⟨-, h, hn⟩ := bounds _ he
    exact ⟨(Nat.max_lt.mp h).1, (Nat.max_lt.mp h).2, hn⟩

/-! ### From a satisfying assignment to two acyclic classes -/

-- Rank the anchor at 3, the initial run of false literals above it (4, 5), and the
-- occurrences from the first true literal onwards below it (0, 1, 2).
private def slot (v : ℕ → Bool) (c : CNFClause) (k : ℕ) : Bool × ℕ :=
  match c with
  | [(x, p), (y, _), (z, _)] =>
    if k = 0 then (!v x, if v x = p then 0 else 4)
    else if k = 1 then (!v y, if v x = p ∨ v y = p then 1 else 5)
    else (!v z, 2)
  | _ => (false, 0)

private def label (i : MonotoneThreeSatInstance) (v : ℕ → Bool) (u : ℕ) : Bool × ℕ :=
  if u < 2 then (decide (u = 1), 3)
  else if u < i.1 + 2 then (v (u - 2), 0)
  else
    let d := u - (i.1 + 2)
    slot v (i.2.getD (d / 3) []) (d % 3)

private theorem label_anchor (i : MonotoneThreeSatInstance) (v : ℕ → Bool) (p : Bool) :
    label i v p.toNat = (p, 3) := by cases p <;> rfl

private theorem label_var {i : MonotoneThreeSatInstance} (v : ℕ → Bool) {x : ℕ} (hx : x < i.1) :
    label i v (x + 2) = (v x, 0) := by
  simp [label, hx]

private theorem label_occ {i : MonotoneThreeSatInstance} (v : ℕ → Bool) {j : ℕ} {c : CNFClause}
    (hc : i.2[j]? = some c) (k : ℕ) (hk : k < 3) :
    label i v (base i.1 j + k) = slot v c k := by
  have hd : (base i.1 j + k - (i.1 + 2)) / 3 = j := by unfold base; omega
  have hm : (base i.1 j + k - (i.1 + 2)) % 3 = k := by unfold base; omega
  have hn : ¬ base i.1 j + k < i.1 + 2 := by unfold base; omega
  simp [label, hn, show ¬ base i.1 j + k < 2 by omega, hd, hm, List.getD_eq_getElem?_getD, hc]

private def rises (l : ℕ → Bool × ℕ) (e : ℕ × ℕ) : Prop :=
  (l e.1).1 = (l e.2).1 → (l e.1).2 < (l e.2).2

private theorem block_rises {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i)
    {v : ℕ → Bool} (hs : CNF.Satisfies v i.2) (t : CNFClause × ℕ) (ht : t ∈ i.2.zipIdx) :
    ∀ e ∈ block i.1 t, rises (label i v) e := by
  obtain ⟨c, j⟩ := t
  have hj : i.2[j]? = some c := List.mem_zipIdx_iff_getElem?.mp ht
  have hc : c ∈ i.2 := List.mem_iff_getElem?.mpr ⟨j, hj⟩
  obtain ⟨x, y, z, p, rfl, hx, hy, hz⟩ := triple hw hc
  have h : v x = p ∨ v y = p ∨ v z = p := by
    simpa only [CNFClause.satisfies_cons, CNFLiteral.satisfies_def, CNFClause.satisfies_nil,
      or_false] using hs _ hc
  have h₀ := label_occ (i := i) v hj 0 (by decide)
  have h₁ := label_occ (i := i) v hj 1 (by decide)
  have h₂ := label_occ (i := i) v hj 2 (by decide)
  rw [Nat.add_zero] at h₀
  rw [block_triple]
  simp [rises, label_anchor, label_var v hx, label_var v hy, label_var v hz,
    h₀, h₁, h₂, slot]
  split_ifs <;> grind

private theorem graph_feasible {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i)
    (hs : MonotoneThreeSatFeasible i) : CutIntoAcyclicSubgraphsFeasible (graph i) := by
  obtain ⟨a, -, ha⟩ := hs
  let l := label i (fun x => a.getD x false)
  have h : ∀ e ∈ (graph i).2, rises l e := by
    intro e he
    simp only [graph, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact fun h => (Bool.false_ne_true h).elim
    · exact fun h => (Bool.false_ne_true h.symm).elim
    obtain ⟨t, ht, he⟩ := List.mem_flatMap.mp he
    exact block_rises hw ha t ht e he
  refine ⟨fun u => finTwoEquiv.symm (l u.val).1, ?_⟩
  rintro m f ⟨hclose, harc⟩ ⟨col, hc⟩
  have inc : StrictMono fun j => (l (f j).val).2 := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    exact h _ (harc j) (finTwoEquiv.symm.injective ((hc _).trans (hc _).symm))
  exact (show (0 : Fin (m + 2)) ≠ Fin.last (m + 1) by simp)
    (inc.injective (congrArg (fun u => (l u.val).2) hclose))

/-! ### Reading an assignment from the two classes -/

-- Only the walks of lengths two and four are needed in this direction.
private theorem short_walks {g : CutIntoAcyclicSubgraphsInstance} (hw : WellFormed g)
    (hn : 0 < g.1) (hf : CutIntoAcyclicSubgraphsFeasible g) :
    ∃ c : ℕ → Fin 2,
      (∀ a b, (a, b) ∈ g.2 → (b, a) ∈ g.2 → c a ≠ c b) ∧
      ∀ a b d e, (a, b) ∈ g.2 → (b, d) ∈ g.2 → (d, e) ∈ g.2 → (e, a) ∈ g.2 →
        c b = c a → c d = c a → c e = c a → False := by
  obtain ⟨c, hc⟩ := hf
  let u (x : ℕ) : Fin g.1 := ⟨x % g.1, Nat.mod_lt _ hn⟩
  have arc {x y : ℕ} (h : (x, y) ∈ g.2) : Arc g (u x) (u y) := by
    obtain ⟨hx, hy, -⟩ := hw.2 _ h
    simpa only [Arc, u, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using h
  refine ⟨c ∘ u, ?_, ?_⟩
  · intro a b hab hba he
    refine hc 1 ![u a, u b, u a] ⟨rfl, fun j => ?_⟩ ⟨c (u a), fun j => ?_⟩
    · fin_cases j
      · exact arc hab
      · exact arc hba
    · fin_cases j <;> first | rfl | exact he.symm
  · intro a b d e hab hbd hde hea hb hd he
    refine hc 3 ![u a, u b, u d, u e, u a] ⟨rfl, fun j => ?_⟩ ⟨c (u a), fun j => ?_⟩
    · fin_cases j
      · exact arc hab
      · exact arc hbd
      · exact arc hde
      · exact arc hea
    · fin_cases j <;> first | rfl | exact hb | exact hd | exact he

private theorem of_graph_feasible {i : MonotoneThreeSatInstance}
    (hw : MonotoneThreeSat.WellFormed i) (hf : CutIntoAcyclicSubgraphsFeasible (graph i)) :
    MonotoneThreeSatFeasible i := by
  obtain ⟨c, digon, cycle⟩ := short_walks (graph_wf hw) (by simp [graph, base]) hf
  have h01 : c 0 ≠ c 1 := digon 0 1 (by simp [graph]) (by simp [graph])
  let a := List.ofFn (fun x : Fin i.1 => decide (c (x.val + 2) = c 1))
  have ha (x : ℕ) (hx : x < i.1) : a.getD x false = decide (c (x + 2) = c 1) := by
    rw [List.getD_eq_getElem _ _ (by simpa [a] using hx)]
    simp [a]
  refine ⟨a, by simp [a], fun t ht => ?_⟩
  obtain ⟨x, y, z, p, rfl, hx, hy, hz⟩ := triple hw ht
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ht
  have edges : ∀ e ∈ block i.1 ([(x, p), (y, p), (z, p)], j), e ∈ (graph i).2 := by
    intro e he
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨_, List.mem_zipIdx_iff_getElem?.mpr hj, he⟩))
  rw [block_triple] at edges
  simp only [List.forall_mem_cons] at edges
  obtain ⟨hab, hbd, hde, hea, hbx, hxb, hdy, hyd, hez, hze, -⟩ := edges
  have off (r u : ℕ) (hr : r < i.1) (h : c u ≠ c (r + 2)) (h' : a.getD r false ≠ p) :
      c u = c p.toNat := by
    rw [ha _ hr] at h'
    cases p <;> simp at h' ⊢ <;> omega
  by_contra h
  simp only [CNFClause.satisfies_cons, CNFLiteral.satisfies_def, CNFClause.satisfies_nil,
    or_false, not_or] at h
  exact cycle _ _ _ _ hab hbd hde hea (off x _ hx (digon _ _ hbx hxb) h.1)
    (off y _ hy (digon _ _ hdy hyd) h.2.1) (off z _ hz (digon _ _ hez hze) h.2.2)

/-! ### Polynomial time on the canonical encodings -/

-- Write one marker per failing element, then test the length of the result.
private theorem poly_all {α β : Type} [encA : BitstringEncoding α] [encB : BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun q : α × β => p q.1 q.2)) : PolyRaw (fun a => (l a).all (p a)) := by
  have h := PolyRaw.listFlatMap (f := fun a b => if p a b then [] else [false]) hl
    (PolyRaw.ite hp PolyRaw.nil (PolyRaw.const [false]))
  refine ((h.comp PolyRaw.length).pair (PolyRaw.const 0) |>.comp PolyRaw.natEq).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff, List.all_eq_true]
  simp

private def checkClause (n : ℕ) (c : CNFClause) : Bool :=
  decide (c.length = 3) && c.all (fun l => decide (l.1 < n)) &&
    (c.all Prod.snd || c.all fun l => !l.2)

private theorem valid_iff (i : MonotoneThreeSatInstance) :
    i.2.all (checkClause i.1) = true ↔ MonotoneThreeSat.WellFormed i := by
  simp only [checkClause, MonotoneThreeSat.WellFormed, List.all_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, and_assoc]

private theorem poly_positive : PolyRaw (fun c : CNFClause => c.all Prod.snd) :=
  poly_all (p := fun (_ : CNFClause) (l : ℕ × Bool) => l.2) PolyRaw.id
    (PolyRaw.comp PolyRaw.snd PolyRaw.snd)

private theorem poly_check : PolyRaw (fun q : ℕ × CNFClause => checkClause q.1 q.2) := by
  have hc : PolyRaw (fun q : ℕ × CNFClause => q.2) := PolyRaw.snd
  have hl := ((hc.comp PolyRaw.length).pair (PolyRaw.const 3)).comp PolyRaw.natEq
  have hb := poly_all (p := fun q l => decide (l.1 < q.1)) hc
    ((PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
      (PolyRaw.comp PolyRaw.fst PolyRaw.fst)).comp PolyRaw.natLt)
  have hn := poly_all (p := fun _ l => !l.2) hc
    (PolyRaw.boolOp (fun b _ => !b) (PolyRaw.comp PolyRaw.snd PolyRaw.snd) (PolyRaw.const false))
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and hl hb)
    (PolyRaw.boolOp Bool.or (hc.comp poly_positive) hn)

private theorem poly_base : PolyRaw (fun q : ℕ × ℕ => base q.1 q.2) :=
  (PolyRaw.natAdd PolyRaw.fst (PolyRaw.const 2)).natAdd
    (PolyRaw.natMul (PolyRaw.const 3) PolyRaw.snd)

private theorem poly_block : PolyRaw (fun q : ℕ × CNFClause × ℕ => block q.1 q.2) := by
  have hc : PolyRaw (fun q : ℕ × CNFClause × ℕ => q.2.1) := PolyRaw.snd_fst
  have ha := PolyRaw.ite (hc.comp poly_positive) (PolyRaw.const 1) (PolyRaw.const 0)
  have hb : PolyRaw (fun q : ℕ × CNFClause × ℕ => base q.1 q.2.2) :=
    (PolyRaw.pair PolyRaw.fst PolyRaw.snd_snd).comp poly_base
  have h₁ := hb.natAdd (PolyRaw.const 1)
  have h₂ := hb.natAdd (PolyRaw.const 2)
  have hr := (ha.pair hb).cons ((hb.pair h₁).cons ((h₁.pair h₂).cons ((h₂.pair ha).singleton)))
  refine PolyRaw.append hr (PolyRaw.listFlatMapIdx (f := fun q l =>
    [(base q.1 q.2.2 + l.2, l.1.1 + 2), (l.1.1 + 2, base q.1 q.2.2 + l.2)]) hc ?_)
  have ho : PolyRaw (fun q : (ℕ × CNFClause × ℕ) × (ℕ × Bool) × ℕ =>
      base q.1.1 q.1.2.2 + q.2.2) := (PolyRaw.comp PolyRaw.fst hb).natAdd PolyRaw.snd_snd
  have hv : PolyRaw (fun q : (ℕ × CNFClause × ℕ) × (ℕ × Bool) × ℕ => q.2.1.1 + 2) :=
    (PolyRaw.comp PolyRaw.snd_fst PolyRaw.fst).natAdd (PolyRaw.const 2)
  exact (ho.pair hv).cons (hv.pair ho).singleton

private def bad : CutIntoAcyclicSubgraphsInstance := (0, [(0, 0)])

private def checkedGraph (i : MonotoneThreeSatInstance) : CutIntoAcyclicSubgraphsInstance :=
  if i.2.all (checkClause i.1) then graph i else bad

private theorem poly_blocks : PolyRaw (fun i : MonotoneThreeSatInstance =>
    i.2.zipIdx.flatMap (block i.1)) := by
  refine PolyRaw.listFlatMapIdx (h := fun i : MonotoneThreeSatInstance => i.2)
    (f := fun i => block i.1) PolyRaw.snd ?_
  exact (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd).comp poly_block

private theorem poly_graph : PolyRaw graph := by
  have hs : PolyRaw (fun i : MonotoneThreeSatInstance => base i.1 i.2.length) :=
    (PolyRaw.pair PolyRaw.fst (PolyRaw.comp PolyRaw.snd PolyRaw.length)).comp poly_base
  have he := PolyRaw.cons (PolyRaw.const (0, 1)) (PolyRaw.cons (PolyRaw.const (1, 0)) poly_blocks)
  exact (hs.pair he).congr fun _ => rfl

private theorem poly_checkedGraph : PolyRaw checkedGraph := by
  have hv : PolyRaw (fun i : MonotoneThreeSatInstance => i.2.all (checkClause i.1)) := by
    refine poly_all (p := fun i : MonotoneThreeSatInstance => checkClause i.1) PolyRaw.snd ?_
    exact (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd).comp poly_check
  exact PolyRaw.ite hv poly_graph (PolyRaw.const bad)

private def reduce (w : List Bool) : List Bool := bitEncode ((bitDecode w).elim bad checkedGraph)

private theorem poly_reduce : IsPolyTime reduce := by
  have lc := polyCanonical_prod polyCanonical_nat polyCanonical_bool
  have ld := polyDecodable_prod polyDecodable_nat polyDecodable_bool
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list lc))
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list ld))
  exact (PolyRaw.decodeElim hc hd poly_checkedGraph bad).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem reduce_correct (w : List Bool) :
    monotoneThreeSatDec w = cutIntoAcyclicSubgraphsDec (reduce w) := by
  have reject : ¬ WellFormed bad := by simp [WellFormed, bad]
  simp only [monotoneThreeSatDec, reduce, cutIntoAcyclicSubgraphsDec, bitDecode_bitEncode]
  cases bitDecode (α := MonotoneThreeSatInstance) w with
  | none => simp [reject]
  | some i =>
    by_cases h : MonotoneThreeSat.WellFormed i
    · have hg : checkedGraph i = graph i := ite_eq_left ((valid_iff i).mpr h)
      simp only [Option.elim_some]
      apply decide_eq_decide.mpr
      rw [hg, and_iff_right h, and_iff_right (graph_wf h)]
      exact ⟨graph_feasible h, of_graph_feasible h⟩
    · have hg : checkedGraph i = bad := ite_eq_right (mt (valid_iff i).mp h)
      simp [hg, h, reject]

/-- **3SAT reduces to CUT INTO ACYCLIC SUBGRAPHS.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Johnson (1982), problem [7] (Gács); Bokal, Fijavž, Juvan,
Kayll and Mohar (2004). -/
public theorem sat3Dec_polyManyOneRed_cutIntoAcyclicSubgraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec cutIntoAcyclicSubgraphsDec :=
  (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.Karp.sat3Dec_npComplete.1).trans ⟨reduce, poly_reduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.CutIntoAcyclicSubgraphs
