/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPiDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Data.List.FinRange

/-!
# INDUCED CONNECTED SUBGRAPH WITH PROPERTY Π belongs to NP

The certificate gives the induced graph in the encoding expected by the property test.
A table of triples (index, original vertex, depth) identifies its vertices. We compare **both**
edge lists on every ordered pair of rows, and require every nonzero index to have a neighbour
of smaller depth. The table need not cover the ambient vertex set: even with a binary vertex
count, all selected vertices except the root occur among the input edge endpoints.

Neither heredity nor nontriviality is needed for membership: the certificate supplies the
particular numbering witnessing the property, without renumbering it.
-/

namespace MetaMathlibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPi

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open InducedSubgraphWithPropertyPi
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise length_encode_list_le gcInst)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Cert := Edges × List Row × ℕ × Edges

private def Parent (D : Edges) (r s : Row) : Prop :=
  s.2.2 < r.2.2 ∧ ((r.1, s.1) ∈ D ∨ (s.1, r.1) ∈ D)

private def Consistent (E D : Edges) (r s : Row) : Prop :=
  (r.2.1 = s.2.1 → r.1 = s.1) ∧ ((r.1, s.1) ∈ D ↔ (r.2.1, s.2.1) ∈ E)

private def ValidRow (n : ℕ) (E D : Edges) (R : List Row) (r : Row) : Prop :=
  r.2.1 < n ∧ (r.1 = 0 ∨ ∃ s ∈ R, Parent D r s) ∧ ∀ s ∈ R, Consistent E D r s

-- The first part of the certificate is an n-colouring, used only to validate the input edges.
private def Accepts (Φ : GraphProperty) (n : ℕ) (E : Edges) (k : ℕ)
    (C : Edges) (R : List Row) (m : ℕ) (D : Edges) : Prop :=
  GraphColoring.Verification.ok n n E C = true ∧ 0 < k ∧ k ≤ m ∧ R.length = m ∧
    ascending Prod.fst R (m, 0, 0) = true ∧ (∀ r ∈ R, ValidRow n E D R r) ∧
    SimpleEdgeList m D ∧ Φ m (edgeGraph m D)

private theorem graph_eq {n m : ℕ} {E D : Edges} (f : Fin m ↪ Fin n)
    (h : ∀ u v : Fin m, (u.val, v.val) ∈ D ↔ ((f u).val, (f v).val) ∈ E) :
    edgeGraph m D = (edgeGraph n E).comap f := by
  ext u v
  simp only [SimpleGraph.comap_adj, edgeGraph, SimpleGraph.fromRel_adj, h, ne_eq,
    f.injective.eq_iff]

private theorem sound {Φ : GraphProperty} {n k m : ℕ} {E C D : Edges} {R : List Row}
    (h : Accepts Φ n E k C R m D) :
    WellFormed (n, E, k) ∧ InducedConnectedSubgraphWithPropertyPiFeasible Φ (n, E, k) := by
  obtain ⟨hc, hk, hkm, hlen, ha, hr, hd, hΦ⟩ := h
  obtain ⟨-, hsorted, hlt⟩ := ascending_iff.mp ha
  have cover (i : Fin m) : ∃ r ∈ R, r.1 = i.val := by
    apply (List.mem_map (f := Prod.fst) (l := R)).mp
    refine mem_of_pairwise hsorted ?_ (by simp [hlen]) i.isLt
    intro a ha
    obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp ha
    exact hlt r hmem
  choose row hmem hidx using cover
  let f : Fin m ↪ Fin n :=
    ⟨fun i => ⟨(row i).2.1, (hr _ (hmem i)).1⟩, by
      intro i j he
      apply Fin.ext
      rw [← hidx i, ← hidx j]
      exact ((hr _ (hmem i)).2.2 _ (hmem j)).1 (congrArg Fin.val he)⟩
  have heq : edgeGraph m D = (edgeGraph n E).comap f :=
    graph_eq f fun u v => by
      have he := ((hr _ (hmem u)).2.2 _ (hmem v)).2
      rwa [hidx, hidx] at he
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
  refine ⟨⟨(GraphColoring.Verification.sound hc).1, hk, hkm.trans hmn⟩, m, hkm, f, ?_⟩
  change ((edgeGraph n E).comap f).Connected ∧ Φ m ((edgeGraph n E).comap f)
  rw [← heq]
  let root : Fin m := ⟨0, hk.trans_le hkm⟩
  have : Nonempty (Fin m) := ⟨root⟩
  have reach (r : Row) (hrow : r ∈ R) (i : Fin m) (hi : r.1 = i.val) :
      (edgeGraph m D).Reachable i root := by
    induction r using WellFounded.induction (measure (fun r : Row => r.2.2)).wf generalizing i with
    | h r ih =>
      rcases (hr r hrow).2.1 with h0 | ⟨s, hs, hdepth, hedge⟩
      · rw [show i = root from Fin.ext (hi.symm.trans h0)]
      let j : Fin m := ⟨s.1, hlt _ hs⟩
      have hadj : (edgeGraph m D).Adj i j := by
        change i ≠ j ∧ ((i.val, s.1) ∈ D ∨ (s.1, i.val) ∈ D)
        rw [hi] at hedge
        refine ⟨fun hij => ?_, hedge⟩
        have eq : i.val = s.1 := congrArg Fin.val hij
        rcases hedge with he | he
        · exact (hd.2 _ he).2.2.1 eq
        · exact (hd.2 _ he).2.2.1 eq.symm
      exact hadj.reachable.trans (ih s hdepth hs j rfl)
  exact ⟨⟨fun i j => (reach _ (hmem i) i (hidx i)).trans (reach _ (hmem j) j (hidx j)).symm⟩, hΦ⟩

-- Pull back the orientation in the input list, so every ordered pair can be checked directly.
private theorem induced_edges {n m : ℕ} {E : Edges} (hw : SimpleEdgeList n E)
    (f : Fin m ↪ Fin n) : ∃ D : Edges, SimpleEdgeList m D ∧ D.length ≤ m * m ∧
      ∀ u v : Fin m, (u.val, v.val) ∈ D ↔ ((f u).val, (f v).val) ∈ E := by
  let S := Finset.univ.filter fun p : Fin m × Fin m => ((f p.1).val, (f p.2).val) ∈ E
  let T := S.image fun p => (p.1.val, p.2.val)
  have mem (u v : Fin m) : (u.val, v.val) ∈ T.toList ↔ ((f u).val, (f v).val) ∈ E := by
    simp only [T, Finset.mem_toList, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, h, ha, hb⟩
      rwa [← show a = u from Fin.ext ha, ← show b = v from Fin.ext hb]
    · exact fun h => ⟨(u, v), h, rfl, rfl⟩
  refine ⟨T.toList, ⟨T.nodup_toList, ?_⟩, ?_, mem⟩
  · intro e he
    obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp he)
    obtain ⟨-, -, hne, hrev⟩ := hw.2 _ ((mem a b).mp he)
    exact ⟨a.isLt, b.isLt, fun h => hne (congrArg (fun i => (f i).val) (Fin.ext h)),
      fun h => hrev ((mem b a).mp h)⟩
  · rw [Finset.length_toList]
    exact Finset.card_image_le.trans (by simpa using S.card_le_univ)

private theorem vertices_le {n m : ℕ} {E : Edges} {f : Fin m ↪ Fin n}
    (h : ((edgeGraph n E).comap f).Connected) (root : Fin m) : m ≤ 2 * E.length + 1 := by
  let L := (f root).val :: (E.map Prod.fst ++ E.map Prod.snd)
  have sub : Finset.univ.map (f.trans Fin.valEmbedding) ⊆ L.toFinset := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
    apply List.mem_toFinset.mpr
    change (f i).val ∈ L
    by_cases hi : i = root
    · subst i; exact List.mem_cons_self
    obtain ⟨j, hadj, -⟩ := SimpleGraph.exists_parent h hi
    apply List.mem_cons_of_mem
    apply List.mem_append.mpr
    rcases hadj.2 with hij | hji
    · exact Or.inl (List.mem_map_of_mem (f := Prod.fst) hij)
    · exact Or.inr (List.mem_map_of_mem (f := Prod.snd) hji)
  have hcard := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  simpa [L, two_mul] using hcard

-- In certificate order: the colouring, the table, the vertex count and the induced edges.
-- With b = 2|x| + 1, the first two lists have at most b entries, the last at most b²,
-- and each number we encode has at most b bits (even when the ambient graph is sparse).
private noncomputable def budget : Polynomial ℕ :=
  let b := Polynomial.C 2 * Polynomial.X + 1
  2 * (b * (6 * b + 3)) + 1 +
    (2 * (b * (2 * (5 * b + 2) + 1)) + 1 + (2 * b + 1 + b * b * (6 * b + 3)))

private theorem short {x : List Bool} {n k m : ℕ} {E C D : Edges} {R : List Row}
    (hx : bitDecode x = some (n, E, k)) (hm : m ≤ 2 * E.length + 1)
    (hc : C.length = E.length) (hb : ∀ c ∈ C, c.1 < 2 * E.length ∧ c.2 < 2 * E.length)
    (hl : R.length = m) (hr : ∀ r ∈ R, r.1 < m ∧ r.2.1 < n ∧ r.2.2 < m)
    (hd : SimpleEdgeList m D) (hlen : D.length ≤ m * m) :
    (bitEncode (C, R, m, D)).length ≤ budget.eval x.length := by
  let b := 2 * x.length + 1
  have he := Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hmb : m ≤ b := by dsimp [b]; omega
  have hs : n.size ≤ b := by
    have hn := MaximumWeightConnectedSubgraph.size_decodeNat_le (firstFrame x)
    rw [Option.some.inj (decode_pair_fields hx).1] at hn
    have := length_frames x
    dsimp [b]; omega
  have small (i : ℕ) (hi : i ≤ m) : i.size ≤ b :=
    Nat.size_le.mpr ((hi.trans hmb).trans_lt Nat.lt_two_pow_self)
  have hR : (bitEncode R).length ≤ b * (2 * (5 * b + 2) + 1) := by
    refine (length_encode_list_le R (B := 5 * b + 2) ?_).trans
      (Nat.mul_le_mul_right _ (hl.le.trans hmb))
    rintro ⟨i, v, d⟩ h
    obtain ⟨hi, hv, hd'⟩ := hr _ h
    have h₁ := small i hi.le
    have h₂ := (Nat.size_le_size hv.le).trans hs
    have h₃ := small d hd'.le
    change (delimit (bitEncode i) ++ (delimit (bitEncode v) ++ bitEncode d)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    dsimp only at h₂
    omega
  have hC : (bitEncode C).length ≤ b * (6 * b + 3) := by
    refine (GraphColoring.Verification.witness_length_le C b ?_).trans
      (Nat.mul_le_mul_right _ (by dsimp [b]; omega))
    intro c h
    obtain ⟨h₁, h₂⟩ := hb _ h
    dsimp [b]; omega
  have hD : (bitEncode D).length ≤ b * b * (6 * b + 3) := by
    refine (GraphColoring.Verification.witness_length_le D b ?_).trans
      (Nat.mul_le_mul_right _ (hlen.trans (Nat.mul_le_mul hmb hmb)))
    exact fun e h => ⟨(hd.2 _ h).1.trans_le hmb, (hd.2 _ h).2.1.trans_le hmb⟩
  change (delimit (bitEncode C) ++ (delimit (bitEncode R) ++
    (delimit (bitEncode m) ++ bitEncode D))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hsize := small m le_rfl
  simp [budget]
  dsimp [b] at *
  omega

private theorem complete {Φ : GraphProperty} {x : List Bool} {n k : ℕ} {E : Edges}
    (hx : bitDecode x = some (n, E, k)) (hw : WellFormed (n, E, k))
    (hf : InducedConnectedSubgraphWithPropertyPiFeasible Φ (n, E, k)) :
    ∃ C R m D, Accepts Φ n E k C R m D ∧
      (bitEncode (C, R, m, D)).length ≤ budget.eval x.length := by
  classical
  obtain ⟨hE, hk, -⟩ := hw
  obtain ⟨m, hkm, f, hg, hΦ⟩ := hf
  let G := (edgeGraph n E).comap f
  change G.Connected at hg
  have hm : 0 < m := hk.trans_le hkm
  let root : Fin m := ⟨0, hm⟩
  obtain ⟨D, hd, hlen, hmem⟩ := induced_edges hE f
  have heq : edgeGraph m D = G := graph_eq f hmem
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (edgeGraph n E).colorable_of_fintype
  obtain ⟨C, hc, hcl, hcb⟩ := GraphColoring.Verification.complete (K := n) hE hcol
  let row : Fin m → Row := fun i => (i.val, (f i).val, G.dist root i)
  let R := (List.finRange m).map row
  have hl : R.length = m := by simp [R]
  have hr (i : Fin m) : row i ∈ R := List.mem_map_of_mem (List.mem_finRange i)
  have bounds : ∀ r ∈ R, r.1 < m ∧ r.2.1 < n ∧ r.2.2 < m := by
    intro r h
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    obtain ⟨p, hp, hdist⟩ := hg.exists_path_of_dist root i
    exact ⟨i.isLt, (f i).isLt, by simpa [row, hdist] using hp.length_lt⟩
  refine ⟨C, R, m, D, ⟨hc, hk, hkm, hl, ?_, ?_, hd, heq.symm ▸ hΦ⟩,
    short hx (vertices_le hg root) hcl hcb hl bounds hd hlen⟩
  · apply ascending_iff.mpr
    refine ⟨by intro h; simp [h] at hl; omega, ?_, fun r h => (bounds r h).1⟩
    have hmap : R.map Prod.fst = List.range m := by
      simp only [R, List.map_map]
      change (List.finRange m).map Fin.val = _
      simp
    rw [hmap]
    exact List.pairwise_lt_range
  · intro r h
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    refine ⟨(f i).isLt, ?_, ?_⟩
    · by_cases hi : i = root
      · exact Or.inl (congrArg Fin.val hi)
      obtain ⟨j, hadj, hdist⟩ := SimpleGraph.exists_parent hg hi
      refine Or.inr ⟨row j, hr j, Nat.lt_of_succ_le hdist.le, ?_⟩
      change (i.val, j.val) ∈ D ∨ (j.val, i.val) ∈ D
      rw [hmem, hmem]
      exact hadj.2
    · intro s hs
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs
      exact ⟨fun he => congrArg Fin.val (f.injective (Fin.ext he)), hmem i j⟩

/-! ### Checking raw bit strings -/

private abbrev Bits := List Bool

private def orig (r : Bits) := firstFrame (afterFrame r)
private def depth (r : Bits) := afterFrame (afterFrame r)

private def edgeAt (es a b : Bits) : Bool :=
  anyF (fun p e => decide (decodeNat (firstFrame e) = decodeNat (firstFrame p)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame p))) (delimit a ++ b) es

private def parentBits (c s : Bits) : Bool :=
  let r := firstFrame c
  let D := afterFrame c
  decide (decodeNat (depth s) < decodeNat (depth r)) &&
    (edgeAt D (firstFrame r) (firstFrame s) || edgeAt D (firstFrame s) (firstFrame r))

private def consistentBits (c s : Bits) : Bool :=
  let r := firstFrame c
  let E := firstFrame (afterFrame c)
  let D := afterFrame (afterFrame c)
  (!decide (decodeNat (orig r) = decodeNat (orig s)) ||
    decide (decodeNat (firstFrame r) = decodeNat (firstFrame s))) &&
      (edgeAt D (firstFrame r) (firstFrame s) == edgeAt E (orig r) (orig s))

private def rowBits (c r : Bits) : Bool :=
  let R := firstFrame (afterFrame c)
  let ED := afterFrame (afterFrame c)
  decide (decodeNat (orig r) < decodeNat (firstFrame c)) &&
    ((firstFrame r).isEmpty || anyF parentBits (delimit r ++ afterFrame ED) R) &&
    allF consistentBits (delimit r ++ ED) R

-- Compare consecutive indices, with m as the last upper bound.
private def orderedBits (M R : Bits) : Bool :=
  all2 (fun _ r s => decide (decodeNat (firstFrame r) < decodeNat (firstFrame s))) [] R
    (afterFrame R ++ delimit (delimit M ++ [false]))

private noncomputable def fields (Φ : GraphProperty) (N E K C R g : Bits) : Bool :=
  let M := firstFrame g
  let D := afterFrame g
  GraphColoring.Verification.gcCheck (gcInst N E) C && !K.isEmpty &&
    !decide (decodeNat M < decodeNat K) && frameCountEq M R && orderedBits M R &&
    allF rowBits (delimit N ++ (delimit R ++ (delimit E ++ D))) R && propertyDec Φ g

private noncomputable def verify (Φ : GraphProperty) (p : Bits × Bits) : Bool :=
  let x := p.1
  let w := p.2
  (bitDecode (α := InducedSubgraphWithPropertyPiInstance) x).isSome &&
    (bitDecode (α := Cert) w).isSome &&
    fields Φ (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
      (firstFrame w) (firstFrame (afterFrame w)) (afterFrame (afterFrame w))

private theorem all_iff {P : Bits → Bits → Bool} {c xs : Bits} {R : List Row} {Q : Row → Prop}
    (h : bitDecode xs = some R) (e : ∀ r a, bitDecode r = some a → (P c r = true ↔ Q a)) :
    allF P c xs = true ↔ ∀ a ∈ R, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) h fun r a hr =>
    Bool.eq_iff_iff.mpr ((e r a hr).trans (iff_of_eq decide_eq_true_eq).symm)]
  simp

private theorem any_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {c xs : Bits} {R : List α} {Q : α → Prop} (h : bitDecode xs = some R)
    (e : ∀ r a, bitDecode r = some a → (P c r = true ↔ Q a)) :
    anyF P c xs = true ↔ ∃ a ∈ R, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) h fun r a hr =>
    Bool.eq_iff_iff.mpr ((e r a hr).trans (iff_of_eq decide_eq_true_eq).symm)]
  simp

private theorem edgeAt_iff {es : Bits} {E : Edges} (he : bitDecode es = some E) (a b : Bits) :
    edgeAt es a b = true ↔ (decodeNat a, decodeNat b) ∈ E := by
  unfold edgeAt
  rw [any_iff (Q := fun p => p = (decodeNat a, decodeNat b)) he ?_]
  · simp
  intro e p h
  obtain ⟨hu, hv⟩ := decode_pair_fields h
  simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj hu, Option.some.inj hv,
    Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]

private theorem rowBits_iff {N E D R r : Bits} {n : ℕ} {es ds : Edges} {rows : List Row} {a : Row}
    (hn : bitDecode N = some n) (he : bitDecode E = some es) (hd : bitDecode D = some ds)
    (hR : bitDecode R = some rows) (hr : bitDecode r = some a) :
    rowBits (delimit N ++ (delimit R ++ (delimit E ++ D))) r = true ↔
      ValidRow n es ds rows a := by
  obtain ⟨hi, ht⟩ := decode_pair_fields hr
  obtain ⟨hv, hz⟩ := decode_pair_fields ht
  have hp : anyF parentBits (delimit r ++ D) R = true ↔ ∃ b ∈ rows, Parent ds a b := by
    refine any_iff hR fun s b hs => ?_
    obtain ⟨hj, ht'⟩ := decode_pair_fields hs
    simp only [parentBits, depth, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, edgeAt_iff hd, Option.some.inj hi, Option.some.inj hj,
      Option.some.inj hz, Option.some.inj (decode_pair_fields ht').2, Parent]
  have hq : allF consistentBits (delimit r ++ (delimit E ++ D)) R = true ↔
      ∀ b ∈ rows, Consistent es ds a b := by
    refine all_iff hR fun s b hs => ?_
    obtain ⟨hj, ht'⟩ := decode_pair_fields hs
    simp only [consistentBits, orig, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, beq_iff_eq,
      Option.some.inj hi, Option.some.inj hj, Option.some.inj hv,
      Option.some.inj (decode_pair_fields ht').1, Consistent]
    rw [Bool.eq_iff_iff, edgeAt_iff he, edgeAt_iff hd, Option.some.inj hi, Option.some.inj hj,
      Option.some.inj hv, Option.some.inj (decode_pair_fields ht').1, imp_iff_not_or]
  simp only [rowBits, ValidRow, orig, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff, ← decodeNat_eq_zero_iff,
    Option.some.inj hi, Option.some.inj hv, Option.some.inj hn, hp, hq, and_assoc]

private theorem orderedBits_eq {M R : Bits} {m : ℕ} {rows : List Row}
    (hm : bitDecode M = some m) (hr : bitDecode R = some rows) :
    orderedBits M R = ascending Prod.fst rows (m, 0, 0) := by
  let last := delimit M ++ [false]
  have hlast : bitDecode (α := Row) last = some (m, 0, 0) := by
    rw [show last = delimit M ++ [false] from rfl,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hm]
    rfl
  have hs : bitDecode (α := List Row) (afterFrame R ++ delimit last) =
      some (rows.tail ++ [(m, 0, 0)]) := by
    obtain ⟨bs, hb, hb'⟩ := Option.bind_eq_some_iff.mp hr
    have htail : (bs.tail.mapM (bitDecode (α := Row))) = some rows.tail := by
      apply List.mapM_eq_some_iff_forall₂.mpr
      cases List.mapM_eq_some_iff_forall₂.mp hb' with
      | nil => exact .nil
      | cons _ h => exact h
    have hframes : afterFrame R ++ delimit last = ((bs.tail ++ [last]).map delimit).flatten := by
      rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
      cases bs <;> simp [afterFrame_delimit]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [hframes, undelimitBlocks_flatten_delimit, Option.bind_some]
    simp [List.mapM_append, htail, hlast]
  unfold orderedBits ascending
  apply all2_decode hr hs (Q := fun a b => decide (a.1 < b.1))
  intro r s a b ha hb
  simp only [Option.some.inj (decode_pair_fields ha).1, Option.some.inj (decode_pair_fields hb).1]

private theorem verify_iff {Φ : GraphProperty} {x w : Bits} {n k m : ℕ} {E C D : Edges}
    {R : List Row} (hx : bitDecode x = some (n, E, k)) (hw : bitDecode w = some (C, R, m, D)) :
    verify Φ (x, w) = true ↔ Accepts Φ n E k C R m D := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  obtain ⟨hc, ht'⟩ := decode_pair_fields hw
  obtain ⟨hr, hg⟩ := decode_pair_fields ht'
  obtain ⟨hm, hd⟩ := decode_pair_fields hg
  have hgc : bitDecode (α := GraphColoring.GraphColoringInstance)
      (gcInst (firstFrame x) (firstFrame (afterFrame x))) = some (n, E, n) := by
    simp only [gcInst, List.append_assoc,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, Option.map_some]
  have hpos : (!(afterFrame (afterFrame x)).isEmpty) = true ↔ 0 < k := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, List.isEmpty_iff, ← decodeNat_eq_zero_iff,
      Option.some.inj hk, Nat.pos_iff_ne_zero]
  simp only [verify, fields, hx, hw, Option.isSome_some, Bool.true_and,
    GraphColoring.Verification.gcCheck, hgc, hc, propertyDec, hg, Bool.and_eq_true, hpos,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decide_eq_true_eq, frameCountEq_decode hr,
    Option.some.inj hm, Option.some.inj hk, orderedBits_eq hm hr,
    all_iff hr (fun r a h => rowBits_iff hn he hd hr h), Accepts, and_assoc]

/-! ### Polynomial time on every input, including unsuccessful decodes -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit polyPair unframeBits
  polyBlocks unframeBits_encode)

private theorem polyEdgeAt {E U V : Bits → Bits} (he : IsPolyTime E) (hu : IsPolyTime U)
    (hv : IsPolyTime V) : IsPolyTime fun x => edgeAt (E x) (U x) (V x) := by
  unfold edgeAt
  refine polyAnyF ?_ (polyPack hu hv) he
  exact combine Bool.and (polyNatEq (polyAfterFrame.comp polyFirstFrame)
    (polyFirstFrame.comp polyFirstFrame)) (polyNatEq (polyAfterFrame.comp polyAfterFrame)
    (polyFirstFrame.comp polyAfterFrame))

private theorem polyRow : IsPolyTime fun x => rowBits (firstFrame x) (afterFrame x) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have i := (F.comp F).comp F
  have j := A.comp F
  have v := ((F.comp F).comp A).comp F
  have w := (A.comp A).comp F
  have ed := (F.comp A).comp A
  have hp : IsPolyTime fun x => parentBits (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyNatLt ((A.comp A).comp A) (((F.comp F).comp A).comp A))
      (combine Bool.or (polyEdgeAt (F.comp A) i j) (polyEdgeAt (F.comp A) j i))
  have hq : IsPolyTime fun x => consistentBits (firstFrame x) (afterFrame x) :=
    combine Bool.and (combine Bool.or (polyNotB (polyNatEq v w)) (polyNatEq i j))
      (combine (· == ·) (polyEdgeAt ed i j) (polyEdgeAt ((F.comp A).comp F) v w))
  have R := (F.comp A).comp F
  exact combine Bool.and (combine Bool.and (polyNatLt w (F.comp F))
    (combine Bool.or (j.comp polyIsEmpty) (polyAnyF hp (polyPack A (ed.comp A)) R)))
    (polyAllF hq (polyPack A ed) R)

private theorem polyFields {Φ : GraphProperty} (h : IsPolyTime (propertyDec Φ))
    {N E K C R g : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E) (hk : IsPolyTime K)
    (hc : IsPolyTime C) (hr : IsPolyTime R) (hg : IsPolyTime g) :
    IsPolyTime fun x => fields Φ (N x) (E x) (K x) (C x) (R x) (g x) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hm := hg.comp F
  have hd := hg.comp A
  have hgc := (polyPair (polyAppend (polyAppend (hn.comp polyDelimit) (he.comp polyDelimit)) hn)
    hc).comp GraphColoring.Verification.isPolyTime_gcCheck
  have ho : IsPolyTime fun x => orderedBits (firstFrame (g x)) (R x) := by
    unfold orderedBits
    refine polyAll2 ?_ (polyConst []) hr
      (polyAppend (hr.comp A) ((polyPack hm (polyConst [false])).comp polyDelimit))
    exact polyNatLt ((A.comp F).comp F) ((A.comp A).comp F)
  have rows := polyAllF polyRow (polyPack hn (polyPack hr (polyPack he hd))) hr
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and hgc (polyNotB (hk.comp polyIsEmpty)))
      (polyNotB (polyNatLt hm hk))) (polyFrameCountEq hm hr)) ho) rows) (hg.comp h)

private theorem polyVerify {Φ : GraphProperty} (h : IsPolyTime (propertyDec Φ)) :
    IsPolyTime (verify Φ) := by
  have u : IsPolyTime unframeBits := polyBlocks _ _ _
  have X := polyFirstFrame.comp u
  have W := polyAfterFrame.comp u
  have F := polyFirstFrame
  have A := polyAfterFrame
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have edges := polyDecodable_list pair
  have inst : PolyDecodable InducedSubgraphWithPropertyPiInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges polyDecodable_nat)
  have cert : PolyDecodable Cert := polyDecodable_prod edges (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat pair))
    (polyDecodable_prod polyDecodable_nat edges))
  have raw := polyFields h (X.comp F) ((X.comp A).comp F) ((X.comp A).comp A)
    (W.comp F) ((W.comp A).comp F) ((W.comp A).comp A)
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ X) (cert _ W)) raw) ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-- For any graph property `Φ` whose recognition problem `propertyDec Φ` belongs to P,
INDUCED CONNECTED SUBGRAPH WITH PROPERTY `Φ` belongs to NP. The verifier checks connectivity
and the induced edge relation separately from the property test. -/
public theorem inducedConnectedSubgraphWithPropertyPi_mem_NP_of_poly (Φ : GraphProperty)
    (hPoly : propertyDec Φ ∈ MetaMathlibExt.ComplexityTheory.P) :
    inducedConnectedSubgraphWithPropertyPiDec Φ ∈ Cslib.Complexity.NP := by
  refine ⟨budget, verify Φ, polyVerify hPoly, fun x => ?_⟩
  cases hx : bitDecode (α := InducedSubgraphWithPropertyPiInstance) x with
  | none => simp [inducedConnectedSubgraphWithPropertyPiDec, hx, verify]
  | some i =>
    obtain ⟨n, E, k⟩ := i
    simp only [inducedConnectedSubgraphWithPropertyPiDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, R, m, D, h, hb⟩ := complete hx hw hf
      exact ⟨bitEncode (C, R, m, D), hb, (verify_iff hx (bitDecode_bitEncode _)).mpr h⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨C, R, m, D⟩ := c
        exact sound ((verify_iff hx hw).mp hv)

/-- **INDUCED CONNECTED SUBGRAPH WITH PROPERTY Π belongs to NP for every hereditary property `Π`
that holds for arbitrarily large connected graphs but not for all connected graphs and can be
tested in polynomial time.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem inducedConnectedSubgraphWithPropertyPi_mem_NP (Φ : GraphProperty)
    (hHer : IsHereditary Φ) (hNontriv : IsConnectedNontrivial Φ)
    (hPoly : propertyDec Φ ∈ MetaMathlibExt.ComplexityTheory.P) :
    inducedConnectedSubgraphWithPropertyPiDec Φ ∈ Cslib.Complexity.NP := by
  clear hHer hNontriv
  exact inducedConnectedSubgraphWithPropertyPi_mem_NP_of_poly Φ hPoly

end MetaMathlibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPi
