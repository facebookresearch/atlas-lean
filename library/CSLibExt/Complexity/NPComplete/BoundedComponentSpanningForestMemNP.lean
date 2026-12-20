/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForestDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# BOUNDED COMPONENT SPANNING FOREST belongs to NP

A certificate lists rows `(v, j, d, a, b)` with a vertex, a block label, a depth and two
endpoints. Within a block, vertices occupy ordered intervals `[a, b)` of length their weight
inside `[0, B)`. Depth decreases along some edge within the block at every nonzero depth,
and at most one vertex has depth zero. Conversely, distances from a root and partial sums of
weights in vertex order give such rows. Only the labels actually used count as blocks.

The verifier checks coverage starting at vertex zero and requiring each successor up to `n - 1`.
It checks the edge list by using the endpoints themselves as colors in GRAPH COLORING. All
loops scan existing frames; none counts up to an arbitrary binary input. The weight list bounds
`n` by the input length on well-formed instances.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForest

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le length_encode_list_le)

private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

private def Compatible (e f : Row) : Prop :=
  (e.1 = f.1 → e.2.1 = f.2.1 ∧ e.2.2.1 = f.2.2.1) ∧
  (e.2.1 = f.2.1 → (e.2.2.1 = 0 → f.2.2.1 = 0 → e.1 = f.1) ∧
    (e.1 < f.1 → e.2.2.2.2 ≤ f.2.2.2.1))

private def Closer (E : List (ℕ × ℕ)) (e f : Row) : Prop :=
  e.2.1 = f.2.1 ∧ f.2.2.1 < e.2.2.1 ∧ ((e.1, f.1) ∈ E ∨ (f.1, e.1) ∈ E)

private def Valid (i : BoundedComponentSpanningForestInstance) (C : List Row) : Prop :=
  (∃ e ∈ C, e.1 = 0) ∧ ∀ e ∈ C,
    e.1 < i.1 ∧ e.2.1 < i.2.2.2.1 ∧
    e.2.2.2.1 + i.2.2.1.getD e.1 0 = e.2.2.2.2 ∧ e.2.2.2.2 ≤ i.2.2.2.2 ∧
    (e.1 + 1 = i.1 ∨ ∃ f ∈ C, e.1 + 1 = f.1) ∧
    (∀ f ∈ C, Compatible e f) ∧ (e.2.2.1 = 0 ∨ ∃ f ∈ C, Closer i.2.1 e f)

/-! ### Soundness -/

private theorem connected_of_depth {V : Type} (G : SimpleGraph V) (d : V → ℕ)
    (hne : Nonempty V) (hu : ∀ u v, d u = 0 → d v = 0 → u = v)
    (hp : ∀ u, d u = 0 ∨ ∃ v, G.Adj u v ∧ d v < d u) : G.Connected := by
  have reach : ∀ u, ∃ r, d r = 0 ∧ G.Reachable u r := by
    intro u
    induction hd : d u using Nat.strong_induction_on generalizing u with
    | _ _ ih =>
      rcases hp u with h | ⟨v, hv, hl⟩
      · exact ⟨u, h, .refl _⟩
      obtain ⟨r, hr, hvr⟩ := ih (d v) (hl.trans_eq hd) v rfl
      exact ⟨r, hr, hv.reachable.trans hvr⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, hne⟩
  obtain ⟨r, hr, hur⟩ := reach u
  obtain ⟨s, hs, hvs⟩ := reach v
  rw [hu r s hr hs] at hur
  exact hur.trans hvs.symm

-- Removing the largest vertex leaves all earlier intervals below its left endpoint.
private theorem sum_le_of_order {n B : ℕ} (w a : Fin n → ℕ) (S : Finset (Fin n))
    (hend : ∀ v ∈ S, a v + w v ≤ B)
    (hord : ∀ u ∈ S, ∀ v ∈ S, u < v → a u + w u ≤ a v) : ∑ v ∈ S, w v ≤ B := by
  induction S using Finset.induction_on_max generalizing B with
  | empty => simp
  | insert v S hlt ih =>
    have hv : v ∉ S := fun h => (hlt v h).false
    have hsub := Finset.subset_insert v S
    have h := ih (B := a v) (fun u hu => hord u (hsub hu) v (Finset.mem_insert_self ..) (hlt u hu))
      (fun u hu t ht => hord u (hsub hu) t (hsub ht))
    rw [Finset.sum_insert hv, add_comm]
    exact (Nat.add_le_add_right h _).trans (hend v (Finset.mem_insert_self ..))

private theorem sound {i : BoundedComponentSpanningForestInstance} {C : List Row}
    (h : Valid i C) : BoundedComponentSpanningForestFeasible i := by
  classical
  have cover : ∀ m, m < i.1 → ∃ e ∈ C, e.1 = m := by
    intro m hm
    induction m with
    | zero => exact h.1
    | succ m ih =>
      obtain ⟨e, he, hv⟩ := ih (by omega)
      rcases (h.2 e he).2.2.2.2.1 with hlast | ⟨f, hf, hs⟩
      · omega
      exact ⟨f, hf, by omega⟩
  -- Repeated rows for a vertex must agree on label and depth, so any representative works.
  choose r hr hv using fun v : Fin i.1 => cover v.val v.isLt
  have ok (v : Fin i.1) := h.2 (r v) (hr v)
  let label : Fin i.1 → Fin i.2.2.2.1 := fun v => ⟨(r v).2.1, (ok v).2.1⟩
  let eqv := Fintype.equivFin (Set.range label)
  let c := eqv ∘ Set.rangeFactorization label
  have hc : Function.Surjective c := eqv.surjective.comp Set.rangeFactorization_surjective
  have same (u v) : c u = c v ↔ (r u).2.1 = (r v).2.1 := by
    simp only [c, Function.comp_apply, EmbeddingLike.apply_eq_iff_eq,
      Set.rangeFactorization_eq_rangeFactorization_iff, label, Fin.mk.injEq]
  have pair (u v) := (ok u).2.2.2.2.2.1 (r v) (hr v)
  have hle : Fintype.card (Set.range label) ≤ i.2.2.2.1 :=
    (Fintype.card_le_of_injective (fun z : Set.range label => z.val)
      Subtype.val_injective).trans (Fintype.card_fin _).le
  refine ⟨_, hle, c, hc, fun j => ⟨?_, ?_⟩⟩
  · obtain ⟨v, hvj⟩ := hc j
    refine connected_of_depth _ (fun u => (r u.val).2.2.1) ⟨⟨v, hvj⟩⟩ ?_ ?_
    · rintro ⟨u, hu⟩ ⟨t, ht⟩ du dt
      have he := ((pair u t).2 ((same u t).mp (Eq.trans hu (Eq.symm ht)))).1 du dt
      exact Subtype.ext (Fin.ext ((hv u).symm.trans (he.trans (hv t))))
    · rintro ⟨u, hu⟩
      rcases (ok u).2.2.2.2.2.2 with hz | ⟨f, hf, heq, hd, hedge⟩
      · exact Or.inl hz
      let t : Fin i.1 := ⟨f.1, (h.2 f hf).1⟩
      obtain ⟨hj, hd'⟩ := ((ok t).2.2.2.2.2.1 f hf).1 (hv t)
      have hut := (same u t).mpr (heq.trans hj.symm)
      have hlt := hd'.trans_lt hd
      refine Or.inr ⟨⟨t, hut.symm.trans hu⟩, ?_, hlt⟩
      change u ≠ t ∧ ((u.val, t.val) ∈ i.2.1 ∨ (t.val, u.val) ∈ i.2.1)
      rw [hv u] at hedge
      exact ⟨fun he => (ne_of_lt hlt) (congrArg (fun z => (r z).2.2.1) he.symm), hedge⟩
  · have hadd (v : Fin i.1) : (r v).2.2.2.1 + i.2.2.1.getD v.val 0 = (r v).2.2.2.2 := by
      rw [← hv v]; exact (ok v).2.2.1
    apply sum_le_of_order _ (fun v => (r v).2.2.2.1)
    · intro v _
      rw [hadd]
      exact (ok v).2.2.2.1
    · intro u hu v hver hlt
      have he := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hver).2.symm
      rw [hadd]
      apply ((pair u v).2 ((same u v).mp he)).2
      rw [hv, hv]
      exact hlt

/-! ### Constructing a certificate -/

private theorem depths {n k : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin k)
    (hc : ∀ j, (G.induce {v | c v = j}).Connected) :
    ∃ d : Fin n → ℕ, (∀ v, d v < n) ∧
      (∀ u v, c u = c v → d u = 0 → d v = 0 → u = v) ∧
      ∀ v, d v = 0 ∨ ∃ u, c v = c u ∧ d u < d v ∧ G.Adj v u := by
  classical
  let S (j : Fin k) := {v | c v = j}
  let root (j : Fin k) : S j := Classical.choice (hc j).nonempty
  let D (j : Fin k) (v : S j) := (G.induce (S j)).dist (root j) v
  let d (v : Fin n) := D (c v) ⟨v, rfl⟩
  have eq (j) (v : S j) : d v.val = D j v := by
    rcases v with ⟨v, hv⟩
    change c v = j at hv
    subst j
    rfl
  refine ⟨d, fun v => ?_, fun u v huv hu hv => ?_, fun v => ?_⟩
  · obtain ⟨p, hp, hl⟩ := ((hc (c v)).preconnected (root (c v)) ⟨v, rfl⟩).exists_path_of_dist
    have hcard := Fintype.card_le_of_injective (fun u : S (c v) => u.val) Subtype.val_injective
    exact hl.symm.trans_lt (hp.length_lt.trans_le (hcard.trans (Fintype.card_fin n).le))
  · have hu' : D (c v) ⟨u, huv⟩ = 0 := (eq (c v) ⟨u, huv⟩).symm.trans hu
    have h₁ := (hc (c v)).dist_eq_zero_iff.mp hu'
    have h₂ := (hc (c v)).dist_eq_zero_iff.mp (show D (c v) ⟨v, rfl⟩ = 0 from hv)
    exact congrArg Subtype.val (h₁.symm.trans h₂)
  · by_cases h : (⟨v, rfl⟩ : S (c v)) = root (c v)
    · exact Or.inl ((hc (c v)).dist_eq_zero_iff.mpr h.symm)
    obtain ⟨u, ha, hd⟩ := SimpleGraph.exists_parent (hc (c v)) h
    refine Or.inr ⟨u.val, Eq.symm u.property, ?_, SimpleGraph.induce_adj.mp ha⟩
    rw [eq (c v) u]
    exact Nat.lt_of_succ_le hd.le

private theorem complete {i : BoundedComponentSpanningForestInstance} (hw : WellFormed i)
    (hf : BoundedComponentSpanningForestFeasible i) :
    ∃ C, Valid i C ∧ C.length = i.1 ∧ ∀ e ∈ C, e.2.2.1 < i.1 := by
  obtain ⟨k, hk, c, -, hc⟩ := hf
  obtain ⟨d, hd, hu, hp⟩ := depths (Graph i) c fun j => (hc j).1
  let w (v : Fin i.1) := i.2.2.1.getD v.val 0
  let before (v : Fin i.1) := Finset.univ.filter fun u => c u = c v ∧ u < v
  let a (v : Fin i.1) := ∑ u ∈ before v, w u
  have fit (v : Fin i.1) (T : Finset (Fin i.1)) (hv : v ∈ T) (hs : before v ⊆ T) :
      a v + w v ≤ ∑ t ∈ T, w t := by
    have hn : v ∉ before v := by simp [before]
    unfold a
    rw [add_comm, ← Finset.sum_insert hn]
    exact Finset.sum_le_sum_of_subset (Finset.insert_subset hv hs)
  let r (v : Fin i.1) : Row := (v.val, (c v).val, d v, a v, a v + w v)
  have mem (v) : r v ∈ List.ofFn r := List.mem_ofFn.mpr ⟨v, rfl⟩
  have hn := hw.2.2.1.trans_le hw.2.2.2.1
  refine ⟨List.ofFn r, ⟨⟨_, mem ⟨0, hn⟩, rfl⟩, ?_⟩, List.length_ofFn, ?_⟩
  · intro e he
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp he
    refine ⟨v.isLt, (c v).isLt.trans_le hk, rfl, ?_, ?_, ?_, ?_⟩
    · refine (fit v (Finset.univ.filter fun u => c u = c v)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) ?_).trans (hc (c v)).2
      intro u h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
    · rcases (Nat.succ_le_of_lt v.isLt).eq_or_lt with h | h
      · exact Or.inl h
      exact Or.inr ⟨_, mem ⟨v.val + 1, h⟩, rfl⟩
    · intro f hf
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hf
      refine ⟨fun h => ?_, fun h => ⟨fun h₁ h₂ => ?_, fun hlt => ?_⟩⟩
      · have : v = u := Fin.ext h
        rw [this]; exact ⟨rfl, rfl⟩
      · exact congrArg Fin.val (hu v u (Fin.ext h) h₁ h₂)
      · have he : c v = c u := Fin.ext h
        refine fit v (before u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hlt⟩) ?_
        intro t ht
        obtain ⟨ht', htv, hlt'⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨ht', htv.trans he, hlt'.trans hlt⟩
    · rcases hp v with hz | ⟨u, he, hl, ha⟩
      · exact Or.inl hz
      exact Or.inr ⟨_, mem u, congrArg Fin.val he, hl, ha.2⟩
  · intro e he
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp he
    exact hd v

/-! ### Checks on raw frames -/

private abbrev Bits := List Bool

-- The last component of a nested pair occupies the entire remaining suffix.
private def rest (j : ℕ) (x : Bits) := afterFrame^[j] x

private def col (j : ℕ) (x : Bits) := firstFrame (rest j x)

private def row (x : Bits) : Row :=
  (decodeNat (col 0 x), decodeNat (col 1 x), decodeNat (col 2 x), decodeNat (col 3 x),
    decodeNat (rest 4 x))

private theorem row_eq {x : Bits} {e : Row} (h : bitDecode x = some e) : row x = e := by
  obtain ⟨v, j, d, a, b⟩ := e
  obtain ⟨hv, h₁⟩ := decode_pair_fields h
  obtain ⟨hj, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hd, h₃⟩ := decode_pair_fields h₂
  obtain ⟨ha, hb⟩ := decode_pair_fields h₃
  exact Prod.ext (Option.some.inj hv) (Prod.ext (Option.some.inj hj)
    (Prod.ext (Option.some.inj hd) (Prod.ext (Option.some.inj ha) (Option.some.inj hb))))

private theorem fields {x : Bits} {i : BoundedComponentSpanningForestInstance}
    (h : bitDecode x = some i) : decodeNat (col 0 x) = i.1 ∧ bitDecode (col 1 x) = some i.2.1 ∧
    bitDecode (col 2 x) = some i.2.2.1 ∧ decodeNat (col 3 x) = i.2.2.2.1 ∧
    decodeNat (rest 4 x) = i.2.2.2.2 := by
  obtain ⟨n, E, W, K, B⟩ := i
  obtain ⟨hn, h₁⟩ := decode_pair_fields h
  obtain ⟨hE, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hW, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hK, hB⟩ := decode_pair_fields h₃
  exact ⟨Option.some.inj hn, hE, hW, Option.some.inj hK, Option.some.inj hB⟩

private theorem all_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → Prop} {c x : Bits} {L : List α} (h : bitDecode x = some L)
    (hp : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ L, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) h (fun b a hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hp b a hb])]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem any_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → Prop} {c x : Bits} {L : List α} (h : bitDecode x = some L)
    (hp : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    anyF P c x = true ↔ ∃ a ∈ L, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) h (fun b a hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hp b a hb])]
  simp only [List.any_eq_true, decide_eq_true_eq]

private def compatibleRaw (x y : Bits) : Bool :=
  let e := row x
  let f := row y
  (!decide (e.1 = f.1) || (decide (e.2.1 = f.2.1) && decide (e.2.2.1 = f.2.2.1))) &&
    (!decide (e.2.1 = f.2.1) ||
      ((!decide (e.2.2.1 = 0) || (!decide (f.2.2.1 = 0) || decide (e.1 = f.1))) &&
        (!decide (e.1 < f.1) || !decide (f.2.2.2.1 < e.2.2.2.2))))

private theorem compatible_iff (x y : Bits) :
    compatibleRaw x y = true ↔ Compatible (row x) (row y) := by
  simp only [compatibleRaw, Compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, ← imp_iff_not_or]
  simp only [not_lt]

-- Look up a directed pair; the caller tries both orientations.
private def edgeRaw (p g : Bits) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame g)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame g))

private theorem edge_iff {E : List (ℕ × ℕ)} {z : Bits} (hz : bitDecode z = some E) (u v : Bits) :
    anyF edgeRaw (delimit u ++ v) z = true ↔ (decodeNat u, decodeNat v) ∈ E := by
  have h : anyF edgeRaw (delimit u ++ v) z = true ↔ ∃ e ∈ E, (decodeNat u, decodeNat v) = e := by
    refine any_iff hz ?_
    rintro g ⟨a, b⟩ hg
    obtain ⟨ha, hb⟩ := decode_pair_fields hg
    simp only [edgeRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj ha,
      Option.some.inj hb, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  simpa using h

private def closerRaw (p y : Bits) : Bool :=
  let x := afterFrame p
  let E := firstFrame p
  decide ((row x).2.1 = (row y).2.1) && (decide ((row y).2.2.1 < (row x).2.2.1) &&
    (anyF edgeRaw (delimit (col 0 x) ++ col 0 y) E ||
      anyF edgeRaw (delimit (col 0 y) ++ col 0 x) E))

private theorem closer_iff {z : Bits} {E : List (ℕ × ℕ)} (hz : bitDecode z = some E) (x y : Bits) :
    closerRaw (delimit z ++ x) y = true ↔ Closer E (row x) (row y) := by
  simp only [closerRaw, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, edge_iff hz, Closer, row]

private def rowRaw (p y : Bits) : Bool :=
  let x := firstFrame p
  let w := afterFrame p
  let e := row y
  decide (e.1 < decodeNat (col 0 x)) && (decide (e.2.1 < decodeNat (col 3 x)) &&
    (decide (e.2.2.2.1 + decodeNat (frameAt (col 0 y) (col 2 x)) = e.2.2.2.2) &&
    (!decide (decodeNat (rest 4 x) < e.2.2.2.2) &&
    ((decide (e.1 + 1 = decodeNat (col 0 x)) ||
      anyF (fun b t => decide ((row b).1 + 1 = (row t).1)) y w) &&
    (allF compatibleRaw y w && (decide (e.2.2.1 = 0) ||
      anyF closerRaw (delimit (col 1 x) ++ y) w))))))

private def rowsRaw (x w : Bits) : Bool :=
  anyF (fun _ y => decide ((row y).1 = 0)) x w && allF rowRaw (delimit x ++ w) w

private theorem rows_iff {x w : Bits} {i : BoundedComponentSpanningForestInstance} {C : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) (hlen : i.2.2.1.length = i.1) :
    rowsRaw x w = true ↔ Valid i C := by
  obtain ⟨hn, hE, hW, hK, hB⟩ := fields hx
  rw [rowsRaw, Bool.and_eq_true, Valid]
  refine and_congr (any_iff hw ?_) (all_iff hw ?_)
  · intro b e hb
    simp only [row_eq hb, decide_eq_true_eq]
  intro y e hy
  have hv : decodeNat (col 0 y) = e.1 := congrArg Prod.fst (row_eq hy)
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, row_eq hy, hn, hK, hB,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt]
  by_cases hlt : e.1 < i.1
  · have hj : decodeNat (col 0 y) < i.2.2.1.length := by rwa [hv, hlen]
    have he : decodeNat (frameAt (col 0 y) (col 2 x)) = i.2.2.1.getD e.1 0 := by
      rw [Option.some.inj (frameAt_decode hW hj), List.getD_eq_getElem _ _ (hlen ▸ hlt)]
      simp only [hv]
    rw [he]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr (or_congr_right (any_iff hw ?_))
        (and_congr (all_iff hw ?_) (or_congr_right (any_iff hw ?_)))
    · intro b f hb
      simp only [row_eq hy, row_eq hb, decide_eq_true_eq]
    · intro b f hb
      rw [compatible_iff, row_eq hy, row_eq hb]
    · intro b f hb
      rw [closer_iff hE, row_eq hy, row_eq hb]
  · simp only [hlt, false_and]

/-! ### Well-formedness and the verifier -/

open GraphColoring.Verification (gcCheck ok recs_map single_iff allPairs_iff pairOk_iff
  isPolyTime_gcCheck)

-- With the identity coloring there is no separate witness for the edge list.
private theorem identity_colors (n : ℕ) (E : List (ℕ × ℕ)) :
    ok n n E E = true ↔ GraphColoring.WellFormed (n, E, n) := by
  refine ⟨fun h => (GraphColoring.Verification.sound h).1, ?_⟩
  rintro ⟨hnd, hs⟩
  have hr := recs_map E id
  rw [List.map_id] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, true_and, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, allPairs_iff, List.pairwise_map]
  refine ⟨⟨em _, ?_⟩, ?_⟩
  · intro r h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨hu, hv, hne, -⟩ := hs e he
    exact (single_iff ..).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hnd.imp_of_mem fun {e f} he hf hne => (pairOk_iff ..).mpr ?_
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hs e he).2.2.2 ?_, id, id, id, id⟩
    exact (show f = (e.2, e.1) from Prod.ext h.2.symm h.1.symm) ▸ hf

private def wellRaw (x : Bits) : Bool :=
  let n := col 0 x
  let E := col 1 x
  let K := col 3 x
  gcCheck (delimit n ++ (delimit E ++ n)) E && (frameCountEq n (col 2 x) &&
    (decide (0 < decodeNat K) && (!decide (decodeNat n < decodeNat K) &&
      decide (0 < decodeNat (rest 4 x)))))

private theorem well_iff {x : Bits} {i : BoundedComponentSpanningForestInstance}
    (hx : bitDecode x = some i) : wellRaw x = true ↔ WellFormed i := by
  obtain ⟨hn, hE, hW, hK, hB⟩ := fields hx
  have hgc : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (col 0 x) ++ (delimit (col 1 x) ++ col 0 x)) = some (i.1, i.2.1, i.1) := by
    have h₀ : bitDecode (col 0 x) = some i.1 := congrArg some hn
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, h₀, hE, Option.map_some]
  simp only [wellRaw, gcCheck, hgc, hE, Bool.and_eq_true, identity_colors, frameCountEq_decode hW,
    hn, hK, hB, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  rfl

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := BoundedComponentSpanningForestInstance) q.1).isSome &&
    ((bitDecode (α := List Row) q.2).isSome && (wellRaw q.1 && rowsRaw q.1 q.2))

private theorem verify_iff {x w : Bits} {i : BoundedComponentSpanningForestInstance}
    (hx : bitDecode x = some i) : verify (x, w) = true ↔
      WellFormed i ∧ ∃ C, bitDecode w = some C ∧ Valid i C := by
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true, well_iff hx,
    Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨C, hC⟩, hw, h⟩
    exact ⟨hw, C, hC, (rows_iff hx hC hw.2.1).mp h⟩
  · rintro ⟨hw, C, hC, h⟩
    exact ⟨⟨C, hC⟩, hw, (rows_iff hx hC hw.2.1).mpr h⟩

/-! ### Polynomial time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private theorem polyRest {X : Bits → Bits} (hx : IsPolyTime X) (j : ℕ) :
    IsPolyTime fun s => rest j (X s) := by
  induction j generalizing X with
  | zero => exact hx
  | succ j ih => exact ih (hx.comp polyAfterFrame)

private theorem polyCol {X : Bits → Bits} (hx : IsPolyTime X) (j : ℕ) :
    IsPolyTime fun s => col j (X s) := (polyRest hx j).comp polyFirstFrame

private theorem polyCompatible :
    IsPolyTime fun s => compatibleRaw (firstFrame s) (afterFrame s) := by
  have e := polyCol polyFirstFrame
  have f := polyCol polyAfterFrame
  have hv := polyNatEq (e 0) (f 0)
  have hj := polyNatEq (e 1) (f 1)
  exact combine Bool.and
    (combine Bool.or (polyNotB hv) (combine Bool.and hj (polyNatEq (e 2) (f 2))))
    (combine Bool.or (polyNotB hj) (combine Bool.and
      (combine Bool.or (polyNotB (polyNatEq (e 2) (polyConst [])))
        (combine Bool.or (polyNotB (polyNatEq (f 2) (polyConst []))) hv))
      (combine Bool.or (polyNotB (polyNatLt (e 0) (f 0)))
        (polyNotB (polyNatLt (f 3) (polyRest polyFirstFrame 4))))))

private theorem polyCloser : IsPolyTime fun s => closerRaw (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have edge : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (F.comp F) (A.comp F)) (polyNatEq (F.comp A) (A.comp A))
  have e := polyCol (F.comp A)
  have f := polyCol A
  exact combine Bool.and (polyNatEq (e 1) (f 1)) (combine Bool.and (polyNatLt (f 2) (e 2))
    (combine Bool.or (polyAnyF edge (polyPack (e 0) (f 0)) (F.comp F))
      (polyAnyF edge (polyPack (f 0) (e 0)) (F.comp F))))

private theorem polyRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have X := F.comp F
  have W := F.comp A
  have e := polyCol A
  have endpt := polyRest A 4
  have next : IsPolyTime fun s => decide ((row (firstFrame s)).1 + 1 = (row (afterFrame s)).1) :=
    polyNatAdd (polyCol F 0) (polyConst [true]) (e 0)
  exact combine Bool.and (polyNatLt (e 0) (polyCol X 0))
    (combine Bool.and (polyNatLt (e 1) (polyCol X 3))
    (combine Bool.and (polyNatAdd (e 3) (polyFrameAt (e 0) (polyCol X 2)) endpt)
    (combine Bool.and (polyNotB (polyNatLt (polyRest X 4) endpt))
    (combine Bool.and (combine Bool.or (polyNatAdd (e 0) (polyConst [true]) (polyCol X 0))
      (polyAnyF next A W)) (combine Bool.and (polyAllF polyCompatible A W)
      (combine Bool.or (polyNatEq (e 2) (polyConst []))
        (polyAnyF polyCloser (polyPack (polyCol X 1) A) W)))))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have X := polyFirstFrame.comp hu
  have W := polyAfterFrame.comp hu
  have n := polyCol X 0
  have E := polyCol X 1
  have K := polyCol X 3
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst : PolyDecodable BoundedComponentSpanningForestInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list pair)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) pair))
  have cert : PolyDecodable (List Row) := polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat pair)))
  have edges := (StreamScan.polyPair (polyPack n (polyPack E n)) E).comp isPolyTime_gcCheck
  have well : IsPolyTime fun s => wellRaw ((StreamScan.unframeBits ∘ firstFrame) s) :=
    combine Bool.and edges (combine Bool.and (polyFrameCountEq n (polyCol X 2))
      (combine Bool.and (polyNatLt (polyConst []) K) (combine Bool.and (polyNotB (polyNatLt n K))
        (polyNatLt (polyConst []) (polyRest X 4)))))
  have start := polyAnyF (P := fun _ y => decide ((row y).1 = 0))
    (polyNatEq (polyCol polyAfterFrame 0) (polyConst [])) X W
  have h := combine Bool.and (inst _ X) (combine Bool.and (cert _ W) (combine Bool.and well
    (combine Bool.and start (polyAllF polyRow (polyPack X W) W))))
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, rowsRaw]

/-! ### Size and NP membership -/

private theorem rest_le (x : Bits) (j : ℕ) : (rest j x).length ≤ x.length := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih => exact (ih (afterFrame x)).trans (length_afterFrame_le x)

private theorem short {x : Bits} {i : BoundedComponentSpanningForestInstance} {C : List Row}
    (hx : bitDecode x = some i) (hw : WellFormed i) (h : Valid i C) (hl : C.length = i.1)
    (hd : ∀ e ∈ C, e.2.2.1 < i.1) : (bitEncode C).length ≤ x.length * (18 * x.length + 27) := by
  obtain ⟨-, -, hW, -, hB⟩ := fields hx
  have hn : i.1 ≤ x.length := by
    rw [← hw.2.1]
    apply (decoded_list_length_le hW).trans
    have := length_frames (rest 2 x)
    have := rest_le x 2
    unfold col
    omega
  have hsize : i.1.size ≤ x.length + 1 :=
    Nat.size_le.mpr (hn.trans_lt (Nat.lt_succ_self _ |>.trans (Nat.lt_two_pow_self)))
  have hb : i.2.2.2.2.size ≤ x.length + 1 := by
    rw [← hB]
    exact (size_decodeNat_le _).trans (Nat.add_le_add_right (rest_le x 4) 1)
  have entry : ∀ e ∈ C, (bitEncode e).length ≤ 9 * x.length + 13 := by
    rintro ⟨v, j, d, a, b⟩ he
    obtain ⟨hv, hj, ha, hend, -⟩ := h.2 _ he
    have hv' := (Nat.size_le_size hv.le).trans hsize
    have hj' := (Nat.size_le_size (hj.le.trans hw.2.2.2.1)).trans hsize
    have hd' := (Nat.size_le_size (hd _ he).le).trans hsize
    have ha' := (Nat.size_le_size ((Nat.le_add_right _ _).trans (ha.le.trans hend))).trans hb
    have hb' := (Nat.size_le_size hend).trans hb
    change (delimit (bitEncode v) ++ (delimit (bitEncode j) ++ (delimit (bitEncode d) ++
      (delimit (bitEncode a) ++ bitEncode b)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    dsimp only at hv' hj' hd' ha' hb'
    omega
  exact (length_encode_list_le _ C entry).trans (Nat.mul_le_mul (hl.trans_le hn) (by omega))

/-- **BOUNDED COMPONENT SPANNING FOREST belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem boundedComponentSpanningForest_mem_NP :
    boundedComponentSpanningForestDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 18 * Polynomial.X + Polynomial.C 27), verify, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := BoundedComponentSpanningForestInstance) x with
  | none => simp [boundedComponentSpanningForestDec, hx, verify]
  | some i =>
    simp only [boundedComponentSpanningForestDec, hx, decide_eq_true_eq, verify_iff hx,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, h, hl, hd⟩ := complete hw hf
      exact ⟨bitEncode C, short hx hw h hl hd, hw, C, bitDecode_bitEncode C, h⟩
    · rintro ⟨_, -, hw, _, -, h⟩
      exact ⟨hw, sound h⟩

end MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForest
