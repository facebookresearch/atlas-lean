/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Logic.Equiv.Fintype

/-!
# Partition into induced isomorphic subgraphs belongs to NP

Both vertex counts are binary. Instead of listing the whole partition, record the block and
pattern vertex of each endpoint of a host edge. Check that these rows describe a partial
bijection preserving and reflecting adjacency within blocks. Every pattern edge must have its
endpoints represented in every block: check the first block and closure under successor, not a
loop of length `q`. When the pattern is edgeless there is no such requirement. Any extension to
a bijection then works because omitted vertices on both sides are isolated within their blocks.

A second table certifies `n = q * m` by doubling and adding, with at most two steps per bit.
The graph coloring verifier checks the two edge lists, using each vertex as its own color.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphs

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ

variable {n m q : ℕ} {E F : Edges} {R : List Row}

/-! ### Coordinates for the partition -/

private def Faithful (E F : Edges) (f : Fin q × Fin m ≃ Fin n) : Prop :=
  ∀ k a b, (edgeGraph n E).Adj (f (k, a)) (f (k, b)) ↔ (edgeGraph m F).Adj a b

private theorem coordinates (h : PartitionIntoInducedIsomorphicSubgraphsFeasible (n, E, m, F)) :
    ∃ q, 0 < q ∧ q ≤ n + 1 ∧ n = q * m ∧ ∃ f : Fin q × Fin m ≃ Fin n, Faithful E F f := by
  classical
  obtain ⟨q, hq, P, hP⟩ := h
  let iso := fun k => (hP k).some
  let f : Fin q × Fin m ≃ Fin n :=
    (Equiv.sigmaEquivProdOfEquiv (fun k => (iso k).toEquiv.symm)).symm.trans
      (Equiv.sigmaFiberEquiv P)
  have hn : n = q * m := by simpa using Fintype.card_congr f.symm
  by_cases hm : m = 0
  · have hn₀ : n = 0 := by simpa [hm] using hn
    refine ⟨1, by decide, by omega, by simp [hm, hn₀],
      Fintype.equivOfCardEq (by simp [hm, hn₀]), ?_⟩
    intro k a
    exact absurd a.isLt (by omega)
  · refine ⟨q, hq, ?_, hn, f, fun k a b => (iso k).map_adj_iff⟩
    exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm)).trans (by omega)

private theorem feasible_of_coordinates (hq : 0 < q) {f : Fin q × Fin m ≃ Fin n}
    (hf : Faithful E F f) : PartitionIntoInducedIsomorphicSubgraphsFeasible (n, E, m, F) := by
  refine ⟨q, hq, fun v => (f.symm v).1, fun k => ?_⟩
  let g : Fin m ≃ {v : Fin n // (f.symm v).1 = k} :=
    { toFun := fun a => ⟨f (k, a), by simp⟩
      invFun := fun v => (f.symm v.val).2
      left_inv := fun a => by simp
      right_inv := fun v => Subtype.ext ((congrArg f (Prod.ext v.property.symm rfl :
        (k, (f.symm v.val).2) = f.symm v.val)).trans (f.apply_symm_apply _)) }
  exact ⟨⟨g, fun {a b} => hf k a b⟩⟩

/-! ### The endpoint table -/

private def edge (E : Edges) (a b : ℕ) : Prop :=
  a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)

private theorem edge_iff {a b : Fin n} :
    edge E a.val b.val ↔ (edgeGraph n E).Adj a b := by
  change _ ↔ a ≠ b ∧ _
  simp only [edge, ne_eq, Fin.ext_iff]

private def InRange (n q m : ℕ) (R : List Row) : Prop :=
  ∀ r ∈ R, r.1 < n ∧ r.2.1 < q ∧ r.2.2 < m

private def Consistent (R : List Row) : Prop :=
  ∀ r ∈ R, ∀ s ∈ R, r.1 = s.1 ↔ r.2.1 = s.2.1 ∧ r.2.2 = s.2.2

private def Preserves (E F : Edges) (R : List Row) : Prop :=
  ∀ r ∈ R, ∀ s ∈ R, r.2.1 = s.2.1 → (edge E r.1 s.1 ↔ edge F r.2.2 s.2.2)

private def CoversHost (E : Edges) (R : List Row) : Prop :=
  ∀ e ∈ E, (∃ r ∈ R, r.1 = e.1) ∧ (∃ r ∈ R, r.1 = e.2)

private def CoversPattern (q : ℕ) (F : Edges) (R : List Row) : Prop :=
  ∀ e ∈ F, (∃ r ∈ R, r.2.1 = 0) ∧ ∀ r ∈ R,
    (r.2.1 + 1 = q ∨ ∃ s ∈ R, r.2.1 + 1 = s.2.1) ∧
    (∃ s ∈ R, s.2.1 = r.2.1 ∧ s.2.2 = e.1) ∧ (∃ s ∈ R, s.2.1 = r.2.1 ∧ s.2.2 = e.2)

private def Sparse (n q m : ℕ) (E F : Edges) (R : List Row) : Prop :=
  InRange n q m R ∧ Consistent R ∧ Preserves E F R ∧ CoversHost E R ∧ CoversPattern q F R

private def row (f : Fin q × Fin m ≃ Fin n) (p : Fin q × Fin m) : Row :=
  ((f p).val, p.1.val, p.2.val)

-- Repeated rows do not matter. On the subtype of distinct rows, both projections are injective.
private theorem extend_rows (hn : n = q * m) (hb : InRange n q m R) (hc : Consistent R) :
    ∃ f : Fin q × Fin m ≃ Fin n, ∀ r ∈ R, ∃ p, row f p = r := by
  let A := {r // r ∈ R}
  let u : A → Fin n := fun r => ⟨r.val.1, (hb _ r.property).1⟩
  let v : A → Fin q × Fin m := fun r =>
    (⟨r.val.2.1, (hb _ r.property).2.1⟩, ⟨r.val.2.2, (hb _ r.property).2.2⟩)
  have hu : Function.Injective u := by
    intro r s h
    have he : r.val.1 = s.val.1 := congrArg Fin.val h
    have hp := (hc _ r.property _ s.property).mp he
    exact Subtype.ext (Prod.ext he (Prod.ext hp.1 hp.2))
  have hv : Function.Injective v := by
    intro r s h
    exact hu (Fin.ext ((hc _ r.property _ s.property).mpr
      ⟨congrArg (fun p => p.1.val) h, congrArg (fun p => p.2.val) h⟩))
  let d : Fin q × Fin m ≃ Fin n := Fintype.equivOfCardEq (by simp [hn])
  let : Finite A := Finite.of_injective u hu
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (d ∘ v) u (d.injective.comp hv) hu
  refine ⟨d.trans σ, fun r hr => ⟨v ⟨r, hr⟩, Prod.ext ?_ rfl⟩⟩
  exact congrArg Fin.val (hσ ⟨r, hr⟩)

private theorem pattern_covered (h : CoversPattern q F R) {e : ℕ × ℕ} (he : e ∈ F)
    (k : ℕ) (hk : k < q) : (∃ s ∈ R, s.2.1 = k ∧ s.2.2 = e.1) ∧
      (∃ s ∈ R, s.2.1 = k ∧ s.2.2 = e.2) := by
  obtain ⟨h₀, hs⟩ := h e he
  have hr : ∃ r ∈ R, r.2.1 = k := by
    induction k with
    | zero => exact h₀
    | succ k ih =>
      obtain ⟨r, hr, heq⟩ := ih (by omega)
      obtain ⟨s, hmem, he'⟩ := (hs r hr).1.resolve_left (by omega)
      exact ⟨s, hmem, by omega⟩
  obtain ⟨r, hr, rfl⟩ := hr
  exact (hs r hr).2

private theorem sparse_sound (hn : n = q * m) (hq : 0 < q) (h : Sparse n q m E F R) :
    PartitionIntoInducedIsomorphicSubgraphsFeasible (n, E, m, F) := by
  obtain ⟨hb, hc, hp, hE, hF⟩ := h
  obtain ⟨f, hf⟩ := extend_rows hn hb hc
  have host (p : Fin q × Fin m) (h : ∃ r ∈ R, r.1 = (f p).val) : row f p ∈ R := by
    obtain ⟨r, hr, he⟩ := h
    obtain ⟨t, rfl⟩ := hf _ hr
    exact f.injective (Fin.ext he) ▸ hr
  have pat (k : Fin q) (a : Fin m) (h : ∃ r ∈ R, r.2.1 = k.val ∧ r.2.2 = a.val) :
      row f (k, a) ∈ R := by
    obtain ⟨r, hr, hk, ha⟩ := h
    obtain ⟨t, rfl⟩ := hf _ hr
    have : t = (k, a) := Prod.ext (Fin.ext hk) (Fin.ext ha)
    exact this ▸ hr
  apply feasible_of_coordinates (f := f) hq
  intro k a b
  rw [← edge_iff, ← edge_iff]
  have both (ha : row f (k, a) ∈ R) (hb : row f (k, b) ∈ R) := hp _ ha _ hb rfl
  constructor
  · intro he
    apply Iff.mp _ he
    rcases he.2 with h | h
    · exact both (host _ (hE _ h).1) (host _ (hE _ h).2)
    · exact both (host _ (hE _ h).2) (host _ (hE _ h).1)
  · intro he
    apply Iff.mpr _ he
    rcases he.2 with h | h
    · obtain ⟨ha, hb⟩ := pattern_covered hF h k k.isLt
      exact both (pat _ _ ha) (pat _ _ hb)
    · obtain ⟨hb, ha⟩ := pattern_covered hF h k k.isLt
      exact both (pat _ _ ha) (pat _ _ hb)

private theorem sparse_complete (hw : WellFormed (n, E, m, F)) (hq : 0 < q)
    {f : Fin q × Fin m ≃ Fin n} (hf : Faithful E F f) :
    ∃ R, Sparse n q m E F R ∧ R.length = 2 * E.length := by
  let ends (e : {e // e ∈ E}) : List Row :=
    [row f (f.symm ⟨e.val.1, (hw.1.2 _ e.property).1⟩),
     row f (f.symm ⟨e.val.2, (hw.1.2 _ e.property).2.1⟩)]
  let R := E.attach.flatMap ends
  have mem (r) (hr : r ∈ R) : ∃ p, row f p = r := by
    obtain ⟨e, -, he⟩ := List.mem_flatMap.mp hr
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨_, rfl⟩
  have both (u v : Fin n) (h : (u.val, v.val) ∈ E) :
      row f (f.symm u) ∈ R ∧ row f (f.symm v) ∈ R := by
    let e : {e // e ∈ E} := ⟨(u.val, v.val), h⟩
    constructor
    · exact List.mem_flatMap.mpr ⟨e, E.mem_attach e, List.mem_cons_self⟩
    · exact List.mem_flatMap.mpr ⟨e, E.mem_attach e, List.mem_cons_of_mem _ List.mem_cons_self⟩
  refine ⟨R, ⟨?_, ?_, ?_, ?_, ?_⟩, by simp [R, ends, List.length_flatMap, Nat.mul_comm]⟩
  · intro r hr
    obtain ⟨p, rfl⟩ := mem r hr
    exact ⟨(f p).isLt, p.1.isLt, p.2.isLt⟩
  · intro r hr s hs
    obtain ⟨p, rfl⟩ := mem r hr
    obtain ⟨t, rfl⟩ := mem s hs
    simp only [row, ← Fin.ext_iff, f.injective.eq_iff, Prod.ext_iff]
  · intro r hr s hs hk
    obtain ⟨⟨k, a⟩, rfl⟩ := mem r hr
    obtain ⟨⟨l, b⟩, rfl⟩ := mem s hs
    obtain rfl : k = l := Fin.ext hk
    exact edge_iff.trans ((hf k a b).trans edge_iff.symm)
  · rintro ⟨a, b⟩ he
    obtain ⟨ha, hb, -⟩ := hw.1.2 _ he
    obtain ⟨hu, hv⟩ := both ⟨a, ha⟩ ⟨b, hb⟩ he
    exact ⟨⟨_, hu, by simp [row]⟩, ⟨_, hv, by simp [row]⟩⟩
  · rintro ⟨a, b⟩ he
    obtain ⟨ha, hb, hab, -⟩ := hw.2.1.2 _ he
    let u : Fin m := ⟨a, ha⟩
    let v : Fin m := ⟨b, hb⟩
    have hit (k : Fin q) : row f (k, u) ∈ R ∧ row f (k, v) ∈ R := by
      have hadj := (hf k u v).mpr (edge_iff.mp ⟨hab, Or.inl he⟩)
      rcases (edge_iff.mpr hadj).2 with h | h
      · simpa using both _ _ h
      · simpa using (both _ _ h).symm
    refine ⟨⟨_, (hit ⟨0, hq⟩).1, rfl⟩, fun r hr => ?_⟩
    obtain ⟨⟨k, c⟩, rfl⟩ := mem r hr
    refine ⟨?_, ⟨_, (hit k).1, rfl, rfl⟩, ⟨_, (hit k).2, rfl, rfl⟩⟩
    by_cases h : k.val + 1 = q
    · exact Or.inl h
    · exact Or.inr ⟨_, (hit ⟨k.val + 1, by omega⟩).1, rfl⟩

/-! ### Certifying the product without enumerating the blocks -/

private def ProductTable (m : ℕ) (T : Edges) : Prop :=
  ∀ t ∈ T, (t.1 = 0 ∧ t.2 = 0) ∨ ∃ s ∈ T, s.1 < t.1 ∧
    ((s.1 + s.1 = t.1 ∧ s.2 + s.2 = t.2) ∨ (s.1 + 1 = t.1 ∧ s.2 + m = t.2))

private theorem product_sound {T : Edges} (h : ProductTable m T) (ht : (q, n) ∈ T) :
    n = q * m := by
  induction q using Nat.strong_induction_on generalizing n with
  | ind q ih =>
    rcases h _ ht with ⟨hq, hn⟩ | ⟨⟨s, v⟩, hs, hlt, hstep⟩
    · change q = 0 at hq
      rw [hq, zero_mul]; exact hn
    · have hv := ih s hlt hs
      dsimp only at hstep
      rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [add_mul, hv]

private theorem product_complete (q m : ℕ) : ∃ T, ProductTable m T ∧ (q, q * m) ∈ T ∧
    T.length ≤ 2 * q.size + 1 ∧ ∀ t ∈ T, t.1 ≤ q ∧ t.2 ≤ q * m := by
  induction q using Nat.binaryRec' with
  | zero => exact ⟨[(0, 0)], by simp [ProductTable], by simp, by simp, by simp⟩
  | bit b q hb ih =>
    obtain ⟨T, hT, htop, hlen, hbound⟩ := ih
    let D := (2 * q, 2 * q * m) :: T
    have hd : ProductTable m D := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · by_cases h : q = 0
        · exact Or.inl (by simp [h])
        · exact Or.inr ⟨_, List.mem_cons_of_mem _ htop, by dsimp; omega,
            Or.inl (by simp [two_mul, add_mul])⟩
      · rcases hT _ ht with hz | ⟨s, hs, hl, hs'⟩
        · exact Or.inl hz
        · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hl, hs'⟩
    have bd : ∀ t ∈ D, t.1 ≤ 2 * q ∧ t.2 ≤ 2 * q * m := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨h₁, h₂⟩ := hbound _ ht
        exact ⟨by omega, h₂.trans (Nat.mul_le_mul_right _ (by omega))⟩
    rw [Nat.size_bit (Nat.bit_ne_zero_iff.mpr hb)]
    cases b
    · rw [Nat.bit_false]
      exact ⟨D, hd, List.mem_cons_self, by simp only [D, List.length_cons]; omega, bd⟩
    · rw [Nat.bit_true]
      refine ⟨(2 * q + 1, (2 * q + 1) * m) :: D, ?_, List.mem_cons_self,
        by simp only [D, List.length_cons]; omega, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Or.inr ⟨(2 * q, 2 * q * m), List.mem_cons_of_mem _ List.mem_cons_self,
            Nat.lt_succ_self _, Or.inr (by simp [add_mul])⟩
        · rcases hd _ ht with hz | ⟨s, hs, hl, hs'⟩
          · exact Or.inl hz
          · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hl, hs'⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨le_rfl, le_rfl⟩
        · obtain ⟨h₁, h₂⟩ := bd _ ht
          exact ⟨Nat.le_succ_of_le h₁, h₂.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

/-! ### Polynomial tests on the decoded fields

A reader need only return *some* representation of the requested field. In particular it can
project a raw frame without normalizing its binary naturals. A test is required to agree on
every representation, not just the canonical one. The final verifier separately checks decoding.
-/

private abbrev Bits := List Bool

section Tests

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reads (a : α → β) : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ x u, bitDecode x = some u → bitDecode (f x) = some (a u)

private def Tests (P : α → Prop) : Prop :=
  ∃ f : Bits → Bool, IsPolyTime f ∧ ∀ x u, bitDecode x = some u → (f x = true ↔ P u)

private theorem decode_pack {x y : Bits} {a : α} {b : β} (ha : bitDecode x = some a)
    (hb : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, ha, hb, Option.map_some]

private theorem Reads.self : Reads (fun u : α => u) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.const (a : ℕ) : Reads (fun _ : α => a) :=
  ⟨_, KeyTheorems.PHCollapse.polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Reads.fst {a : α → β × γ} (ha : Reads a) : Reads (fun u => (a u).1) := by
  obtain ⟨f, hf, h⟩ := ha
  refine ⟨_, hf.comp polyFirstFrame, fun x u hx => ?_⟩
  obtain ⟨p, r, he, hp, -⟩ := decoded_pair_parts (h x u hx)
  simp only [Function.comp_apply, he, firstFrame_delimit, hp]

private theorem Reads.snd {a : α → β × γ} (ha : Reads a) : Reads (fun u => (a u).2) := by
  obtain ⟨f, hf, h⟩ := ha
  refine ⟨_, hf.comp polyAfterFrame, fun x u hx => ?_⟩
  obtain ⟨p, r, he, -, hr⟩ := decoded_pair_parts (h x u hx)
  simp only [Function.comp_apply, he, afterFrame_delimit, hr]

variable {P Q : α → Prop}

private theorem Tests.and (hp : Tests P) (hq : Tests Q) : Tests (fun u => P u ∧ Q u) := by
  obtain ⟨f, hf, h⟩ := hp
  obtain ⟨g, hg, k⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hf hg, fun x u hx => by simp [h x u hx, k x u hx]⟩

private theorem Tests.or (hp : Tests P) (hq : Tests Q) : Tests (fun u => P u ∨ Q u) := by
  obtain ⟨f, hf, h⟩ := hp
  obtain ⟨g, hg, k⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.or hf hg, fun x u hx => by simp [h x u hx, k x u hx]⟩

private theorem Tests.not (hp : Tests P) : Tests (fun u => ¬P u) := by
  obtain ⟨f, hf, h⟩ := hp
  exact ⟨_, polyNotB hf, fun x u hx => by simp [← h x u hx]⟩

private theorem Tests.imp (hp : Tests P) (hq : Tests Q) : Tests (fun u => P u → Q u) := by
  simpa only [← imp_iff_not_or] using hp.not.or hq

private theorem Tests.iff (hp : Tests P) (hq : Tests Q) : Tests (fun u => P u ↔ Q u) := by
  simp only [iff_iff_implies_and_implies]
  exact (hp.imp hq).and (hq.imp hp)

variable {a b c : α → ℕ}

private theorem Reads.eq (ha : Reads a) (hb : Reads b) : Tests (fun u => a u = b u) := by
  obtain ⟨f, hf, h⟩ := ha
  obtain ⟨g, hg, k⟩ := hb
  refine ⟨_, polyNatEq hf hg, fun x u hx => ?_⟩
  simp only [decide_eq_true_eq, Option.some.inj (h x u hx), Option.some.inj (k x u hx)]

private theorem Reads.lt (ha : Reads a) (hb : Reads b) : Tests (fun u => a u < b u) := by
  obtain ⟨f, hf, h⟩ := ha
  obtain ⟨g, hg, k⟩ := hb
  refine ⟨_, polyNatLt hf hg, fun x u hx => ?_⟩
  simp only [decide_eq_true_eq, Option.some.inj (h x u hx), Option.some.inj (k x u hx)]

private theorem Reads.add (ha : Reads a) (hb : Reads b) (hc : Reads c) :
    Tests (fun u => a u + b u = c u) := by
  obtain ⟨f, hf, h⟩ := ha
  obtain ⟨g, hg, k⟩ := hb
  obtain ⟨r, hr, l⟩ := hc
  refine ⟨_, MaximumWeightConnectedSubgraph.polyNatAdd hf hg hr, fun x u hx => ?_⟩
  simp only [decide_eq_true_eq, Option.some.inj (h x u hx), Option.some.inj (k x u hx),
    Option.some.inj (l x u hx)]

variable {L : α → List β} {p : α → β → Prop}

private theorem Reads.all (hl : Reads L) (hp : Tests (fun z : α × β => p z.1 z.2)) :
    Tests (fun u => ∀ t ∈ L u, p u t) := by
  classical
  obtain ⟨f, hf, h⟩ := hl
  obtain ⟨g, hg, k⟩ := hp
  let d : Bits → Bits → Bool := fun x y => g (delimit x ++ y)
  have hd : IsPolyTime (fun s => d (firstFrame s) (afterFrame s)) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hg
  refine ⟨_, polyAllF hd (c := id) ⟨Turing.idComputableInPolyTime bitEncode⟩ hf,
    fun x u hx => ?_⟩
  rw [allF_decode (Q := fun t => decide (p u t)) (h x u hx) (fun y t hy =>
    Bool.eq_iff_iff.mpr ((k _ _ (decode_pack hx hy)).trans decide_eq_true_iff.symm))]
  simp [List.all_eq_true]

private theorem Reads.any (hl : Reads L) (hp : Tests (fun z : α × β => p z.1 z.2)) :
    Tests (fun u => ∃ t ∈ L u, p u t) := by
  have h := (hl.all (p := fun u t => ¬p u t) hp.not).not
  simpa only [not_forall, exists_prop, not_imp, not_not] using h

private theorem Reads.comp {f : β → γ} {g : α → β} (hf : Reads f) (hg : Reads g) :
    Reads (fun u => f (g u)) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hg
  exact ⟨_, hs.comp hr, fun x u hx => h _ _ (k x u hx)⟩

private theorem tests_mem {es : α → Edges} (hs : Reads es) (ha : Reads a) (hb : Reads b) :
    Tests (fun u => (a u, b u) ∈ es u) := by
  have h : Tests (fun u => ∃ e ∈ es u, e.1 = a u ∧ e.2 = b u) := by
    apply hs.any
    have r := Reads.self (α := α × (ℕ × ℕ))
    exact (r.snd.fst.eq (ha.comp r.fst)).and (r.snd.snd.eq (hb.comp r.fst))
  simpa [Prod.exists, and_assoc, and_left_comm, and_comm] using h

private theorem tests_edge {es : α → Edges} (hs : Reads es) (ha : Reads a) (hb : Reads b) :
    Tests (fun u => edge (es u) (a u) (b u)) :=
  (ha.eq hb).not.and ((tests_mem hs ha hb).or (tests_mem hs hb ha))

end Tests

/-! ### The decoded verifier -/

open GraphColoring.Verification (ok)

private theorem identity_colors (h : GraphColoring.WellFormed (n, E, n)) : ok n n E E = true := by
  have hr : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using GraphColoring.Verification.recs_map E id
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, GraphColoring.Verification.allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hu, hv, hne, -⟩ := h.2 _ he
    exact (GraphColoring.Verification.single_iff _ _ _).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine h.1.imp_of_mem fun {e d} he hd hne => ?_
    rw [GraphColoring.Verification.pairOk_iff]
    refine ⟨fun hh => hne (Prod.ext hh.1 hh.2), fun hh => ?_, id, id, id, id⟩
    have heq : (d.2, d.1) = e := Prod.ext hh.1.symm hh.2.symm
    exact (h.2 d hd).2.2.2 (heq.symm ▸ he)

private theorem tests_ok {α : Type} [BitstringEncoding α] {n : α → ℕ} {es : α → Edges}
    (hn : Reads n) (hs : Reads es) : Tests (fun u => ok (n u) (n u) (es u) (es u) = true) := by
  obtain ⟨f, hf, h⟩ := hn
  obtain ⟨g, hg, k⟩ := hs
  have hpair := StreamScan.polyPair (polyPack hf (polyPack hg hf)) hg
  refine ⟨_, hpair.comp GraphColoring.Verification.isPolyTime_gcCheck, fun x u hx => ?_⟩
  have he := decode_pack (h x u hx) (decode_pack (k x u hx) (h x u hx))
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck, he, k x u hx]

private abbrev Instance := PartitionIntoInducedIsomorphicSubgraphsInstance
private abbrev Certificate := ℕ × Edges × List Row

private def Check (i : Instance) (w : Certificate) : Prop :=
  ok i.1 i.1 i.2.1 i.2.1 = true ∧ ok i.2.2.1 i.2.2.1 i.2.2.2 i.2.2.2 = true ∧
    0 < w.1 ∧ (w.1, i.1) ∈ w.2.1 ∧ ProductTable i.2.2.1 w.2.1 ∧
    Sparse i.1 w.1 i.2.2.1 i.2.1 i.2.2.2 w.2.2

private theorem check_sound {w : Certificate} (h : Check (n, E, m, F) w) :
    WellFormed (n, E, m, F) ∧ PartitionIntoInducedIsomorphicSubgraphsFeasible (n, E, m, F) := by
  obtain ⟨he, hf, hq, ht, hp, hs⟩ := h
  have hn := product_sound hp ht
  exact ⟨⟨(GraphColoring.Verification.sound he).1, (GraphColoring.Verification.sound hf).1,
    w.1, hq, hn⟩, sparse_sound hn hq hs⟩

private theorem tests_product :
    Tests (fun z : Instance × Certificate => ProductTable z.1.2.2.1 z.2.2.1) := by
  have h := Reads.self (α := Instance × Certificate)
  apply h.snd.snd.fst.all
  have r := Reads.self (α := (Instance × Certificate) × (ℕ × ℕ))
  refine Tests.or ((r.snd.fst.eq (.const 0)).and (r.snd.snd.eq (.const 0))) ?_
  apply r.fst.snd.snd.fst.any
  have s := Reads.self (α := ((Instance × Certificate) × (ℕ × ℕ)) × (ℕ × ℕ))
  have a := s.snd.fst
  have b := s.snd.snd
  have c := s.fst.snd.fst
  have d := s.fst.snd.snd
  exact (a.lt c).and (((a.add a c).and (b.add b d)).or
    ((a.add (.const 1) c).and (b.add s.fst.fst.fst.snd.snd.fst d)))

private theorem tests_check : Tests (fun z : Instance × Certificate => Check z.1 z.2) := by
  have h := Reads.self (α := Instance × Certificate)
  have i := h.fst
  have w := h.snd
  have rows := w.snd.snd
  refine (tests_ok i.fst i.snd.fst).and ((tests_ok i.snd.snd.fst i.snd.snd.snd).and
    (((Reads.const 0).lt w.fst).and ((tests_mem w.snd.fst w.fst i.fst).and
      (tests_product.and ?_))))
  have r := Reads.self (α := (Instance × Certificate) × Row)
  have s := Reads.self (α := ((Instance × Certificate) × Row) × Row)
  have t := s.fst.snd
  have u := s.snd
  have e := Reads.self (α := (Instance × Certificate) × (ℕ × ℕ))
  have a := Reads.self (α := ((Instance × Certificate) × (ℕ × ℕ)) × Row)
  have b := Reads.self (α := (((Instance × Certificate) × (ℕ × ℕ)) × Row) × Row)
  refine Tests.and ?_ (Tests.and ?_ (Tests.and ?_ (Tests.and ?_ ?_)))
  · apply rows.all
    exact (r.snd.fst.lt r.fst.fst.fst).and ((r.snd.snd.fst.lt r.fst.snd.fst).and
      (r.snd.snd.snd.lt r.fst.fst.snd.snd.fst))
  · apply rows.all
    apply r.fst.snd.snd.snd.all
    exact (t.fst.eq u.fst).iff ((t.snd.fst.eq u.snd.fst).and (t.snd.snd.eq u.snd.snd))
  · apply rows.all
    apply r.fst.snd.snd.snd.all
    exact (t.snd.fst.eq u.snd.fst).imp ((tests_edge s.fst.fst.fst.snd.fst t.fst u.fst).iff
      (tests_edge s.fst.fst.fst.snd.snd.snd t.snd.snd u.snd.snd))
  · apply i.snd.fst.all
    refine Tests.and ?_ ?_
    · apply e.fst.snd.snd.snd.any
      exact a.snd.fst.eq a.fst.snd.fst
    · apply e.fst.snd.snd.snd.any
      exact a.snd.fst.eq a.fst.snd.snd
  · apply i.snd.snd.snd.all
    refine Tests.and ?_ ?_
    · apply e.fst.snd.snd.snd.any
      exact a.snd.snd.fst.eq (.const 0)
    · apply e.fst.snd.snd.snd.all
      have l := a.fst.fst.snd.snd.snd
      refine Tests.and (Tests.or (a.snd.snd.fst.add (.const 1) a.fst.fst.snd.fst) ?_)
        (Tests.and ?_ ?_)
      · apply l.any
        exact b.fst.snd.snd.fst.add (.const 1) b.snd.snd.fst
      · apply l.any
        exact (b.snd.snd.fst.eq b.fst.snd.snd.fst).and (b.snd.snd.snd.eq b.fst.fst.snd.fst)
      · apply l.any
        exact (b.snd.snd.fst.eq b.fst.snd.snd.fst).and (b.snd.snd.snd.eq b.fst.fst.snd.snd)

/-! ### Decoding and certificate length -/

private def verify (f : Bits → Bool) (z : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) z.1).isSome && (bitDecode (α := Certificate) z.2).isSome &&
    f (delimit z.1 ++ z.2)

private theorem poly_verify {f : Bits → Bool} (hf : IsPolyTime f) : IsPolyTime (verify f) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have he := polyDecodable_list hp
  have hi : PolyDecodable Instance := polyDecodable_prod hn
    (polyDecodable_prod he (polyDecodable_prod hn he))
  have hc : PolyDecodable Certificate := polyDecodable_prod hn
    (polyDecodable_prod he (polyDecodable_list (polyDecodable_prod hn hp)))
  have h := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hi _ hx) (hc _ hw))
    ((polyPack hx hw).comp hf)
  refine KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, w⟩
  have hpair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [verify, Function.comp_apply, hpair, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]

private theorem input_bounds {x : Bits} (hx : bitDecode x = some ((n, E, m, F) : Instance)) :
    n.size ≤ x.length + 1 ∧ E.length ≤ x.length ∧ m.size ≤ x.length + 1 := by
  obtain ⟨a, b, rfl, ha, hb⟩ := decoded_pair_parts hx
  obtain ⟨c, d, rfl, hc, hd⟩ := decoded_pair_parts hb
  obtain ⟨e, r, rfl, he, -⟩ := decoded_pair_parts hd
  have hn := MaximumWeightConnectedSubgraph.size_decodeNat_le a
  have hm := MaximumWeightConnectedSubgraph.size_decodeNat_le e
  rw [Option.some.inj ha] at hn
  rw [Option.some.inj he] at hm
  have hE := decoded_list_length_le hc
  simp only [List.length_append, length_delimit]
  omega

private theorem check_complete {x : Bits} (hx : bitDecode x = some ((n, E, m, F) : Instance))
    (hw : WellFormed (n, E, m, F))
    (hf : PartitionIntoInducedIsomorphicSubgraphsFeasible (n, E, m, F)) :
    ∃ w, Check (n, E, m, F) w ∧ (bitEncode w).length ≤ 150 * (x.length + 2) ^ 2 := by
  obtain ⟨q, hq, hqn, hn, f, hfaith⟩ := coordinates hf
  obtain ⟨R, hr, hlen⟩ := sparse_complete hw hq hfaith
  obtain ⟨T, ht, htop, htl, htb⟩ := product_complete q m
  rw [← hn] at htop htb
  refine ⟨(q, T, R), ⟨identity_colors hw.1, identity_colors hw.2.1, hq, htop, ht, hr⟩, ?_⟩
  obtain ⟨hns, hE, hms⟩ := input_bounds hx
  let M := x.length + 2
  have hqs : q.size ≤ M := by
    apply Nat.size_le.mpr
    have hn' := Nat.size_le.mp hns
    change q < 2 ^ (x.length + 1 + 1)
    rw [pow_succ]
    omega
  have hT : (bitEncode T).length ≤ (2 * M + 1) * (6 * M + 3) := by
    have hentry (t) (h : t ∈ T) : (bitEncode t).length ≤ 3 * M + 1 := by
      obtain ⟨h₁, h₂⟩ := htb t h
      have := Nat.size_le_size h₁
      have := Nat.size_le_size h₂
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      dsimp only [M] at *
      omega
    exact (MaximumWeightConnectedSubgraph.length_encode_list_le _ T hentry).trans
      (Nat.mul_le_mul (by omega) (by omega))
  have hR : (bitEncode R).length ≤ 2 * M * (10 * M + 5) := by
    have hentry (r) (h : r ∈ R) : (bitEncode r).length ≤ 5 * M + 2 := by
      obtain ⟨ha, hb, hc⟩ := hr.1 r h
      have := Nat.size_le_size ha.le
      have := Nat.size_le_size hb.le
      have := Nat.size_le_size hc.le
      change (delimit (bitEncode r.1) ++ bitEncode r.2).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.bitEncode_pair_nat_length]
      dsimp only [M] at *
      omega
    exact (MaximumWeightConnectedSubgraph.length_encode_list_le _ R hentry).trans
      (Nat.mul_le_mul (by dsimp only [M]; omega) (by omega))
  change (delimit (bitEncode q) ++ (delimit (bitEncode T) ++ bitEncode R)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  dsimp only [M] at hT hR hqs
  nlinarith

/-- **PARTITION INTO ISOMORPHIC SUBGRAPHS, in Garey and Johnson's induced form, belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoInducedIsomorphicSubgraphs_mem_NP :
    partitionIntoInducedIsomorphicSubgraphsDec ∈ Cslib.Complexity.NP := by
  obtain ⟨f, hf, h⟩ := tests_check
  refine ⟨Polynomial.C 150 * (Polynomial.X + Polynomial.C 2) ^ 2, verify f, poly_verify hf,
    fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [partitionIntoInducedIsomorphicSubgraphsDec, hx, verify]
  | some i =>
    obtain ⟨n, E, m, F⟩ := i
    simp only [partitionIntoInducedIsomorphicSubgraphsDec, hx, decide_eq_true_eq,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X]
    constructor
    · rintro ⟨hw, hfeas⟩
      obtain ⟨w, hw', hlen⟩ := check_complete hx hw hfeas
      have hcheck := (h _ _ (decode_pack hx (bitDecode_bitEncode w))).mpr hw'
      exact ⟨bitEncode w, hlen, by simp [verify, hx, hcheck]⟩
    · rintro ⟨w, -, hw⟩
      simp only [verify, Bool.and_eq_true] at hw
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hw.1.2
      exact check_sound ((h _ _ (decode_pack hx hc)).mp hw.2)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphs
