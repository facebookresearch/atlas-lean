/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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

open MetaMathlibExt BitstringEncoding DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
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

private def InRange (n q m : ℕ) (R : List Row) : Prop :=
  ∀ r ∈ R, r.1 < n ∧ r.2.1 < q ∧ r.2.2 < m

private def Consistent (R : List Row) : Prop :=
  ∀ r ∈ R, ∀ s ∈ R, r.1 = s.1 ↔ r.2.1 = s.2.1 ∧ r.2.2 = s.2.2

private def Preserves (E F : Edges) (R : List Row) : Prop :=
  ∀ r ∈ R, ∀ s ∈ R, r.2.1 = s.2.1 → (joins E r.1 s.1 ↔ joins F r.2.2 s.2.2)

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
  rw [← joins_iff, ← joins_iff]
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
    exact (joins_iff _ _).trans ((hf k a b).trans (joins_iff _ _).symm)
  · rintro ⟨a, b⟩ he
    obtain ⟨ha, hb, -⟩ := hw.1.2 _ he
    obtain ⟨hu, hv⟩ := both ⟨a, ha⟩ ⟨b, hb⟩ he
    exact ⟨⟨_, hu, by simp [row]⟩, ⟨_, hv, by simp [row]⟩⟩
  · rintro ⟨a, b⟩ he
    obtain ⟨ha, hb, hab, -⟩ := hw.2.1.2 _ he
    let u : Fin m := ⟨a, ha⟩
    let v : Fin m := ⟨b, hb⟩
    have hit (k : Fin q) : row f (k, u) ∈ R ∧ row f (k, v) ∈ R := by
      have hadj := (hf k u v).mpr ((joins_iff u v).mp ⟨hab, Or.inl he⟩)
      rcases ((joins_iff _ _).mpr hadj).2 with h | h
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

private theorem checks_iff {α : Type} [BitstringEncoding α] {P Q : α → Prop}
    (hp : Checks P) (hq : Checks Q) : Checks (fun u => P u ↔ Q u) := by
  simp only [iff_iff_implies_and_implies]
  exact (hp.imp hq).and (hq.imp hp)

private theorem tests_product :
    Checks (fun z : Instance × Certificate => ProductTable z.1.2.2.1 z.2.2.1) := by
  have h := Reads.self (α := Instance × Certificate)
  apply Checks.all h.snd.snd.fst
  have r := Reads.self (α := (Instance × Certificate) × (ℕ × ℕ))
  refine Checks.or ((Checks.eq r.snd.fst (.const 0)).and (Checks.eq r.snd.snd (.const 0))) ?_
  apply Checks.any r.fst.snd.snd.fst
  have s := Reads.self (α := ((Instance × Certificate) × (ℕ × ℕ)) × (ℕ × ℕ))
  have a := s.snd.fst
  have b := s.snd.snd
  have c := s.fst.snd.fst
  have d := s.fst.snd.snd
  exact (Checks.lt a c).and (((Checks.eq (Decoded.Reads.add a a) c).and
    (Checks.eq (Decoded.Reads.add b b) d)).or
      ((Checks.eq (Decoded.Reads.add a (Reads.const 1)) c).and
        (Checks.eq (Decoded.Reads.add b s.fst.fst.fst.snd.snd.fst) d)))

private theorem tests_check : Checks (fun z : Instance × Certificate => Check z.1 z.2) := by
  have h := Reads.self (α := Instance × Certificate)
  have i := h.fst
  have w := h.snd
  have rows := w.snd.snd
  refine (Checks.colour i.fst i.snd.fst i.snd.fst).and
    ((Checks.colour i.snd.snd.fst i.snd.snd.snd i.snd.snd.snd).and
      ((Checks.lt (.const 0) w.fst).and ((Checks.edge w.snd.fst w.fst i.fst).and
        (tests_product.and ?_))))
  have r := Reads.self (α := (Instance × Certificate) × Row)
  have s := Reads.self (α := ((Instance × Certificate) × Row) × Row)
  have t := s.fst.snd
  have u := s.snd
  refine Checks.and ?_ (Checks.and ?_ (Checks.and ?_ (Checks.and ?_ ?_)))
  · apply Checks.all rows
    exact (Checks.lt r.snd.fst i.fst.lift).and ((Checks.lt r.snd.snd.fst w.fst.lift).and
      (Checks.lt r.snd.snd.snd i.snd.snd.fst.lift))
  · apply Checks.all rows
    apply Checks.all rows.lift
    exact checks_iff (Checks.eq t.fst u.fst)
      ((Checks.eq t.snd.fst u.snd.fst).and (Checks.eq t.snd.snd u.snd.snd))
  · apply Checks.all rows
    apply Checks.all rows.lift
    exact (Checks.eq t.snd.fst u.snd.fst).imp (checks_iff
      (Checks.joins i.snd.fst.lift.lift t.fst u.fst)
      (Checks.joins i.snd.snd.snd.lift.lift t.snd.snd u.snd.snd))
  · apply Checks.all i.snd.fst
    exact (Checks.any rows.lift (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst)).and
      (Checks.any rows.lift (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.snd))
  · apply Checks.all i.snd.snd.snd
    apply Checks.and (Checks.any rows.lift (Checks.eq Reads.self.snd.snd.fst (.const 0)))
    apply Checks.all rows.lift
    have a := Reads.self (α := ((Instance × Certificate) × (ℕ × ℕ)) × Row)
    have b := Reads.self (α := (((Instance × Certificate) × (ℕ × ℕ)) × Row) × Row)
    have next := Decoded.Reads.add a.snd.snd.fst (Reads.const 1)
    refine Checks.and (Checks.or (Checks.eq next w.fst.lift.lift) ?_) (Checks.and ?_ ?_)
    · apply Checks.any rows.lift.lift
      exact Checks.eq (Decoded.Reads.add b.fst.snd.snd.fst (Reads.const 1)) b.snd.snd.fst
    · apply Checks.any rows.lift.lift
      exact (Checks.eq b.snd.snd.fst b.fst.snd.snd.fst).and
        (Checks.eq b.snd.snd.snd b.fst.fst.snd.fst)
    · apply Checks.any rows.lift.lift
      exact (Checks.eq b.snd.snd.fst b.fst.snd.snd.fst).and
        (Checks.eq b.snd.snd.snd b.fst.fst.snd.snd)

/-! ### Certificate length -/

private theorem check_complete {x : List Bool} (hx : bitDecode x = some ((n, E, m, F) : Instance))
    (hw : WellFormed (n, E, m, F))
    (hf : PartitionIntoInducedIsomorphicSubgraphsFeasible (n, E, m, F)) :
    ∃ w, Check (n, E, m, F) w ∧ (bitEncode w).length ≤ 150 * (x.length + 2) ^ 2 := by
  obtain ⟨q, hq, hqn, hn, f, hfaith⟩ := coordinates hf
  obtain ⟨R, hr, hlen⟩ := sparse_complete hw hq hfaith
  obtain ⟨T, ht, htop, htl, htb⟩ := product_complete q m
  rw [← hn] at htop htb
  refine ⟨(q, T, R), ⟨identity_colors hw.1, identity_colors hw.2.1, hq, htop, ht, hr⟩, ?_⟩
  have hE := decoded_middle_list_length_le hx
  have ⟨hns, hms⟩ : n.size ≤ x.length + 1 ∧ m.size ≤ x.length + 1 := by
    obtain ⟨a, b, rfl, ha, hb⟩ := decoded_pair_parts hx
    obtain ⟨_, d, rfl, -, hd⟩ := decoded_pair_parts hb
    obtain ⟨e, _, rfl, he, -⟩ := decoded_pair_parts hd
    have hn := MaximumWeightConnectedSubgraph.size_decodeNat_le a
    have hm := MaximumWeightConnectedSubgraph.size_decodeNat_le e
    rw [Option.some.inj ha] at hn
    rw [Option.some.inj he] at hm
    simp only [List.length_append, length_delimit]
    omega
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
    exact (length_bitEncode_list_le hentry).trans (Nat.mul_le_mul (by omega) (by omega))
  have hR : (bitEncode R).length ≤ 2 * M * (10 * M + 5) := by
    have hentry (r) (h : r ∈ R) : (bitEncode r).length ≤ 5 * M + 2 := by
      obtain ⟨ha, hb, hc⟩ := hr.1 r h
      have := Nat.size_le_size ha.le
      have := Nat.size_le_size hb.le
      have := Nat.size_le_size hc.le
      rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.bitEncode_pair_nat_length]
      dsimp only [M] at *
      omega
    exact (length_bitEncode_list_le hentry).trans
      (Nat.mul_le_mul (by dsimp only [M]; omega) (by omega))
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  dsimp only [M] at hT hR hqs
  nlinarith

/-- **PARTITION INTO ISOMORPHIC SUBGRAPHS, in Garey and Johnson's induced form, belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoInducedIsomorphicSubgraphs_mem_NP :
    partitionIntoInducedIsomorphicSubgraphsDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have he := polyDecodable_list hp
  have hi : PolyDecodable Instance := polyDecodable_prod hn
    (polyDecodable_prod he (polyDecodable_prod hn he))
  have hc : PolyDecodable Certificate := polyDecodable_prod hn
    (polyDecodable_prod he (polyDecodable_list (polyDecodable_prod hn hp)))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧
    PartitionIntoInducedIsomorphicSubgraphsFeasible i) (check := Check) hi hc
    (Polynomial.C 150 * (Polynomial.X + Polynomial.C 2) ^ 2) (fun x => ?_)
    tests_check (fun i w h => ?_) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Instance) x <;> simp [partitionIntoInducedIsomorphicSubgraphsDec, hx]
  · obtain ⟨n, E, m, F⟩ := i
    exact check_sound h
  · obtain ⟨n, E, m, F⟩ := i
    obtain ⟨w, hw, hlen⟩ := check_complete hx hg.1 hg.2
    exact ⟨w, hw, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphs
