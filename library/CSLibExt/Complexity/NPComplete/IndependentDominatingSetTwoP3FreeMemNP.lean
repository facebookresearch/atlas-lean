/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3FreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort

/-!
# INDEPENDENT DOMINATING SET for 2P₃-free graphs belongs to NP

The binary vertex count can be exponentially larger than the input. Instead of listing the
independent set, list its complement: each omitted vertex has a neighbour in the set, so there
are at most twice as many omissions as edges. Check independence by testing that every edge
meets the list. Likewise, all six vertices of an induced `2P₃` must occur as edge endpoints;
only a fixed number of nested searches of the edge list is needed.

The certificate also gives both set sizes and a GRAPH COLORING witness for the edge list with
`n` colours. This last check enforces simplicity without imposing any colourability restriction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3Free

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyDecode polyEncode polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open IndependentDominatingSet
  (IndependentDominatingSetInstance Graph IndependentDominatingSetFeasible)

private abbrev Edges := List (ℕ × ℕ)

/-! ### Polynomial-time tests on decoded fields

`Reads` and `Tests` keep the original payloads, including noncanonical ones. They require the
machine to be polynomial-time even on malformed strings, but only specify its answer on a
successful decode. The outer verifier checks decoding separately.
-/

section

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def Reads (f : A → B) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ {s a}, bitDecode s = some a → bitDecode (r s) = some (f a)

private def Tests (P : A → Prop) : Prop :=
  ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ {s a}, bitDecode s = some a → (t s = true ↔ P a)

private theorem readSelf : Reads (fun x : A => x) :=
  ⟨id, polyDecode polyEncode, fun h => h⟩

private theorem Reads.left {f : A → B × C} (h : Reads f) : Reads fun x => (f x).1 := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun h => (decode_pair_fields (he h)).1⟩

private theorem Reads.right {f : A → B × C} (h : Reads f) : Reads fun x => (f x).2 := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun h => (decode_pair_fields (he h)).2⟩

private theorem Reads.lift {f : A → B} (h : Reads f) : Reads fun x : A × C => f x.1 := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, polyFirstFrame.comp hr, fun h => he (decode_pair_fields h).1⟩

private theorem Reads.pair {f : A → B} {g : A → C} (hf : Reads f) (hg : Reads g) :
    Reads fun x => (f x, g x) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨s, hs, es⟩ := hg
  refine ⟨_, polyPack hr hs, fun h => ?_⟩
  simp [bitDecode_prod_eq, undelimit_delimit, er h, es h]

variable {P Q : A → Prop}

private theorem Tests.congr (h : Tests P) (e : ∀ x, P x ↔ Q x) : Tests Q :=
  (funext fun x => propext (e x)) ▸ h

private theorem Tests.and (hp : Tests P) (hq : Tests Q) : Tests fun x => P x ∧ Q x := by
  obtain ⟨_, ht, et⟩ := hp
  obtain ⟨_, hu, eu⟩ := hq
  exact ⟨_, combine Bool.and ht hu, fun h => by rw [Bool.and_eq_true, et h, eu h]⟩

private theorem Tests.or (hp : Tests P) (hq : Tests Q) : Tests fun x => P x ∨ Q x := by
  obtain ⟨_, ht, et⟩ := hp
  obtain ⟨_, hu, eu⟩ := hq
  exact ⟨_, combine Bool.or ht hu, fun h => by rw [Bool.or_eq_true, et h, eu h]⟩

private theorem Tests.neg (hp : Tests P) : Tests fun x => ¬ P x := by
  obtain ⟨_, ht, et⟩ := hp
  exact ⟨_, polyNotB ht, fun h => by simp [← et h]⟩

private theorem Tests.const (p : Prop) : Tests fun _ : A => p := by
  classical
  exact ⟨_, polyHead (polyConst [decide p]), fun _ => decide_eq_true_iff⟩

private theorem Tests.finite {ι : Type} [Finite ι] {R : A → ι → Prop}
    (h : ∀ i, Tests fun x => R x i) : Tests fun x => ∀ i, R x i := by
  classical
  let _ := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Tests fun x => ∀ i ∈ s, R x i by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Tests.const (A := A) True)
  | insert i s _ ih => simpa using (h i).and ih

private theorem Tests.any {l : A → List B} (hl : Reads l) {R : A → B → Prop}
    (h : Tests fun x : A × B => R x.1 x.2) : Tests fun a => ∃ b ∈ l a, R a b := by
  classical
  obtain ⟨r, hr, er⟩ := hl
  obtain ⟨t, ht, et⟩ := h
  let body := fun c b => t (delimit c ++ b)
  have hb : IsPolyTime fun s => body (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp ht
  refine ⟨_, polyAnyF hb (polyDecode polyEncode) hr, ?_⟩
  intro s a ha
  have e : ∀ b v, bitDecode b = some v → body s b = decide (R a v) := by
    intro b v hv
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact et (a := (a, v)) (by simp [bitDecode_prod_eq, undelimit_delimit, ha, hv])
  rw [anyF_decode (er ha) (Q := fun v => decide (R a v)) e]
  simp

private theorem Tests.all {l : A → List B} (hl : Reads l) {R : A → B → Prop}
    (h : Tests fun x : A × B => R x.1 x.2) : Tests fun a => ∀ b ∈ l a, R a b := by
  simpa using (Tests.any hl (R := fun a b => ¬ R a b) h.neg).neg

variable {f g : A → ℕ}

private theorem Reads.eq (hf : Reads f) (hg : Reads g) : Tests fun a => f a = g a := by
  obtain ⟨_, hr, er⟩ := hf
  obtain ⟨_, hs, es⟩ := hg
  exact ⟨_, polyNatEq hr hs, fun h => by rw [decide_eq_true_eq, Option.some.inj (er h),
    Option.some.inj (es h)]⟩

private theorem Reads.lt (hf : Reads f) (hg : Reads g) : Tests fun a => f a < g a := by
  obtain ⟨_, hr, er⟩ := hf
  obtain ⟨_, hs, es⟩ := hg
  exact ⟨_, polyNatLt hr hs, fun h => by rw [decide_eq_true_eq, Option.some.inj (er h),
    Option.some.inj (es h)]⟩

private theorem Reads.mem {l : A → List ℕ} (hf : Reads f) (hl : Reads l) :
    Tests fun a => f a ∈ l a := by
  simpa using Tests.any hl (R := fun a v => f a = v) (hf.lift.eq readSelf.right)

private theorem Reads.edge {l : A → Edges} (hl : Reads l) (hf : Reads f) (hg : Reads g) :
    Tests fun a => (f a, g a) ∈ l a := by
  refine (Tests.any hl (R := fun a e => f a = e.1 ∧ g a = e.2)
    ((hf.lift.eq readSelf.right.left).and (hg.lift.eq readSelf.right.right))).congr ?_
  intro a
  simp

end

/-! ### Induced copies: a fixed number of endpoint choices -/

private abbrev Vertex := Fin 3 ⊕ Fin 3
private abbrev patternGraph := SimpleGraph.pathGraph 3 ⊕g SimpleGraph.pathGraph 3

private def ends (E : Edges) := E.map Prod.fst ++ E.map Prod.snd

private def linked (E : Edges) (u v : ℕ) : Prop :=
  u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)

private theorem adj_iff {n k : ℕ} {E : Edges} {u v : Fin n} :
    (Graph (n, E, k)).Adj u v ↔ linked E u.val v.val := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
    Fin.ext_iff, linked]

private theorem left_end {E : Edges} {u v : ℕ} (h : linked E u v) : u ∈ ends E := by
  rcases h.2 with h | h
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩)

private theorem end_lt {n k : ℕ} {E : Edges} (h : IndependentDominatingSet.WellFormed (n, E, k))
    {u : ℕ} (hu : u ∈ ends E) : u < n := by
  simp only [ends, List.mem_append, List.mem_map] at hu
  rcases hu with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · exact (h.2 e he).1
  · exact (h.2 e he).2.1

private def matchesPattern (E : Edges) (g : Vertex → ℕ) : Prop :=
  ∀ i j, (g i = g j → i = j) ∧ (linked E (g i) (g j) ↔ patternGraph.Adj i j)

-- `s` is the set of remaining choices. Values already chosen are fixed by `f`.
private def extend (s : Finset Vertex) (E : Edges) (f : Vertex → ℕ) : Prop :=
  ∃ g : Vertex → ℕ, (∀ i ∈ s, g i ∈ ends E) ∧ (∀ i ∉ s, g i = f i) ∧ matchesPattern E g

private theorem extend_iff {n k : ℕ} {E : Edges}
    (h : IndependentDominatingSet.WellFormed (n, E, k)) :
    extend Finset.univ E (fun _ => n) ↔ patternGraph.IsIndContained (Graph (n, E, k)) := by
  constructor
  · rintro ⟨g, hg, -, hm⟩
    let f : Vertex → Fin n := fun i => ⟨g i, end_lt h (hg i (Finset.mem_univ i))⟩
    have hi : Function.Injective f := fun i j hij => (hm i j).1 (congrArg Fin.val hij)
    exact ⟨⟨⟨f, hi⟩, fun {i j} => adj_iff.trans (hm i j).2⟩⟩
  · rintro ⟨f⟩
    refine ⟨fun i => (f i).val, ?_, by simp, fun i j =>
      ⟨fun he => f.injective (Fin.ext he), adj_iff.symm.trans f.map_adj_iff⟩⟩
    intro i _
    have hpath (a : Fin 3) : ∃ b, (SimpleGraph.pathGraph 3).Adj a b := by
      simp only [SimpleGraph.pathGraph_adj]
      fin_cases a
      · exact ⟨1, Or.inl rfl⟩
      · exact ⟨2, Or.inl rfl⟩
      · exact ⟨1, Or.inr rfl⟩
    have hi : ∃ j, patternGraph.Adj i j := by
      cases i with
      | inl a =>
        obtain ⟨b, hb⟩ := hpath a
        exact ⟨.inl b, SimpleGraph.sum_adj_inl.mpr hb⟩
      | inr a =>
        obtain ⟨b, hb⟩ := hpath a
        exact ⟨.inr b, SimpleGraph.sum_adj_inr.mpr hb⟩
    obtain ⟨j, hj⟩ := hi
    exact left_end (adj_iff.mp (f.map_adj_iff.mpr hj))

private theorem extend_insert {i : Vertex} {s : Finset Vertex} (hi : i ∉ s) (E : Edges)
    (f : Vertex → ℕ) : extend (insert i s) E f ↔
      ∃ e ∈ E, extend s E (Function.update f i e.1) ∨ extend s E (Function.update f i e.2) := by
  constructor
  · rintro ⟨g, hg, he, hm⟩
    have h : extend s E (Function.update f i (g i)) := by
      refine ⟨g, fun j hj => hg j (Finset.mem_insert_of_mem hj), ?_, hm⟩
      intro j hj
      by_cases hji : j = i
      · simp [hji]
      · simpa [hji] using he j (by simp [hji, hj])
    have hv := hg i (Finset.mem_insert_self ..)
    simp only [ends, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨e, he, heq⟩ | ⟨e, he, heq⟩
    · exact ⟨e, he, Or.inl (heq.symm ▸ h)⟩
    · exact ⟨e, he, Or.inr (heq.symm ▸ h)⟩
  · rintro ⟨e, he, h⟩
    suffices ∀ v ∈ ends E, extend s E (Function.update f i v) → extend (insert i s) E f by
      exact h.elim (this _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩)))
        (this _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, he, rfl⟩)))
    rintro v hv ⟨g, hg, hfix, hm⟩
    refine ⟨g, ?_, ?_, hm⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa [hfix _ hi] using hv
      · exact hg j hj
    · intro j hj
      simp only [Finset.mem_insert, not_or] at hj
      simpa [hj.1] using hfix j hj.2

section

variable {A : Type} [BitstringEncoding A] {E : A → Edges} {f : A → Vertex → ℕ}

private theorem testPattern (he : Reads E) (hf : ∀ i, Reads fun a => f a i) :
    Tests fun a => matchesPattern (E a) (f a) := by
  unfold matchesPattern
  refine Tests.finite fun i => Tests.finite fun j => ?_
  have eq := (hf i).eq (hf j)
  have hl := eq.neg.and ((he.edge (hf i) (hf j)).or (he.edge (hf j) (hf i)))
  have inj := eq.neg.or (Tests.const (i = j))
  by_cases h : patternGraph.Adj i j
  · exact (inj.and hl).congr fun a => by
      simp only [linked, h, imp_iff_not_or, iff_true, ne_eq]
  · exact (inj.and hl.neg).congr fun a => by
      simp only [linked, h, imp_iff_not_or, iff_false, ne_eq]

private theorem testExtend (s : Finset Vertex) (he : Reads E) (hf : ∀ i, Reads fun a => f a i) :
    Tests fun a => extend s (E a) (f a) := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    refine (testPattern he hf).congr fun a => ?_
    simp [extend, ← funext_iff]
  | insert i s hi ih =>
    have step (v : A × (ℕ × ℕ) → ℕ) (hv : Reads v) :
        Tests fun x => extend s (E x.1) (Function.update (f x.1) i (v x)) := by
      refine ih he.lift fun j => ?_
      by_cases h : j = i
      · simpa [h] using hv
      · simpa [h] using (hf j).lift (C := ℕ × ℕ)
    simp only [extend_insert hi]
    exact Tests.any he ((step _ readSelf.right.left).or (step _ readSelf.right.right))

end

/-! ### Checking the binary sizes and the sorted complement -/

open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)

section

variable {A : Type} [BitstringEncoding A] {n d m : A → ℕ} {L : A → List ℕ}

private theorem Reads.canonical (h : Reads n) :
    ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ {s a}, bitDecode s = some a → r s = encodeNat (n a) := by
  obtain ⟨r, hr, er⟩ := h
  refine ⟨_, hr.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat, ?_⟩
  intro s a ha
  rw [Function.comp_apply, normalizeNat_eq_encode_decode, Option.some.inj (er ha)]

-- Check the two cardinalities against `n` by selecting both summands in SUBSET SUM.
private theorem testSizes (hd : Reads d) (hm : Reads m) (hn : Reads n) :
    Tests fun a => d a + m a = n a := by
  obtain ⟨_, pd, ed⟩ := hd.canonical
  obtain ⟨_, pm, em⟩ := hm.canonical
  obtain ⟨_, pn, en⟩ := hn.canonical
  have input := polyPack pn (polyPack pd (pm.comp polyDelimit))
  refine ⟨_, (polyPair input (polyConst [true, true])).comp isPolyTime_ssCheck, ?_⟩
  intro s a ha
  simp only [Function.comp_apply, ed ha, em ha, en ha]
  rw [show delimit (encodeNat (n a)) ++ (delimit (encodeNat (d a)) ++ delimit (encodeNat (m a))) =
      encodeSS [d a, m a] (n a) by simp [encodeSS], Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

private theorem testCount (hl : Reads L) (hd : Reads d) : Tests fun a => (L a).length = d a := by
  obtain ⟨_, pl, el⟩ := hl
  obtain ⟨_, pd, ed⟩ := hd
  refine ⟨_, polyFrameCountEq pd pl, fun ha => ?_⟩
  rw [frameCountEq_decode (el ha), decide_eq_true_eq, Option.some.inj (ed ha)]

-- Compare each entry with its successor, using `n` after the last entry. For the empty list
-- the two lists have unequal lengths; handle that case with a separate zero-count test.
private theorem testSorted (hl : Reads L) (hn : Reads n) :
    Tests fun a => (L a).Pairwise (· < ·) ∧ ∀ v ∈ L a, v < n a := by
  obtain ⟨r, pl, el⟩ := hl
  obtain ⟨u, pn, en⟩ := hn
  let cmp := fun (_ p q : Bits) => decide (decodeNat p < decodeNat q)
  have pc : IsPolyTime fun x => cmp (firstFrame x) (firstFrame (afterFrame x))
      (afterFrame (afterFrame x)) :=
    polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  have ps := polyAppend (pl.comp polyAfterFrame) (pn.comp polyDelimit)
  refine ⟨_, combine Bool.or (polyFrameCountEq (polyConst []) pl)
    (polyAll2 pc (polyConst []) pl ps), ?_⟩
  intro x a ha
  have hx := el ha
  have hs : bitDecode (α := List ℕ) (afterFrame (r x) ++ delimit (u x)) =
      some ((L a).tail ++ [n a]) := by
    rw [decode_list_nat] at hx ⊢
    obtain ⟨bs, hb, he⟩ := Option.map_eq_some_iff.mp hx
    rw [blocks_decode_sound hb, ← he, ← Option.some.inj (en ha)]
    have shift : afterFrame (bs.map delimit).flatten ++ delimit (u x) =
        ((bs.tail ++ [u x]).map delimit).flatten := by
      cases bs <;> simp [afterFrame_delimit]
    rw [shift, undelimitBlocks_flatten_delimit]
    simp
  simp only [Function.comp_apply]
  rw [Bool.or_eq_true, frameCountEq_decode hx,
    all2_decode (P := cmp) (Q := fun i j => decide (i < j)) hx hs (by
      intro p q i j hp hq
      simp only [cmp, Option.some.inj hp, Option.some.inj hq])]
  change (decide ((L a).length = 0) = true ∨ _) ↔ _
  cases L a with
  | nil => simp
  | cons v vs =>
    rw [← show (v :: vs ++ [n a]).IsChain (· < ·) ↔
        (v :: vs).Pairwise (· < ·) ∧ ∀ w ∈ v :: vs, w < n a by
      rw [List.isChain_iff_pairwise, List.pairwise_append]
      simp]
    rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    simp

private theorem testGraph {E C : A → Edges} (hn : Reads n) (he : Reads E) (hc : Reads C) :
    Tests fun a => GraphColoring.Verification.ok (n a) (n a) (E a) (C a) = true := by
  obtain ⟨_, pi, ei⟩ := hn.pair (he.pair hn)
  obtain ⟨_, pc, ec⟩ := hc
  refine ⟨_, (polyPair pi pc).comp GraphColoring.Verification.isPolyTime_gcCheck, ?_⟩
  intro s a ha
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck, ei ha, ec ha]

end

/-! ### The certificate -/

-- The omitted vertices `L` in increasing order, `|L|`, the size of the independent set,
-- and the colouring witness `C`.
private abbrev Cert := List ℕ × ℕ × ℕ × Edges

private def check (i : IndependentDominatingSetInstance) (c : Cert) : Prop :=
  let (n, E, k) := i
  let (L, d, m, C) := c
  GraphColoring.Verification.ok n n E C = true ∧
    ¬ extend Finset.univ E (fun _ => n) ∧ 0 < k ∧ ¬ n < k ∧
    L.length = d ∧ d + m = n ∧ ¬ k < m ∧
    (L.Pairwise (· < ·) ∧ ∀ v ∈ L, v < n) ∧
    (∀ e ∈ E, e.1 ∈ L ∨ e.2 ∈ L) ∧
    ∀ v ∈ L, ∃ e ∈ E, (e.1 = v ∧ e.2 ∉ L) ∨ (e.2 = v ∧ e.1 ∉ L)

private theorem testCheck : Tests fun x : IndependentDominatingSetInstance × Cert =>
    check x.1 x.2 := by
  have hi := (readSelf (A := IndependentDominatingSetInstance × Cert)).left
  have hc := (readSelf (A := IndependentDominatingSetInstance × Cert)).right
  have hn := hi.left
  have he := hi.right.left
  have hk := hi.right.right
  have hl := hc.left
  have hd := hc.right.left
  have hm := hc.right.right.left
  have hz : Reads fun _ : IndependentDominatingSetInstance × Cert => (0 : ℕ) :=
    ⟨_, polyConst [], fun _ => rfl⟩
  unfold check
  refine (testGraph hn he hc.right.right.right).and ?_
  refine (testExtend Finset.univ he (f := fun x _ => x.1.1) (fun _ => hn)).neg.and ?_
  refine (hz.lt hk).and ((hn.lt hk).neg.and ?_)
  refine (testCount hl hd).and ((testSizes hd hm hn).and ((hk.lt hm).neg.and ?_))
  refine (testSorted hl hn).and (Tests.and (Tests.all he ?_) (Tests.all hl ?_))
  · exact (readSelf.right.left.mem hl.lift).or (readSelf.right.right.mem hl.lift)
  · refine Tests.any he.lift ?_
    exact ((readSelf.right.left.eq readSelf.left.right).and
      (readSelf.right.right.mem hl.lift.lift).neg).or
      ((readSelf.right.right.eq readSelf.left.right).and (readSelf.right.left.mem hl.lift.lift).neg)

private theorem sound {i : IndependentDominatingSetInstance} {c : Cert} (h : check i c) :
    WellFormed i ∧ IndependentDominatingSetFeasible i := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨L, d, m, C⟩ := c
  obtain ⟨hc, hp, hk, hkn, hd, hm, hmk, ⟨hs, hb⟩, hit, dom⟩ := h
  have hw : IndependentDominatingSet.WellFormed (n, E, k) :=
    (GraphColoring.Verification.sound hc).1
  let T : Finset (Fin n) := Finset.univ.filter fun v => v.val ∈ L
  have mem (v : Fin n) : v ∈ T ↔ v.val ∈ L := by simp [T]
  have hmap : T.map Fin.valEmbedding = L.toFinset := by
    ext a
    rw [Finset.mem_map, List.mem_toFinset]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (mem v).mp hv
    · exact fun ha => ⟨⟨a, hb a ha⟩, (mem _).mpr ha, rfl⟩
  have hcard : T.card = L.length := by
    rw [← Finset.card_map Fin.valEmbedding, hmap, List.toFinset_card_of_nodup (hs.imp ne_of_lt)]
  refine ⟨⟨hw, mt (extend_iff hw).mpr hp, hk, le_of_not_gt hkn⟩, Tᶜ, ?_, ?_, ?_⟩
  · change Tᶜ.card ≤ k
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  · intro v
    by_cases hv : v ∈ T
    · right
      obtain ⟨⟨a, b⟩, he, h⟩ := dom v.val ((mem v).mp hv)
      obtain ⟨ha, hb, hab, -⟩ := hw.2 _ he
      dsimp only at h ha hb hab
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact ⟨⟨b, hb⟩, Finset.mem_compl.mpr (mt (mem _).mp h),
          adj_iff.mpr ⟨hab.symm, Or.inr he⟩⟩
      · exact ⟨⟨a, ha⟩, Finset.mem_compl.mpr (mt (mem _).mp h),
          adj_iff.mpr ⟨hab, Or.inl he⟩⟩
    · exact Or.inl (Finset.mem_compl.mpr hv)
  · intro u hu v hv _ huv
    have h₁ := mt (mem u).mpr (Finset.mem_compl.mp hu)
    have h₂ := mt (mem v).mpr (Finset.mem_compl.mp hv)
    rcases (adj_iff.mp huv).2 with he | he
    · exact (hit _ he).elim h₁ h₂
    · exact (hit _ he).elim h₂ h₁

private theorem complete {x : Bits} {n k : ℕ} {E : Edges}
    (hx : bitDecode x = some (n, E, k)) (hw : WellFormed (n, E, k))
    (hf : IndependentDominatingSetFeasible (n, E, k)) :
    ∃ c : Cert, check (n, E, k) c ∧ (bitEncode c).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨he, hp, hk, hkn⟩ := hw
  obtain ⟨S, hs, dom, ind⟩ := hf
  change Finset (Fin n) at S
  change S.card ≤ k at hs
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n E).colorable_of_fintype
  obtain ⟨C, hc, hlen, hbd⟩ := GraphColoring.Verification.complete (K := n) he hcol
  let L := (Sᶜ.map Fin.valEmbedding).sort (· ≤ ·)
  have mem (v : Fin n) : v.val ∈ L ↔ v ∉ S := by
    simp [L, Finset.mem_map, ← Fin.ext_iff]
  have vertex {a : ℕ} (ha : a ∈ L) : ∃ v : Fin n, v ∉ S ∧ v.val = a := by
    simpa [L, Finset.mem_map] using ha
  have hb : ∀ v ∈ L, v < n := by
    intro v hv
    obtain ⟨u, -, rfl⟩ := vertex hv
    exact u.isLt
  have hdom : ∀ v ∈ L, ∃ u : Fin n, u ∈ S ∧ linked E v u.val := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := vertex hv
    obtain ⟨u, hu, hadj⟩ := (dom w).resolve_left hw
    exact ⟨u, hu, adj_iff.mp hadj.symm⟩
  have hsize : L.length + S.card = n := by
    rw [Finset.length_sort, Finset.card_map, Finset.card_compl_add_card, Fintype.card_fin]
  have hsorted : L.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  refine ⟨(L, L.length, S.card, C), ?_, ?_⟩
  · refine ⟨hc, mt (extend_iff he).mp hp, hk, not_lt.mpr hkn, rfl, hsize, not_lt.mpr hs,
      ⟨hsorted, hb⟩, ?_, ?_⟩
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb, hne, -⟩ := he.2 _ hab
      let u : Fin n := ⟨a, ha⟩
      let v : Fin n := ⟨b, hb⟩
      change u.val ∈ L ∨ v.val ∈ L
      rw [mem, mem]
      by_cases hu : u ∈ S
      · exact Or.inr fun hv => ind u hu v hv (fun h => hne (congrArg Fin.val h))
          (adj_iff.mpr ⟨hne, Or.inl hab⟩)
      · exact Or.inl hu
    · intro v hv
      obtain ⟨u, hu, -, h⟩ := hdom v hv
      have hnot : u.val ∉ L := fun h => (mem u).mp h hu
      rcases h with h | h
      · exact ⟨_, h, Or.inl ⟨rfl, hnot⟩⟩
      · exact ⟨_, h, Or.inr ⟨rfl, hnot⟩⟩
  · -- The list length is bounded by the number of endpoints, not by the binary vertex count.
    have hsub : L ⊆ ends E := by
      intro v hv
      obtain ⟨_, _, h⟩ := hdom v hv
      exact left_end h
    have hl : L.length ≤ 2 * E.length := by
      simpa [ends, two_mul] using (List.subperm_of_subset (hsorted.imp ne_of_lt) hsub).length_le
    have hE := decoded_middle_list_length_le hx
    have hn : n.size ≤ x.length := by
      obtain ⟨p, r, rfl, h, -⟩ := decoded_pair_parts hx
      have hnorm := length_normalizeNat_le p
      rw [normalizeNat_eq_encode_decode, Option.some.inj h, BinaryNatEncoding.length_encodeNat]
        at hnorm
      rw [List.length_append, length_delimit]
      omega
    have hL := list_nat_encode_length_le L x.length fun a ha =>
      (Nat.size_le_size (hb a ha).le).trans hn
    have hC := GraphColoring.Verification.witness_length_le C (2 * E.length) hbd
    rw [hlen] at hC
    have hd := (Nat.size_le_size (show L.length ≤ n by omega)).trans hn
    have hm := (Nat.size_le_size (show S.card ≤ n by omega)).trans hn
    change (delimit (bitEncode L) ++ (delimit (bitEncode L.length) ++
      (delimit (bitEncode S.card) ++ bitEncode C))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have hl' := hL.trans (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left 2 hE)))
    have hc' := hC.trans (Nat.mul_le_mul hE (show 6 * (2 * E.length) + 3 ≤
      6 * (2 * x.length) + 3 by omega))
    nlinarith

/-! ### Verification on arbitrary bitstrings -/

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w,
    V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ check i c := by
  obtain ⟨t, ht, et⟩ := testCheck
  let accept := fun s => (bitDecode (α := IndependentDominatingSetInstance × Cert) s).isSome && t s
  have nat := polyDecodable_nat
  have es := polyDecodable_list (polyDecodable_prod nat nat)
  have dec : PolyDecodable (IndependentDominatingSetInstance × Cert) :=
    polyDecodable_prod (polyDecodable_prod nat (polyDecodable_prod es nat))
      (polyDecodable_prod (polyDecodable_list nat)
        (polyDecodable_prod nat (polyDecodable_prod nat es)))
  refine ⟨fun q => accept (delimit q.1 ++ q.2), ?_, ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have pack := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
    refine polyFromRaw (combine Bool.and (dec _ pack) (pack.comp ht)) ?_
    rintro ⟨x, w⟩
    have eq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [eq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, accept]
  · intro x w
    have split := bitDecode_prod_eq (α := IndependentDominatingSetInstance) (β := Cert)
      (delimit x ++ w)
    rw [undelimit_delimit, Option.bind_some] at split
    cases hx : bitDecode (α := IndependentDominatingSetInstance) x with
    | none => simp [accept, split, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [accept, split, hx, hw]
      | some c =>
        have h : bitDecode (delimit x ++ w) = some (i, c) := by simp [split, hx, hw]
        simp [accept, h, et h]

/-- **INDEPENDENT DOMINATING SET for 2P₃-free graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem independentDominatingSetTwoP3Free_mem_NP :
    independentDominatingSetTwoP3FreeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, ev⟩ := verifier
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := IndependentDominatingSetInstance) x with
  | none => simp [independentDominatingSetTwoP3FreeDec, hx, ev]
  | some i =>
    obtain ⟨n, E, k⟩ := i
    simp only [independentDominatingSetTwoP3FreeDec, hx, decide_eq_true_eq, ev]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hb⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hb, _, c, rfl, bitDecode_bitEncode _, hc⟩
    · rintro ⟨w, -, j, c, hj, -, hc⟩
      exact (Option.some.inj hj).symm ▸ sound hc

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3Free
