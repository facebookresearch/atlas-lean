/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3FreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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
open Cslib.Complexity.PolynomialEncoding FrameLoop ListChecks
open DecodedInputTests
open IndependentDominatingSet
  (IndependentDominatingSetInstance Graph IndependentDominatingSetFeasible)

private abbrev Edges := List (ℕ × ℕ)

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

private theorem checkConst (p : Prop) : Checks fun _ : A => p := by
  classical
  exact ⟨_, PolyTime.const (decide p), fun _ => decide_eq_true_iff⟩

private theorem checkFinite {ι : Type} [Finite ι] {R : A → ι → Prop}
    (h : ∀ i, Checks fun x => R x i) : Checks fun x => ∀ i, R x i := by
  classical
  let _ := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Checks fun x => ∀ i ∈ s, R x i by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (checkConst (A := A) True)
  | insert i s _ ih => simpa using (h i).and ih

private theorem testPattern (he : Reads E) (hf : ∀ i, Reads fun a => f a i) :
    Checks fun a => matchesPattern (E a) (f a) := by
  unfold matchesPattern
  refine checkFinite fun i => checkFinite fun j => ?_
  refine ((Checks.eq (hf i) (hf j)).imp (checkConst (i = j))).and ?_
  have hl := Checks.joins he (hf i) (hf j)
  by_cases h : patternGraph.Adj i j
  · simp only [h, iff_true]
    exact hl
  · simp only [h, iff_false]
    exact hl.not

private theorem testExtend (s : Finset Vertex) (he : Reads E) (hf : ∀ i, Reads fun a => f a i) :
    Checks fun a => extend s (E a) (f a) := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    simpa [extend, ← funext_iff] using testPattern he hf
  | insert i s hi ih =>
    have step (v : A × (ℕ × ℕ) → ℕ) (hv : Reads v) :
        Checks fun x => extend s (E x.1) (Function.update (f x.1) i (v x)) := by
      refine ih he.lift fun j => ?_
      by_cases h : j = i
      · simpa [h] using hv
      · simpa [h] using (hf j).lift (γ := ℕ × ℕ)
    simp only [extend_insert hi]
    exact Checks.any he ((step _ Reads.self.snd.fst).or (step _ Reads.self.snd.snd))

end

/-! ### Checking the sorted complement -/

-- Use `n` as the sentinel after the last entry. The empty list has no last entry.
private theorem testSorted {A : Type} [BitstringEncoding A] {L : A → List ℕ} {n : A → ℕ}
    (hl : Reads L) (hn : Reads n) :
    Checks fun a => (L a).Pairwise (· < ·) ∧ ∀ v ∈ L a, v < n a := by
  have empty := Checks.lengthEq hl (Reads.const 0)
  obtain ⟨r, pl, el⟩ := hl
  obtain ⟨u, pn, en⟩ := hn
  let cmp := fun (_ p q : List Bool) => decide (decodeNat p < decodeNat q)
  have pc : IsPolyTime fun x => cmp (firstFrame x) (firstFrame (afterFrame x))
      (afterFrame (afterFrame x)) :=
    polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  have chain : Checks fun a => chainTo (fun i j => decide (i < j)) (L a) (n a) = true := by
    refine ⟨_, polyChainToRaw (P := cmp) pc (PolyTime.const []) pl pn, fun ha => ?_⟩
    rw [chainToRaw_eq (Q := fun i j => decide (i < j)) (el ha) (en ha) (by
      intro p q i j hp hq
      simp only [cmp, Option.some.inj hp, Option.some.inj hq])]
  suffices ∀ l : List ℕ, ∀ z : ℕ, (l.length = 0 ∨ chainTo (fun i j => decide (i < j)) l z = true) ↔
      l.Pairwise (· < ·) ∧ ∀ v ∈ l, v < z by
    simpa only [this] using empty.or chain
  intro l z
  cases l with
  | nil => simp
  | cons v vs =>
    rw [← show (v :: vs ++ [z]).IsChain (· < ·) ↔
        (v :: vs).Pairwise (· < ·) ∧ ∀ w ∈ v :: vs, w < z by
      rw [List.isChain_iff_pairwise, List.pairwise_append]
      simp]
    rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    simp [chainTo_def]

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

private theorem testCheck : Checks fun x : IndependentDominatingSetInstance × Cert =>
    check x.1 x.2 := by
  have hi := (Reads.self (α := IndependentDominatingSetInstance × Cert)).fst
  have hc := (Reads.self (α := IndependentDominatingSetInstance × Cert)).snd
  have hn := hi.fst
  have he := hi.snd.fst
  have hk := hi.snd.snd
  have hl := hc.fst
  have hd := hc.snd.fst
  have hm := hc.snd.snd.fst
  unfold check
  refine (Checks.colour hn he hc.snd.snd.snd).and ?_
  refine (testExtend Finset.univ he (f := fun x _ => x.1.1) (fun _ => hn)).not.and ?_
  refine (Checks.lt (Reads.const 0) hk).and ((Checks.lt hn hk).not.and ?_)
  refine (Checks.lengthEq hl hd).and ((Checks.eq (Decoded.Readable.add hd hm) hn).and ?_)
  refine (Checks.lt hk hm).not.and ((testSorted hl hn).and ?_)
  repeat' first
    | apply Checks.and
    | apply Checks.or
    | apply Checks.all
    | apply Checks.any
    | apply Checks.not
    | apply Checks.eq
    | apply Checks.mem
    | apply Reads.self
    | apply Reads.fst
    | apply Reads.snd

open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)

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

private theorem complete {x : List Bool} {n k : ℕ} {E : Edges}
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
    have hC : (bitEncode C).length ≤ x.length * (2 * (6 * x.length + 1) + 1) := by
      refine (Cslib.Complexity.PolyTimeKit.length_bitEncode_list_le ?_).trans
        (Nat.mul_le_mul_right _ (hlen.le.trans hE))
      intro c hc
      obtain ⟨hu, hv⟩ := hbd c hc
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have := Cslib.Complexity.PolyTimeKit.size_le_self c.1
      have := Cslib.Complexity.PolyTimeKit.size_le_self c.2
      omega
    have hd := (Nat.size_le_size (show L.length ≤ n by omega)).trans hn
    have hm := (Nat.size_le_size (show S.card ≤ n by omega)).trans hn
    change (delimit (bitEncode L) ++ (delimit (bitEncode L.length) ++
      (delimit (bitEncode S.card) ++ bitEncode C))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have hl' := hL.trans (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left 2 hE)))
    nlinarith

/-- **INDEPENDENT DOMINATING SET for 2P₃-free graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem independentDominatingSetTwoP3Free_mem_NP :
    independentDominatingSetTwoP3FreeDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have he := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable IndependentDominatingSetInstance :=
    polyDecodable_prod hn (polyDecodable_prod he hn)
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list hn)
    (polyDecodable_prod hn (polyDecodable_prod hn he))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ IndependentDominatingSetFeasible i)
    hi hc (Polynomial.C 40 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    testCheck (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := IndependentDominatingSetInstance) x <;>
      simp [independentDominatingSetTwoP3FreeDec, hx]
  · obtain ⟨n, E, k⟩ := i
    obtain ⟨c, hc, hb⟩ := complete hx h.1 h.2
    exact ⟨c, hc, by simpa using hb⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3Free
