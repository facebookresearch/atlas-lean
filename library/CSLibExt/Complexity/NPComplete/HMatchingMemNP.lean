/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.OfFn

/-!
# H-MATCHING belongs to NP

Fix a simple edge list for a pattern with a connected component of at least three vertices.
A certificate lists one row per copy: a table of vertex images followed by a row number.
The verifier compares the row numbers with the positions of the rows, checks each row against
the input edges and checks that equal images anywhere in the table have equal row and column
numbers. Since the pattern is fixed, the column checks are fixed finite conjunctions. Neither the
vertex count nor the required number of copies is unrolled from its binary encoding. Each copy
uses a different input edge, bounding the number of rows even when most vertices are isolated.

The original proof followed `CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP` in
using the GRAPH COLORING verifier and a shifted frame comparison. Its identity coloring argument
specialized `GraphColoring.Verification.complete` to the vertices' own numbers as colors.
Here `mem_NP_of_polyRaw` handles decoding and the verifier checks `WellFormed` directly.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HMatching

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)

private abbrev Row := List ℕ × ℕ

-- A short table still assigns a number to every column: the missing entries are zero.
private def imageAt {m : ℕ} (r : Row) (a : Fin m) : ℕ := r.1.getD a.val 0

private def check (m : ℕ) (hs : List (ℕ × ℕ)) (z : HMatchingInstance × List Row) : Bool :=
  let i := z.1
  let rs := z.2
  let wf : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  let adj : DecidableRel (edgeGraph m hs).Adj := by unfold edgeGraph; infer_instance
  decide (WellFormed i) && decide (rs.length = i.2.2) &&
    decide (rs.map Prod.snd = List.range rs.length) &&
    (rs.all fun r => (List.finRange m).all fun a =>
      decide (imageAt r a < i.1) && (List.finRange m).all fun b =>
        !decide ((edgeGraph m hs).Adj a b) ||
          (decide ((imageAt r a, imageAt r b) ∈ i.2.1) ||
            decide ((imageAt r b, imageAt r a) ∈ i.2.1))) &&
    rs.all fun r => rs.all fun s => (List.finRange m).all fun a => (List.finRange m).all fun b =>
      !decide (imageAt r a = imageAt s b) || (decide (r.2 = s.2) && decide (a = b))

-- The pattern's column indices are fixed, so they need no bitstring encoding.
@[local fun_prop]
private theorem polyRaw_all_fixed {X I : Type} [BitstringEncoding X] (L : List I)
    {p : X → I → Bool} (hp : ∀ i, PolyRaw fun x => p x i) : PolyRaw fun x => L.all (p x) :=
  PolyRaw.congr (f := fun x => (L.map fun i => p x i).all fun b => b)
    (PolyRaw.all_comp (PolyRaw.map_const L fun i _ => hp i) (by fun_prop)) fun x => by
      simp [List.all_map, Function.comp_def]

private theorem polyRaw_check (m : ℕ) (hs : List (ℕ × ℕ)) : PolyRaw (check m hs) := by
  unfold check
  simp only [WellFormed, imageAt, Bool.decide_and, List.decide_forall_mem, ne_eq, decide_not,
    ← List.dedup_eq_self]
  fun_prop

/-! ## Recovering the copies -/

private theorem check_iff (m : ℕ) (hs : List (ℕ × ℕ)) (i : HMatchingInstance) (rs : List Row) :
    check m hs (i, rs) = true ↔ WellFormed i ∧ rs.length = i.2.2 ∧
      rs.map Prod.snd = List.range rs.length ∧
      (∀ r ∈ rs, ∀ a : Fin m, imageAt r a < i.1 ∧ ∀ b, (edgeGraph m hs).Adj a b →
        (imageAt r a, imageAt r b) ∈ i.2.1 ∨ (imageAt r b, imageAt r a) ∈ i.2.1) ∧
      ∀ r ∈ rs, ∀ s ∈ rs, ∀ a b : Fin m, imageAt r a = imageAt s b → r.2 = s.2 ∧ a = b := by
  simp only [check, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    ← imp_iff_not_or, and_assoc]

private theorem check_sound {m : ℕ} {hs : List (ℕ × ℕ)} {i : HMatchingInstance} {rs : List Row}
    (h : check m hs (i, rs) = true) : WellFormed i ∧ HMatchingFeasible m hs i := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨hw, hlen, htags, hrow, hapart⟩ := (check_iff m hs _ rs).mp h
  dsimp only at hlen hrow
  subst K
  refine ⟨hw, ?_⟩
  let v (i : Fin rs.length) (a : Fin m) : Fin n :=
    ⟨imageAt (rs.get i) a, (hrow _ (rs.get_mem i) a).1⟩
  have htag (i : Fin rs.length) : (rs.get i).2 = i.val := by
    have hi := congrArg (fun l => l[i.val]?) htags
    simpa [List.getElem?_range i.isLt, List.getElem?_eq_getElem i.isLt] using hi
  have heq {i j : Fin rs.length} {a b : Fin m} (h : v i a = v j b) : i = j ∧ a = b := by
    obtain ⟨ht, hab⟩ := hapart _ (rs.get_mem i) _ (rs.get_mem j) a b (congrArg Fin.val h)
    rw [htag, htag] at ht
    exact ⟨Fin.ext ht, hab⟩
  have hcopy (i : Fin rs.length) {a b : Fin m} (h : (edgeGraph m hs).Adj a b) :
      (edgeGraph n es).Adj (v i a) (v i b) :=
    ⟨fun he => h.ne (heq he).2, (hrow _ (rs.get_mem i) a).2 b h⟩
  refine ⟨fun i => ⟨⟨v i, hcopy i⟩, fun _ _ h => (heq h).2⟩, fun i j hij =>
    Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  exact hij (heq hb.symm).1

/-! ## A short certificate -/

-- A component of size at least three contains an edge. Choose one occurrence of its image
-- in the input per copy. Even with either orientation allowed, equal positions would give
-- the two copies a common vertex, the first endpoint of that edge.
private theorem copies_le_edges {m : ℕ} {hs : List (ℕ × ℕ)} {n K : ℕ} {es : List (ℕ × ℕ)}
    (c : (edgeGraph m hs).ConnectedComponent) (hc : 3 ≤ c.supp.ncard)
    (hf : HMatchingFeasible m hs (n, es, K)) : K ≤ es.length := by
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (s := c.supp)).mp (by omega)
  obtain ⟨d, had⟩ := SimpleGraph.mem_support_of_reachable hab (c.reachable_of_mem_supp ha hb)
  obtain ⟨f, hdisj⟩ := hf
  have pick (j : Fin K) : ∃ i : Fin es.length, ∃ u, (f j u).val = (es.get i).1 := by
    have hj : (edgeGraph n es).Adj (f j a) (f j d) := (f j).toHom.map_adj had
    rcases hj.2 with h | h
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
      exact ⟨i, a, congrArg Prod.fst hi.symm⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
      exact ⟨i, d, congrArg Prod.fst hi.symm⟩
  choose pos u hu using pick
  have hinj : Function.Injective pos := by
    intro i j h
    by_contra hij
    have he : f i (u i) = f j (u j) := Fin.ext (by rw [hu, hu, h])
    exact Set.disjoint_left.mp (hdisj hij) ⟨_, rfl⟩ ⟨_, he.symm⟩
  simpa using Fintype.card_le_of_injective pos hinj

private def copyRow {m n K : ℕ} (v : Fin m → Fin n) (j : Fin K) : Row :=
  (List.ofFn fun a => (v a).val, j.val)

private theorem imageAt_copyRow {m n K : ℕ} (v : Fin m → Fin n) (j : Fin K) (a : Fin m) :
    imageAt (copyRow v j) a = (v a).val := by simp [imageAt, copyRow]

private theorem copyRow_length {m n K L : ℕ} (v : Fin m → Fin n) (j : Fin K)
    (hn : n.size ≤ L) (hK : K.size ≤ L) :
    (bitEncode (copyRow v j)).length ≤ 2 * (m * (2 * L + 1)) + 1 + L := by
  have htable := PolyRaw.length_encode_list_le (List.ofFn fun a => (v a).val) L fun a ha => by
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp ha
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (v b).isLt.le).trans hn
  rw [List.length_ofFn] at htable
  have hj := (Nat.size_le_size j.isLt.le).trans hK
  simp only [copyRow, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  omega

open Polynomial in
private noncomputable def certBound (m : ℕ) : Polynomial ℕ :=
  X * (2 * (2 * (C m * (2 * X + 1)) + 1 + X) + 1)

private theorem check_complete {m : ℕ} {hs : List (ℕ × ℕ)} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : WellFormed (n, es, K)) (hf : HMatchingFeasible m hs (n, es, K)) (hk : K ≤ es.length) :
    ∃ rs, check m hs ((n, es, K), rs) = true ∧
      (bitEncode rs).length ≤ (certBound m).eval (bitEncode (n, es, K)).length := by
  obtain ⟨f, hdisj⟩ := hf
  let rs := List.ofFn fun j : Fin K => copyRow (f j) j
  refine ⟨rs, (check_iff m hs _ rs).mpr ?_, ?_⟩
  · refine ⟨hw, List.length_ofFn, ?_, ?_, ?_⟩
    · exact List.ext_getElem (by simp) fun _ _ _ => by simp [rs, copyRow]
    · intro r hr a
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      simp only [imageAt_copyRow]
      refine ⟨(f j a).isLt, fun b hab => ?_⟩
      have he : (edgeGraph n es).Adj (f j a) (f j b) := (f j).toHom.map_adj hab
      exact he.2
    · intro r hr s hs' a b he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs'
      rw [imageAt_copyRow, imageAt_copyRow] at he
      have heq : f i a = f j b := Fin.ext he
      by_cases hij : i = j
      · subst j
        exact ⟨rfl, (f i).injective heq⟩
      · exact (Set.disjoint_left.mp (hdisj hij) ⟨a, rfl⟩ ⟨b, heq.symm⟩).elim
  · let L := (bitEncode (n, es, K)).length
    have ⟨hn, hK, hr⟩ : n.size ≤ L ∧ K.size ≤ L ∧ rs.length ≤ L := by
      have := hk.trans (PolyRaw.length_le_encode_list es)
      simp only [L, rs, List.length_ofFn, PolyRaw.length_encode_prod,
        BinaryNatEncoding.length_bitEncode]
      omega
    simp only [certBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
    refine (PolyRaw.length_encode_list_le rs _ ?_).trans (Nat.mul_le_mul_right _ hr)
    intro r h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact copyRow_length _ _ hn hK

/-- **H-MATCHING belongs to NP for every fixed `H` with a connected component of at least 3
vertices.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem hMatching_mem_NP (m : ℕ) (hs : List (ℕ × ℕ))
    (_hH : PerfectHPacking.ValidPattern m hs) :
    hMatchingDec m hs ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (α := HMatchingInstance) (β := List Row) ?_ ?_ ?_ ?_
    (P := fun i => WellFormed i ∧ HMatchingFeasible m hs i) (fun x => ?_) (polyRaw_check m hs)
    (fun _ _ h => check_sound h) (certBound m) ?_
  · have edge := polyCanonical_prod polyCanonical_nat polyCanonical_nat
    exact polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list edge) polyCanonical_nat)
  · have edge := polyDecodable_prod polyDecodable_nat polyDecodable_nat
    exact polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list edge) polyDecodable_nat)
  · exact polyCanonical_list
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)
  · exact polyDecodable_list
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
  · cases h : bitDecode (α := HMatchingInstance) x <;> simp [hMatchingDec, h]
  · rintro ⟨n, es, K⟩ ⟨hw, hf⟩
    obtain ⟨c, hc⟩ := _hH.2
    exact check_complete hw hf (copies_le_edges c hc hf)

end MetaMathlibExt.Complexity.NPComplete.HMatching
