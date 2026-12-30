/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinaryDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# NP membership for ISOMORPHIC SPANNING TREE with a full binary pattern

For the pattern `T` on `m` vertices we ask the MAXIMUM LEAF SPANNING TREE verifier for a
spanning tree with at least zero leaves. Checking that `T` itself has `m - 1` edges then
forces the spanning tree to be all of `T`. For the host we use the GRAPH COLORING verifier
with as many colours as vertices to check the edge list.

The remaining witness is a table of pairs (pattern vertex, host vertex). We check that it
covers zero and both endpoints of every pattern edge. Connectedness gives full coverage,
even for the singleton tree. The table lets us quantify over vertices by loops over frames,
without ever iterating up to a number given in binary. In particular we can check the
neighbour sets of the root and all other vertices by listing at most three neighbours.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinary

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolyTimeKit (Decodable polyDecodeThen polyLengthBound)
open DecodedInputTests
open IsomorphicSpanningTree

private abbrev Table := List (ℕ × ℕ)
private abbrev Data := IsomorphicSpanningTreeInstance × Table × Table

/-! ### The conditions checked on the table -/

private def Linked (E : Table) (u v : ℕ) : Prop :=
  u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)

private def Shape (T : Table) (V : List ℕ) : Prop :=
  ∃ r ∈ V, (∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ ∀ w ∈ V, (Linked T r w ↔ w = x ∨ w = y)) ∧
    ∀ v ∈ V, v ≠ r → (∃ x ∈ V, ∀ w ∈ V, (Linked T v w ↔ w = x)) ∨
      ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        ∀ w ∈ V, (Linked T v w ↔ w = x ∨ w = y ∨ w = z)

private def Good (d : Data) : Prop :=
  let i := d.1
  let R := d.2.2
  let T := i.2.2.2
  let m := i.2.2.1
  GraphColoring.Verification.ok i.1 i.1 i.2.1 d.2.1 = true ∧
    i.1 = m ∧ T.length + 1 = m ∧
    (∃ p ∈ R, p.1 = 0) ∧ (∀ e ∈ T, (∃ p ∈ R, p.1 = e.1) ∧ (∃ p ∈ R, p.1 = e.2)) ∧
    (∀ p ∈ R, p.1 < m ∧ p.2 < i.1) ∧
    (∀ p ∈ R, ∀ q ∈ R, (p.2 = q.2 → p.1 = q.1) ∧
      (Linked T p.1 q.1 → Linked i.2.1 p.2 q.2)) ∧
    (m = 1 ∨ Shape T (R.map Prod.fst))

section TableTests

variable {α : Type} [BitstringEncoding α] {E R : α → Table} {P Q : α → Prop}

private theorem Checks.iff (hp : Checks P) (hq : Checks Q) : Checks (fun a => P a ↔ Q a) := by
  simpa only [← iff_def] using (hp.imp hq).and (hq.imp hp)

private theorem checksShape (he : Reads E) (hr : Reads R) :
    Checks (fun a => Shape (E a) ((R a).map Prod.fst)) := by
  have key (l : Table) (p : ℕ → Prop) : (∃ v ∈ l.map Prod.fst, p v) ↔ ∃ e ∈ l, p e.1 := by
    simp
  simp only [Shape, List.forall_mem_map, key]
  apply Checks.any hr
  have root : Reads (fun p : α × ℕ × ℕ => p.2.1) := Reads.self.snd.fst
  apply Checks.and
  · apply Checks.any hr.lift
    apply Checks.any hr.lift.lift
    apply Checks.and (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst).not
    apply Checks.all hr.lift.lift.lift
    apply Checks.iff (Checks.joins he.lift.lift.lift.lift root.lift.lift.lift Reads.self.snd.fst)
    exact (Checks.eq Reads.self.snd.fst Reads.self.fst.fst.snd.fst).or
      (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst)
  · apply Checks.all hr.lift
    have vert : Reads (fun p : (α × ℕ × ℕ) × ℕ × ℕ => p.2.1) := Reads.self.snd.fst
    apply Checks.imp (Checks.eq vert root.lift).not
    apply Checks.or
    · apply Checks.any hr.lift.lift
      apply Checks.all hr.lift.lift.lift
      apply Checks.iff (Checks.joins he.lift.lift.lift.lift vert.lift.lift Reads.self.snd.fst)
      exact Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst
    · apply Checks.any hr.lift.lift
      apply Checks.any hr.lift.lift.lift
      apply Checks.any hr.lift.lift.lift.lift
      apply Checks.and (Checks.eq Reads.self.fst.fst.snd.fst Reads.self.fst.snd.fst).not
      apply Checks.and (Checks.eq Reads.self.fst.fst.snd.fst Reads.self.snd.fst).not
      apply Checks.and (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst).not
      apply Checks.all hr.lift.lift.lift.lift.lift
      apply Checks.iff (Checks.joins he.lift.lift.lift.lift.lift.lift vert.lift.lift.lift.lift
        Reads.self.snd.fst)
      exact (Checks.eq Reads.self.snd.fst Reads.self.fst.fst.fst.snd.fst).or
        ((Checks.eq Reads.self.snd.fst Reads.self.fst.fst.snd.fst).or
          (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst))

private theorem checksGood {f : α → Data} (d : Reads f) : Checks (fun a => Good (f a)) := by
  have n := d.fst.fst
  have E := d.fst.snd.fst
  have m := d.fst.snd.snd.fst
  have T := d.fst.snd.snd.snd
  have R := d.snd.snd
  unfold Good
  dsimp only
  apply Checks.and (Checks.colour n E d.snd.fst)
  apply Checks.and (Checks.eq n m)
  apply Checks.and (Checks.eq (Decoded.Readable.add (Decoded.Readable.len T)
    (Decoded.Readable.const 1)) m)
  apply Checks.and
  · apply Checks.any R
    exact Checks.eq Reads.self.snd.fst (Reads.const 0)
  apply Checks.and
  · apply Checks.all T
    exact (Checks.any R.lift (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst)).and
      (Checks.any R.lift (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.snd))
  apply Checks.and
  · apply Checks.all R
    exact (Checks.lt Reads.self.snd.fst m.lift).and (Checks.lt Reads.self.snd.snd n.lift)
  apply Checks.and
  · apply Checks.all R
    apply Checks.all R.lift
    exact ((Checks.eq Reads.self.fst.snd.snd Reads.self.snd.snd).imp
      (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst)).and
      ((Checks.joins T.lift.lift Reads.self.fst.snd.fst Reads.self.snd.fst).imp
        (Checks.joins E.lift.lift Reads.self.fst.snd.snd Reads.self.snd.snd))
  exact (Checks.eq m (Reads.const 1)).or (checksShape T R)

end TableTests

/-! ### Agreement with the graph definitions -/

private theorem linked_iff {n : ℕ} {E : Table} {u v : Fin n} :
    Linked E u v ↔ (edgeGraph n E).Adj u v := by
  simp only [Linked, edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.val_inj]

private theorem full_iff {m : ℕ} {T : Table} {V : List ℕ} (hv : ∀ v, v ∈ V ↔ v < m)
    (ht : (edgeGraph m T).IsTree) :
    IsFullBinary (edgeGraph m T) ↔ m = 1 ∨ Shape T V := by
  simp only [IsFullBinary, ht, true_and, Set.ncard_eq_one, Set.ncard_eq_two,
    Set.ncard_eq_three, Set.ext_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    SimpleGraph.mem_neighborSet, ← linked_iff, Fin.exists_iff, Fin.forall_iff, Fin.mk.injEq,
    Shape, hv, ne_eq, exists_prop]

/-- A well-formed edge list is in bijection with the undirected edges. -/
private theorem edges_card {m : ℕ} {T : Table} (hw : GraphColoring.WellFormed (m, T, m)) :
    Nat.card (edgeGraph m T).edgeSet = T.length := by
  classical
  have hb (e : ℕ × ℕ) (he : e ∈ T.toFinset) := hw.2 e (List.mem_toFinset.mp he)
  rw [Nat.card_coe_set_eq, ← List.toFinset_card_of_nodup hw.1, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun e h =>
    s((⟨e.1, (hb e h).1⟩ : Fin m), (⟨e.2, (hb e h).2.1⟩ : Fin m))) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeSet, ← linked_iff]
    exact ⟨(hb e he).2.2.1, Or.inl (List.mem_toFinset.mp he)⟩
  · intro e f he hf h
    simp only [Sym2.eq_iff, Fin.mk.injEq] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · exact False.elim ((hb e he).2.2.2 (by rw [h₁, h₂]; exact List.mem_toFinset.mp hf))
  · rintro ⟨u, v⟩ h
    rw [SimpleGraph.mem_edgeSet, ← linked_iff] at h
    rcases h.2 with h | h
    · exact ⟨_, List.mem_toFinset.mpr h, rfl⟩
    · exact ⟨_, List.mem_toFinset.mpr h, Sym2.eq_swap⟩

private def Pattern (m : ℕ) (T : Table) : Prop :=
  MaximumLeafSpanningTree.WellFormed (m, T, 0) ∧
    MaximumLeafSpanningTree.MaximumLeafSpanningTreeFeasible (m, T, 0)

private theorem pattern_iff {m : ℕ} {T : Table} :
    (Pattern m T ∧ T.length + 1 = m) ↔
      GraphColoring.WellFormed (m, T, m) ∧ (edgeGraph m T).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_fin]
  constructor
  · rintro ⟨⟨⟨_, hw⟩, F, hsub, _, hf, hc, _⟩, hl⟩
    change F.length = m - 1 at hf
    change F.Sublist T at hsub
    change GraphColoring.WellFormed (m, T, m) at hw
    have eq : F = T := hsub.eq_of_length_le (by omega)
    subst F
    exact ⟨hw, hc, by rw [edges_card hw, hl]⟩
  · rintro ⟨hw, hc, hl⟩
    rw [edges_card hw] at hl
    refine ⟨⟨⟨?_, hw⟩, T, List.Sublist.refl _, hw.1, ?_, hc, ∅, le_rfl, ?_⟩, hl⟩
    · change 0 < m
      omega
    · change T.length = m - 1
      omega
    · simp

/-- The table can contain extra rows. Choosing just one image per vertex suffices: the
comparison of second coordinates guarantees injectivity for every such choice. -/
private theorem sound {i : IsomorphicSpanningTreeInstance} {c R : Table}
    (hg : Good (i, c, R)) (hp : Pattern i.2.2.1 i.2.2.2) :
    WellFormed i ∧ IsomorphicSpanningTreeFeasible i := by
  obtain ⟨n, E, m, T⟩ := i
  simp only [Good] at hg
  obtain ⟨hc, rfl, hl, hz, he, hb, hrel, hs⟩ := hg
  obtain ⟨hw, ht⟩ := pattern_iff.mp ⟨hp, hl⟩
  have hn : 0 < n := by omega
  have cover (v : Fin n) : ∃ p ∈ R, p.1 = v.val := by
    by_cases hv : v = ⟨0, hn⟩
    · subst v
      exact hz
    obtain ⟨w, ha, _⟩ := SimpleGraph.exists_parent ht.connected hv
    rcases (linked_iff.mpr ha).2 with h | h
    · exact (he _ h).1
    · exact (he _ h).2
  have keys (v : ℕ) : v ∈ R.map Prod.fst ↔ v < n := by
    rw [List.mem_map]
    exact ⟨by rintro ⟨p, h, rfl⟩; exact (hb p h).1, fun h => cover ⟨v, h⟩⟩
  refine ⟨⟨⟨(GraphColoring.Verification.sound hc).1, hw, ht⟩, (full_iff keys ht).mpr hs⟩, ?_⟩
  choose row hrow hkey using cover
  let f : Fin n → Fin n := fun v => ⟨(row v).2, (hb _ (hrow v)).2⟩
  have hinj : Function.Injective f := by
    intro u v huv
    apply Fin.ext
    rw [← hkey u, ← hkey v]
    exact (hrel _ (hrow u) _ (hrow v)).1 (congrArg Fin.val huv)
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  let iso := SimpleGraph.Iso.comap e.symm (edgeGraph n T)
  refine ⟨_, ?_, iso.isTree_iff.mpr ht, ⟨iso⟩⟩
  intro u v ha
  change (edgeGraph n T).Adj (e.symm u) (e.symm v) at ha
  have hom (x y : Fin n) (h : (edgeGraph n T).Adj x y) : (edgeGraph n E).Adj (e x) (e y) := by
    apply linked_iff.mp
    apply (hrel _ (hrow x) _ (hrow y)).2
    rw [hkey, hkey]
    exact linked_iff.mpr h
  change (edgeGraph n E).Adj u v
  simpa only [Equiv.apply_symm_apply] using hom _ _ ha

/-- Use the inverse of the given isomorphism as the table. Its number of rows is one more
than the number of pattern edges, which bounds its encoding even for noncanonical inputs. -/
private theorem complete {x : List Bool} {i : IsomorphicSpanningTreeInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : IsomorphicSpanningTreeFeasible i) :
    Pattern i.2.2.1 i.2.2.2 ∧ ∃ c R : Table, Good (i, c, R) ∧
      (bitEncode (c, R)).length ≤ 40 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨n, E, m, T⟩ := i
  obtain ⟨H, hsub, _, ⟨iso⟩⟩ := hf
  have he : n = m := by simpa using Fintype.card_congr iso.toEquiv
  subst m
  obtain ⟨⟨hE, hT, ht⟩, hfull⟩ := hw
  obtain ⟨hp, hl⟩ := (pattern_iff (m := n) (T := T)).mpr ⟨hT, ht⟩
  have hn : 0 < n := by omega
  have col : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (edgeGraph n E).colorable_of_fintype
  obtain ⟨c, hc, lc, bc⟩ := GraphColoring.Verification.complete hE col
  let R : Table := List.ofFn fun v : Fin n => (v.val, (iso.symm v).val)
  have mem (v : Fin n) : (v.val, (iso.symm v).val) ∈ R := List.mem_ofFn.mpr ⟨v, rfl⟩
  have keys (v : ℕ) : v ∈ R.map Prod.fst ↔ v < n := by
    constructor
    · intro h
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp h
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hp'
      exact u.isLt
    · exact fun h => List.mem_map.mpr ⟨_, mem ⟨v, h⟩, rfl⟩
  have br : ∀ p ∈ R, p.1 < n ∧ p.2 < n := by
    intro p h
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp h
    exact ⟨v.isLt, (iso.symm v).isLt⟩
  refine ⟨hp, c, R, ?_, ?_⟩
  · refine ⟨hc, rfl, hl, ⟨_, mem ⟨0, hn⟩, rfl⟩, ?_, br, ?_, (full_iff keys ht).mp hfull⟩
    · intro e h
      exact ⟨⟨_, mem ⟨e.1, (hT.2 e h).1⟩, rfl⟩, ⟨_, mem ⟨e.2, (hT.2 e h).2.1⟩, rfl⟩⟩
    · intro p hp q hq
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hp
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hq
      refine ⟨fun h => congrArg Fin.val (iso.symm.injective (Fin.ext h)), fun h => ?_⟩
      exact linked_iff.mpr (hsub (iso.symm.map_rel_iff.mpr (linked_iff.mp h)))
  · have lE := decoded_middle_list_length_le hx
    have lT := decoded_snd_list_length_le (decode_pair_fields (decode_pair_fields hx).2).2
    have lX : T.length ≤ x.length := lT.trans
      ((length_afterFrame_le _).trans (length_afterFrame_le _))
    have ln : n ≤ x.length + 1 := by omega
    have small {v k : ℕ} (h : v < k) : (bitEncode v).length ≤ k := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.mpr (h.trans Nat.lt_two_pow_self)
    have ec := Decoded.list_bound lc.le fun e h =>
      Decoded.pair_bound (small (bc e h).1) (small (bc e h).2)
    have er := Decoded.list_bound (show R.length ≤ n by simp [R]) fun e h =>
      Decoded.pair_bound (small (br e h).1) (small (br e h).2)
    simp only [Decoded.listSize, Decoded.pairSize] at ec er
    change (delimit (bitEncode c) ++ bitEncode R).length ≤ _
    rw [List.length_append, length_delimit]
    have b₁ : E.length * (6 * (2 * E.length) + 3) ≤ 15 * (x.length + 1) ^ 2 := by nlinarith
    have b₂ : n * (6 * n + 3) ≤ 9 * (x.length + 1) ^ 2 := by nlinarith
    nlinarith

/-! ### Combining the two certificates -/

/-- Fix one input for the pattern verifier, independent of the outer encoding. -/
private def patternInput (i : IsomorphicSpanningTreeInstance) : List Bool :=
  bitEncode (i.2.2.1, i.2.2.2, (0 : ℕ))

private theorem pattern_dec (x : IsomorphicSpanningTreeInstance) :
    MaximumLeafSpanningTree.maximumLeafSpanningTreeDec (patternInput x) = true ↔
      Pattern x.2.2.1 x.2.2.2 := by
  have hd : bitDecode (patternInput x) = some (x.2.2.1, x.2.2.2, (0 : ℕ)) := bitDecode_bitEncode _
  simp only [MaximumLeafSpanningTree.maximumLeafSpanningTreeDec, hd, decide_eq_true_eq, Pattern]

/-- **ISOMORPHIC SPANNING TREE belongs to NP for full binary trees.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem isomorphicSpanningTreeFullBinary_mem_NP :
    isomorphicSpanningTreeFullBinaryDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, v, hv, spec⟩ := MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP
  -- The last field holds the pattern witness. Enforce its own bound on the canonical
  -- pattern input, so acceptance is independent of how the outer pair was encoded.
  let Cert := (Table × Table) × List Bool
  let check (i : IsomorphicSpanningTreeInstance) (c : Cert) := Good (i, c.1) ∧
    c.2.length ≤ p.eval (patternInput i).length ∧ v (patternInput i, c.2) = true
  have a := (Reads.self (α := IsomorphicSpanningTreeInstance)).snd.snd
  obtain ⟨f, hf, he⟩ := a.fst.pair (a.snd.pair (Reads.const (0 : ℕ)))
  obtain ⟨g, hg, hd⟩ := Decodable.canon (α := ℕ × Table × ℕ)
  have ht := hf.comp hg
  have et {x i} (hx : bitDecode x = some i) : g (f x) = patternInput i := hd _ _ (he hx)
  obtain ⟨q, hq⟩ := polyLengthBound ht
  have table := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have pair := polyDecodable_prod polyDecodable_nat table
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod table pair)
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_prod table table)
    (polyDecodable_list polyDecodable_bool)
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ IsomorphicSpanningTreeFeasible i) (check := check) hi hc
    (Polynomial.C 81 * (Polynomial.X + 1) ^ 2 +
      Polynomial.C 3 * p.comp (q.comp (Polynomial.C 3 * Polynomial.X)))
    (fun x => ?_) ?_ (fun i c h => ?_) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := IsomorphicSpanningTreeInstance) x <;>
      simp [isomorphicSpanningTreeFullBinaryDec, hx]
  · unfold check
    apply Checks.and (checksGood (Reads.self.fst.pair Reads.self.snd.fst))
    have hT := polyFirstFrame.comp ht
    have hW := (polyAfterFrame.comp polyAfterFrame).comp
      (polyDecodeThen Cslib.Complexity.isPolyTime_id ([] : List Bool))
    apply Checks.and
    · refine ⟨_, (PolyCount.length hW).le (PolyCount.length (hT.comp (polyReplicate p))), ?_⟩
      intro s z h
      obtain ⟨h₁, h₂⟩ := decode_pair_fields h
      simp [et h₁, (decode_pair_fields h₂).2]
    · refine ⟨_, (StreamScan.polyPair hT hW).comp hv, ?_⟩
      intro s z h
      obtain ⟨h₁, h₂⟩ := decode_pair_fields h
      simp [et h₁, (decode_pair_fields h₂).2]
  · exact sound h.1 ((pattern_dec i).mp ((spec _).mpr ⟨_, h.2.1, h.2.2⟩))
  · obtain ⟨hpat, c, R, hgood, hlen⟩ := complete hx h.1 h.2
    obtain ⟨w, hwlen, hwv⟩ := (spec _).mp ((pattern_dec i).mpr hpat)
    refine ⟨((c, R), w), ⟨hgood, hwlen, hwv⟩, ?_⟩
    have bound := hq x
    rw [Function.comp_apply, et hx, length_bitEncode_bits, length_bitEncode_bits] at bound
    have hle := hwlen.trans (TM2Composition.eval_mono p
      (show (patternInput i).length ≤ q.eval (3 * x.length) by omega))
    rw [PolyRaw.encode_pair, List.length_append, length_delimit, length_bitEncode_bits]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
    have : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinary
