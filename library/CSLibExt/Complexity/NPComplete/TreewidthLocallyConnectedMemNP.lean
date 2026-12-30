/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthLocallyConnectedDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# TREEWIDTH on locally connected graphs belongs to NP

There is one row per vertex: its label, rank, other bag members and a distance table for its
open neighbourhood. The graph colouring verifier with one colour per vertex checks the input
edge list. Neighbourhoods must be nonempty, so the vertex count is bounded by twice the number
of edges despite the binary encoding. The verifier loops only over supplied lists.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthLocallyConnected

open Treewidth MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise length_encode_list_le)
open GraphColoring.Verification (ok)
open MetaMathlibExt.Complexity.NPComplete.DecodedInputTests

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × List ℕ × Pairs
private abbrev Cert := Pairs × List Row

private def localCheck (n : ℕ) (E : Pairs) (R : List Row) (u : ℕ) (D : Pairs) : Prop :=
  (∀ s ∈ R, joins E u s.1 → ∃ e ∈ D, e.1 = s.1) ∧
  ∃ r ∈ D, ∀ e ∈ D, e.1 < n ∧ joins E u e.1 ∧
    (e.1 = r.1 ∨ ∃ f ∈ D, f.2 < e.2 ∧ joins E e.1 f.1)

private def rowCheck (n k : ℕ) (E : Pairs) (R : List Row) (r : Row) : Prop :=
  r.2.2.1.length ≤ k ∧
  (∀ s ∈ R, joins E r.1 s.1 → s.1 ∈ r.2.2.1 ∨ r.1 ∈ s.2.2.1) ∧
  (r.2.2.1.length = 0 ∨ ∃ p ∈ R, p.2.1 < r.2.1 ∧
    ∀ a ∈ r.2.2.1, a = p.1 ∨ a ∈ p.2.2.1) ∧
  localCheck n E R r.1 r.2.2.2

private def check (i : TreewidthInstance) (c : Cert) : Prop :=
  ok i.1 i.1 i.2.1 c.1 = true ∧ c.2.length = i.1 ∧
  (i.1 = 0 ∨ ascending Prod.fst c.2 (i.1, 0, [], []) = true) ∧
  ∀ r ∈ c.2, rowCheck i.1 i.2.2 i.2.1 c.2 r

variable {n k : ℕ} {E : Pairs} {R : List Row}

private theorem local_sound (u : Fin n) {D : Pairs} (h : localCheck n E R u D)
    (cov : ∀ v : Fin n, ∃ r ∈ R, r.1 = v.val) :
    let G := Cslib.Complexity.Karp.edgeGraph n E
    (G.induce (G.neighborSet u)).Connected := by
  let G := Cslib.Complexity.Karp.edgeGraph n E
  let S := G.neighborSet u
  obtain ⟨hall, r, hr, hD⟩ := h
  let node (e) (he : e ∈ D) : S :=
    ⟨⟨e.1, (hD e he).1⟩, (joins_iff _ _).mp (hD e he).2.1⟩
  have reach : ∀ e : ℕ × ℕ, ∀ he : e ∈ D,
      (G.induce S).Reachable (node r hr) (node e he) := by
    intro z
    induction z using (measure (fun e : ℕ × ℕ => e.2)).wf.induction
    rename_i e ih
    intro he
    rcases (hD e he).2.2 with h | ⟨f, hf, hlt, ha⟩
    · rw [show node e he = node r hr from Subtype.ext (Fin.ext h)]
    · have hadj : (G.induce S).Adj (node e he) (node f hf) :=
        (joins_iff (node e he).val (node f hf).val).mp ha
      exact (ih f hlt hf).trans hadj.symm.reachable
  refine (SimpleGraph.connected_iff_exists_forall_reachable ..).mpr ⟨node r hr, fun v => ?_⟩
  obtain ⟨s, hs, hsv⟩ := cov v.val
  obtain ⟨e, he, hev⟩ := hall s hs (hsv.symm ▸ (joins_iff u v.val).mpr v.property)
  rw [← show node e he = v from Subtype.ext (Fin.ext (hev.trans hsv))]
  exact reach e he

private theorem sound {c : Cert} (h : check (n, E, k) c) :
    LocallyConnectedWellFormed (n, E, k) ∧ TreewidthFeasible (n, E, k) := by
  classical
  obtain ⟨C, R⟩ := c
  obtain ⟨hgc, hlen, hasc, rows⟩ := h
  dsimp only at hlen hasc rows
  have keys : (R.map Prod.fst).Pairwise (· < ·) ∧ ∀ r ∈ R, r.1 < n := by
    rcases hasc with h0 | ha
    · have : R = [] := List.length_eq_zero_iff.mp (hlen.trans h0)
      simp [this]
    · exact (ascending_iff.mp ha).2
  have cov (v : Fin n) : ∃ r ∈ R, r.1 = v.val := by
    apply (List.mem_map (f := Prod.fst) (l := R)).mp
    apply mem_of_pairwise keys.1 _ (by simpa using hlen) v.isLt
    rintro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact keys.2 r hr
  choose row hrow hkey using cov
  have fromRow (p : Row) (hp : p ∈ R) : ∃ v, row v = p := by
    let v : Fin n := ⟨p.1, keys.2 p hp⟩
    exact ⟨v, List.inj_on_of_nodup_map (keys.1.imp ne_of_lt) (hrow v) hp (hkey v)⟩
  have valid (v) := rows _ (hrow v)
  refine ⟨⟨(GraphColoring.Verification.sound hgc).1, fun v => ?_⟩, ?_⟩
  · have h := (valid v).2.2.2
    rw [hkey] at h
    exact local_sound v h fun w => ⟨_, hrow w, hkey w⟩
  let B (v : Fin n) := Finset.univ.filter fun w : Fin n => w.val ∈ (row v).2.2.1
  have mem (v w : Fin n) : w ∈ B v ↔ w.val ∈ (row v).2.2.1 := by simp [B]
  refine treewidthAtMost_of_rankedBags (fun v => (row v).2.1) B ?_ ?_ ?_
  · intro v
    have hs : (B v).map Fin.valEmbedding ⊆ (row v).2.2.1.toFinset := by
      intro a ha
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp ha
      exact List.mem_toFinset.mpr ((mem v w).mp hw)
    have hcard := Finset.card_le_card hs
    rw [Finset.card_map] at hcard
    exact hcard.trans ((List.toFinset_card_le _).trans (valid v).1)
  · intro u v huv
    have hs := (valid u).2.1 _ (hrow v)
    rw [hkey, hkey] at hs
    exact (hs ((joins_iff u v).mpr huv)).imp (mem u v).mpr (mem v u).mpr
  · intro v
    rcases (valid v).2.2.1 with h0 | ⟨p, hp, hlt, hs⟩
    · left
      simp [B, List.length_eq_zero_iff.mp h0]
    obtain ⟨u, rfl⟩ := fromRow p hp
    refine Or.inr ⟨u, hlt, fun w hw => Finset.mem_insert.mpr ?_⟩
    exact (hs _ ((mem v w).mp hw)).imp (fun e => Fin.ext (e.trans (hkey u))) (mem u w).mpr

private theorem local_complete (u : Fin n)
    (hc : let G := Cslib.Complexity.Karp.edgeGraph n E
          (G.induce (G.neighborSet u)).Connected) :
    ∃ D : Pairs, D.length ≤ n ∧ (∀ e ∈ D, e.1 < n ∧ e.2 < n) ∧
      ∀ R : List Row, (∀ s ∈ R, s.1 < n) → localCheck n E R u D := by
  classical
  let G := Cslib.Complexity.Karp.edgeGraph n E
  let S := G.neighborSet u
  let H := G.induce S
  change H.Connected at hc
  obtain ⟨r⟩ := hc.nonempty
  let f (v : S) := (v.val.val, H.dist r v)
  let D := (Finset.univ : Finset S).toList.map f
  have hD (v : S) : f v ∈ D := List.mem_map.mpr ⟨v, by simp, rfl⟩
  have hsize : Fintype.card S ≤ n := by
    simpa using Fintype.card_le_of_injective (Subtype.val : S → Fin n) Subtype.val_injective
  refine ⟨D, by simpa [D] using hsize, ?_, fun R hR => ⟨?_, f r, hD r, ?_⟩⟩
  · intro e he
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨p, hp, hlen⟩ := hc.exists_path_of_dist r v
    exact ⟨v.val.isLt, hlen.symm.trans_lt (hp.length_lt.trans_le hsize)⟩
  · intro s hs ha
    let v : S := ⟨⟨s.1, hR s hs⟩, (joins_iff _ _).mp ha⟩
    exact ⟨f v, hD v, rfl⟩
  · intro e he
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp he
    refine ⟨v.val.isLt, (joins_iff u v.val).mpr v.property, ?_⟩
    by_cases h : v = r
    · exact Or.inl (by rw [h])
    obtain ⟨p, ha, hd⟩ := SimpleGraph.exists_parent hc h
    exact Or.inr ⟨f p, hD p, Nat.lt_of_succ_le hd.le, (joins_iff v.val p.val).mpr ha⟩

private theorem vertices_le_edges (h : LocallyConnectedWellFormed (n, E, k)) :
    n ≤ 2 * E.length := by
  have hsub : List.range n ⊆ E.map Prod.fst ++ E.map Prod.snd := by
    intro a ha
    let u : Fin n := ⟨a, List.mem_range.mp ha⟩
    obtain ⟨v⟩ := (h.2 u).nonempty
    rcases ((joins_iff u v.val).mpr v.property).2 with he | he
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, he, rfl⟩)
  simpa [two_mul] using List.nodup_range.length_le_of_subset hsub

private theorem row_bound (v : Fin n) (d : ℕ) (hd : d ≤ n) (B : Finset (Fin n))
    (D : Pairs) (hD : D.length ≤ n) (hb : ∀ e ∈ D, e.1 < n ∧ e.2 < n) :
    (bitEncode (v.val, d, B.toList.map Fin.val, D)).length ≤ 10 * n ^ 2 + 9 * n + 3 := by
  have h₁ : v.val.size ≤ n := Nat.size_le.mpr (v.isLt.trans Nat.lt_two_pow_self)
  have h₂ : d.size ≤ n := Nat.size_le.mpr (hd.trans_lt Nat.lt_two_pow_self)
  have h₃ := bounded_nat_list_encode_length_le (B.toList.map Fin.val) n
    (by simpa using B.card_le_univ) (by
      intro a ha
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp ha
      exact w.isLt)
  have h₄ := (GraphColoring.Verification.witness_length_le D n hb).trans
    (Nat.mul_le_mul_right _ hD)
  change (delimit (bitEncode v.val) ++ (delimit (bitEncode d) ++
    (delimit (bitEncode (B.toList.map Fin.val)) ++ bitEncode D))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  linarith

private theorem complete {x : List Bool} (hx : bitDecode x = some (n, E, k))
    (hw : LocallyConnectedWellFormed (n, E, k)) (hf : TreewidthFeasible (n, E, k)) :
    ∃ c : Cert, check (n, E, k) c ∧ (bitEncode c).length ≤ 300 * (x.length + 1) ^ 3 := by
  classical
  have hg : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n E).colorable_of_fintype
  obtain ⟨C, hgc, hC, hb⟩ := GraphColoring.Verification.complete (K := n) hw.1 hg
  obtain ⟨d, B, hd, hsize, hedge, hpar⟩ := TreewidthAtMost.rankedBags hf
  choose D hD hDb hloc using fun u : Fin n => local_complete (E := E) u (hw.2 u)
  let L (v : Fin n) := (B v).toList.map Fin.val
  let row (v : Fin n) : Row := (v.val, d v, L v, D v)
  let R := (List.finRange n).map row
  have hlen : R.length = n := by simp [R]
  have hR (v) : row v ∈ R := List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
  have hkey : ∀ s ∈ R, s.1 < n := by
    intro s hs
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hs
    exact v.isLt
  have listed (u v) (h : v ∈ B u) : v.val ∈ L u :=
    List.mem_map.mpr ⟨v, Finset.mem_toList.mpr h, rfl⟩
  refine ⟨(C, R), ⟨hgc, hlen, ?_, ?_⟩, ?_⟩
  · by_cases h : n = 0
    · exact Or.inl h
    refine Or.inr (ascending_iff.mpr
      ⟨fun e => h (hlen.symm.trans (List.length_eq_zero_iff.mpr e)), ?_, hkey⟩)
    change (R.map Prod.fst).Pairwise (· < ·)
    rw [List.pairwise_map, List.pairwise_map]
    exact List.pairwise_lt_finRange n
  · intro r hr
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨?_, ?_, ?_, hloc u R hkey⟩
    · simpa [row, L] using hsize u
    · intro s hs ha
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hs
      exact (hedge u v ((joins_iff u v).mp ha)).imp (listed u v) (listed v u)
    · rcases hpar u with h0 | ⟨p, hlt, hs⟩
      · exact Or.inl (by simp [row, L, h0])
      refine Or.inr ⟨row p, hR p, hlt, fun a ha => ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
      exact (Finset.mem_insert.mp (hs (Finset.mem_toList.mp hv))).imp
        (congrArg Fin.val) (listed p v)
  · have hE := decoded_middle_list_length_le hx
    have hn := (vertices_le_edges hw).trans (Nat.mul_le_mul_left 2 hE)
    have hc := GraphColoring.Verification.witness_length_le C (2 * E.length) hb
    rw [hC] at hc
    have hr : (bitEncode R).length ≤ R.length * (2 * (10 * n ^ 2 + 9 * n + 3) + 1) := by
      apply length_encode_list_le
      intro r hr
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      exact row_bound v _ (hd v) _ _ (hD v) (hDb v)
    rw [hlen] at hr
    change (delimit (bitEncode C) ++ bitEncode R).length ≤ _
    rw [List.length_append, length_delimit]
    refine le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc) _) hr) ?_
    calc
      _ ≤ 2 * (x.length * (6 * (2 * x.length) + 3)) + 1 +
          2 * x.length * (2 * (10 * (2 * x.length) ^ 2 + 9 * (2 * x.length) + 3) + 1) := by
        gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (x.length ^ 3)]

/-! ### Polynomial-time tests on decoded inputs

Each projection keeps the actual input bits, not a re-encoding. A bounded quantifier extends the
current input by one raw frame payload. In particular the test is correct on noncanonical binary
encodings too. -/

section Tests

variable {α : Type} [BitstringEncoding α] {a : α → ℕ}

private theorem Checks.localTest {N : α → ℕ} {E D : α → Pairs} {R : α → List Row}
    (hn : Reads N) (he : Reads E) (hr : Reads R) (ha : Reads a) (hd : Reads D) :
    Checks (fun x => localCheck (N x) (E x) (R x) (a x) (D x)) := by
  unfold localCheck
  apply Checks.and
  · apply Checks.all hr
    apply Checks.imp (Checks.joins he.lift ha.lift Reads.self.snd.fst)
    apply Checks.any hd.lift
    exact Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst
  · apply Checks.any hd
    apply Checks.all hd.lift
    apply Checks.and (Checks.lt Reads.self.snd.fst hn.lift.lift)
    apply Checks.and (Checks.joins he.lift.lift ha.lift.lift Reads.self.snd.fst)
    apply Checks.or (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst)
    apply Checks.any hd.lift.lift
    exact (Checks.lt Reads.self.snd.snd Reads.self.fst.snd.snd).and
      (Checks.joins he.lift.lift.lift Reads.self.fst.snd.fst Reads.self.snd.fst)

private theorem Checks.rowTest {N K : α → ℕ} {E : α → Pairs} {R : α → List Row} {r : α → Row}
    (hn : Reads N) (hk : Reads K) (he : Reads E) (hr : Reads R) (hu : Reads r) :
    Checks (fun x => rowCheck (N x) (K x) (E x) (R x) (r x)) := by
  unfold rowCheck
  apply Checks.and (Checks.lengthLe hu.snd.snd.fst hk)
  apply Checks.and
  · apply Checks.all hr
    apply Checks.imp (Checks.joins he.lift hu.fst.lift Reads.self.snd.fst)
    exact (Checks.mem Reads.self.snd.fst hu.snd.snd.fst.lift).or
      (Checks.mem hu.fst.lift Reads.self.snd.snd.snd.fst)
  apply Checks.and
  · apply Checks.or (Checks.lengthEq hu.snd.snd.fst (Reads.const 0))
    apply Checks.any hr
    apply Checks.and (Checks.lt Reads.self.snd.snd.fst hu.snd.fst.lift)
    apply Checks.all hu.snd.snd.fst.lift
    exact (Checks.eq Reads.self.snd Reads.self.fst.snd.fst).or
      (Checks.mem Reads.self.snd Reads.self.fst.snd.snd.snd.fst)
  · exact Checks.localTest hn he hr hu.fst hu.snd.snd.snd

end Tests

private theorem checkPoly : Checks (fun z : TreewidthInstance × Cert => check z.1 z.2) := by
  have h : Reads (fun z : TreewidthInstance × Cert => z) := Reads.self
  have hi := h.fst
  have hc := h.snd
  unfold check
  apply Checks.and (Checks.colour hi.fst hi.snd.fst hc.fst)
  apply Checks.and (Checks.lengthEq hc.snd hi.fst)
  apply Checks.and ((Checks.eq hi.fst (Reads.const 0)).or (Checks.ordered hc.snd hi.fst))
  apply Checks.all hc.snd
  exact Checks.rowTest hi.fst.lift hi.snd.snd.lift hi.snd.fst.lift hc.snd.lift Reads.self.snd

/-- **TREEWIDTH on locally connected graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem treewidthLocallyConnected_mem_NP :
    treewidthLocallyConnectedDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hE := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable TreewidthInstance := polyDecodable_prod hn (polyDecodable_prod hE hn)
  have hr : PolyDecodable Row := polyDecodable_prod hn (polyDecodable_prod hn
    (polyDecodable_prod (polyDecodable_list hn) hE))
  have hc : PolyDecodable Cert := polyDecodable_prod hE (polyDecodable_list hr)
  refine mem_NP_of_checks (good := fun i => LocallyConnectedWellFormed i ∧ TreewidthFeasible i)
    hi hc (Polynomial.C 300 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    checkPoly (fun i c h => ?_) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := TreewidthInstance) x with
    | none => simp [treewidthLocallyConnectedDec, hx]
    | some i => simp [treewidthLocallyConnectedDec, hx]
  · obtain ⟨n, E, k⟩ := i
    exact sound h
  · obtain ⟨n, E, k⟩ := i
    obtain ⟨c, hc, hlen⟩ := complete hx hg.1 hg.2
    exact ⟨c, hc, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.TreewidthLocallyConnected
