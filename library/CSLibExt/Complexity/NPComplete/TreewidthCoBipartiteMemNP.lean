/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthCoBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# TREEWIDTH OF CO-BIPARTITE GRAPHS belongs to NP

Proves `treewidthCoBipartite_mem_NP`. Membership is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolyTimeKit
open MetaMathlibExt.Complexity.NPComplete.DecodedInputTests
open MetaMathlibExt.Complexity.NPComplete.Treewidth
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree (ascending ascending_iff)

/-! ### The check on decoded data -/

-- A certificate is a GRAPH COLORING certificate for the edge list with as many colors as vertices,
-- and one row `(v, r, s, B)` per vertex `v`, listed in increasing order of `v`: a rank `r`, a
-- side `s` and a list `B` of vertices.
private abbrev Row := ℕ × ℕ × ℕ × List ℕ

private def dflt : Row := (0, 0, 0, [])

-- The list `B` of the row at position `v`; empty past the end.
private def bag (R : List Row) (v : ℕ) : List ℕ := (R.getD v dflt).2.2.2

private def adj (es : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

private def Good (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) (cs : List (ℕ × ℕ)) (R : List Row) :
    Prop :=
  GraphColoring.Verification.ok n n es cs = true ∧ R.length = n ∧
    (R = [] ∨ ascending (·.1) R (n, 0, 0, []) = true) ∧
    (∀ r ∈ R, r.2.2.1 < 2 ∧ r.2.2.2.length ≤ k ∧ (r.2.2.2 = [] ∨
      ∃ p ∈ R, p.2.1 < r.2.1 ∧ ∀ w ∈ r.2.2.2, w = p.1 ∨ w ∈ p.2.2.2)) ∧
    (∀ e ∈ es, e.2 ∈ bag R e.1 ∨ e.1 ∈ bag R e.2) ∧
    ∀ r ∈ R, ∀ s ∈ R, r.1 ≠ s.1 → r.2.2.1 = s.2.2.1 → adj es r.1 s.1

-- `m` strictly increasing numbers below `m` are `0, …, m - 1`.
private theorem eq_range {l : List ℕ} {m : ℕ} (hp : l.Pairwise (· < ·)) (hb : ∀ a ∈ l, a < m)
    (hl : l.length = m) : l = List.range m := by
  have hperm := (List.subperm_of_subset (hp.imp ne_of_lt) fun a ha =>
    List.mem_range.2 (hb a ha)).perm_of_length_le (by simp [hl])
  exact hperm.eq_of_pairwise (fun a b _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl a)) hp
    List.pairwise_lt_range

private theorem key_getElem {R : List Row} {n : ℕ} (hl : R.length = n)
    (ha : R = [] ∨ ascending (·.1) R (n, 0, 0, []) = true) {v : ℕ} (hv : v < R.length) :
    R[v].1 = v := by
  have hkeys : R.map (·.1) = List.range n := by
    rcases ha with hR | ha
    · subst hR
      simp only [List.length_nil] at hl
      simp [← hl]
    obtain ⟨-, hp, hb⟩ := ascending_iff.mp ha
    exact eq_range hp (by simpa using hb) (by simp [hl])
  have h := congrArg (·[v]?) hkeys
  simp only [List.getElem?_map, List.getElem?_eq_getElem hv, List.getElem?_range (hl ▸ hv),
    Option.map_some, Option.some.injEq] at h
  exact h

private theorem graph_adj {n K : ℕ} {es : List (ℕ × ℕ)} (u v : Fin n) :
    (Graph (n, es, K)).Adj u v ↔ u ≠ v ∧ adj es u v :=
  Iff.rfl

private theorem good_sound {n k : ℕ} {es cs : List (ℕ × ℕ)} {R : List Row}
    (h : Good n es k cs R) : CoBipartiteWellFormed (n, es, k) ∧ TreewidthFeasible (n, es, k) := by
  classical
  obtain ⟨hok, hlen, hasc, hrow, hedge, hcob⟩ := h
  have hwf : WellFormed (n, es, k) := (GraphColoring.Verification.sound hok).1
  have hR : ∀ v (hv : v < n), R.getD v dflt = R[v]'(hlen ▸ hv) := fun v hv =>
    List.getD_eq_getElem _ _ _
  have hkey : ∀ v (hv : v < n), (R[v]'(hlen ▸ hv)).1 = v := fun v hv =>
    key_getElem hlen hasc (hlen ▸ hv)
  have hmem : ∀ v (hv : v < n), R[v]'(hlen ▸ hv) ∈ R := fun v hv => List.getElem_mem _
  refine ⟨⟨hwf, ?_⟩, ?_⟩
  · -- Color each vertex by the side of its row.
    refine ⟨SimpleGraph.Coloring.mk (fun v => if (R[v.val]'(hlen ▸ v.2)).2.2.1 = 0 then 0 else 1)
      fun {u v} huv => ?_⟩
    rw [SimpleGraph.compl_adj, graph_adj] at huv
    intro hc
    have hu := (hrow _ (hmem u u.2)).1
    have hv := (hrow _ (hmem v v.2)).1
    have hs : (R[u.val]'(hlen ▸ u.2)).2.2.1 = (R[v.val]'(hlen ▸ v.2)).2.2.1 := by
      split_ifs at hc with h1 h2 h2 <;> omega
    have hne : (R[u.val]'(hlen ▸ u.2)).1 ≠ (R[v.val]'(hlen ▸ v.2)).1 := by
      rw [hkey u u.2, hkey v v.2]
      exact fun e => huv.1 (Fin.ext e)
    have := hcob _ (hmem u u.2) _ (hmem v v.2) hne hs
    rw [hkey u u.2, hkey v v.2] at this
    exact huv.2 ⟨huv.1, this⟩
  · let d : Fin n → ℕ := fun u => (R[u.val]'(hlen ▸ u.2)).2.1
    let B : Fin n → Finset (Fin n) := fun u =>
      Finset.univ.filter fun w => w.val ∈ (R[u.val]'(hlen ▸ u.2)).2.2.2
    have hB : ∀ u w, w ∈ B u ↔ w.val ∈ (R[u.val]'(hlen ▸ u.2)).2.2.2 := fun u w => by simp [B]
    refine treewidthAtMost_of_rankedBags d B (fun u => ?_) (fun u v huv => ?_) (fun u => ?_)
    · refine le_trans ?_ ((List.toFinset_card_le _).trans (hrow _ (hmem u u.2)).2.1)
      exact Finset.card_le_card_of_injOn Fin.val
        (fun w hw => List.mem_toFinset.2 ((hB u w).1 hw)) (fun _ _ _ _ h => Fin.ext h)
    · rw [graph_adj] at huv
      have hb : ∀ a b : Fin n, (a.val, b.val) ∈ es → b ∈ B a ∨ a ∈ B b := by
        intro a b hab
        have := hedge _ hab
        simp only [bag, hR a a.2, hR b b.2] at this
        rcases this with h | h
        · exact Or.inl ((hB a b).2 h)
        · exact Or.inr ((hB b a).2 h)
      rcases huv.2 with h | h
      · exact hb u v h
      · exact (hb v u h).symm
    · obtain ⟨-, -, h | ⟨p, hp, hlt, hsub⟩⟩ := hrow _ (hmem u u.2)
      · left
        ext w
        simp [hB, h]
      · right
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have hjn : j < n := hlen ▸ hj
        refine ⟨⟨j, hjn⟩, hlt, fun w hw => ?_⟩
        rcases hsub _ ((hB u w).1 hw) with h | h
        · rw [Finset.mem_insert]
          left
          apply Fin.ext
          rw [h]
          exact hkey j hjn
        · exact Finset.mem_insert_of_mem ((hB _ w).2 h)

-- The endpoints of the edges, with repetitions.
private def ends (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

private theorem length_ends (es : List (ℕ × ℕ)) : (ends es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ends] at ih ⊢; omega

-- All vertices but at most one per side of the complement lie on an edge.
private theorem vertices_le {n K : ℕ} {es : List (ℕ × ℕ)}
    (C : (Graph (n, es, K))ᶜ.Coloring (Fin 2)) : n ≤ 2 * es.length + 2 := by
  classical
  let V := (ends es).toFinset
  let S := (Finset.univ : Finset (Fin n)).filter fun v => v.val ∉ V
  have hinj : Set.InjOn C S := by
    intro u hu v hv h
    by_contra hne
    have hu' : u.val ∉ V := (Finset.mem_filter.mp hu).2
    refine C.valid ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne, fun ha => hu' ?_⟩) h
    rw [graph_adj] at ha
    rcases ha.2 with h' | h'
    · exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, h', by simp⟩)
    · exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, h', by simp⟩)
  have hS : S.card ≤ 2 := by
    rw [← Finset.card_image_of_injOn hinj]
    simpa using Finset.card_le_univ (S.image C)
  have hT : ((Finset.univ : Finset (Fin n)).filter fun v => v.val ∈ V).card ≤ 2 * es.length := by
    refine (Finset.card_le_card_of_injOn Fin.val (fun v hv => (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ h => Fin.ext h)).trans ?_
    exact (List.toFinset_card_le _).trans (length_ends es).le
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun v => v.val ∈ V)
  rw [show ((Finset.univ : Finset (Fin n)).filter fun v => ¬v.val ∈ V) = S from rfl,
    Finset.card_univ, Fintype.card_fin] at this
  omega

private theorem good_complete {n k : ℕ} {es : List (ℕ × ℕ)} (hw : CoBipartiteWellFormed (n, es, k))
    (hf : TreewidthFeasible (n, es, k)) :
    ∃ cs R, Good n es k cs R ∧ n ≤ 2 * es.length + 2 ∧ cs.length = es.length ∧
      (∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length) ∧ R.length = n ∧
      ∀ r ∈ R, r.1 < n ∧ r.2.1 ≤ n ∧ r.2.2.1 < 2 ∧ r.2.2.2.length ≤ n ∧ ∀ w ∈ r.2.2.2, w < n := by
  classical
  obtain ⟨hwf, ⟨C⟩⟩ := hw
  obtain ⟨d, B, hd, hBk, hBe, hBp⟩ := TreewidthAtMost.rankedBags hf
  have hgc : GraphColoring.WellFormed (n, es, n) := hwf
  have hcol : GraphColoring.GraphColoringFeasible (n, es, n) := by
    have := (Cslib.Complexity.Karp.edgeGraph n es).selfColoring.colorable
    rwa [Fintype.card_fin] at this
  obtain ⟨cs, hok, hcsl, hcsb⟩ := GraphColoring.Verification.complete hgc hcol
  let row : Fin n → Row := fun v => (v.val, d v, (C v).val, (B v).toList.map Fin.val)
  let R : List Row := List.ofFn row
  have hRl : R.length = n := List.length_ofFn
  have hmemR : ∀ r ∈ R, ∃ v, r = row v := fun r hr => by
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨v, rfl⟩
  have hbag : ∀ v : Fin n, bag R v.val = (B v).toList.map Fin.val := fun v => by
    rw [bag, List.getD_eq_getElem _ _ (by simp [R]), List.getElem_ofFn]
  have hmemB : ∀ v w : Fin n, w.val ∈ (B v).toList.map Fin.val ↔ w ∈ B v := fun v w => by
    simp only [List.mem_map, Finset.mem_toList]
    exact ⟨fun ⟨a, ha, he⟩ => Fin.ext he ▸ ha, fun h => ⟨w, h, rfl⟩⟩
  refine ⟨cs, R, ⟨hok, hRl, ?_, ?_, ?_, ?_⟩, vertices_le C, hcsl, hcsb, hRl, ?_⟩
  · by_cases hn : n = 0
    · left
      exact List.eq_nil_of_length_eq_zero (hRl.trans hn)
    right
    refine ascending_iff.mpr ⟨?_, ?_, ?_⟩
    · intro h
      have := congrArg List.length h
      simp only [hRl, List.length_nil] at this
      exact hn this
    · have : R.map (·.1) = List.range n := by
        apply List.ext_getElem (by simp [hRl])
        intro i h₁ h₂
        simp [R, row]
      rw [this]
      exact List.pairwise_lt_range
    · intro r hr
      obtain ⟨v, rfl⟩ := hmemR r hr
      exact v.2
  · intro r hr
    obtain ⟨v, rfl⟩ := hmemR r hr
    refine ⟨(C v).isLt, by simpa [row] using hBk v, ?_⟩
    rcases hBp v with h | ⟨p, hp, hsub⟩
    · left
      simp [row, h]
    · right
      refine ⟨row p, List.mem_ofFn.mpr ⟨p, rfl⟩, hp, fun w hw => ?_⟩
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      rcases Finset.mem_insert.mp (hsub (Finset.mem_toList.mp hw')) with h | h
      · left; rw [h]
      · right; exact (hmemB p w').2 h
  · intro e he
    obtain ⟨h1, h2, hne, -⟩ := hwf.2 e he
    have hadj : (Graph (n, es, k)).Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ :=
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    rw [hbag ⟨e.1, h1⟩, hbag ⟨e.2, h2⟩]
    rcases hBe _ _ hadj with h | h
    · exact Or.inl ((hmemB _ ⟨e.2, h2⟩).2 h)
    · exact Or.inr ((hmemB _ ⟨e.1, h1⟩).2 h)
  · intro r hr s hs hne hside
    obtain ⟨u, rfl⟩ := hmemR r hr
    obtain ⟨v, rfl⟩ := hmemR s hs
    by_contra hn
    have huv : u ≠ v := fun h => hne (by rw [h])
    exact C.valid ((SimpleGraph.compl_adj _ _ _).mpr ⟨huv, fun h => hn ((graph_adj u v).mp h).2⟩)
      (Fin.ext hside)
  · intro r hr
    obtain ⟨v, rfl⟩ := hmemR r hr
    refine ⟨v.2, hd v, (C v).isLt, ?_, ?_⟩
    · simpa [row] using Finset.card_le_univ (B v)
    · intro w hw
      obtain ⟨w', -, rfl⟩ := List.mem_map.mp hw
      exact w'.2

/-! ### Checking the decoded certificate -/

private abbrev Cert := List (ℕ × ℕ) × List Row

private def check (i : TreewidthInstance) (c : Cert) : Prop := Good i.1 i.2.1 i.2.2 c.1 c.2

-- Executable entry point for the examples, using the same predicate as the membership proof.
private def verify (q : List Bool × List Bool) : Bool :=
  match bitDecode q.1, bitDecode q.2 with
  | some i, some c => @decide (check i c) (by unfold check Good adj; infer_instance)
  | _, _ => false

private theorem checkPoly : Checks (fun z : TreewidthInstance × Cert => check z.1 z.2) := by
  have h := Reads.self (α := TreewidthInstance × Cert)
  have hn := h.fst.fst
  have he := h.fst.snd.fst
  have hr := h.snd.snd
  unfold check Good
  simp only [← List.length_eq_zero_iff]
  apply Checks.and (Checks.colour hn he h.snd.fst)
  apply Checks.and (Checks.lengthEq hr hn)
  apply Checks.and ((Checks.lengthEq hr (Reads.const 0)).or (Checks.ordered hr hn))
  apply Checks.and
  · apply Checks.all hr
    apply Checks.and (Checks.lt Reads.self.snd.snd.snd.fst (Reads.const 2))
    apply Checks.and (Checks.lengthLe Reads.self.snd.snd.snd.snd h.fst.snd.snd.lift)
    apply Checks.or (Checks.lengthEq Reads.self.snd.snd.snd.snd (Reads.const 0))
    apply Checks.any hr.lift
    apply Checks.and (Checks.lt Reads.self.snd.snd.fst Reads.self.fst.snd.snd.fst)
    apply Checks.all Reads.self.fst.snd.snd.snd.snd
    exact (Checks.eq Reads.self.snd Reads.self.fst.snd.fst).or
      (Checks.mem Reads.self.snd Reads.self.fst.snd.snd.snd.snd)
  apply Checks.and
  · apply Checks.all he
    have hbag {v : (TreewidthInstance × Cert) × (ℕ × ℕ) → ℕ} (hv : Reads v) :
        Reads (fun z => bag z.1.2.2 (v z)) :=
      (Decoded.Reads.getD hr.lift hv dflt).right.right.right
    exact (Checks.mem Reads.self.snd.snd (hbag Reads.self.snd.fst)).or
      (Checks.mem Reads.self.snd.fst (hbag Reads.self.snd.snd))
  · apply Checks.all hr
    apply Checks.all hr.lift
    apply Checks.imp (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst).not
    apply Checks.imp (Checks.eq Reads.self.fst.snd.snd.snd.fst Reads.self.snd.snd.snd.fst)
    exact (Checks.edge he.lift.lift Reads.self.fst.snd.fst Reads.self.snd.fst).or
      (Checks.edge he.lift.lift Reads.self.snd.fst Reads.self.fst.snd.fst)

/-! ### The certificate bound and membership -/

private noncomputable def bound : Polynomial ℕ := Polynomial.C 500 * (Polynomial.X + 1) ^ 3

private theorem cert_size {L n : ℕ} {es cs : List (ℕ × ℕ)} {R : List Row}
    (hL : es.length ≤ L) (hn : n ≤ 2 * es.length + 2) (hcsl : cs.length = es.length)
    (hcsb : ∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length) (hRl : R.length = n)
    (hRb : ∀ r ∈ R, r.1 < n ∧ r.2.1 ≤ n ∧ r.2.2.1 < 2 ∧ r.2.2.2.length ≤ n ∧ ∀ w ∈ r.2.2.2, w < n) :
    (bitEncode (cs, R)).length ≤ bound.eval L := by
  have hC := GraphColoring.Verification.witness_length_le cs (2 * es.length) hcsb
  have hrow : ∀ r ∈ R, (bitEncode r).length ≤ 7 * (n + 1) ^ 2 := by
    intro r hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := hRb r hr
    have hB := length_bitEncode_list_le (l := r.2.2.2) (m := n) fun w hw => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (size_le_self w).trans (h5 w hw).le
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := size_le_self r.1
    have := size_le_self r.2.1
    have := size_le_self r.2.2.1
    have : r.2.2.2.length * (2 * n + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul_right _ h4
    nlinarith
  have hR := length_bitEncode_list_le hrow
  rw [hRl] at hR
  rw [hcsl] at hC
  simp only [length_bitEncode_prod, bound, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hn' : n + 1 ≤ 3 * (L + 1) := by omega
  have h1 : es.length * (6 * (2 * es.length) + 3) ≤ 15 * (L + 1) ^ 2 := by nlinarith
  have h2 : n * (2 * (7 * (n + 1) ^ 2) + 1) ≤ 15 * (n + 1) ^ 3 := by nlinarith
  have h3 : (n + 1) ^ 3 ≤ 27 * (L + 1) ^ 3 := by
    calc (n + 1) ^ 3 ≤ (3 * (L + 1)) ^ 3 := Nat.pow_le_pow_left hn' 3
      _ = 27 * (L + 1) ^ 3 := by ring
  nlinarith [Nat.zero_le ((L + 1) ^ 3), Nat.one_le_pow 2 (L + 1) (by omega),
    Nat.one_le_pow 3 (L + 1) (by omega)]

/-- **TREEWIDTH OF CO-BIPARTITE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem treewidthCoBipartite_mem_NP :
    treewidthCoBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_checks (check := check)
    (good := fun i => CoBipartiteWellFormed i ∧ TreewidthFeasible i)
    (fun _ hg => hg.comp Decodable.isSome) (fun _ hg => hg.comp Decodable.isSome)
    bound (fun x => ?_) checkPoly (fun i c h => good_sound h) ?_
  · cases hx : bitDecode (α := TreewidthInstance) x <;> simp [treewidthCoBipartiteDec, hx]
  · rintro x ⟨n, es, k⟩ hx ⟨hw, hf⟩
    obtain ⟨cs, R, hgood, hn, hcsl, hcsb, hRl, hRb⟩ := good_complete hw hf
    exact ⟨(cs, R), hgood, cert_size (decoded_middle_list_length_le hx) hn hcsl hcsb hRl hRb⟩

end MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite
