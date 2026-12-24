/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SClubDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to s-CLUB

For each fixed `s ≥ 2`, `satDec_polyManyOneRed_sClub` reduces SAT to s-CLUB via CLIQUE.
For adjacent source vertices, the construction connects the roots of their stems by an edge
when `s` is odd and by a two-edge path through a hub when `s` is even. A clique gives a club
containing the terminal groups of its vertices. Conversely, the size threshold forces a club
to meet enough terminal groups, and the diameter bound forces the corresponding source vertices
to form a clique. The reduction enumerates the output edge list in polynomial time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SClub

open Cslib.Complexity Karp BitstringEncoding ComplexityTheory SimpleGraph

private abbrev Vertex (n r w : ℕ) :=
  (Fin (w + r) × Fin n) ⊕ (Fin n × Fin n)

private def depth (w t : ℕ) : ℕ := t + 1 - w

private def stepOn (w t u : ℕ) : Prop :=
  depth w t + 1 = depth w u ∨ depth w u + 1 = depth w t

private def incident {α : Type} (G : SimpleGraph α) (i a b : α) : Prop :=
  i = a ∨ (i = b ∧ G.Adj a b)

private def clubGraph {n : ℕ} (G : SimpleGraph (Fin n)) (odd : Bool) (r w : ℕ) :
    SimpleGraph (Vertex n r w) where
  Adj
    | .inl (t, i), .inl (u, j) =>
      (i = j ∧ stepOn w t u) ∨
        (odd = true ∧ depth w t = r ∧ depth w u = r ∧ G.Adj i j)
    | .inl (t, i), .inr (a, b) => depth w t = r ∧ (odd = true ∨ incident G i a b)
    | .inr (a, b), .inl (t, i) => depth w t = r ∧ (odd = true ∨ incident G i a b)
    | .inr a, .inr b => a ≠ b
  symm := by
    constructor
    rintro (⟨t, i⟩ | a) (⟨u, j⟩ | b) h
    · rcases h with ⟨rfl, h⟩ | ⟨hp, ht, hu, h⟩
      · exact Or.inl ⟨rfl, h.symm⟩
      · exact Or.inr ⟨hp, hu, ht, h.symm⟩
    · exact h
    · exact h
    · exact h.symm
  loopless := by
    constructor
    rintro (⟨t, i⟩ | a)
    · simp [stepOn]
    · exact fun h => h rfl

private def coreBound (odd : Bool) : ℕ := if odd then 1 else 2

open scoped Classical in
private noncomputable def potential {n : ℕ} (G : SimpleGraph (Fin n)) (odd : Bool) (r w : ℕ)
    (i j : Fin n) : Vertex n r w → ℕ
  | .inl (t, a) =>
    if a = i then depth w t
    else if a = j then 2 * r + coreBound odd + 1 - depth w t
    else r + 1
  | .inr (a, b) => if odd = true ∨ incident G i a b then r + 1 else r + 2

private theorem incident_disjoint {n : ℕ} {G : SimpleGraph (Fin n)} {i j a b : Fin n}
    (hij : i ≠ j) (hG : ¬ G.Adj i j) (hi : incident G i a b) (hj : incident G j a b) :
    False := by
  rcases hi with rfl | ⟨rfl, he⟩ <;> rcases hj with rfl | ⟨rfl, hf⟩
  · exact hij rfl
  · exact hG hf
  · exact hG he.symm
  · exact hij rfl

private theorem potential_edge {n r w : ℕ} {G : SimpleGraph (Fin n)} {odd : Bool}
    {i j : Fin n} (hij : i ≠ j) (hG : ¬ G.Adj i j) {a b : Vertex n r w}
    (h : (clubGraph G odd r w).Adj a b) :
    potential G odd r w i j a ≤ potential G odd r w i j b + 1 ∧
      potential G odd r w i j b ≤ potential G odd r w i j a + 1 := by
  have cross (t : Fin (w + r)) (c u v : Fin n)
      (ht : depth w t = r) (hc : odd = true ∨ incident G c u v) :
      potential G odd r w i j (.inl (t, c)) ≤
        potential G odd r w i j (.inr (u, v)) + 1 ∧
      potential G odd r w i j (.inr (u, v)) ≤
        potential G odd r w i j (.inl (t, c)) + 1 := by
    simp only [potential, ht]
    cases odd <;> simp only [coreBound, Bool.false_eq_true, false_or, true_or, ite_true] at hc ⊢
    · by_cases hi : c = i
      · subst c
        simp only [hc, or_true, ite_true]
        omega
      by_cases hj : c = j
      · subst c
        have hinc : ¬ incident G i u v := fun h => incident_disjoint hij hG h hc
        simp [hi, hinc]
        omega
      · simp only [hi, hj, ↓reduceIte]
        split <;> omega
    · split_ifs <;> omega
  rcases a with ⟨t, a⟩ | ⟨u, v⟩ <;> rcases b with ⟨z, b⟩ | ⟨x, y⟩
  · rcases h with ⟨rfl, h⟩ | ⟨hp, ht, hz, hab⟩
    · simp only [potential]
      unfold stepOn at h
      split_ifs <;> omega
    · subst odd
      simp only [potential, ht, hz, coreBound, ite_true]
      have h₁ : ¬ (a = i ∧ b = j) := fun ⟨ha, hb⟩ => hG (ha ▸ hb ▸ hab)
      have h₂ : ¬ (a = j ∧ b = i) := fun ⟨ha, hb⟩ => hG (ha ▸ hb ▸ hab.symm)
      split_ifs <;> omega
  · exact cross t a x y h.1 h.2
  · exact (cross z b u v h.1 h.2).symm
  · simp only [potential]
    split_ifs <;> omega

private theorem walk_height {V : Type} {G : SimpleGraph V} {f : V → ℕ}
    (hf : ∀ {a b}, G.Adj a b → f b ≤ f a + 1) {a b : V} (p : G.Walk a b) :
    f b ≤ f a + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := hf h
    simp only [Walk.length_cons]
    omega

private theorem short_walk {V : Type} {G : SimpleGraph V} {a b : V} {s : ℕ}
    (h : G.edist a b ≤ (s : ℕ∞)) : ∃ p : G.Walk a b, p.length ≤ s := by
  have hr := edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) h)
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  exact ⟨p, by
    rw [hp]
    exact Nat.cast_le.mp (hr.coe_dist_eq_edist.trans_le h)⟩

private theorem terminals_compatible {n r w : ℕ} {G : SimpleGraph (Fin n)} {odd : Bool}
    {S : Finset (Vertex n r w)} (hd : ((clubGraph G odd r w).induce (S : Set _)).ediam ≤
      ((2 * r + coreBound odd : ℕ) : ℕ∞)) {i j : Fin n} (hne : i ≠ j)
    {t u : Fin (w + r)} (ht : t.val < w) (hu : u.val < w)
    (hi : Sum.inl (t, i) ∈ S) (hj : Sum.inl (u, j) ∈ S) : G.Adj i j := by
  by_contra h
  let H := (clubGraph G odd r w).induce (S : Set _)
  let a : (S : Set (Vertex n r w)) := ⟨.inl (t, i), hi⟩
  let b : (S : Set (Vertex n r w)) := ⟨.inl (u, j), hj⟩
  have hab : H.edist a b ≤ ((2 * r + coreBound odd : ℕ) : ℕ∞) :=
    (ediam_le_iff.mp hd) a b
  obtain ⟨p, hp⟩ := short_walk hab
  have hb := walk_height (G := H) (f := fun x => potential G odd r w i j x.val)
    (fun he => (potential_edge hne h (induce_adj.mp he)).2) p
  have ht' : depth w t = 0 := by unfold depth; omega
  have hu' : depth w u = 0 := by unfold depth; omega
  change potential G odd r w i j b.val ≤ potential G odd r w i j a.val + p.length at hb
  simp only [a, b, potential, ite_eq_right hne.symm, ite_true, ht', hu', Nat.sub_zero,
    Nat.zero_add] at hb
  omega

private theorem close_edge {V : Type} {G : SimpleGraph V} {a b : V}
    (h : a = b ∨ G.Adj a b) : G.edist a b ≤ 1 := by
  rcases h with rfl | h
  · simp
  · exact (edist_eq_one_iff_adj.mpr h).le

private theorem close_add {V : Type} {G : SimpleGraph V} {a b c : V} {p q : ℕ}
    (h₁ : G.edist a b ≤ (p : ℕ∞)) (h₂ : G.edist b c ≤ (q : ℕ∞)) :
    G.edist a c ≤ ((p + q : ℕ) : ℕ∞) := by
  rw [Nat.cast_add]
  exact SimpleGraph.edist_triangle.trans (add_le_add h₁ h₂)

open scoped Classical in
private noncomputable def selected {n : ℕ} (r w : ℕ) (C : Finset (Fin n)) :
    Finset (Vertex n r w) :=
  Finset.univ.filter fun
    | .inl (_, i) => i ∈ C
    | .inr _ => True

private theorem selected_lane {n r w : ℕ} {C : Finset (Fin n)} {t : Fin (w + r)} {i : Fin n} :
    Sum.inl (t, i) ∈ selected r w C ↔ i ∈ C := by
  simp [selected]

private theorem selected_hub {n r w : ℕ} {C : Finset (Fin n)} (i j : Fin n) :
    Sum.inr (i, j) ∈ selected r w C := by
  simp [selected]

private theorem club_forward {n r w : ℕ} {G : SimpleGraph (Fin n)} {odd : Bool}
    (hr : odd = true → 0 < r) {C : Finset (Fin n)} (hC : G.IsClique C) :
    ((clubGraph G odd r w).induce (selected r w C : Set (Vertex n r w))).ediam ≤
      ((2 * r + coreBound odd : ℕ) : ℕ∞) := by
  let H := (clubGraph G odd r w).induce (selected r w C : Set (Vertex n r w))
  let lane (i : Fin n) (hi : i ∈ C) (t : Fin (w + r)) : (selected r w C : Set (Vertex n r w)) :=
    ⟨Sum.inl (t, i), (selected_lane (r := r) (w := w) (t := t)).mpr hi⟩
  let hub (i j : Fin n) : (selected r w C : Set (Vertex n r w)) :=
    ⟨Sum.inr (i, j), selected_hub i j⟩
  have stepLane (i : Fin n) (hi : i ∈ C) (t u : Fin (w + r)) (h : stepOn w t u) :
      H.Adj (lane i hi t) (lane i hi u) := Or.inl ⟨rfl, h⟩
  have stepHub (i a b : Fin n) (hi : i ∈ C) (t : Fin (w + r))
      (ht : depth w t = r) (h : odd = true ∨ incident G i a b) :
      H.edist (lane i hi t) (hub a b) ≤ (1 : ℕ∞) :=
    close_edge (Or.inr (show H.Adj (lane i hi t) (hub a b) from ⟨ht, h⟩))
  have hubs (a b c d : Fin n) : H.edist (hub a b) (hub c d) ≤ 1 := by
    apply close_edge
    by_cases h : (a, b) = (c, d)
    · exact Or.inl (Subtype.ext (congrArg Sum.inr h))
    · exact Or.inr h
  have ascend (i : Fin n) (hi : i ∈ C) (t : Fin (w + r)) (d : ℕ)
      (hd : d + depth w t = r) :
      ∃ u : Fin (w + r), depth w u = r ∧ H.edist (lane i hi t) (lane i hi u) ≤ (d : ℕ∞) := by
    induction d generalizing t with
    | zero => exact ⟨t, by omega, by simp⟩
    | succ d ih =>
      let v : Fin (w + r) := ⟨w + depth w t, by omega⟩
      have hv : depth w v = depth w t + 1 := by
        change w + depth w t + 1 - w = depth w t + 1
        omega
      obtain ⟨u, hu, hdist⟩ := ih v (by omega)
      have htv := close_edge (Or.inr (stepLane i hi t v (Or.inl hv.symm)))
      exact ⟨u, hu, by simpa only [Nat.one_add] using close_add (p := 1) htv hdist⟩
  have roots (i j : Fin n) (hi : i ∈ C) (hj : j ∈ C) (t u : Fin (w + r))
      (ht : depth w t = r) (hu : depth w u = r) :
      H.edist (lane i hi t) (lane j hj u) ≤ (coreBound odd : ℕ∞) := by
    cases hp : odd with
    | false =>
      have h : incident G j i j := by
        by_cases h : i = j
        · exact Or.inl h.symm
        · exact Or.inr ⟨rfl, hC hi hj h⟩
      have htu : H.edist (hub i j) (lane j hj u) ≤ 1 := by
        rw [SimpleGraph.edist_comm]
        exact stepHub j i j hj u hu (Or.inr h)
      simpa only [coreBound, hp, Bool.false_eq_true, ite_false] using close_add (p := 1) (q := 1)
        (stepHub i i j hi t ht (Or.inr (Or.inl rfl))) htu
    | true =>
      simp only [coreBound, ite_true, Nat.cast_one]
      apply close_edge
      by_cases h : i = j
      · subst j
        have htu : t = u := Fin.ext (by
          unfold depth at ht hu
          have := hr hp
          omega)
        subst u
        exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hp, ht, hu, hC hi hj h⟩)
  have laneDist (i : Fin n) (hi : i ∈ C) (t : Fin (w + r)) :=
    ascend i hi t (r - depth w t) (by
      have := t.isLt
      unfold depth
      omega)
  have hubDist (i a b : Fin n) (hi : i ∈ C) (t : Fin (w + r)) :
      H.edist (lane i hi t) (hub a b) ≤ ((2 * r + coreBound odd : ℕ) : ℕ∞) := by
    obtain ⟨u, hu, htu⟩ := laneDist i hi t
    have h := close_add (q := 1)
      (close_add (q := 1) htu (stepHub i i i hi u hu (Or.inr (Or.inl rfl)))) (hubs i i a b)
    refine h.trans (by
      apply Nat.cast_le.mpr
      cases hp : odd
      · simp [coreBound]; omega
      · have := hr hp
        simp [coreBound]; omega)
  apply ediam_le_iff.mpr
  rintro ⟨⟨t, i⟩ | ⟨a, b⟩, ht⟩ ⟨⟨u, j⟩ | ⟨c, d⟩, hu⟩
  · have hi := selected_lane.mp ht
    have hj := selected_lane.mp hu
    obtain ⟨v, hv, htv⟩ := laneDist i hi t
    obtain ⟨z, hz, huz⟩ := laneDist j hj u
    change H.edist (lane i hi t) (lane j hj u) ≤ _
    have h := close_add (close_add htv (roots i j hi hj v z hv hz))
      (by rw [H.edist_comm]; exact huz)
    exact h.trans (Nat.cast_le.mpr (by omega))
  · exact hubDist i c d (selected_lane.mp ht) t
  · rw [H.edist_comm]
    exact hubDist j a b (selected_lane.mp hu) u
  · exact (hubs a b c d).trans (by
      change ((1 : ℕ) : ℕ∞) ≤ _
      apply Nat.cast_le.mpr
      cases odd <;> simp [coreBound])

private def copies (n r : ℕ) : ℕ := r * n + n * n + 1

private def terminalEmbedding (n r w : ℕ) : (Fin w × Fin n) ↪ Vertex n r w where
  toFun x := Sum.inl (Fin.castLE (Nat.le_add_right w r) x.1, x.2)
  inj' := by
    intro a b h
    obtain ⟨ht, hi⟩ := Prod.mk.inj (Sum.inl.inj h)
    have hv := congrArg (fun x : Fin (w + r) => x.val) ht
    exact Prod.ext (Fin.ext hv) hi

private def terminals {n : ℕ} (r w : ℕ) (C : Finset (Fin n)) : Finset (Vertex n r w) :=
  (Finset.univ.product C : Finset (Fin w × Fin n)).map (terminalEmbedding n r w)

open scoped Classical in
private theorem terminal_mem {n r w : ℕ} {C : Finset (Fin n)} (t : Fin (w + r)) (i : Fin n) :
    Sum.inl (t, i) ∈ terminals r w C ↔ t.val < w ∧ i ∈ C := by
  constructor
  · intro h
    obtain ⟨⟨u, j⟩, hj, he⟩ := Finset.mem_map.mp h
    change Sum.inl (Fin.castLE (Nat.le_add_right w r) u, j) = Sum.inl (t, i) at he
    obtain ⟨ht, hji⟩ := Prod.mk.inj (Sum.inl.inj he)
    have huv := congrArg (fun x : Fin (w + r) => x.val) ht
    change u.val = t.val at huv
    exact ⟨huv ▸ u.isLt, hji ▸ (Finset.mem_product.mp hj).2⟩
  · rintro ⟨ht, hi⟩
    exact Finset.mem_map.mpr ⟨(⟨t, ht⟩, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, hi⟩,
      rfl⟩

private theorem terminals_card {n : ℕ} (r w : ℕ) (C : Finset (Fin n)) :
    (terminals r w C).card = w * C.card := by
  simp [terminals]

open scoped Classical in
private theorem club_iff_clique {n r k : ℕ} {G : SimpleGraph (Fin n)} {odd : Bool}
    (hr : odd = true → 0 < r) :
    (∃ S : Finset (Vertex n r (copies n r)), k * copies n r ≤ S.card ∧
      ((clubGraph G odd r (copies n r)).induce (S : Set _)).ediam ≤
        ((2 * r + coreBound odd : ℕ) : ℕ∞)) ↔ ∃ C, G.IsNClique k C := by
  let w := copies n r
  constructor
  · rintro ⟨S, hS, hd⟩
    let C := Finset.univ.filter fun i : Fin n =>
      ∃ t : Fin (w + r), t.val < w ∧ Sum.inl (t, i) ∈ S
    have hC (i : Fin n) : i ∈ C ↔ ∃ t : Fin (w + r), t.val < w ∧ Sum.inl (t, i) ∈ S := by
      simp [C]
    have hcl : G.IsClique C := by
      intro i hi j hj hne
      obtain ⟨t, ht, hti⟩ := (hC i).mp hi
      obtain ⟨u, hu, huj⟩ := (hC j).mp hj
      exact terminals_compatible hd hne ht hu hti huj
    let T := terminals r w (Finset.univ : Finset (Fin n))
    have hs : S ⊆ terminals r w C ∪ (Finset.univ \ T) := by
      intro v hv
      rcases v with ⟨t, i⟩ | ⟨a, b⟩
      · by_cases ht : t.val < w
        · exact Finset.mem_union_left _ ((terminal_mem t i).mpr ⟨ht, (hC i).mpr ⟨t, ht, hv⟩⟩)
        · exact Finset.mem_union_right _ (by simp [T, terminal_mem, ht])
      · exact Finset.mem_union_right _ (by simp [T, terminals, terminalEmbedding])
    have hcap : (Finset.univ \ T).card = r * n + n * n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T)]
      simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        T, terminals_card, add_mul]
      omega
    have hcount := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    rw [terminals_card, hcap] at hcount
    have hk : k ≤ C.card := by
      by_contra! h
      have hmul := Nat.mul_le_mul_left w (show C.card + 1 ≤ k by omega)
      rw [Nat.mul_add, Nat.mul_one, mul_comm w k] at hmul
      change k * w ≤ S.card at hS
      have heq : w = r * n + n * n + 1 := rfl
      omega
    obtain ⟨D, hDC, hD⟩ := Finset.exists_subset_card_eq hk
    exact ⟨D, ⟨fun i hi j hj hne => hcl (hDC hi) (hDC hj) hne, hD⟩⟩
  · rintro ⟨C, hC⟩
    refine ⟨selected r w C, ?_, club_forward hr hC.isClique⟩
    have hsub : terminals r w C ⊆ selected r w C := by
      intro v hv
      rcases v with ⟨t, i⟩ | ⟨a, b⟩
      · exact selected_lane.mpr ((terminal_mem t i).mp hv).2
      · exact selected_hub a b
    simpa only [terminals_card, hC.card_eq, mul_comm w k] using Finset.card_le_card hsub

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polyDecode polyEncode polyFromRaw polySize)
open Computability (encodeNat decodeNat decode_encodeNat)

private abbrev Bits := List Bool

-- The iteration machine permits any polynomial bound on the intermediate encodings.
open Function Turing TM2Iteration TM2Composition in
private theorem polyIterate {α : Type} [BitstringEncoding α] {f : α → α}
    (hf : IsPolyTime f) (p : Polynomial ℕ)
    (hbound : ∀ a i, i ≤ (bitEncode a).length + 1 →
      (bitEncode (f^[i] a)).length ≤ p.eval (bitEncode a).length) :
    IsPolyTime (fun a => f^[(bitEncode a).length + 1] a) := by
  obtain ⟨m⟩ := hf
  refine ⟨{
    tm := iterTM m.tm (glue m m)
    inputAlphabet := m.inputAlphabet
    outputAlphabet := m.outputAlphabet
    time := Polynomial.C 4 * Polynomial.X + 2 + (Polynomial.X + 1) *
      (m.time.comp p + Polynomial.C 4 * p + 3)
    outputsFun := fun a => Classical.choice ?_ }⟩
  let x := inp m a
  let φ := glue m m
  have hx : x.length = (bitEncode a).length := by simp [x, inp, bitEncode]
  have read := cnt_loop φ x m.tm.initialState none (initList m.tm x).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at read
  simp only [List.append_nil] at read
  have restore := rst_loop φ x.reverse m.tm.initialState none (fun _ => []) x.reverse
  simp only [List.reverse_reverse, List.append_nil, update_nil_eq_initList]
    at restore
  obtain ⟨t, ht, done⟩ := run_loop m (p.eval (bitEncode a).length) (bitEncode a).length
    a x.reverse (by simpa using hx) (hbound a)
  refine ⟨⟨⟨t + (2 * x.reverse.length + 1) + (2 * x.length + 1), ?_⟩, ?_⟩⟩
  · change (flip bind (iterTM m.tm φ).step)^[_]
      (some (initList (iterTM m.tm φ) x)) =
      some (haltList (iterTM m.tm φ) (out m (f^[(bitEncode a).length + 1] a)))
    rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (prog m.tm φ)))^[_] _ = _
    erw [iterate_add_apply (flip bind (TM2.step (prog m.tm φ))),
      iterate_add_apply (flip bind (TM2.step (prog m.tm φ))), read, restore]
    exact done
  · have he : (BitstringEncoding.toEncoding.encode a).length = (bitEncode a).length := rfl
    simp only [List.length_reverse, hx, he, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp,
      Polynomial.eval_ofNat]
    change t ≤ _ at ht
    omega

private def enumerateStep (emit : Bits → Bits) (s : Bits × Bits × Bits) : Bits × Bits × Bits :=
  if s.1.isEmpty then s
  else (s.1.tail, s.2.1, emit (delimit s.1.tail ++ s.2.1) ++ s.2.2)

private theorem poly_enumStep {emit : Bits → Bits} (he : IsPolyTime emit) :
    IsPolyTime (enumerateStep emit) := by
  let dec : Bits → Bits := unframeBits
  let i := dec ∘ firstFrame
  let c := dec ∘ firstFrame ∘ afterFrame
  let a := dec ∘ afterFrame ∘ afterFrame
  let out (x : Bits) := if (i x).isEmpty then x else
    delimit (bitEncode (i x).tail) ++
      (delimit (bitEncode (c x)) ++ bitEncode (emit (delimit (i x).tail ++ c x) ++ a x))
  apply polyEncoded (f := out)
  · have hd : IsPolyTime dec := polyBlocks [] (fun b => [b]) (fun _ => [])
    have hi := polyFirstFrame.comp hd
    have hc := (polyAfterFrame.comp polyFirstFrame).comp hd
    have ha := (polyAfterFrame.comp polyAfterFrame).comp hd
    have ht := hi.comp polyTail
    have hout := polyAppend ((polyPack ht hc).comp he) ha
    exact polyIte (hi.comp polyIsEmpty)
      (show IsPolyTime (id : Bits → Bits) from ⟨Turing.idComputableInPolyTime bitEncode⟩)
      (polyPack (ht.comp polyEncode) (polyPack (hc.comp polyEncode) (hout.comp polyEncode)))
  · rintro ⟨i', c', a'⟩
    change out (delimit (bitEncode i') ++ (delimit (bitEncode c') ++ bitEncode a')) = _
    simp only [out, i, c, a, dec, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, enumerateStep]
    split <;> rfl

private theorem enum_length (i c a : Bits) :
    (bitEncode (i, c, a)).length = 6 * i.length + 6 * c.length + 3 * a.length + 2 := by
  change (delimit (bitEncode i) ++ (delimit (bitEncode c) ++ bitEncode a)).length = _
  simp only [List.length_append, length_delimit, length_bitEncode_bits]
  omega

private theorem poly_enumerate {g : Bits → Bits} (hg : IsPolyTime g)
    {emit : Bits → Bits} (he : IsPolyTime emit) :
    IsPolyTime fun c => (List.range (g c).length).flatMap fun i =>
      emit (delimit (List.replicate i false) ++ c) := by
  obtain ⟨q, hq⟩ := he.length_bound
  let step := enumerateStep emit
  have hiter : IsPolyTime fun s : Bits × Bits × Bits =>
      step^[(bitEncode s).length + 1] s := by
    apply polyIterate (poly_enumStep he)
      (Polynomial.X + Polynomial.C 3 * (Polynomial.X + 1) * q)
    rintro ⟨i, c, a⟩ j hj
    let m := (bitEncode (i, c, a)).length
    have hi (j : ℕ) : let s := step^[j] (i, c, a)
        s.1.length ≤ i.length ∧ s.2.1 = c ∧ s.2.2.length ≤ a.length + j * q.eval m := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨h₁, h₂, h₃⟩ := ih
        let s := step^[j] (i, c, a)
        change s.1.length ≤ i.length at h₁
        change s.2.1 = c at h₂
        change s.2.2.length ≤ a.length + j * q.eval m at h₃
        change (step s).1.length ≤ _ ∧ (step s).2.1 = _ ∧ (step s).2.2.length ≤ _
        simp only [step, enumerateStep]
        split
        · rw [Nat.succ_mul]
          exact ⟨h₁, h₂, by omega⟩
        · have hl : (delimit s.1.tail ++ s.2.1).length ≤ m := by
            simp only [m, enum_length, List.length_append, length_delimit, List.length_tail, h₂]
            omega
          have heval := (hq (delimit s.1.tail ++ s.2.1)).trans (TM2Composition.eval_mono q hl)
          simp only [List.length_append, Nat.succ_mul, List.length_tail]
          exact ⟨by omega, h₂, by omega⟩
    let z := step^[j] (i, c, a)
    obtain ⟨h₁, h₂, h₃⟩ := hi j
    change z.1.length ≤ i.length at h₁
    change z.2.1 = c at h₂
    change z.2.2.length ≤ a.length + j * q.eval m at h₃
    change j ≤ m + 1 at hj
    have h₄ := Nat.mul_le_mul_right (q.eval m) hj
    have hm : m = 6 * i.length + 6 * c.length + 3 * a.length + 2 := enum_length i c a
    change (bitEncode z).length ≤ _
    have hz : (bitEncode z).length = 6 * z.1.length + 6 * z.2.1.length +
        3 * z.2.2.length + 2 := enum_length z.1 z.2.1 z.2.2
    change (bitEncode z).length ≤
      (Polynomial.X + Polynomial.C 3 * (Polynomial.X + 1) * q).eval m
    rw [hz, h₂]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Nat.mul_assoc]
    omega
  have run (c acc : Bits) (n t : ℕ) (ht : n ≤ t) :
      step^[t] (List.replicate n false, c, acc) =
        ([], c, (List.range n).flatMap (fun i => emit (delimit (List.replicate i false) ++ c))
          ++ acc) := by
    induction n generalizing t acc with
    | zero =>
      simpa using Function.iterate_fixed (f := step) (by simp [step, enumerateStep]) t
    | succ n ih =>
      cases t with
      | zero => omega
      | succ t =>
        rw [Function.iterate_succ_apply]
        simp only [step, enumerateStep, List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true,
          ite_false, List.tail_cons]
        rw [ih _ _ (by omega), List.range_succ, List.flatMap_append]
        simp [List.append_assoc]
  let start (c : Bits) := (List.replicate (g c).length false, c, ([] : Bits))
  have hs : IsPolyTime start := by
    apply polyDecode
    have h := hg.comp (polySize Polynomial.X)
    simp only [Polynomial.eval_X] at h
    exact polyPack (h.comp polyEncode) (polyPack polyEncode (polyConst []))
  have hout : IsPolyTime (fun s : Bits × Bits × Bits => s.2.2) :=
    polyFromRaw ((polyAfterFrame.comp polyAfterFrame).comp
      (polyBlocks [] (fun b => [b]) (fun _ => []))) (fun ⟨i, c, a⟩ => by
        change unframeBits (afterFrame (afterFrame
          (delimit (bitEncode i) ++ (delimit (bitEncode c) ++ bitEncode a)))) = a
        simp [unframeBits_encode])
  convert (hs.comp hiter).comp hout using 2 with c
  have hle : (g c).length ≤ (bitEncode (start c)).length + 1 := by
    simp only [start, enum_length, List.length_replicate, List.length_nil]
    omega
  change _ = (step^[(bitEncode (start c)).length + 1]
    (List.replicate (g c).length false, c, [])).2.2
  rw [run c [] (g c).length ((bitEncode (start c)).length + 1) hle]
  simp

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest edgesOfBits)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

private abbrev Site := Bool × ℕ × ℕ

private def span (n r w : ℕ) (hub : Bool) : ℕ := if hub then n else w + r

private def number (n r w : ℕ) (v : Site) : ℕ :=
  ((if v.1 then w + r else 0) + v.2.1) * n + v.2.2

private def vertexEquiv (n r w : ℕ) : Vertex n r w ≃ Fin ((w + r) * n + n * n) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

private def site {n r w : ℕ} : Vertex n r w → Site
  | .inl (t, i) => (false, t, i)
  | .inr (i, j) => (true, i, j)

private theorem number_site {n r w : ℕ} (a : Vertex n r w) :
    number n r w (site a) = (vertexEquiv n r w a).val := by
  rcases a with ⟨t, i⟩ | ⟨a, b⟩
  · simp [number, site, vertexEquiv, finProdFinEquiv_apply_val, mul_comm, add_comm]
  · simp [number, site, vertexEquiv, finProdFinEquiv_apply_val]
    ring

private def endpoint (w r t : ℕ) : Bool := decide (r = 0 ∨ t + 1 = w + r)

private def up (w t u : ℕ) : Bool :=
  decide (t < w ∧ u = w ∨ w ≤ t ∧ t + 1 = u)

private def emitAdj (linked : ℕ → ℕ → Bool) (odd : Bool) (r w : ℕ) (a b : Site) : Bool :=
  match a, b with
  | (false, t, i), (false, u, j) =>
    (decide (i = j) && (up w t u || up w u t)) ||
      (odd && endpoint w r t && endpoint w r u && linked i j)
  | (false, t, i), (true, a, b) =>
    endpoint w r t && (odd || decide (i = a) || (decide (i = b) && linked a b))
  | (true, a, b), (false, t, i) =>
    endpoint w r t && (odd || decide (i = a) || (decide (i = b) && linked a b))
  | (true, _, _), (true, _, _) => true

private def sites (n r w : ℕ) : List Site :=
  [false, true].flatMap fun tag =>
    ((List.range (span n r w tag)).product (List.range n)).map (tag, ·)

private theorem sites_domain {n r w : ℕ} {v : Site} :
    v ∈ sites n r w ↔ v.2.1 < span n r w v.1 ∧ v.2.2 < n := by
  rcases v with ⟨tag, t, i⟩
  cases tag <;> simp [sites]

private theorem site_exists {n r w : ℕ} {v : Site} (hv : v ∈ sites n r w) :
    ∃ a : Vertex n r w, site a = v := by
  obtain ⟨ht, hi⟩ := sites_domain.mp hv
  rcases v with ⟨tag, t, i⟩
  cases tag with
  | false => exact ⟨.inl (⟨t, ht⟩, ⟨i, hi⟩), rfl⟩
  | true => exact ⟨.inr (⟨t, ht⟩, ⟨i, hi⟩), rfl⟩

private theorem sites_distinct (n r w : ℕ) : (sites n r w).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun tag _ => (List.nodup_range.product List.nodup_range).map
    (Prod.mk_right_injective tag), ?_⟩
  apply List.Pairwise.imp (R := (· ≠ ·)) _ (by decide)
  rintro a b hab v ha hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, _, hb⟩ := List.mem_map.mp hb
  exact hab (congrArg Prod.fst hb).symm

private theorem site_mem {n r w : ℕ} (a : Vertex n r w) : site a ∈ sites n r w := by
  apply sites_domain.mpr
  rcases a with ⟨t, i⟩ | ⟨i, j⟩
  · exact ⟨t.isLt, i.isLt⟩
  · exact ⟨i.isLt, j.isLt⟩

private def emitted (linked : ℕ → ℕ → Bool) (odd : Bool) (n r w : ℕ) : List (ℕ × ℕ) :=
  (((sites n r w).product (sites n r w)).filter fun (a, b) =>
    decide (number n r w a < number n r w b) && emitAdj linked odd r w a b).map
    (Prod.map (number n r w) (number n r w))

private theorem emitted_mem {n r w : ℕ} {odd : Bool} {linked : ℕ → ℕ → Bool}
    {u v : ℕ} : (u, v) ∈ emitted linked odd n r w ↔
      ∃ a b : Vertex n r w, (vertexEquiv n r w a).val = u ∧
        (vertexEquiv n r w b).val = v ∧ u < v ∧ emitAdj linked odd r w (site a) (site b) := by
  rw [emitted, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hm, heq⟩
    obtain ⟨hm, he⟩ := List.mem_filter.mp hm
    obtain ⟨ha, hb⟩ := List.mem_product.mp hm
    obtain ⟨a, rfl⟩ := site_exists ha
    obtain ⟨b, rfl⟩ := site_exists hb
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq
    simp only [Bool.and_eq_true, decide_eq_true_eq, h₁, h₂] at he
    exact ⟨a, b, (number_site a).symm.trans h₁, (number_site b).symm.trans h₂, he⟩
  · rintro ⟨a, b, rfl, rfl, hlt, he⟩
    refine ⟨(site a, site b), List.mem_filter.mpr ⟨List.mem_product.mpr
      ⟨site_mem a, site_mem b⟩, ?_⟩, Prod.ext (number_site a) (number_site b)⟩
    simp [number_site, hlt, he]

private theorem emitted_wf (linked : ℕ → ℕ → Bool) (odd : Bool) (n r w k : ℕ)
    (hk : 0 < k) : WellFormed ((w + r) * n + n * n, emitted linked odd n r w, k) := by
  refine ⟨⟨?_, ?_⟩, hk⟩
  · unfold emitted
    apply List.Nodup.map_on (f := Prod.map (number n r w) (number n r w)) _
      (((sites_distinct n r w).product (sites_distinct n r w)).filter _)
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
    obtain ⟨ha, hb⟩ := List.mem_product.mp (List.mem_filter.mp hab).1
    obtain ⟨hc, hd⟩ := List.mem_product.mp (List.mem_filter.mp hcd).1
    obtain ⟨a, rfl⟩ := site_exists ha
    obtain ⟨b, rfl⟩ := site_exists hb
    obtain ⟨c, rfl⟩ := site_exists hc
    obtain ⟨d, rfl⟩ := site_exists hd
    obtain ⟨hac, hbd⟩ := Prod.mk.inj he
    rw [number_site, number_site] at hac hbd
    rw [(vertexEquiv n r w).injective (Fin.ext hac),
      (vertexEquiv n r w).injective (Fin.ext hbd)]
  · rintro ⟨u, v⟩ h
    obtain ⟨a, b, rfl, rfl, hlt, _⟩ := emitted_mem.mp h
    exact ⟨(vertexEquiv n r w a).isLt, (vertexEquiv n r w b).isLt, hlt.ne,
      fun hr => by
        obtain ⟨_, _, _, _, hrev, _⟩ := emitted_mem.mp hr
        exact hlt.asymm hrev⟩

private theorem emit_agrees {n r w : ℕ} {G : SimpleGraph (Fin n)} {linked : ℕ → ℕ → Bool}
    (hl : ∀ i j : Fin n, linked i j = true ↔ G.Adj i j)
    (odd : Bool) (a b : Vertex n r w) (hne : a ≠ b) :
    emitAdj linked odd r w (site a) (site b) = true ↔ (clubGraph G odd r w).Adj a b := by
  have top (t : Fin (w + r)) : endpoint w r t = true ↔ depth w t = r := by
    have := t.isLt
    simp [endpoint, depth]
    omega
  have step (t u : ℕ) : (up w t u || up w u t) = true ↔ stepOn w t u := by
    simp [up, stepOn, depth]
    omega
  rcases a with ⟨t, i⟩ | ⟨a₁, a₂⟩ <;> rcases b with ⟨u, j⟩ | ⟨b₁, b₂⟩
  · change (_ || _) = true ↔ (_ ∧ _) ∨ (_ ∧ _ ∧ _ ∧ _)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Fin.val_inj,
      step, top, hl, and_assoc]
  · change (_ && _) = true ↔ _ ∧ (_ ∨ incident G i b₁ b₂)
    simp [top, hl, incident, or_assoc, Fin.val_inj]
  · change (_ && _) = true ↔ _ ∧ (_ ∨ incident G j a₁ a₂)
    simp [top, hl, incident, or_assoc, Fin.val_inj]
  · change true = true ↔ (a₁, a₂) ≠ (b₁, b₂)
    exact ⟨fun _ h => hne (congrArg Sum.inr h), fun _ => rfl⟩

private def encoded_iso {n r w k : ℕ} {G : SimpleGraph (Fin n)} {linked : ℕ → ℕ → Bool}
    (hl : ∀ i j : Fin n, linked i j = true ↔ G.Adj i j) (odd : Bool) :
    clubGraph G odd r w ≃g Graph ((w + r) * n + n * n, emitted linked odd n r w, k) where
  toEquiv := vertexEquiv n r w
  map_rel_iff' := by
    intro a b
    let e := vertexEquiv n r w
    change (edgeGraph _ _).Adj (e a) (e b) ↔ _
    rw [edgeGraph, fromRel_adj]
    have mem (a b : Vertex n r w) :
        ((e a).val, (e b).val) ∈ emitted linked odd n r w ↔
          (e a).val < (e b).val ∧ emitAdj linked odd r w (site a) (site b) := by
      rw [emitted_mem]
      constructor
      · rintro ⟨u, v, hu, hv, h, he⟩
        rw [e.injective (Fin.ext hu), e.injective (Fin.ext hv)] at he
        exact ⟨h, he⟩
      · exact fun h => ⟨a, b, rfl, rfl, h⟩
    rw [mem, mem]
    by_cases h : a = b
    · subst b
      simp
    · rw [emit_agrees hl odd a b h, emit_agrees hl odd b a (Ne.symm h), adj_comm (u := b)]
      have he : e a ≠ e b := e.injective.ne h
      have hlt : (e a).val < (e b).val ∨ (e b).val < (e a).val := lt_or_gt_of_ne
        (fun hab => he (Fin.ext hab))
      tauto

private theorem induced_club_transport {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k s : ℕ) :
    (∃ S : Finset V, k ≤ S.card ∧ (G.induce (S : Set V)).ediam ≤ (s : ℕ∞)) ↔
    (∃ S : Finset W, k ≤ S.card ∧ (H.induce (S : Set W)).ediam ≤ (s : ℕ∞)) := by
  have move {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
      (e : G ≃g H) (S : Finset V) (hS : k ≤ S.card)
      (hd : (G.induce (S : Set V)).ediam ≤ (s : ℕ∞)) :
      ∃ T : Finset W, k ≤ T.card ∧ (H.induce (T : Set W)).ediam ≤ (s : ℕ∞) := by
    let T := S.map e.toEquiv.toEmbedding
    have hm (a : T) : e.symm a.val ∈ S := by
      obtain ⟨u, hu, h⟩ := Finset.mem_map.mp a.property
      change e u = a.val at h
      rwa [← h, e.symm_apply_apply]
    let f : G.induce (S : Set V) →g H.induce (T : Set W) :=
      ⟨fun u => ⟨e u.val, Finset.mem_map.mpr ⟨u, u.property, rfl⟩⟩,
        fun h => e.map_rel_iff.mpr h⟩
    refine ⟨T, by simpa [T] using hS, ediam_le_iff.mpr fun a b => ?_⟩
    obtain ⟨p, hp⟩ := short_walk ((ediam_le_iff.mp hd) ⟨e.symm a.val, hm a⟩
      ⟨e.symm b.val, hm b⟩)
    have ha : f ⟨e.symm a.val, hm a⟩ = a := Subtype.ext (e.apply_symm_apply _)
    have hb : f ⟨e.symm b.val, hm b⟩ = b := Subtype.ext (e.apply_symm_apply _)
    rw [← ha, ← hb]
    exact (edist_le (p.map f)).trans (by simpa using hp)
  exact ⟨fun ⟨S, hS, hd⟩ => move e S hS hd, fun ⟨S, hS, hd⟩ => move e.symm S hS hd⟩

private abbrev PolyNat (f : Bits → ℕ) := IsPolyTime (fun s => encodeNat (f s))

open GraphColoring.Hardness GraphColoring.Transducer in
private theorem count_bits : PolyNat List.length := by
  have h := ((polySize Polynomial.X).comp
    (polyScan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) ()))
  have hrepl (x : Bits) : scan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) ()
      (List.replicate x.length false) = List.replicate x.length true := by
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, List.replicate_succ, ih]
  have hcode : IsPolyTime fun s : Bits => encodeE s.length [] := by
    simpa only [Function.comp_apply, Polynomial.eval_X, hrepl, encodeE,
      List.flatMap_nil, List.cons_append, List.nil_append] using
      polyAppend h (polyConst [false])
  convert ((hcode.comp isPolyTime_convF).comp polyFirstFrame) using 2 with s
  rw [Function.comp_apply, Function.comp_apply, convF_encodeE]
  change _ = firstFrame (delimit (encodeNat (s.length + 3 * ([] : List (ℕ × ℕ)).length)) ++ _)
  simp

private theorem PolyNat.const (a : ℕ) : PolyNat (fun _ => a) :=
  polyConst (encodeNat a)

private theorem PolyNat.add {a b : Bits → ℕ} (ha : PolyNat a) (hb : PolyNat b) :
    PolyNat (fun s => a s + b s) := by
  simpa only [decode_encodeNat] using polyEncodeAdd ha hb

private theorem PolyNat.mul {a b : Bits → ℕ} (ha : PolyNat a) (hb : PolyNat b) :
    PolyNat (fun s => a s * b s) := by
  simpa only [decode_encodeNat] using polyEncodeMul ha hb

private theorem PolyNat.eq {a b : Bits → ℕ} (ha : PolyNat a) (hb : PolyNat b) :
    IsPolyTime (fun s => decide (a s = b s)) := by
  simpa only [decode_encodeNat] using polyNatEq ha hb

private theorem PolyNat.lt {a b : Bits → ℕ} (ha : PolyNat a) (hb : PolyNat b) :
    IsPolyTime (fun s => decide (a s < b s)) := by
  simpa only [decode_encodeNat] using polyNatLt ha hb

private theorem PolyNat.le {a b : Bits → ℕ} (ha : PolyNat a) (hb : PolyNat b) :
    IsPolyTime (fun s => decide (a s ≤ b s)) := by
  convert polyNotB (hb.lt ha) using 2 with s
  by_cases h : b s < a s <;> simp [h, not_le.mpr, le_of_not_gt]

private theorem polyBool (b : Bool) : IsPolyTime (fun _ : Bits => b) :=
  polyHead (polyConst [b])

private def compareEndpoints (a b : Bits) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

private def oriented (es : Bits) (i j : ℕ) : Bool :=
  anyF compareEndpoints (delimit (encodeNat i) ++ encodeNat j) es

private def linkedBy (es : Bits) (i j : ℕ) : Bool :=
  !decide (i = j) && (oriented es i j || oriented es j i)

private theorem oriented_spec (es : List (ℕ × ℕ)) (i j : ℕ) :
    oriented (bitEncode es) i j = true ↔ (i, j) ∈ es := by
  unfold oriented
  rw [anyF_decode (Q := fun e => decide (i = e.1 ∧ j = e.2)) (bitDecode_bitEncode es)]
  · simp
  intro data e he
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  change some (decodeNat (firstFrame data)) = some e.1 at h₁
  change some (decodeNat (afterFrame data)) = some e.2 at h₂
  simp [compareEndpoints, decode_encodeNat, Option.some.inj h₁, Option.some.inj h₂]

private theorem poly_linked {es : Bits → Bits} {i j : Bits → ℕ}
    (he : IsPolyTime es) (hi : PolyNat i) (hj : PolyNat j) :
    IsPolyTime (fun s => linkedBy (es s) (i s) (j s)) := by
  have hp : IsPolyTime (fun s => compareEndpoints (firstFrame s) (afterFrame s)) :=
    IsPolyTime.combine Bool.and
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
  have d {a b : Bits → ℕ} (ha : PolyNat a) (hb : PolyNat b) :
      IsPolyTime (fun s => oriented (es s) (a s) (b s)) :=
    polyAnyF hp (polyPack ha hb) he
  exact IsPolyTime.combine Bool.and (polyNotB (hi.eq hj)) (IsPolyTime.combine Bool.or
    (d hi hj) (d hj hi))

private theorem linked_spec {n : ℕ} (es : List (ℕ × ℕ)) (i j : Fin n) :
    linkedBy (bitEncode es) i j = true ↔ (edgeGraph n es).Adj i j := by
  rw [edgeGraph, fromRel_adj]
  simp [linkedBy, oriented_spec, Fin.val_inj]

private theorem poly_siteEdge {n t i u j w : Bits → ℕ} {es : Bits → Bits}
    (hn : PolyNat n) (hw : PolyNat w) (ht : PolyNat t) (hi : PolyNat i)
    (hu : PolyNat u) (hj : PolyNat j) (he : IsPolyTime es) (odd a b : Bool) (r : ℕ) :
    IsPolyTime (fun s =>
      let l := number (n s) r (w s) (a, t s, i s)
      let m := number (n s) r (w s) (b, u s, j s)
      if decide (l < m) && emitAdj (linkedBy (es s)) odd r (w s) (a, t s, i s) (b, u s, j s)
      then delimit (delimit (encodeNat l) ++ encodeNat m) else []) := by
  let and := @IsPolyTime.combine Bool.and
  let or := @IsPolyTime.combine Bool.or
  have bound := hw.add (PolyNat.const r)
  have root {z : Bits → ℕ} (hz : PolyNat z) :
      IsPolyTime (fun s => endpoint (w s) r (z s)) := by
    simpa only [endpoint, Bool.decide_or] using or (polyBool (decide (r = 0)))
      ((hz.add (PolyNat.const 1)).eq bound)
  have next {v z : Bits → ℕ} (hv : PolyNat v) (hz : PolyNat z) :
      IsPolyTime (fun s => up (w s) (v s) (z s)) := by
    simpa only [up, Bool.decide_or, Bool.decide_and] using or (and (hv.lt hw) (hz.eq hw))
      (and (hw.le hv) ((hv.add (PolyNat.const 1)).eq hz))
  have edge {v x z : Bits → ℕ} (hv : PolyNat v) (hx : PolyNat x) (hz : PolyNat z) :
      IsPolyTime (fun s => odd || decide (v s = x s) ||
        (decide (v s = z s) && linkedBy (es s) (x s) (z s))) :=
    or (or (polyBool odd) (hv.eq hx)) (and (hv.eq hz) (poly_linked he hx hz))
  have ha : IsPolyTime (fun s => emitAdj (linkedBy (es s)) odd r (w s)
      (a, t s, i s) (b, u s, j s)) := by
    cases a <;> cases b
    · exact or (and (hi.eq hj) (or (next ht hu) (next hu ht)))
        (and (and (and (polyBool odd) (root ht)) (root hu)) (poly_linked he hi hj))
    · exact and (root ht) (edge hi hu hj)
    · exact and (root hu) (edge hj ht hi)
    · exact polyBool true
  have label (tag : Bool) {v x : Bits → ℕ} (hv : PolyNat v) (hx : PolyNat x) :
      PolyNat (fun s => number (n s) r (w s) (tag, v s, x s)) := by
    cases tag
    · simpa [number] using (hv.mul hn).add hx
    · exact ((bound.add hv).mul hn).add hx
  have h₁ := label a ht hi
  have h₂ := label b hu hj
  exact polyIte (and (h₁.lt h₂) ha) ((polyPack h₁ h₂).comp polyDelimit) (polyConst [])

private def word (n r w : ℕ) (es : Bits) (odd : Bool) (a b : Site) : Bits :=
  if decide (number n r w a < number n r w b) && emitAdj (linkedBy es) odd r w a b
  then delimit (delimit (encodeNat (number n r w a)) ++ encodeNat (number n r w b)) else []

private theorem emitted_bits (n r w : ℕ) (es : Bits) (odd : Bool) :
    bitEncode (emitted (linkedBy es) odd n r w) =
      [false, true].flatMap fun a =>
        (List.range (span n r w a)).flatMap fun t => (List.range n).flatMap fun i =>
          [false, true].flatMap fun b =>
            (List.range (span n r w b)).flatMap fun u => (List.range n).flatMap fun j =>
              word n r w es odd (a, t, i) (b, u, j) := by
  unfold emitted
  rw [DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]
  let p := fun (ab : Site × Site) => decide (number n r w ab.1 < number n r w ab.2) &&
    emitAdj (linkedBy es) odd r w ab.1 ab.2
  let f := fun (ab : Site × Site) => delimit (bitEncode
    (number n r w ab.1, number n r w ab.2))
  have hf (xs : List (Site × Site)) :
      (xs.filter p).flatMap f = xs.flatMap (fun ab => word n r w es odd ab.1 ab.2) := by
    induction xs with
    | nil => rfl
    | cons ab xs ih =>
      have hw : word n r w es odd ab.1 ab.2 = if p ab then f ab else [] := rfl
      rw [List.flatMap_cons, hw]
      cases h : p ab <;> simp [h, ih]
  change (((sites n r w).product (sites n r w)).filter p).flatMap f = _
  rw [hf]
  simp only [sites, List.product, List.flatMap_assoc, List.flatMap_map]

private theorem span_poly (r : ℕ) (b : Bool) :
    ∃ p : Polynomial ℕ, ∀ n, p.eval n = span n r (copies n r) b := by
  cases b
  · refine ⟨Polynomial.C r * Polynomial.X + Polynomial.X * Polynomial.X +
      Polynomial.C (1 + r), ?_⟩
    intro n
    simp [span, copies]
    omega
  · exact ⟨Polynomial.X, by simp [span]⟩

private theorem poly_edges {g es : Bits → Bits} (hg : IsPolyTime g) (he : IsPolyTime es)
    (odd : Bool) (r : ℕ) :
    IsPolyTime fun x => bitEncode
      (emitted (linkedBy (es x)) odd (g x).length r (copies (g x).length r)) := by
  simp only [emitted_bits]
  have tags {f : Bool → Bits → Bits} (h : ∀ b, IsPolyTime (f b)) :
      IsPolyTime (fun x => [false, true].flatMap fun b => f b x) := by
    simpa using polyAppend (h false) (h true)
  have loop {m : Bits → ℕ} {g : Bits → Bits} (hg : IsPolyTime g) (hm : ∀ s, (g s).length = m s)
      {f : Bits → ℕ → Bits}
      (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
      IsPolyTime fun s => (List.range (m s)).flatMap (f s) := by
    convert poly_enumerate (emit := fun s => f (afterFrame s) (firstFrame s).length) hg hf
      using 2 with s
    simp [hm]
  have spanLoop' {g : Bits → Bits} (hg : IsPolyTime g) (b : Bool)
      {f : Bits → ℕ → Bits} (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
      IsPolyTime fun s => (List.range (span (g s).length r (copies (g s).length r) b)).flatMap
        (f s) := by
    obtain ⟨p, hp⟩ := span_poly r b
    apply loop (hg.comp (polySize p)) (fun s => by simp [hp]) hf
  apply tags
  intro a
  apply spanLoop' hg a
  apply loop (polyAfterFrame.comp hg) (fun _ => rfl)
  apply tags
  intro b
  apply spanLoop' ((polyAfterFrame.comp polyAfterFrame).comp hg) b
  apply loop ((polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)).comp hg) (fun _ => rfl)
  let rest := polyAfterFrame
  have idx := polyFirstFrame.comp count_bits
  have hn : PolyNat (fun x => (g (afterFrame (afterFrame (afterFrame (afterFrame x))))).length) :=
    ((rest.comp (rest.comp (rest.comp rest))).comp hg).comp count_bits
  have hes := (rest.comp (rest.comp (rest.comp rest))).comp he
  have hw : PolyNat (fun x => copies (List.length
      (g (afterFrame (afterFrame (afterFrame (afterFrame x)))))) r) :=
    (((PolyNat.const r).mul hn).add (hn.mul hn)).add (PolyNat.const 1)
  simpa only [Function.comp_apply, word, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate, BinaryNatEncoding.bitEncode_nat] using
    poly_siteEdge hn hw ((rest.comp (rest.comp rest)).comp idx) ((rest.comp rest).comp idx)
      (rest.comp idx) idx hes odd a b r

-- The unary CLIQUE headers give polynomial bounds for both outer enumeration ranges.
private def frameHeader : Bits → Bits :=
  scan (fun active b => if active then
    (if b then (true, [true, false]) else (false, [false]))
    else (false, [b])) (fun active => if active then [false] else []) true

private theorem frameHeader_spec (n : ℕ) (x : Bits) :
    frameHeader (List.replicate n true ++ false :: x) =
      delimit (List.replicate n false) ++ x := by
  induction n with
  | zero =>
    have h (x : Bits) :
        scan (fun active b => if active then
          (if b then (true, [true, false]) else (false, [false]))
          else (false, [b])) (fun active => if active then [false] else []) false x = x := by
      induction x with
      | nil => rfl
      | cons b x ih => simp [scan, ih]
    simpa [frameHeader, scan, delimit] using congrArg (false :: ·) (h x)
  | succ n ih =>
    simpa only [List.replicate_succ, List.cons_append, delimit, frameHeader, scan, ite_true,
      List.nil_append] using congrArg ([true, false] ++ ·) ih

private def cliqueSize (x : Bits) := (firstFrame (frameHeader x)).length

private def sourceRange (x : Bits) := firstFrame (frameHeader (afterFrame (frameHeader x)))

private def sourceEdges (x : Bits) := firstFrame (afterFrame (cliqueToDensest x))

private def yesClub : SClubInstance := (1, [], 1)

private def convert (odd : Bool) (r : ℕ) (x : Bits) : Bits :=
  let n := (sourceRange x).length
  let k := cliqueSize x
  let w := copies n r
  if k = 0 then bitEncode yesClub
  else bitEncode (((w + r) * n + n * n,
    emitted (linkedBy (sourceEdges x)) odd n r w, k * w) : SClubInstance)

private theorem poly_convert (odd : Bool) (r : ℕ) : IsPolyTime (convert odd r) := by
  have hf : IsPolyTime frameHeader := polyScan _ _ _
  have hk : PolyNat cliqueSize := (hf.comp polyFirstFrame).comp count_bits
  have hg : IsPolyTime sourceRange :=
    (((hf.comp polyAfterFrame).comp hf).comp polyFirstFrame)
  have hn : PolyNat (fun x => (sourceRange x).length) := hg.comp count_bits
  have he : IsPolyTime sourceEdges :=
    (isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame
  have hw : PolyNat (fun x => copies (sourceRange x).length r) :=
    (((PolyNat.const r).mul hn).add (hn.mul hn)).add (PolyNat.const 1)
  have hv := (((hw.add (PolyNat.const r)).mul hn).add (hn.mul hn))
  convert polyIte (hk.eq (PolyNat.const 0)) (polyConst (bitEncode yesClub))
    (polyPack hv (polyPack (poly_edges hg he odd r) (hk.mul hw))) using 2 with x
  by_cases h : cliqueSize x = 0 <;> simp only [convert, decide_eq_true_eq, h, ↓reduceIte]
  rfl

private theorem input_graph (n : ℕ) (bs : Bits) (hb : bs.length = (pairs n).length) :
    edgeGraph n (edgesOfBits n bs) = toGraph n bs := by
  have hmem {i j : ℕ} (hij : i < j) (hj : j < n) :
      (i, j) ∈ edgesOfBits n bs ↔ adjBits n bs i j = true := by
    let zs := (pairs n).zip bs
    have hn : (zs.map Prod.fst).Nodup := by
      rw [List.map_fst_zip hb.ge]
      exact pairs_nodup n
    have hx : (i, j) ∈ zs.map Prod.fst := by
      rw [List.map_fst_zip hb.ge]
      exact mem_pairs.mpr ⟨hij, hj⟩
    obtain ⟨⟨e, b⟩, he, rfl⟩ := List.mem_map.mp hx
    have hl := KGVerify.lookup_of_mem hn he
    have ha : adjBits n bs i j = b := by
      rw [adjBits, min_eq_left hij.le, max_eq_right hij.le]
      exact congrArg (·.getD false) hl
    rw [ha]
    change (i, j) ∈ Cslib.Complexity.DensestKSubgraph.Internal.markedEdges (pairs n) bs ↔ _
    simp only [Cslib.Complexity.DensestKSubgraph.Internal.markedEdges, List.mem_filterMap]
    constructor
    · rintro ⟨⟨e, bb⟩, h, hh⟩
      cases bb with
      | false => cases hh
      | true =>
        cases hh
        exact Option.some.inj (hl.symm.trans (KGVerify.lookup_of_mem hn h))
    · rintro rfl
      exact ⟨((i, j), true), he, rfl⟩
  have increasing {i j : ℕ} (h : (i, j) ∈ edgesOfBits n bs) : i < j := by
    simp only [edgesOfBits, Cslib.Complexity.DensestKSubgraph.Internal.markedEdges,
      List.mem_filterMap] at h
    obtain ⟨⟨e, b⟩, he, h⟩ := h
    cases b with
    | false => cases h
    | true =>
      cases h
      exact (mem_pairs.mp (List.of_mem_zip he).1).1
  ext i j
  rw [edgeGraph, fromRel_adj]
  change _ ↔ i ≠ j ∧ adjBits n bs i j = true
  apply and_congr_right
  intro h
  rcases lt_or_gt_of_ne (fun h' => h (Fin.ext h')) with hij | hji
  · rw [hmem hij j.isLt, or_iff_left (fun hm => hij.asymm (increasing hm))]
  · rw [hmem hji i.isLt, adjBits_comm, or_iff_right (fun hm => hji.asymm (increasing hm))]

private theorem yesClub_accepts (s : ℕ) : sClubDec s (bitEncode yesClub) = true := by
  have hw : WellFormed yesClub := by unfold WellFormed yesClub; simp
  have hf : SClubFeasible s yesClub := by
    refine ⟨Finset.univ, by change 1 ≤ (Finset.univ : Finset (Fin 1)).card; simp, ?_⟩
    let instClubSubsingleton :
        Subsingleton ((Finset.univ : Finset (Fin yesClub.1)) : Set (Fin yesClub.1)) :=
      inferInstanceAs (Subsingleton ((Finset.univ : Finset (Fin 1)) : Set (Fin 1)))
    rw [ediam_eq_zero_of_subsingleton]
    exact bot_le
  simp [sClubDec, hw, hf]

private theorem convert_spec (odd : Bool) (r : ℕ) (hr : odd = true → 0 < r)
    (k n : ℕ) (bs : Bits) (hb : bs.length = (pairs n).length) :
    cliqueDec (encodeKG k n bs) =
      sClubDec (2 * r + coreBound odd) (convert odd r (encodeKG k n bs)) := by
  have hk : cliqueSize (encodeKG k n bs) = k := by
    simp [cliqueSize, encodeKG, frameHeader_spec]
  have hn : (sourceRange (encodeKG k n bs)).length = n := by
    simp [sourceRange, encodeKG, frameHeader_spec]
  have he : sourceEdges (encodeKG k n bs) = bitEncode (edgesOfBits n bs) := by
    simp only [sourceEdges, cliqueToDensest, decodeKG_encodeKG, hb, ite_true]
    change firstFrame (afterFrame (delimit (bitEncode n) ++
      (delimit (bitEncode (edgesOfBits n bs)) ++ bitEncode (k, k.choose 2)))) = _
    simp
  simp only [convert, hk, hn, he]
  by_cases h : k = 0
  · subst k
    rw [ite_eq_left rfl, yesClub_accepts]
    exact kgDec_encodeKG_eq_true.mpr ⟨hb, ∅, by simp [isNClique_iff]⟩
  · rw [ite_eq_right h]
    let w := copies n r
    have hw : 0 < w := by simp [w, copies]
    let linked := linkedBy (bitEncode (edgesOfBits n bs))
    have hl (i j : Fin n) : linked i j = true ↔ (toGraph n bs).Adj i j := by
      rw [← input_graph n bs hb]
      exact linked_spec _ i j
    apply Bool.eq_iff_iff.mpr
    rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb]
    simp only [sClubDec, bitDecode_bitEncode, decide_eq_true_eq]
    rw [and_iff_right (emitted_wf linked odd n r w (k * w) (Nat.mul_pos (Nat.pos_of_ne_zero h) hw))]
    exact (club_iff_clique hr).symm.trans
      (induced_club_transport (encoded_iso hl odd) (k * w) (2 * r + coreBound odd))

/-- **SAT reduces to s-CLUB for every fixed `s ≥ 2`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Balasundaram, Butenko and Trukhanov (2005); Hartung,
Komusiewicz and Nichterlein (2013), Section 1. -/
public theorem satDec_polyManyOneRed_sClub (s : ℕ) (hs : 2 ≤ s) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (sClubDec s)
    := by
  let odd : Bool := decide (s % 2 = 1)
  let r : ℕ := (s - coreBound odd) / 2
  have h : 2 * r + coreBound odd = s := by
    by_cases hodd : s % 2 = 1 <;> simp [r, odd, coreBound, hodd] <;> omega
  have hr : odd = true → 0 < r := by
    intro ho
    have hc : coreBound odd = 1 := by simp [coreBound, ho]
    omega
  rw [← h]
  refine ⟨convert odd r ∘ reduceClique, isPolyTime_reduceClique.comp (poly_convert odd r),
    fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact convert_spec odd r hr 1 0 [] rfl
  | some φ =>
    exact convert_spec odd r hr φ.length (occs φ).length (cliqueBits φ) (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.SClub
