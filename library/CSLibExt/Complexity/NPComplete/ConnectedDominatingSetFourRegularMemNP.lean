/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetFourRegularDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Data.Finset.Sort

/-!
# CONNECTED DOMINATING SET on 4-regular graphs belongs to NP

A certificate gives a root, a list of selected vertices with depth labels, and a sorted
adjacency table. Each non-root selection needs a selected neighbor of smaller depth. Distances
in the induced subgraph supply such labels, but the verifier requires only strict descent.
The verifier checks the table against the input in both directions and checks domination row by
row. It never loops up to the binary vertex count: the table supplies the loop bounds. On a
yes-instance every vertex is an endpoint, so even the whole table has polynomial size.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetFourRegular

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open ConnectedDominatingSet (ConnectedDominatingSetInstance ConnectedDominatingSetFeasible Graph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Rows := List (ℕ × List ℕ)
private abbrev Cert := ℕ × Pairs × Rows
private abbrev Bits := List Bool

private def linked (E : Pairs) (u v : ℕ) : Prop :=
  u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)

private theorem adj {i : ConnectedDominatingSetInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ linked i.2.1 u v := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, linked, Fin.ext_iff]

private def ordered (n : ℕ) (xs : List ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, x < n

private def rowOK (n : ℕ) (E D : Pairs) (R : Rows) (a : ℕ × List ℕ) : Prop :=
  a.2.length = 4 ∧ ordered n a.2 ∧
  (∀ b ∈ R, b.1 ∈ a.2 ↔ linked E a.1 b.1) ∧
  ∃ p ∈ D, p.1 = a.1 ∨ linked E p.1 a.1

private def valid (n : ℕ) (E : Pairs) (K r : ℕ) (D : Pairs) (R : Rows) : Prop :=
  ConnectedDominatingSet.WellFormed (n, E, K) ∧ 0 < K ∧ K ≤ n ∧
  R.length = n ∧ ordered n (R.map Prod.fst) ∧ (∀ a ∈ R, rowOK n E D R a) ∧
  D.length ≤ K ∧ (∃ p ∈ D, p.1 = r) ∧
  ∀ p ∈ D, p.1 < n ∧ (p.1 = r ∨ ∃ q ∈ D, q.2 < p.2 ∧ linked E p.1 q.1)

/-! ### Recovering a connected dominating set -/

private theorem covers {n : ℕ} {R : Rows} (hl : R.length = n)
    (ho : ordered n (R.map Prod.fst)) (v : Fin n) : ∃ a ∈ R, a.1 = v.val := by
  have he : (R.map Prod.fst).toFinset = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun x hx => Finset.mem_range.mpr (ho.2 x (List.mem_toFinset.mp hx))
    · rw [List.toFinset_card_of_nodup ho.1.nodup, List.length_map, hl, Finset.card_range]
  exact List.mem_map.mp (List.mem_toFinset.mp (he.symm ▸ Finset.mem_range.mpr v.isLt))

private theorem sound {n K r : ℕ} {E D : Pairs} {R : Rows} (h : valid n E K r D R) :
    WellFormed (n, E, K) ∧ ConnectedDominatingSetFeasible (n, E, K) := by
  classical
  obtain ⟨hw, hk, hkn, hl, ho, rows, hd, ⟨p₀, hp₀, rfl⟩, tree⟩ := h
  let G : SimpleGraph (Fin n) := Graph (n, E, K)
  have ha : ∀ u v : Fin n, G.Adj u v ↔ linked E u v := fun _ _ => adj (i := (n, E, K))
  have hreg : G.IsRegularOfDegree 4 := by
    intro v
    obtain ⟨a, hmem, hv⟩ := covers hl ho v
    obtain ⟨h4, hs, hex, -⟩ := rows a hmem
    have he : (G.neighborFinset v).image Fin.val = a.2.toFinset := by
      ext x
      rw [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨b, hb, hbu⟩ := covers hl ho u
        rw [SimpleGraph.mem_neighborFinset, ha] at hu
        simpa only [hbu, hv] using (hex b hb).mpr (by rwa [hbu, hv])
      · intro hx
        let u : Fin n := ⟨x, hs.2 _ hx⟩
        obtain ⟨b, hb, hbu⟩ := covers hl ho u
        refine ⟨u, (G.mem_neighborFinset v u).mpr ((ha v u).mpr ?_), rfl⟩
        simpa only [hv, hbu] using (hex b hb).mp (by rw [hbu]; exact hx)
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective _ Fin.val_injective, he,
      List.toFinset_card_of_nodup hs.1.nodup, h4]
  let S := Finset.univ.filter fun v : Fin n => ∃ p ∈ D, p.1 = v.val
  have mem (v : Fin n) : v ∈ S ↔ ∃ p ∈ D, p.1 = v.val := by simp [S]
  let vertex (p : ℕ × ℕ) (hp : p ∈ D) : S :=
    ⟨⟨p.1, (tree p hp).1⟩, (mem _).mpr ⟨p, hp, rfl⟩⟩
  refine ⟨⟨hw, hk, hkn, hreg⟩, S, ?_, ?_, ?_⟩
  · have sub : S.image Fin.val ⊆ (D.map Prod.fst).toFinset := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (List.mem_map.mpr ((mem v).mp hv))
    rw [← Finset.card_image_of_injective S Fin.val_injective]
    exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans (by simpa using hd))
  · intro v
    obtain ⟨a, hmem, hv⟩ := covers hl ho v
    obtain ⟨p, hp, h⟩ := (rows a hmem).2.2.2
    rw [hv] at h
    exact h.imp (fun e => (mem v).mpr ⟨p, hp, e⟩)
      (fun e => ⟨(vertex p hp).val, (vertex p hp).property, (ha _ _).mpr e⟩)
  · let H := G.induce (S : Set (Fin n))
    let root := vertex p₀ hp₀
    have path (d : ℕ) (p : ℕ × ℕ) (hp : p ∈ D) (he : p.2 = d) :
        H.Reachable (vertex p hp) root := by
      induction d using Nat.strong_induction_on generalizing p with
      | ind d ih =>
        rcases (tree p hp).2 with hroot | ⟨q, hq, hlt, hlink⟩
        · have eq : vertex p hp = root := Subtype.ext (Fin.ext hroot)
          rw [eq]
        · have edge : H.Adj (vertex p hp) (vertex q hq) :=
            SimpleGraph.induce_adj.mpr ((ha _ _).mpr hlink)
          exact edge.reachable.trans (ih q.2 (he ▸ hlt) q hq rfl)
    have reach (v : S) : H.Reachable v root := by
      obtain ⟨p, hp, he⟩ := (mem _).mp v.property
      have eq : vertex p hp = v := Subtype.ext (Fin.ext he)
      exact eq ▸ path p.2 p hp rfl
    let : Nonempty (S : Set (Fin n)) := ⟨root⟩
    exact ⟨fun u v => (reach u).trans (reach v).symm⟩

/-! ### Building a short certificate -/

open Classical in
private theorem vertex_bound {n K : ℕ} {E : Pairs}
    (h : (Graph (n, E, K)).IsRegularOfDegree 4) : n ≤ 2 * E.length := by
  let ends := E.flatMap fun e => [e.1, e.2]
  have sub : Finset.range n ⊆ ends.toFinset := by
    intro x hx
    let v : Fin n := ⟨x, Finset.mem_range.mp hx⟩
    obtain ⟨w, hw⟩ := ((Graph (n, E, K)).degree_pos_iff_exists_adj v).mp (by rw [h]; decide)
    apply List.mem_toFinset.mpr
    apply List.mem_flatMap.mpr
    rcases (adj.mp hw).2 with e | e
    · exact ⟨_, e, by simp [v]⟩
    · exact ⟨_, e, by simp [v]⟩
  simpa [ends, List.length_flatMap, mul_comm] using
    (Finset.card_le_card sub).trans (List.toFinset_card_le _)

private theorem table_size (n : ℕ) (R : Rows)
    (h : ∀ a ∈ R, a.1 < n ∧ a.2.length = 4 ∧ ∀ v ∈ a.2, v < n) :
    (bitEncode R).length ≤ R.length * (20 * n + 11) := by
  induction R with
  | nil => exact Nat.zero_le _
  | cons a R ih =>
    obtain ⟨ha, hl, hv⟩ := h a List.mem_cons_self
    have hs := list_nat_encode_length_le a.2 n fun x hx =>
      Nat.size_le.mpr ((hv x hx).trans Nat.lt_two_pow_self)
    rw [hl] at hs
    have hf : a.1.size ≤ n := Nat.size_le.mpr (ha.trans Nat.lt_two_pow_self)
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    change (delimit (delimit (bitEncode a.1) ++ bitEncode a.2) ++ bitEncode R).length ≤ _
    rw [List.length_append, length_delimit, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, List.length_cons, Nat.add_mul R.length, one_mul]
    omega

private theorem complete {n K : ℕ} {E : Pairs} {x : Bits}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (hf : ConnectedDominatingSetFeasible (n, E, K)) :
    ∃ r D R, valid n E K r D R ∧ (bitEncode (r, D, R)).length ≤ 250 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨he, hk, hkn, hreg⟩ := hw
  obtain ⟨S, hs, dom, conn⟩ := hf
  let G : SimpleGraph (Fin n) := Graph (n, E, K)
  let H := G.induce (S : Set (Fin n))
  let root : S := Classical.choice conn.nonempty
  let entry (v : S) := (v.val.val, H.dist root v)
  let D := (Finset.univ : Finset S).toList.map entry
  have hd (v : S) : entry v ∈ D := List.mem_map.mpr ⟨v, by simp, rfl⟩
  have lenD : D.length = S.card := by simp [D]
  let ns (v : Fin n) := (G.neighborFinset v).image Fin.val
  let row (v : Fin n) := (v.val, (ns v).sort)
  let R := (Finset.univ : Finset (Fin n)).sort.map row
  have lenR : R.length = n := by simp [R]
  have ord : ordered n (R.map Prod.fst) := by
    constructor
    · simp only [R, List.map_map, List.pairwise_map]
      exact (Finset.sortedLT_sort _).pairwise
    · intro a ha
      obtain ⟨_, hm, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hm
      exact v.isLt
  have rows (a) (ha : a ∈ R) : rowOK n E D R a := by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    refine ⟨?_, ⟨(Finset.sortedLT_sort (ns v)).pairwise, ?_⟩, ?_, ?_⟩
    · change (ns v).sort.length = 4
      rw [Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective]
      exact hreg v
    · intro u hu
      simp only [row, ns, Finset.mem_sort, Finset.mem_image] at hu
      obtain ⟨w, -, rfl⟩ := hu
      exact w.isLt
    · intro b hb
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hb
      simp only [row, ns, Finset.mem_sort, Finset.mem_image, SimpleGraph.mem_neighborFinset,
        ← Fin.ext_iff, exists_eq_right]
      exact adj (i := (n, E, K))
    · rcases dom v with hv | ⟨u, hu, huv⟩
      · exact ⟨_, hd ⟨v, hv⟩, Or.inl rfl⟩
      · exact ⟨_, hd ⟨u, hu⟩, Or.inr (adj.mp huv)⟩
  refine ⟨root.val.val, D, R, ⟨he, hk, hkn, lenR, ord, rows, lenD.le.trans hs,
    ⟨_, hd root, rfl⟩, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
    refine ⟨v.val.isLt, ?_⟩
    by_cases hv : v = root
    · exact Or.inl (by rw [hv])
    obtain ⟨u, hu, hd'⟩ := SimpleGraph.exists_parent conn hv
    exact Or.inr ⟨_, hd u, Nat.lt_of_succ_le hd'.le, adj.mp (SimpleGraph.induce_adj.mp hu)⟩
  · have hD := GraphColoring.Verification.witness_length_le D n (by
      intro p hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨q, hq, hlen⟩ := conn.exists_path_of_dist root v
      have hq' := hq.length_lt
      rw [hlen] at hq'
      exact ⟨v.val.isLt, hq'.trans_le (by simpa using hs.trans hkn)⟩)
    have hR := table_size n R fun a ha =>
      ⟨ord.2 _ (List.mem_map.mpr ⟨a, ha, rfl⟩), (rows a ha).1, (rows a ha).2.1.2⟩
    have hr : root.val.val.size ≤ n := Nat.size_le.mpr (root.val.isLt.trans Nat.lt_two_pow_self)
    have hn := (vertex_bound hreg).trans (Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hx))
    have hd' := hD.trans (Nat.mul_le_mul_right _ (lenD.le.trans (hs.trans hkn)))
    rw [lenR] at hR
    change (delimit (bitEncode root.val.val) ++ (delimit (bitEncode D) ++ bitEncode R)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    nlinarith [Nat.pow_le_pow_left hn 2]

/-! ### Checks on the actual (possibly noncanonical) encodings -/

private theorem every {α : Type} [BitstringEncoding α] {xs : List α} {x c : Bits}
    {P : Bits → Bits → Bool} {Q : α → Prop} (h : bitDecode x = some xs)
    (e : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ xs, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) h (fun b a hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact e b a hb)]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem someEntry {α : Type} [BitstringEncoding α] {xs : List α} {x c : Bits}
    {P : Bits → Bits → Bool} {Q : α → Prop} (h : bitDecode x = some xs)
    (e : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    anyF P c x = true ↔ ∃ a ∈ xs, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) h (fun b a hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact e b a hb)]
  simp only [List.any_eq_true, decide_eq_true_eq]

/-- Compare successive keys, including a final comparison with a strict upper bound. -/
private def increasing (key : Bits → Bits) (s x : Bits) : Bool :=
  all2 (fun _ a b => decide (decodeNat (key a) < decodeNat (key b))) [] x
    (afterFrame (x ++ delimit s))

private theorem zip_chain (f : Bits → ℕ) (s : Bits) (bs : List Bits) :
    ((bs.zip (bs ++ [s]).tail).all fun p => decide (f p.1 < f p.2)) = true ↔
      ((bs ++ [s]).map f).IsChain (· < ·) := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    cases bs <;> simp_all only [List.cons_append, List.nil_append, List.tail_cons,
      List.zip_cons_cons, List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq,
      List.isChain_cons_cons]

private theorem increasing_iff {α : Type} [BitstringEncoding α] {xs : List α} {x : Bits}
    (h : bitDecode x = some xs) (key : Bits → Bits) (f : α → ℕ) (s : Bits)
    (hk : ∀ b a, bitDecode b = some a → decodeNat (key b) = f a) :
    increasing key s x = true ↔ ordered (decodeNat (key s)) (xs.map f) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨bs, hb, hd⟩ := Option.bind_eq_some_iff.mp h
  let g := fun b => decodeNat (key b)
  have he : bs.map g = xs.map f := by
    replace hd := List.mapM_eq_some_iff_forall₂.mp hd
    clear hb h
    induction hd with
    | nil => rfl
    | cons hba _ ih => rw [List.map_cons, List.map_cons, ih, show g _ = _ from hk _ _ hba]
  have hx : x = (bs.map delimit).flatten := blocks_decode_sound hb
  have ht : afterFrame (x ++ delimit s) = (((bs ++ [s]).tail).map delimit).flatten := by
    rw [hx]
    cases bs with
    | nil => simpa using afterFrame_delimit s []
    | cons b bs => simp
  unfold increasing
  rw [ht, hx, all2_frames, Bool.and_eq_true, decide_eq_true_eq, zip_chain g,
    List.isChain_iff_pairwise, List.map_append, he, List.pairwise_append]
  simp [ordered, g]

private def edge (E u v : Bits) : Bool :=
  !decide (decodeNat u = decodeNat v) &&
    anyF (fun c e =>
      (decide (decodeNat (firstFrame c) = decodeNat (firstFrame e)) &&
        decide (decodeNat (afterFrame c) = decodeNat (afterFrame e))) ||
      (decide (decodeNat (afterFrame c) = decodeNat (firstFrame e)) &&
        decide (decodeNat (firstFrame c) = decodeNat (afterFrame e)))) (delimit u ++ v) E

private theorem edge_iff {E : Pairs} {e : Bits} (he : bitDecode e = some E) (u v : Bits) :
    edge e u v = true ↔ linked E (decodeNat u) (decodeNat v) := by
  unfold edge linked
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    someEntry (Q := fun p => (decodeNat u, decodeNat v) = p ∨ (decodeNat v, decodeNat u) = p) he]
  · simp [exists_or, and_or_left]
  · intro b p hb
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
    simp [Option.some.inj h₁, Option.some.inj h₂, Prod.ext_iff]

/-- The input edge list doubles as a GRAPH COLORING certificate: each vertex colors itself. -/
private def graphCheck (N E : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) E

open GraphColoring.Verification in
private theorem graphCheck_iff {E : Pairs} {e : Bits} (he : bitDecode e = some E) (N : Bits)
    (K : ℕ) : graphCheck N e = true ↔ ConnectedDominatingSet.WellFormed (decodeNat N, E, K) := by
  let n := decodeNat N
  have h : bitDecode (delimit N ++ (delimit e ++ N)) = some (n, E, n) := by
    have hn : bitDecode N = some n := rfl
    simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hn, he]
  unfold graphCheck gcCheck
  rw [h, he]
  change ok n n E E = true ↔ _
  refine ⟨fun hok => (GraphColoring.Verification.sound hok).1, fun hw => ?_⟩
  have recEq := recs_map E id
  rw [List.map_id] at recEq
  simp only [ok, recEq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    List.all_eq_true, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hu, hv, hne, -⟩ := hw.2 p hp
    exact (single_iff _ _ _).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hw.1.imp_of_mem fun {a b} ha hb hab => (pairOk_iff _ _).mpr ?_
    refine ⟨fun h => hab (Prod.ext h.1 h.2), fun h => (hw.2 _ ha).2.2.2 ?_, id, id, id, id⟩
    have eq : (a.2, a.1) = b := Prod.ext h.2 h.1
    rwa [eq]

private def rowCheck (N E D R a : Bits) : Bool :=
  frameCountEq (bitEncode (4 : ℕ)) (afterFrame a) && (increasing id N (afterFrame a) &&
    (allF (fun c b =>
      anyF (fun v w => decide (decodeNat v = decodeNat w)) (firstFrame b)
        (afterFrame (afterFrame c)) == edge (firstFrame c) (firstFrame (afterFrame c))
          (firstFrame b)) (delimit E ++ a) R &&
    anyF (fun c p => decide (decodeNat (firstFrame p) = decodeNat (afterFrame c)) ||
      edge (firstFrame c) (firstFrame p) (afterFrame c)) (delimit E ++ firstFrame a) D))

private theorem rowCheck_iff {E D : Pairs} {R : Rows} {a : ℕ × List ℕ} {e d t b : Bits}
    (he : bitDecode e = some E) (hd : bitDecode d = some D) (ht : bitDecode t = some R)
    (hb : bitDecode b = some a) (N : Bits) :
    rowCheck N e d t b = true ↔ rowOK (decodeNat N) E D R a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
  have hs := increasing_iff h₂ id id N (fun _ _ h => Option.some.inj h)
  have h4 : decodeNat (bitEncode (4 : ℕ)) = 4 := rfl
  simp only [rowCheck, rowOK, Bool.and_eq_true, frameCountEq_decode h₂, decide_eq_true_eq,
    h4, hs, List.map_id, id_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · apply every ht
    intro z w hz
    have hw : decodeNat (firstFrame z) = w.1 := Option.some.inj (decode_pair_fields hz).1
    rw [beq_iff_eq, Bool.eq_iff_iff, firstFrame_delimit, afterFrame_delimit, edge_iff he,
      hw, Option.some.inj h₁]
    have hm := someEntry (P := fun v u => decide (decodeNat v = decodeNat u))
      (Q := fun u => w.1 = u) (c := firstFrame z) h₂ (fun _ _ h => by
        rw [decide_eq_true_eq, hw, Option.some.inj h])
    simp [hm]
  · apply someEntry hd
    intro z p hz
    simp only [firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, decide_eq_true_eq,
      edge_iff he, Option.some.inj h₁, Option.some.inj (decode_pair_fields hz).1]

private def treeCheck (N E r D p : Bits) : Bool :=
  decide (decodeNat (firstFrame p) < decodeNat N) &&
    (decide (decodeNat (firstFrame p) = decodeNat r) ||
    anyF (fun c q => decide (decodeNat (afterFrame q) < decodeNat (afterFrame (afterFrame c))) &&
      edge (firstFrame c) (firstFrame (afterFrame c)) (firstFrame q)) (delimit E ++ p) D)

private def fields (N E K r D R : Bits) : Bool :=
  graphCheck N E && (!K.isEmpty && (!decide (decodeNat N < decodeNat K) &&
    (frameCountEq N R && (increasing firstFrame (delimit N ++ []) R &&
    (allF (fun c => rowCheck (firstFrame c) (firstFrame (afterFrame c))
      (firstFrame (afterFrame (afterFrame c))) (afterFrame (afterFrame (afterFrame c))))
      (delimit N ++ (delimit E ++ (delimit D ++ R))) R &&
    (!frameLt K D && (anyF (fun s p => decide (decodeNat (firstFrame p) = decodeNat s)) r D &&
    allF (fun c => treeCheck (firstFrame c) (firstFrame (afterFrame c))
      (firstFrame (afterFrame (afterFrame c))) (afterFrame (afterFrame (afterFrame c))))
      (delimit N ++ (delimit E ++ (delimit r ++ D))) D)))))))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := ConnectedDominatingSetInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome &&
    fields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (firstFrame (afterFrame q.2)) (afterFrame (afterFrame q.2))

private theorem fields_iff {E D : Pairs} {R : Rows} {e d t : Bits} (N K r : Bits)
    (he : bitDecode e = some E) (hd : bitDecode d = some D) (ht : bitDecode t = some R) :
    fields N e K r d t = true ↔ valid (decodeNat N) E (decodeNat K) (decodeNat r) D R := by
  have hs := increasing_iff ht firstFrame Prod.fst (delimit N ++ [])
    (fun _ _ h => Option.some.inj (decode_pair_fields h).1)
  have hk : (!K.isEmpty) = true ↔ 0 < decodeNat K := by
    rw [Nat.pos_iff_ne_zero, Ne, decodeNat_eq_zero_iff]
    simp
  simp only [fields, valid, Bool.and_eq_true, graphCheck_iff he N (decodeNat K), hk,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, frameCountEq_decode ht,
    decide_eq_true_eq, hs, firstFrame_delimit, frameLt_decode hd]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ (and_congr_right fun _ =>
      and_congr ?_ ?_)
  · apply every ht
    intro b a hb
    simp only [firstFrame_delimit, afterFrame_delimit, rowCheck_iff he hd ht hb]
  · apply someEntry hd
    intro b a hb
    rw [decide_eq_true_eq, Option.some.inj (decode_pair_fields hb).1]
  · apply every hd
    intro b p hb
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
    simp only [firstFrame_delimit, afterFrame_delimit, treeCheck, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Option.some.inj h₁]
    refine and_congr_right fun _ => or_congr_right ?_
    apply someEntry hd
    intro z q hz
    obtain ⟨h₃, h₄⟩ := decode_pair_fields hz
    simp only [firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, decide_eq_true_eq,
      edge_iff he, Option.some.inj h₁, Option.some.inj h₂, Option.some.inj h₃, Option.some.inj h₄]

private theorem verify_iff {x w : Bits} {n K r : ℕ} {E D : Pairs} {R : Rows}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (r, D, R)) :
    verify (x, w) = true ↔ valid n E K r D R := by
  obtain ⟨hn, h⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields h
  obtain ⟨hr, h'⟩ := decode_pair_fields hw
  obtain ⟨hd, ht⟩ := decode_pair_fields h'
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, fields_iff _ _ _ he hd ht,
    Option.some.inj hn, Option.some.inj hk, Option.some.inj hr]

/-! ### Polynomial time -/

private theorem polyIncreasing {key s x : Bits → Bits}
    (hk : ∀ f : Bits → Bits, IsPolyTime f → IsPolyTime fun t => key (f t))
    (hs : IsPolyTime s) (hx : IsPolyTime x) : IsPolyTime fun t => increasing key (s t) (x t) := by
  have h := polyAfterFrame
  exact polyAll2 (P := fun _ a b => decide (decodeNat (key a) < decodeNat (key b)))
    (polyNatLt (hk _ (h.comp polyFirstFrame)) (hk _ (h.comp h))) (polyConst []) hx
    ((StreamScan.polyAppend hx (hs.comp StreamScan.polyDelimit)).comp h)

private theorem polyEdge {e u v : Bits → Bits} (he : IsPolyTime e) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun t => edge (e t) (u t) (v t) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  unfold edge
  apply combine Bool.and (polyNotB (polyNatEq hu hv))
  apply polyAnyF _ (polyPack hu hv) he
  exact combine Bool.or
    (combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a)))
    (combine Bool.and (polyNatEq (f.comp a) (a.comp f)) (polyNatEq (f.comp f) (a.comp a)))

private theorem polyRow {n e d t b : Bits → Bits} (hn : IsPolyTime n) (he : IsPolyTime e)
    (hd : IsPolyTime d) (ht : IsPolyTime t) (hb : IsPolyTime b) :
    IsPolyTime fun s => rowCheck (n s) (e s) (d s) (t s) (b s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  unfold rowCheck
  apply combine Bool.and (polyFrameCountEq (polyConst _) (hb.comp a))
  apply combine Bool.and (polyIncreasing (key := id) (fun _ h => h) hn (hb.comp a))
  apply combine Bool.and
  · apply polyAllF _ (polyPack he hb) ht
    apply combine (fun x y => x == y)
    · apply polyAnyF _ (a.comp f) ((f.comp a).comp a)
      exact polyNatEq f a
    · exact polyEdge (f.comp f) ((f.comp a).comp f) (a.comp f)
  · apply polyAnyF _ (polyPack he (hb.comp f)) hd
    exact combine Bool.or (polyNatEq (a.comp f) (f.comp a))
      (polyEdge (f.comp f) (a.comp f) (f.comp a))

private theorem polyTree {n e r d b : Bits → Bits} (hn : IsPolyTime n) (he : IsPolyTime e)
    (hr : IsPolyTime r) (hd : IsPolyTime d) (hb : IsPolyTime b) :
    IsPolyTime fun s => treeCheck (n s) (e s) (r s) (d s) (b s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  unfold treeCheck
  apply combine Bool.and (polyNatLt (hb.comp f) hn)
  apply combine Bool.or (polyNatEq (hb.comp f) hr)
  apply polyAnyF _ (polyPack he hb) hd
  exact combine Bool.and (polyNatLt (a.comp a) ((f.comp a).comp a))
    (polyEdge (f.comp f) ((f.comp a).comp f) (a.comp f))

private theorem polyFields {n e k r d t : Bits → Bits} (hn : IsPolyTime n) (he : IsPolyTime e)
    (hk : IsPolyTime k) (hr : IsPolyTime r) (hd : IsPolyTime d) (ht : IsPolyTime t) :
    IsPolyTime fun s => fields (n s) (e s) (k s) (r s) (d s) (t s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have g := (StreamScan.polyPair (polyPack hn (polyPack he hn)) he).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  unfold fields
  apply combine Bool.and g
  apply combine Bool.and (polyNotB (hk.comp polyIsEmpty))
  apply combine Bool.and (polyNotB (polyNatLt hn hk))
  apply combine Bool.and (polyFrameCountEq hn ht)
  apply combine Bool.and (polyIncreasing (key := firstFrame) (fun _ h => h.comp f)
    (polyPack hn (polyConst [])) ht)
  have h₁ := f.comp f
  have h₂ := (f.comp a).comp f
  have h₃ := ((f.comp a).comp a).comp f
  have h₄ := ((f.comp a).comp a).comp a
  apply combine Bool.and
  · apply polyAllF _ (polyPack hn (polyPack he (polyPack hd ht))) ht
    exact polyRow h₁ h₂ h₃ h₄ a
  apply combine Bool.and (polyNotB (polyFrameLt hk hd))
  apply combine Bool.and
  · apply polyAnyF _ hr hd
    exact polyNatEq (a.comp f) f
  · apply polyAllF _ (polyPack hn (polyPack he (polyPack hr hd))) hd
    exact polyTree h₁ h₂ h₃ h₄ a

private theorem polyVerify : IsPolyTime verify := by
  have dec := polyDecodable_nat
  have pairs := polyDecodable_list (polyDecodable_prod dec dec)
  have hc : PolyDecodable Cert := polyDecodable_prod dec (polyDecodable_prod pairs
    (polyDecodable_list (polyDecodable_prod dec (polyDecodable_list dec))))
  have hi : PolyDecodable ConnectedDominatingSetInstance :=
    polyDecodable_prod dec (polyDecodable_prod pairs dec)
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have f := polyFirstFrame
  have a := polyAfterFrame
  have x := f.comp hu
  have w := a.comp hu
  have h := polyFields (x.comp f) ((x.comp a).comp f) ((x.comp a).comp a)
    (w.comp f) ((w.comp a).comp f) ((w.comp a).comp a)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ x) (hc _ w)) h) ?_
  rintro ⟨i, c⟩
  rw [show bitEncode (i, c) = delimit (bitEncode i) ++ bitEncode c from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **CONNECTED DOMINATING SET on 4-regular graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem connectedDominatingSetFourRegular_mem_NP :
    connectedDominatingSetFourRegularDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 250 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ConnectedDominatingSetInstance) x with
  | none => simp [connectedDominatingSetFourRegularDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [connectedDominatingSetFourRegularDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨r, D, R, hv, hl⟩ := complete hx hw hf
      exact ⟨bitEncode (r, D, R), by simpa using hl,
        (verify_iff hx (bitDecode_bitEncode (r, D, R))).mpr hv⟩
    · rintro ⟨w, -, hv⟩
      have hd := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hv).1
      obtain ⟨⟨r, D, R⟩, hw⟩ := Option.isSome_iff_exists.mp hd.2
      exact sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetFourRegular
