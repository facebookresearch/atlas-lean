/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetBipartiteDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Tactic.Linarith

/-!
# Connected dominating set on bipartite graphs belongs to NP

The certificate lists selected vertices with ranks. Each selected vertex other than the root
must have a neighbour of lower rank among the selected vertices. Distances to the root in the
induced graph supply such ranks. Repetitions are harmless: we charge for every row.

To check domination without looping up to a binary input `n`, the certificate also enumerates
the vertices as the leaves of a star with centre `n`. The graph colouring verifier checks both
the input graph and this auxiliary star. In particular it checks that the star edges are distinct,
so `n` leaves below `n` exhaust the vertices. This much space is available on yes-instances:
except possibly for the root, every vertex occurs in the input edge list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetBipartite

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open ConnectedDominatingSet (ConnectedDominatingSetInstance ConnectedDominatingSetFeasible Graph)
open GraphColoring hiding Graph WellFormed
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Rows := List (ℕ × ℕ)

-- Two lists of colour pairs, a vertex bound for the star, its edges, the root and ranked rows.
private abbrev Witness := Rows × Rows × ℕ × Rows × ℕ × Rows

private def linked (E : Rows) (u v : ℕ) : Bool :=
  E.any fun e => (decide (e.1 = u) && decide (e.2 = v)) ||
    (decide (e.1 = v) && decide (e.2 = u))

private def covered (E R : Rows) (n : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 = n) &&
    R.any fun t => decide (t.1 = e.1) || linked E t.1 e.1

private def descends (E R : Rows) (n r : ℕ) (t : ℕ × ℕ) : Bool :=
  decide (t.1 < n) && (decide (t.1 = r) ||
    R.any fun u => decide (u.2 < t.2) && linked E t.1 u.1)

private def accepts (n : ℕ) (E : Rows) (K : ℕ) (C D : Rows) (m : ℕ) (V : Rows) (r : ℕ)
    (R : Rows) : Bool :=
  Verification.ok n 2 E C && Verification.ok m 2 V D &&
    decide (0 < K) && !decide (n < K) && decide (V.length = n) &&
    !decide (K < R.length) && R.any (fun t => decide (t.1 = r)) &&
    V.all (covered E R n) && R.all (descends E R n r)

private theorem linked_iff {n K : ℕ} {E : Rows} (hw : ConnectedDominatingSet.WellFormed (n, E, K))
    (u v : Fin n) : linked E u v = true ↔ (Graph (n, E, K)).Adj u v := by
  change _ ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E)
  simp only [linked, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, h | h⟩
    · exact ⟨fun huv => (hw.2 e he).2.2.1 (h.1.trans ((congrArg Fin.val huv).trans h.2.symm)),
        Or.inl (by rw [← h.1, ← h.2]; exact he)⟩
    · exact ⟨fun huv => (hw.2 e he).2.2.1 (h.1.trans ((congrArg Fin.val huv.symm).trans h.2.symm)),
        Or.inr (by rw [← h.1, ← h.2]; exact he)⟩
  · rintro ⟨-, h | h⟩
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

private theorem sound {n K m r : ℕ} {E C D V R : Rows}
    (h : accepts n E K C D m V r R = true) :
    WellFormed (n, E, K) ∧ ConnectedDominatingSetFeasible (n, E, K) := by
  simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, not_lt, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hg, hs⟩, hk⟩, hkn⟩, hlen⟩, hsize⟩, t₀, ht₀, hr⟩, hcov⟩, hdown⟩ := h
  obtain ⟨hw, hb⟩ := Verification.sound hg
  refine ⟨⟨hw, hb, hk, hkn⟩, ?_⟩
  simp only [covered, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true]
    at hcov
  simp only [descends, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true]
    at hdown
  have hv : (V.map Prod.fst).toFinset = Finset.range n := by
    have hnd : (V.map Prod.fst).Nodup := (Verification.sound hs).1.1.map_on
      fun a ha b hb' he => Prod.ext he ((hcov a ha).1.2.trans (hcov b hb').1.2.symm)
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      exact Finset.mem_range.mpr (hcov e he).1.1
    · rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen, Finset.card_range]
  let S := Finset.univ.filter fun v : Fin n => v.val ∈ R.map Prod.fst
  have mem (v : Fin n) : v ∈ S ↔ ∃ t ∈ R, t.1 = v.val := by simp [S]
  have vertex (t) (ht : t ∈ R) : (⟨t.1, (hdown t ht).1⟩ : Fin n) ∈ S :=
    (mem _).mpr ⟨t, ht, rfl⟩
  refine ⟨S, ?_, ?_, ?_⟩
  · have hc : S.card ≤ (R.map Prod.fst).toFinset.card :=
      Finset.card_le_card_of_injOn Fin.val (fun _ hu =>
        List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2) Fin.val_injective.injOn
    exact hc.trans ((List.toFinset_card_le _).trans (by simpa using hsize))
  · intro v
    have hvin : v.val ∈ (V.map Prod.fst).toFinset := hv.symm ▸ Finset.mem_range.mpr v.isLt
    obtain ⟨e, he, hev⟩ := List.mem_map.mp (List.mem_toFinset.mp hvin)
    obtain ⟨t, ht, ht'⟩ := (hcov e he).2
    rw [hev] at ht'
    rcases ht' with heq | ha
    · exact Or.inl ((mem v).mpr ⟨t, ht, heq⟩)
    · exact Or.inr ⟨_, vertex t ht, (linked_iff hw _ _).mp ha⟩
  · let G := (Graph (n, E, K)).induce (↑S : Set (Fin n))
    let root : S := ⟨_, vertex t₀ ht₀⟩
    have reach (d : ℕ) (v : S) (hv : (v.val.val, d) ∈ R) : G.Reachable root v := by
      induction d using Nat.strong_induction_on generalizing v with
      | ind d ih =>
        rcases (hdown _ hv).2 with heq | ⟨u, hu, hlt, ha⟩
        · have eq : v = root := Subtype.ext (Fin.ext (heq.trans hr.symm))
          rw [eq]
        · let p : S := ⟨_, vertex u hu⟩
          have hadj : G.Adj v p := (linked_iff hw v.val p.val).mp ha
          exact (ih u.2 hlt p hu).trans hadj.symm.reachable
    refine (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨root, fun v => ?_⟩
    obtain ⟨t, ht, he⟩ := (mem v).mp v.property
    exact reach t.2 v (by rw [← he]; exact ht)

-- Distinct star edges certify distinct leaf labels, including on the one-vertex instance.
private def star (n : ℕ) : Rows := (List.range n).map fun v => (v, n)

private theorem star_valid (n : ℕ) : GraphColoring.WellFormed (n + 1, star n, 2) ∧
    GraphColoringFeasible (n + 1, star n, 2) := by
  have leaf (a b : ℕ) : (a, b) ∈ star n ↔ a < n ∧ n = b := by simp [star]
  constructor
  · refine ⟨List.nodup_range.map (fun _ _ he => congrArg Prod.fst he), ?_⟩
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, rfl⟩ := (leaf a b).mp hab
    exact ⟨Nat.lt_succ_of_lt ha, Nat.lt_succ_self n, ha.ne,
      fun h => (lt_irrefl n) ((leaf n a).mp h).1⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun v : Fin (n + 1) => if v.val = n then 0 else 1) ?_⟩
    intro u v h
    change u ≠ v ∧ ((u.val, v.val) ∈ star n ∨ (v.val, u.val) ∈ star n) at h
    rcases h.2 with h | h
    · obtain ⟨hu, hv⟩ := (leaf _ _).mp h
      simp [hu.ne, hv.symm]
    · obtain ⟨hv, hu⟩ := (leaf _ _).mp h
      simp [hv.ne, hu.symm]

private theorem vertex_bound {n K : ℕ} {E : Rows} (hf : ConnectedDominatingSetFeasible (n, E, K)) :
    n ≤ 2 * E.length + 1 := by
  obtain ⟨S, -, hd, hc⟩ := hf
  obtain ⟨r⟩ := hc.nonempty
  let ends := E.flatMap fun e => [e.1, e.2]
  have touch (v u : Fin n) (h : (Graph (n, E, K)).Adj v u) : v.val ∈ ends := by
    rcases h.2 with he | he
    · exact List.mem_flatMap.mpr ⟨_, he, by simp⟩
    · exact List.mem_flatMap.mpr ⟨_, he, by simp⟩
  have sub : Finset.range n ⊆ insert r.val.val ends.toFinset := by
    intro i hi
    let v : Fin n := ⟨i, Finset.mem_range.mp hi⟩
    rw [Finset.mem_insert, List.mem_toFinset]
    rcases hd v with hv | ⟨u, -, hu⟩
    · by_cases he : (⟨v, hv⟩ : S) = r
      · exact Or.inl (congrArg (fun s : S => s.val.val) he)
      obtain ⟨p, hp, -⟩ := SimpleGraph.exists_parent hc he
      exact Or.inr (touch v p.val hp)
    · exact Or.inr (touch v u hu.symm)
  have h := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_range] at h
  refine h.trans (Nat.add_le_add_right ((List.toFinset_card_le ends).trans ?_) 1)
  simp [ends, List.length_flatMap, Nat.mul_comm]

private theorem complete {x : List Bool} {n K : ℕ} {E : Rows}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (hf : ConnectedDominatingSetFeasible (n, E, K)) :
    ∃ (C D : Rows) (m : ℕ) (V : Rows) (r : ℕ) (R : Rows),
      (bitEncode (C, D, m, V, r, R)).length ≤ 1000 * (x.length + 1) ^ 2 ∧
      accepts n E K C D m V r R = true := by
  have hn := vertex_bound hf
  obtain ⟨hc, hb, hk, hkn⟩ := hw
  obtain ⟨C, hC, lc, bc⟩ := Verification.complete (n := n) (es := E) (K := 2) hc hb
  obtain ⟨D, hD, ld, bd⟩ := Verification.complete (star_valid n).1 (star_valid n).2
  obtain ⟨S, hS, hdom, hconn⟩ := hf
  obtain ⟨r⟩ := hconn.nonempty
  let G := (Graph (n, E, K)).induce (↑S : Set (Fin n))
  let row (v : S) := (v.val.val, G.dist r v)
  let R := S.attach.toList.map row
  have entry (v : S) : row v ∈ R := List.mem_map.mpr
    ⟨v, Finset.mem_toList.mpr (S.mem_attach v), rfl⟩
  have lr : R.length = S.card := by simp [R]
  have lv : (star n).length = n := by simp [star]
  change S.card ≤ K at hS
  change K ≤ n at hkn
  refine ⟨C, D, n + 1, star n, r.val.val, R, ?_, ?_⟩
  · have le := decoded_middle_list_length_le hx
    let M := 4 * (x.length + 1)
    have hM : 2 * n < M := by unfold M; omega
    have bound (L : Rows) (hl : L.length ≤ M) (b : ∀ e ∈ L, e.1 < M ∧ e.2 < M) :
        (bitEncode L).length ≤ M * (6 * M + 3) :=
      (Verification.witness_length_le L M b).trans (Nat.mul_le_mul_right _ hl)
    rw [lv] at ld bd
    have c := bound C (by unfold M; omega) fun t ht => by
      obtain ⟨h₁, h₂⟩ := bc t ht
      unfold M
      omega
    have d := bound D (by omega) fun t ht => by
      obtain ⟨h₁, h₂⟩ := bd t ht
      omega
    have v := bound (star n) (by omega) fun t ht => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      have := List.mem_range.mp hi
      dsimp only
      omega
    have a := bound R (by omega) fun t ht => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
      obtain ⟨p, hp, he⟩ := hconn.exists_path_of_dist r u
      have hp' : p.length < S.card := by simpa [Nat.card_eq_fintype_card] using hp.length_lt_natCard
      change p.length = G.dist r u at he
      exact ⟨u.val.isLt.trans (by omega), he.ge.trans_lt (hp'.trans_le (by omega))⟩
    have hr : r.val.val.size ≤ M := Nat.size_le.mpr
      ((r.val.isLt.trans (by omega : n < M)).trans Nat.lt_two_pow_self)
    have hm : (n + 1).size ≤ M := Nat.size_le.mpr
      (lt_of_le_of_lt (by unfold M; omega : n + 1 ≤ M) Nat.lt_two_pow_self)
    change (delimit (bitEncode C) ++ (delimit (bitEncode D) ++ (delimit (bitEncode (n + 1)) ++
      (delimit (bitEncode (star n)) ++ (delimit (bitEncode r.val.val) ++ bitEncode R))))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    unfold M at c d v a hr hm
    nlinarith
  · simp only [accepts, hC, hD, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_lt, lv, lr, hk, hkn, hS, true_and, List.any_eq_true, List.all_eq_true]
    refine ⟨⟨⟨_, entry r, rfl⟩, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      have hi' := List.mem_range.mp hi
      simp only [covered, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨⟨hi', trivial⟩, ?_⟩
      rcases hdom ⟨i, hi'⟩ with h | ⟨u, hu, ha⟩
      · exact ⟨_, entry ⟨_, h⟩, Or.inl rfl⟩
      · exact ⟨_, entry ⟨u, hu⟩, Or.inr ((linked_iff hc _ _).mpr ha)⟩
    · intro t ht
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
      simp only [descends, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨u.val.isLt, ?_⟩
      by_cases hu : u = r
      · exact Or.inl (by rw [hu])
      obtain ⟨p, hp, he⟩ := SimpleGraph.exists_parent hconn hu
      exact Or.inr ⟨_, entry p, Nat.lt_of_succ_le he.le, (linked_iff hc u.val p.val).mpr hp⟩

/-! ## Framed verifier

We compare decoded naturals, not their possibly noncanonical payloads. The contexts of the
inner searches carry the edge list alongside the current leaf or ranked vertex.
-/

private def readRow (b : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame b), decodeNat (afterFrame b))

private theorem readRow_of_decode {b : List Bool} {t : ℕ × ℕ} (h : bitDecode b = some t) :
    readRow b = t := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private def edgeMatch (q b : List Bool) : Bool :=
  let e := readRow b
  let p := readRow q
  (decide (e.1 = p.1) && decide (e.2 = p.2)) || (decide (e.1 = p.2) && decide (e.2 = p.1))

private def nearBits (q t : List Bool) : Bool :=
  decide ((readRow t).1 = decodeNat (firstFrame q)) ||
    anyF edgeMatch (delimit (firstFrame t) ++ firstFrame q) (afterFrame q)

private def lowerBits (q u : List Bool) : Bool :=
  decide ((readRow u).2 < (readRow (firstFrame q)).2) &&
    anyF edgeMatch (delimit (firstFrame (firstFrame q)) ++ firstFrame u) (afterFrame q)

-- The outer context packs `N`, `E`, the root and the ranked list, in that order.
private def leafBits (c b : List Bool) : Bool :=
  decide ((readRow b).1 < decodeNat (firstFrame c)) &&
    decide ((readRow b).2 = decodeNat (firstFrame c)) &&
    anyF nearBits (delimit (firstFrame b) ++ firstFrame (afterFrame c))
      (afterFrame (afterFrame (afterFrame c)))

private def rankBits (c t : List Bool) : Bool :=
  decide ((readRow t).1 < decodeNat (firstFrame c)) &&
    (decide ((readRow t).1 = decodeNat (firstFrame (afterFrame (afterFrame c)))) ||
      anyF lowerBits (delimit t ++ firstFrame (afterFrame c))
        (afterFrame (afterFrame (afterFrame c))))

private def fields (N E K C D M V r R : List Bool) : Bool :=
  let c := delimit N ++ (delimit E ++ (delimit r ++ R))
  Verification.gcCheck (delimit N ++ (delimit E ++ bitEncode (2 : ℕ))) C &&
    Verification.gcCheck (delimit M ++ (delimit V ++ bitEncode (2 : ℕ))) D &&
    decide (decodeNat [] < decodeNat K) && !decide (decodeNat N < decodeNat K) &&
    frameCountEq N V && !frameLt K R &&
    anyF (fun a t => decide ((readRow t).1 = decodeNat a)) r R &&
    allF leafBits c V && allF rankBits c R

private def verify (p : List Bool × List Bool) : Bool :=
  let x := p.1
  let w := p.2
  let s := afterFrame (afterFrame w)
  let t := afterFrame (afterFrame s)
  (bitDecode (α := ConnectedDominatingSetInstance) x).isSome &&
    (bitDecode (α := Witness) w).isSome &&
    fields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
      (firstFrame w) (firstFrame (afterFrame w)) (firstFrame s) (firstFrame (afterFrame s))
      (firstFrame t) (afterFrame t)

private theorem edgeSearch {b : List Bool} {E : Rows} (he : bitDecode b = some E)
    (u v : List Bool) :
    anyF edgeMatch (delimit u ++ v) b = linked E (decodeNat u) (decodeNat v) := by
  apply anyF_decode he
  intro q e h
  have hp : readRow (delimit u ++ v) = (decodeNat u, decodeNat v) := by simp [readRow]
  simp only [edgeMatch, readRow_of_decode h, hp]

private theorem fields_eq {N E K C D M V r R : List Bool} {es cs ds vs rs : Rows}
    (he : bitDecode E = some es) (hc : bitDecode C = some cs) (hd : bitDecode D = some ds)
    (hv : bitDecode V = some vs) (hr : bitDecode R = some rs) :
    fields N E K C D M V r R =
      accepts (decodeNat N) es (decodeNat K) cs ds (decodeNat M) vs (decodeNat r) rs := by
  let c := delimit N ++ (delimit E ++ (delimit r ++ R))
  have leaf : allF leafBits c V = vs.all (covered es rs (decodeNat N)) := by
    apply allF_decode hv
    intro b e hb
    have h₁ : decodeNat (firstFrame b) = e.1 := congrArg Prod.fst (readRow_of_decode hb)
    simp only [leafBits, c, firstFrame_delimit, afterFrame_delimit, readRow_of_decode hb, covered]
    congr 1
    apply anyF_decode hr
    intro z t ht
    have hz : decodeNat (firstFrame z) = t.1 := congrArg Prod.fst (readRow_of_decode ht)
    simp only [nearBits, firstFrame_delimit, afterFrame_delimit, edgeSearch he, h₁, hz,
      readRow_of_decode ht]
  have rank : allF rankBits c R = rs.all (descends es rs (decodeNat N) (decodeNat r)) := by
    apply allF_decode hr
    intro b t ht
    have hb : decodeNat (firstFrame b) = t.1 := congrArg Prod.fst (readRow_of_decode ht)
    simp only [rankBits, c, firstFrame_delimit, afterFrame_delimit, readRow_of_decode ht, descends]
    congr 2
    apply anyF_decode hr
    intro z u hu
    have hz : decodeNat (firstFrame z) = u.1 := congrArg Prod.fst (readRow_of_decode hu)
    simp only [lowerBits, firstFrame_delimit, afterFrame_delimit, edgeSearch he, hb, hz,
      readRow_of_decode ht, readRow_of_decode hu]
  have root : anyF (fun a t => decide ((readRow t).1 = decodeNat a)) r R =
      rs.any (fun t => decide (t.1 = decodeNat r)) := by
    apply anyF_decode hr
    intro z t ht
    rw [readRow_of_decode ht]
  have hn : bitDecode N = some (decodeNat N) := rfl
  have hm : bitDecode M = some (decodeNat M) := rfl
  dsimp only [fields, accepts]
  rw [leaf, rank, root, frameCountEq_decode hv, frameLt_decode hr]
  simp only [Verification.gcCheck, GraphColoringInstance, bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hn, hm, he, hv, bitDecode_bitEncode, Option.map_some, hc, hd]
  rfl

private theorem verify_decoded {x w : List Bool} {n K m r : ℕ} {E C D V R : Rows}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (C, D, m, V, r, R)) :
    verify (x, w) = accepts n E K C D m V r R := by
  obtain ⟨hn, he'⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields he'
  obtain ⟨hc, hd'⟩ := decode_pair_fields hw
  obtain ⟨hd, hm'⟩ := decode_pair_fields hd'
  obtain ⟨hm, hv'⟩ := decode_pair_fields hm'
  obtain ⟨hv, hr'⟩ := decode_pair_fields hv'
  obtain ⟨hr, hs⟩ := decode_pair_fields hr'
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, fields_eq he hc hd hv hs]
  congr 1
  · exact Option.some.inj hn
  · exact Option.some.inj hk
  · exact Option.some.inj hm
  · exact Option.some.inj hr

private theorem fields_poly {N E K C D M V r R : List Bool → List Bool}
    (hn : IsPolyTime N) (he : IsPolyTime E) (hk : IsPolyTime K) (hc : IsPolyTime C)
    (hd : IsPolyTime D) (hm : IsPolyTime M) (hv : IsPolyTime V) (hr : IsPolyTime r)
    (hs : IsPolyTime R) :
    IsPolyTime fun x => fields (N x) (E x) (K x) (C x) (D x) (M x) (V x) (r x) (R x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have ff := f.comp f
  have fa := f.comp a
  have af := a.comp f
  have aa := a.comp a
  have edge : IsPolyTime fun x => edgeMatch (firstFrame x) (afterFrame x) :=
    combine Bool.or (combine Bool.and (polyNatEq af ff) (polyNatEq aa fa))
      (combine Bool.and (polyNatEq af fa) (polyNatEq aa ff))
  have near : IsPolyTime fun x => nearBits (firstFrame x) (afterFrame x) :=
    combine Bool.or (polyNatEq af ff) (polyAnyF edge (polyPack af ff) fa)
  have lower : IsPolyTime fun x => lowerBits (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyNatLt aa (ff.comp a)) (polyAnyF edge (polyPack (ff.comp f) af) fa)
  have rows := (fa.comp a).comp a
  have leaf : IsPolyTime fun x => leafBits (firstFrame x) (afterFrame x) :=
    combine Bool.and (combine Bool.and (polyNatLt af ff) (polyNatEq aa ff))
      (polyAnyF near (polyPack af (fa.comp f)) rows)
  have rank : IsPolyTime fun x => rankBits (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyNatLt af ff) (combine Bool.or (polyNatEq af ((fa.comp a).comp f))
      (polyAnyF lower (polyPack a (fa.comp f)) rows))
  have ctx := polyPack hn (polyPack he (polyPack hr hs))
  have two := polyConst (bitEncode (2 : ℕ))
  have graph := (polyPair (polyPack hn (polyPack he two)) hc).comp Verification.isPolyTime_gcCheck
  have aux := (polyPair (polyPack hm (polyPack hv two)) hd).comp Verification.isPolyTime_gcCheck
  have root := polyAnyF (P := fun b t => decide ((readRow t).1 = decodeNat b))
    (polyNatEq af f) hr hs
  have h₁ := combine Bool.and (combine Bool.and graph aux) (polyNatLt (polyConst []) hk)
  have h₂ := combine Bool.and (combine Bool.and h₁ (polyNotB (polyNatLt hn hk)))
    (polyFrameCountEq hn hv)
  have h₃ := combine Bool.and (combine Bool.and h₂ (polyNotB (polyFrameLt hk hs))) root
  exact combine Bool.and (combine Bool.and h₃ (polyAllF leaf ctx hv)) (polyAllF rank ctx hs)

private theorem verify_poly : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp unpack
  have w := a.comp unpack
  have s := (w.comp a).comp a
  have t := (s.comp a).comp a
  have rows : PolyDecodable Rows :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst : PolyDecodable ConnectedDominatingSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod rows polyDecodable_nat)
  have cert : PolyDecodable Witness := polyDecodable_prod rows (polyDecodable_prod rows
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod rows
      (polyDecodable_prod polyDecodable_nat rows))))
  have h := fields_poly (x.comp f) ((x.comp a).comp f) ((x.comp a).comp a)
    (w.comp f) ((w.comp a).comp f) (s.comp f) ((s.comp a).comp f) (t.comp f) (t.comp a)
  apply polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) h)
  rintro ⟨u, v⟩
  change verify (unframeBits (firstFrame (delimit (bitEncode u) ++ bitEncode v)),
    unframeBits (afterFrame (delimit (bitEncode u) ++ bitEncode v))) = verify (u, v)
  rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]

/-- **CONNECTED DOMINATING SET on bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem connectedDominatingSetBipartite_mem_NP :
    connectedDominatingSetBipartiteDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 1000 * (Polynomial.X + 1) ^ 2, verify, verify_poly, fun x => ?_⟩
  unfold connectedDominatingSetBipartiteDec
  cases hx : bitDecode (α := ConnectedDominatingSetInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, D, m, V, r, R, hb, ha⟩ := complete hx hw hf
      exact ⟨bitEncode (C, D, m, V, r, R), by simpa using hb,
        (verify_decoded hx (bitDecode_bitEncode _)).trans ha⟩
    · rintro ⟨w, -, ha⟩
      cases hw : bitDecode (α := Witness) w with
      | none => simp [verify, hw] at ha
      | some q =>
        obtain ⟨C, D, m, V, r, R⟩ := q
        exact sound ((verify_decoded hx hw).symm.trans ha)

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetBipartite
