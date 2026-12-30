/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonianDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# 3-COLORABILITY on k-regular Hamiltonian graphs belongs to NP

For each fixed `k ≥ 4`, `threeColorabilityRegularHamiltonian_mem_NP` proves that 3-COLORABILITY
on `k`-regular Hamiltonian graphs belongs to NP.

The cyclic-list API does not require regularity or a coloring: `cycleCheck` tests a listing,
`hamiltonian_of_cycleCheck` and `cycleCheck_of_isHamiltonianCycle` give its soundness and
completeness, and `polyCycleCheck` gives its polynomial-time bound.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonian

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.Karp.SSVerify (lastF)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring (GraphColoringInstance Graph)

/-! ### Degrees in the graph of an instance -/

-- The entries of the edge list `E` that have `v` as an endpoint.
private def incident (E : List (ℕ × ℕ)) (v : ℕ) : List (ℕ × ℕ) :=
  E.filter fun e => decide (e.1 = v) || decide (e.2 = v)

-- In the graph of a well-formed instance, the degree of a vertex `v` is the number of entries of
-- the edge list with endpoint `v`: every neighbour `w` of `v` comes from exactly one entry,
-- `(v, w)` or `(w, v)`.
private theorem degree_eq_length {n K : ℕ} {E : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, E, K)) (v : Fin n)
    [Fintype ((Graph (n, E, K)).neighborSet v)] :
    (Graph (n, E, K)).degree v = (incident E v).length := by
  classical
  obtain ⟨hnd, hE⟩ := hw
  -- The endpoint other than `v` of an entry that has `v` as an endpoint.
  let f (e : ℕ × ℕ) := if e.1 = v then e.2 else e.1
  have hf : ((incident E v).map f).Nodup := by
    refine (hnd.filter _).map_on fun ⟨a, b⟩ he ⟨c, d⟩ hg h => ?_
    simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, incident] at he hg
    have h₁ := (hE _ he.1).2.2
    dsimp only [f] at h h₁
    grind
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding,
    ← List.length_map f, ← List.toFinset_card_of_nodup hf]
  congr 1
  ext w
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Fin.valEmbedding_apply,
    List.mem_toFinset, List.mem_map, incident, List.mem_filter, Bool.or_eq_true,
    decide_eq_true_eq]
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨u, ⟨-, h | h⟩, rfl⟩
    exacts [⟨_, ⟨h, .inl rfl⟩, by simp [f]⟩, ⟨_, ⟨h, .inr rfl⟩, by simp [f, (hE _ h).2.2.1]⟩]
  · rintro ⟨⟨a, b⟩, ⟨h, rfl | rfl⟩, rfl⟩ <;> obtain ⟨ha, hb, hab, -⟩ := hE _ h
    · exact ⟨⟨b, hb⟩, ⟨fun e => hab (congrArg Fin.val e), .inl h⟩, by simp [f]⟩
    · exact ⟨⟨a, ha⟩, ⟨fun e => hab (congrArg Fin.val e).symm, .inr h⟩, by
        simp [f, show a ≠ v from hab]⟩

/-! ### Canonical binary codes -/

-- The trailing-zero test `lastF false`, which tells the canonical binary codes from the other
-- bit strings, is a finite-state scan that remembers whether the last bit read is `false`.
private theorem polyLastF : IsPolyTime (lastF false) := by
  have key : ∀ (z : Bool) (b : List Bool),
      Cslib.Complexity.PolynomialEncoding.StreamScan.scan (fun _ c => (!c, [])) (fun z => [z]) z
        b = [lastF z b] := by
    intro z b
    induction b generalizing z with
    | nil => rfl
    | cons c b ih =>
      simp only [Cslib.Complexity.PolynomialEncoding.StreamScan.scan, List.nil_append, ih, lastF]
  have h := polyHead (Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan
    (fun (_ c : Bool) => (!c, ([] : List Bool))) (fun z => [z]) false)
  simpa only [key, List.headD_cons] using h

/-! ### The check on raw bit strings -/

/-- Check a cyclic listing against a binary vertex count and a framed edge list. The listing must
contain each vertex exactly once, canonically encoded, and every step including the closing edge
must be present. Counts below three are rejected. -/
public def cycleCheck (N E p : List Bool) : Bool :=
  decide (2 < decodeNat N) && frameCountEq N p &&
    allF (fun M a => decide (decodeNat a < decodeNat M)) N p &&
    allF (fun _ a => !lastF false a) [] p && countCheck false p [true, true] &&
    all2 (fun F a b => anyF (fun t e => decide (s(decodeNat (firstFrame e),
      decodeNat (afterFrame e)) = s(decodeNat (firstFrame t), decodeNat (afterFrame t))))
        (delimit a ++ b) F) E p (afterFrame p ++ delimit (firstFrame p))

-- On the canonical code of a nonempty listing, for a raw vertex count that decodes to `n` and a
-- raw edge list that decodes to `E`, `cycleCheck` tests that `n > 2`, that the `n` listed vertices
-- are distinct and below `n`, and that consecutive ones, the last and the first included, are
-- joined by entries of `E`.
private theorem cycleCheck_cons {N Er : List Bool} {n : ℕ} {E : List (ℕ × ℕ)}
    (hN : decodeNat N = n) (hE : bitDecode Er = some E) (a : ℕ) (t : List ℕ) :
    cycleCheck N Er (bitEncode (a :: t)) = true ↔ 2 < n ∧ (a :: t).length = n ∧
      (∀ v ∈ a :: t, v < n) ∧ (a :: t).Nodup ∧
        (a :: t ++ [a]).IsChain fun u v => (u, v) ∈ E ∨ (v, u) ∈ E := by
  have hrot : afterFrame (bitEncode (a :: t)) ++ delimit (firstFrame (bitEncode (a :: t))) =
      bitEncode (t ++ [a]) := by
    simp [PolyRaw.encode_cons, PolyRaw.encode_append, PolyRaw.encode_nil]
  have hdec (v : ℕ) (b : List Bool) (hb : bitDecode b = some v) : decodeNat b = v :=
    Option.some.inj hb
  have hnd : countCheck false (bitEncode (a :: t)) [true, true] = true ↔ (a :: t).Nodup := by
    rw [PolyRaw.encode_list, ← List.nodup_map_iff (f := bitEncode)
      Computability.encodingNatBool.encode_injective, List.nodup_iff_count_le_one]
    simp only [countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true, List.length_cons,
      List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
    refine ⟨fun h b => ?_, fun h b _ => Nat.lt_succ_of_le (h b)⟩
    by_cases hb : b ∈ (a :: t).map bitEncode
    · exact Nat.le_of_lt_succ (h b hb)
    · exact (List.count_eq_zero_of_not_mem hb).trans_le zero_le_one
  have hcan : allF (fun _ a => !lastF false a) [] (bitEncode (a :: t)) = true := by
    rw [PolyRaw.encode_list]
    simp only [allF, undelimitBlocks_flatten_delimit, List.all_eq_true, List.mem_map]
    rintro _ ⟨v, -, rfl⟩
    rw [PolyRaw.encode_nat, Cslib.Complexity.Karp.SSVerify.lastF_encodeNat, Bool.not_false]
  rw [cycleCheck, hrot, all2_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)
      (Q := fun u v => E.any fun e => decide (s(e.1, e.2) = s(u, v))) fun y z u v hy hz =>
        anyF_decode hE fun b e hb => by
          simp only [firstFrame_delimit, afterFrame_delimit, hdec _ _ hy, hdec _ _ hz,
            hdec _ _ (decode_pair_fields hb).1, hdec _ _ (decode_pair_fields hb).2],
    allF_decode (bitDecode_bitEncode _) (Q := fun v => decide (v < n)) fun y v hy => by
      rw [hdec _ _ hy, hN], frameCountEq_decode (bitDecode_bitEncode _), hN,
    List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hcan, hnd, List.all_eq_true, List.any_eq_true,
    Sym2.eq_iff, and_true, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr (by simp) ?_
  refine ⟨fun h u v huv => ?_, fun h ⟨u, v⟩ huv => ?_⟩
  · obtain ⟨_, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h _ huv
    exacts [.inl he, .inr he]
  · exact (h huv).elim (fun he => ⟨_, he, .inl ⟨rfl, rfl⟩⟩) fun he => ⟨_, he, .inr ⟨rfl, rfl⟩⟩

/-- If the vertex count and edge list decode to a well-formed graph and the cyclic listing passes,
the graph is Hamiltonian and every vertex occurs among the edge endpoints. -/
public theorem hamiltonian_of_cycleCheck {N Er p : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hN : decodeNat N = n) (hE : bitDecode Er = some E) (hw : GraphColoring.WellFormed (n, E, K))
    (h : cycleCheck N Er p = true) :
    (Graph (n, E, K)).IsHamiltonian ∧ ∀ v : Fin n, (v : ℕ) ∈ E.map Prod.fst ++ E.map Prod.snd := by
  obtain ⟨c, rfl⟩ : ∃ c : List ℕ, p = bitEncode c := by
    simp only [cycleCheck, Bool.and_eq_true] at h
    obtain ⟨⟨⟨-, hcan⟩, -⟩, -⟩ := h
    cases hp : undelimitBlocks p with
    | none => simp [allF, hp] at hcan
    | some ps =>
      obtain rfl := blocks_decode_sound hp
      simp only [allF, undelimitBlocks_flatten_delimit, List.all_eq_true, Bool.not_eq_true'] at hcan
      have hps : (ps.map decodeNat).map bitEncode = ps := by
        rw [List.map_map]
        exact (List.map_congr_left fun b hb =>
          (Cslib.Complexity.Karp.SSVerify.encodeNat_decodeNat_iff b).mpr (hcan b hb)).trans
            (List.map_id ps)
      exact ⟨ps.map decodeNat, by rw [PolyRaw.encode_list, hps]⟩
  cases c with
  | nil =>
    simp only [cycleCheck, frameCountEq_decode (bitDecode_bitEncode _), Bool.and_eq_true,
      decide_eq_true_eq, List.length_nil] at h
    omega
  | cons a t =>
    obtain ⟨h3, hlen, hlt, hnd, hchain⟩ := (cycleCheck_cons hN hE a t).mp h
    -- The listing as a list of vertices of the graph.
    obtain ⟨l, hl⟩ : ∃ l : List (Fin n), l.map Fin.val = a :: t := CanLift.prf _ hlt
    obtain ⟨b, s, rfl⟩ : ∃ b s, l = b :: s := List.exists_cons_of_ne_nil (by rintro rfl; simp at hl)
    have hbs : (b :: s ++ [b]).map Fin.val = a :: t ++ [a] := by simp_all
    rw [← hl, List.nodup_map_iff Fin.val_injective] at hnd
    rw [← hbs, List.isChain_map] at hchain
    have hls : s.length + 1 = n := by simpa using (congrArg List.length hl).trans hlen
    have hH : (Graph (n, E, K)).IsHamiltonian := by
      refine SimpleGraph.IsHamiltonian.of_cyclic_list _ (b :: s ++ [b]) (by simp) (by simp)
        (hchain.imp fun u v he => ⟨?_, he⟩) ?_ (fun v => ?_) (by simp; omega)
      · rintro rfl
        rcases he with he | he <;> exact (hw.2 _ he).2.2.1 rfl
      · rw [List.cons_append, List.tail_cons, List.nodup_append_comm]
        simpa using hnd
      · have hv : v ∈ b :: s := by
          rw [← List.mem_toFinset, Finset.eq_univ_of_card (b :: s).toFinset
            (by rw [List.toFinset_card_of_nodup hnd, Fintype.card_fin]; exact hls)]
          exact Finset.mem_univ v
        simpa [or_comm] using hv
    refine ⟨hH, fun v => ?_⟩
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h3.le
    obtain ⟨w, hvw⟩ := hH.connected.preconnected.exists_adj_of_nontrivial v
    rcases hvw.2 with he | he
    · exact List.mem_append_left _ (List.mem_map_of_mem he)
    · exact List.mem_append_right _ (List.mem_map_of_mem he)

/-- If `N` decodes to the vertex count `n` and `Er` decodes to the edge list `E`, dropping the
opening vertex of a Hamiltonian cycle in `Graph (n, E, K)` gives a listing accepted by
`cycleCheck N Er`. -/
public theorem cycleCheck_of_isHamiltonianCycle {N Er : List Bool} {n K : ℕ}
    {E : List (ℕ × ℕ)} (hN : decodeNat N = n) (hE : bitDecode Er = some E) {a b : Fin n}
    (hab : (Graph (n, E, K)).Adj a b) (q : (Graph (n, E, K)).Walk b a)
    (hp : (SimpleGraph.Walk.cons hab q).IsHamiltonianCycle) :
    cycleCheck N Er (bitEncode (q.support.map Fin.val)) = true := by
  have hsupp : q.support.Nodup := by simpa using hp.isCycle.support_nodup
  have hlen : q.support.length = n := by
    simpa only [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_cons, Fintype.card_fin]
      using hp.length_eq
  have h3 := hp.isCycle.three_le_length
  have hchain := (q.concat hab).isChain_adj_support
  rw [SimpleGraph.Walk.length_cons, ← SimpleGraph.Walk.length_support, hlen] at h3
  rw [SimpleGraph.Walk.support_concat] at hchain
  rw [← q.cons_tail_support] at hsupp hlen hchain ⊢
  rw [List.map_cons, cycleCheck_cons hN hE, ← List.map_cons]
  refine ⟨h3, by simpa using hlen, by simp, hsupp.map Fin.val_injective, ?_⟩
  rw [← List.map_singleton (f := Fin.val), ← List.map_append, List.isChain_map]
  exact hchain.imp fun _ _ h => h.2

/-! ### The check of a cyclic listing is polynomial-time -/

/-- If `N`, `E`, and `P` each extract their field in polynomial time from the same input `s`,
then checking the cyclic listing with `cycleCheck (N s) (E s) (P s)` takes polynomial time in `s`.
-/
public theorem polyCycleCheck {N E P : List Bool → List Bool} (hN : IsPolyTime N)
    (hE : IsPolyTime E) (hP : IsPolyTime P) :
    IsPolyTime fun s => cycleCheck (N s) (E s) (P s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hconst (b : List Bool) : IsPolyTime fun _ : List Bool => b := (PolyRaw.const b).isPolyTime
  -- The test of an entry `e` against a raw pair `t`, read on `delimit t ++ e`.
  have hJoins : IsPolyTime fun s => decide (s(decodeNat (firstFrame (afterFrame s)),
      decodeNat (afterFrame (afterFrame s))) =
        s(decodeNat (firstFrame (firstFrame s)), decodeNat (afterFrame (firstFrame s)))) := by
    have h := combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
        (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
        (polyNatEq (hA.comp hA) (hF.comp hF)))
    convert h using 2 with s
    simp only [Function.comp_apply, Sym2.eq_iff, Bool.decide_or, Bool.decide_and]
  have hAdj := polyAnyF (P := fun t e => decide (s(decodeNat (firstFrame e),
      decodeNat (afterFrame e)) = s(decodeNat (firstFrame t), decodeNat (afterFrame t))))
    hJoins (polyPack (hA.comp hF) (hA.comp hA)) hF
  have hRot : IsPolyTime fun s => afterFrame (P s) ++ delimit (firstFrame (P s)) :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hP.comp hA)
      ((hP.comp hF).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNatLt (hconst [false, true]) hN) (polyFrameCountEq hN hP))
    (polyAllF (P := fun M a => decide (decodeNat a < decodeNat M)) (polyNatLt hA hF) hN hP))
    (polyAllF (P := fun _ a => !lastF false a) (polyNotB (hA.comp polyLastF)) (hconst []) hP))
    ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hP (hconst [true, true])).comp
      (isPolyTime_countCheck false)))
    (polyAll2 (P := fun F a b => anyF (fun t e => decide (s(decodeNat (firstFrame e),
      decodeNat (afterFrame e)) = s(decodeNat (firstFrame t), decodeNat (afterFrame t))))
        (delimit a ++ b) F) hAdj hE hP hRot)
  convert h using 2 with s
  have h2 : decodeNat [false, true] = 2 := rfl
  simp only [cycleCheck, Function.comp_apply, h2]

-- If `n`, `E` and `p` are raw polynomial-time maps, then so is `cycleCheck` on the canonical codes
-- of their values.
private theorem polyRaw_cycleCheck {α : Type} [BitstringEncoding α] {n : α → ℕ}
    {E : α → List (ℕ × ℕ)} {p : α → List ℕ} (hn : PolyRaw n) (hE : PolyRaw E) (hp : PolyRaw p) :
    PolyRaw fun a => cycleCheck (bitEncode (n a)) (bitEncode (E a)) (bitEncode (p a)) := by
  obtain ⟨N, hN, eN⟩ := hn
  obtain ⟨F, hF, eF⟩ := hE
  obtain ⟨P, hP, eP⟩ := hp
  exact ⟨_, polyBit (polyCycleCheck hN hF hP), fun a => by
    simp only [eN, eF, eP, PolyRaw.encode_bool]⟩

/-! ### The verifier -/

-- The check of an instance `(n, E, K)` and a certificate `(p, c)`: a listing `p` of the vertices
-- along a Hamiltonian cycle and a list `c` whose entry at a vertex, modulo `3`, is its color. The
-- instance is well formed with `K = 3`, every endpoint of an entry of `E` lies on exactly `k`
-- entries, and the endpoints of an entry have different colors. The listing passes `cycleCheck`,
-- except that a single vertex passes with any listing, and only for `k = 0`.
private def check (k : ℕ) (z : GraphColoringInstance × List ℕ × List ℕ) : Bool :=
  decide (z.1.2.1.dedup = z.1.2.1) && decide (z.1.2.2 = 3) &&
    z.1.2.1.all (fun e => decide (e.1 < z.1.1) && decide (e.2 < z.1.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ z.1.2.1) && decide ((incident z.1.2.1 e.1).length = k) &&
      decide ((incident z.1.2.1 e.2).length = k) &&
      !decide (z.2.2.getD e.1 0 % 3 = z.2.2.getD e.2 0 % 3)) &&
    (decide (z.1.1 = 1) && decide (k = 0) ||
      cycleCheck (bitEncode z.1.1) (bitEncode z.1.2.1) (bitEncode z.2.1))

attribute [local fun_prop] BinaryNatGcd.mod2 polyRaw_cycleCheck in
private theorem polyRaw_check (k : ℕ) : PolyRaw (check k) := by
  unfold check incident
  fun_prop

private theorem check_iff {k n K : ℕ} {E : List (ℕ × ℕ)} {p c : List ℕ} :
    check k ((n, E, K), p, c) = true ↔ GraphColoring.WellFormed (n, E, K) ∧ K = 3 ∧
      (∀ e ∈ E, (incident E e.1).length = k ∧ (incident E e.2).length = k ∧
        c.getD e.1 0 % 3 ≠ c.getD e.2 0 % 3) ∧
      (n = 1 ∧ k = 0 ∨ cycleCheck (bitEncode n) (bitEncode E) (bitEncode p) = true) := by
  simp only [check, GraphColoring.WellFormed, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self, and_assoc,
    forall_and, ne_eq]
  tauto

-- **Soundness.** An instance with a certificate that passes the check is a yes-instance.
private theorem sound {k : ℕ} {i : GraphColoringInstance} {w : List ℕ × List ℕ}
    (h : check k (i, w) = true) : WellFormed k i ∧ GraphColoring.GraphColoringFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨p, c⟩ := w
  obtain ⟨hw, rfl, hE, hham⟩ := check_iff.mp h
  have hcol : (Graph (n, E, 3)).Colorable 3 :=
    ⟨.mk (fun v => ⟨c.getD v 0 % 3, Nat.mod_lt _ (by decide)⟩) fun huv he =>
      huv.2.elim (fun h => (hE _ h).2.2 (congrArg Fin.val he))
        fun h => (hE _ h).2.2 (congrArg Fin.val he.symm)⟩
  rcases hham with ⟨rfl, rfl⟩ | hcyc
  · exact ⟨⟨hw, rfl, fun v => SimpleGraph.degree_eq_zero_of_subsingleton v,
      SimpleGraph.IsHamiltonian.of_card_eq_one (by simp)⟩, hcol⟩
  · obtain ⟨hH, hall⟩ :=
      hamiltonian_of_cycleCheck (decode_encodeNat n) (bitDecode_bitEncode E) hw hcyc
    refine ⟨⟨hw, rfl, fun v => ?_, hH⟩, hcol⟩
    rw [degree_eq_length hw v]
    rcases List.mem_append.mp (hall v) with hv | hv <;>
      obtain ⟨e, he, hev⟩ := List.mem_map.mp hv <;> rw [← hev]
    exacts [(hE e he).1, (hE e he).2.1]

-- **Completeness.** A yes-instance has a certificate that passes the check, of encoded length at
-- most `10 (b + 1) ^ 2`, where `b` is the length of the encoding of the instance: the vertices
-- along a Hamiltonian cycle (an empty listing for a single vertex), and the colors of the vertices
-- `0, …, n - 1` in a proper coloring.
private theorem complete {k : ℕ} {i : GraphColoringInstance} (hi : WellFormed k i)
    (hf : GraphColoring.GraphColoringFeasible i) :
    ∃ w : List ℕ × List ℕ, check k (i, w) = true ∧
      (bitEncode w).length ≤ 10 * ((bitEncode i).length + 1) ^ 2 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, hK, hreg, hham⟩ := hi
  dsimp only at hK
  subst hK
  obtain ⟨col⟩ := hf
  -- The listing of the cycle.
  obtain ⟨p, hpl, hpn, hcyc, hnE⟩ : ∃ p : List ℕ, p.length ≤ n ∧ (∀ a ∈ p, a < n) ∧
      (n = 1 ∧ k = 0 ∨ cycleCheck (bitEncode n) (bitEncode E) (bitEncode p) = true) ∧
        n ≤ 2 * E.length + 1 := by
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨[], by simp, by simp, .inl ⟨rfl, (hreg 0).symm.trans
        (SimpleGraph.degree_eq_zero_of_subsingleton _)⟩, by omega⟩
    · obtain ⟨a, w, hp⟩ := hham (by simpa using hn1)
      cases w with
      | nil => exact absurd hp.isCycle.not_nil (by simp)
      | cons hab q =>
        have hc := cycleCheck_of_isHamiltonianCycle (decode_encodeNat n) (bitDecode_bitEncode E)
          hab q hp
        have hsub : List.range n ⊆ E.map Prod.fst ++ E.map Prod.snd := fun v hv =>
          (hamiltonian_of_cycleCheck (decode_encodeNat n) (bitDecode_bitEncode E) hw hc).2
            ⟨v, List.mem_range.mp hv⟩
        refine ⟨_, ?_, by simp, .inr hc, ?_⟩
        · simpa [SimpleGraph.Walk.length_support] using hp.length_eq.le
        · have := (List.nodup_range.subperm hsub).length_le
          simp only [List.length_range, List.length_append, List.length_map] at this
          omega
  have hget {a : ℕ} (ha : a < n) :
      (List.ofFn fun v => (col v).val).getD a 0 % 3 = (col ⟨a, ha⟩).val := by
    rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_ofFn]
    exact Nat.mod_eq_of_lt (col _).isLt
  refine ⟨(p, List.ofFn fun v => (col v).val), check_iff.mpr ⟨hw, rfl, fun e he => ?_, hcyc⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hw.2 e he
    refine ⟨(degree_eq_length hw ⟨e.1, h₁⟩).symm.trans (hreg _),
      (degree_eq_length hw ⟨e.2, h₂⟩).symm.trans (hreg _), ?_⟩
    rw [hget h₁, hget h₂]
    exact fun h => col.valid (v := ⟨e.1, h₁⟩) (w := ⟨e.2, h₂⟩)
      ⟨fun h => h₃ (congrArg Fin.val h), .inl he⟩ (Fin.ext h)
  · have hB : n ≤ (bitEncode ((n, E, 3) : GraphColoringInstance)).length + 1 ∧
        2 ≤ (bitEncode ((n, E, 3) : GraphColoringInstance)).length := by
      have := PolyRaw.length_le_encode_list E
      simp only [PolyRaw.length_encode_prod]
      omega
    generalize (bitEncode ((n, E, 3) : GraphColoringInstance)).length = b at hB ⊢
    have h₁ := bounded_nat_list_encode_length_le p (b + 1) (by omega) fun a ha =>
      (hpn a ha).trans_le hB.1
    have h₂ := bounded_nat_list_encode_length_le (List.ofFn fun v => (col v).val) (b + 1)
      (by simpa using hB.1) fun a ha => by
        obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
        exact (show (col v).val < 3 from (col v).isLt).trans_le (by omega)
    rw [PolyRaw.length_encode_prod]
    nlinarith

/-! ### Membership in NP -/

-- `_hk` is kept from the wanted statement; the check works for every `k`.
/-- **3-COLORABILITY on `k`-regular Hamiltonian graphs belongs to NP for every fixed `k ≥ 4`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeColorabilityRegularHamiltonian_mem_NP (k : ℕ) (_hk : 4 ≤ k) :
    threeColorabilityRegularHamiltonianDec k ∈ Cslib.Complexity.NP := by
  have cn : PolyCanonical ℕ := polyCanonical_nat
  have dn : PolyDecodable ℕ := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn))
    (P := fun i => WellFormed k i ∧ GraphColoring.GraphColoringFeasible i) (fun x => ?_)
    (polyRaw_check k) (fun _ _ => sound) (Polynomial.C 10 * (Polynomial.X + 1) ^ 2)
    fun i hi => by simpa using complete hi.1 hi.2
  unfold threeColorabilityRegularHamiltonianDec
  cases bitDecode (α := GraphColoringInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonian
