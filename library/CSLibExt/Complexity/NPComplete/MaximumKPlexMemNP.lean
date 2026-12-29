/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumKPlexDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# MAXIMUM K-PLEX belongs to NP

A certificate for an instance `(n, E, c)` is a list `T` of pairs `(v, J)`: the vertices `v`
of a `k`-plex `S` in increasing order, each with the increasing list `J` of the positions in `T`
of its neighbours in `S`. The check `check` asks that `T` has `c` entries, that `c > 0`, that
the vertices increase and are below `n`, and that for each entry the positions increase and are
below `c`, each names a vertex joined to `v` by an edge of `E`, and there are at least `c - k`
of them. The verifier checks well-formedness of the edge list directly on the decoded instance.

The vertex count is only compared, never unrolled. A `k`-plex with more than `k` vertices has no
isolated vertex, so its size is at most `k + 2 |E|`, and the certificate stays polynomially
bounded.

* `check_sound`, `check_complete`: a passing certificate on a well-formed edge list gives a
  well-formed instance with a `k`-plex of size `c`, and a `k`-plex of size `c` of a well-formed
  instance gives a passing certificate (`certificateOf`). It has at most `200 (|x| + k + 1)³` bits
  on an encoding `x` (`length_certificate_le`).
* `checkPoly`: the decoded checks run in polynomial time.
* `maximumKPlexDec_mem_NP`: MAXIMUM K-PLEX belongs to NP for every `k`, and
  `maximumKPlex_mem_NP` for every `k ≥ 1`.

The check and its proofs follow the layout of `ConjunctiveBooleanQueryMemNP`.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumKPlex

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests

/-! ### The check on decoded instances -/

/-- The certificate: the vertices `v` of a `k`-plex in increasing order, each with the positions
`J` of its neighbours in the list. -/
private abbrev Certificate := List (ℕ × List ℕ)

/-- Some edge of `E` joins `a` and `b`, in one orientation or the other. -/
private def joined (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  decide ((a, b) ∈ E ∨ (b, a) ∈ E)

/-- Each entry of `l` is below the next one, and the last is below `top`. -/
private def ascBelow (l : List ℕ) (top : ℕ) : Bool :=
  (l.zip (l.tail ++ [top])).all fun p => decide (p.1 < p.2)

/-- An entry `(v, J)` of the certificate `T`: the positions `J` increase and are below `c`, each
names a vertex of `T` joined to `v`, and there are at least `c - k` of them. -/
private def entryOk (k c : ℕ) (E : List (ℕ × ℕ)) (T : Certificate) (e : ℕ × List ℕ) : Bool :=
  ascBelow e.2 c && e.2.all (fun t => joined E e.1 ((T.map Prod.fst).getD t 0)) &&
    decide (c < e.2.length + (k + 1))

/-- The check of a certificate against a decoded instance `(n, E, c)`. -/
private def check (k : ℕ) (i : MaximumKPlexInstance) (T : Certificate) : Bool :=
  decide (T.length = i.2.2) && decide (0 < i.2.2) && ascBelow (T.map Prod.fst) i.1 &&
    T.all (entryOk k i.2.2 i.2.1 T)

private theorem joined_iff (E : List (ℕ × ℕ)) (a b : ℕ) :
    joined E a b = true ↔ (a, b) ∈ E ∨ (b, a) ∈ E :=
  decide_eq_true_iff

private theorem ascBelow_isChain (top : ℕ) : ∀ l : List ℕ,
    ascBelow l top = true ↔ List.IsChain (· < ·) (l ++ [top])
  | [] => by simp [ascBelow]
  | [a] => by simp [ascBelow]
  | a :: b :: l => by
    have ih := ascBelow_isChain top (b :: l)
    simp only [ascBelow, List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, decide_eq_true_eq, List.isChain_cons_cons] at ih ⊢
    rw [ih]

private theorem ascBelow_iff (top : ℕ) (l : List ℕ) :
    ascBelow l top = true ↔ l.Pairwise (· < ·) ∧ ∀ v ∈ l, v < top := by
  rw [ascBelow_isChain, List.isChain_iff_pairwise, List.pairwise_append]
  simp

private theorem graph_adj {n c : ℕ} {E : List (ℕ × ℕ)} (u v : Fin n) :
    (Graph (n, E, c)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) :=
  SimpleGraph.fromRel_adj _ _ _

/-- **Soundness.** A passing certificate on a well-formed edge list gives a well-formed instance
with a `k`-plex of size `c`. -/
private theorem check_sound {k n c : ℕ} {E : List (ℕ × ℕ)} {T : Certificate}
    (hg : GraphColoring.WellFormed (n, E, n)) (h : check k (n, E, c) T = true) :
    WellFormed (n, E, c) ∧ MaximumKPlexFeasible k (n, E, c) := by
  classical
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hc⟩, hasc⟩, hent⟩ := h
  obtain ⟨hsort, hbelow⟩ := (ascBelow_iff _ _).mp hasc
  refine ⟨⟨hg, hc⟩, ?_⟩
  set L := T.map Prod.fst
  have hLlen : L.length = c := by simp [L, hlen]
  have hnd : L.Nodup := hsort.imp fun h => ne_of_lt h
  let S : Finset (Fin n) := Finset.univ.filter fun u => (u : ℕ) ∈ L
  have hmem : ∀ u : Fin n, u ∈ S ↔ (u : ℕ) ∈ L := fun u => by simp [S]
  have hcard : S.card = c := by
    have hS : S.map Fin.valEmbedding = L.toFinset := by
      ext v
      simp only [Finset.mem_map, Fin.valEmbedding_apply, List.mem_toFinset, hmem]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro hv
        exact ⟨⟨v, hbelow v hv⟩, hv, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, hS, List.toFinset_card_of_nodup hnd, hLlen]
  refine ⟨S, hcard, fun v hv => ?_⟩
  obtain ⟨e, he, hev⟩ : ∃ e ∈ T, e.1 = v.val := by
    simpa [L] using (hmem v).mp hv
  have hok := hent e he
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hJ, hadj⟩, hcount⟩ := hok
  obtain ⟨hJs, hJb⟩ := (ascBelow_iff _ _).mp hJ
  have hpos : ∀ t ∈ e.2, t < L.length := fun t ht => hLlen ▸ hJb t ht
  -- A position of the certificate names the vertex there.
  let f : ℕ → Fin n := fun t =>
    if h : t < L.length then ⟨L[t], hbelow _ (List.getElem_mem h)⟩ else v
  have hf : ∀ t (h : t < L.length), f t = ⟨L[t], hbelow _ (List.getElem_mem h)⟩ :=
    fun t h => by simp [f, h]
  have hle : e.2.length ≤ (S.filter fun u => (Graph (n, E, c)).Adj v u).card := by
    rw [← List.toFinset_card_of_nodup (hJs.imp fun h => ne_of_lt h)]
    apply Finset.card_le_card_of_injOn f
    · intro t ht
      have ht' := List.mem_toFinset.mp ht
      have htl := hpos t ht'
      rw [Finset.mem_coe, Finset.mem_filter, hf t htl, hmem]
      refine ⟨List.getElem_mem htl, ?_⟩
      have hj := hadj t ht'
      rw [List.getD_eq_getElem _ _ htl, hev, joined_iff] at hj
      rw [graph_adj]
      refine ⟨fun hvu => ?_, hj⟩
      have hvu' : v.val = L[t] := congrArg Fin.val hvu
      rcases hj with hj | hj
      · exact (hg.2 _ hj).2.2.1 hvu'
      · exact (hg.2 _ hj).2.2.1 hvu'.symm
    · intro t ht t' ht' htt
      have h1 := hpos t (List.mem_toFinset.mp ht)
      have h2 := hpos t' (List.mem_toFinset.mp ht')
      rw [hf t h1, hf t' h2] at htt
      exact (hnd.getElem_inj_iff).mp (congrArg Fin.val htt)
  rw [hcard]
  omega

/-- The certificate of a set `S` of vertices: its vertices in increasing order, each with the
positions in that order of the vertices joined to it by an edge of `E`. -/
private def certificateOf {n : ℕ} (E : List (ℕ × ℕ)) (S : Finset (Fin n)) : Certificate :=
  ((S.sort (· ≤ ·)).map Fin.val).map fun v =>
    (v, (List.range (S.sort (· ≤ ·)).length).filter fun t =>
      joined E v (((S.sort (· ≤ ·)).map Fin.val).getD t 0))

/-- **Completeness.** A `k`-plex of size `c` of a well-formed instance gives a passing
certificate. -/
private theorem check_complete {k n c : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, c))
    {S : Finset (Fin n)} (hS : S.card = c) (hk : IsKPlex (Graph (n, E, c)) k S) :
    check k (n, E, c) (certificateOf E S) = true := by
  classical
  set Ls := S.sort (· ≤ ·)
  set L := Ls.map Fin.val
  have hLlen : L.length = c := by simp [L, Ls, Finset.length_sort, hS]
  have hLs_sort : Ls.Pairwise (· < ·) :=
    ((Finset.pairwise_sort S (· ≤ ·)).and (Finset.sort_nodup S (· ≤ ·))).imp
      fun h => lt_of_le_of_ne h.1 h.2
  have hL_sort : L.Pairwise (· < ·) := List.pairwise_map.mpr (hLs_sort.imp fun h => h)
  have hcert : certificateOf E S =
      L.map fun v => (v, (List.range L.length).filter fun t => joined E v (L.getD t 0)) := by
    simp [certificateOf, L, Ls]
  have hfst : ((L.map fun v => (v, (List.range L.length).filter fun t =>
      joined E v (L.getD t 0))).map Prod.fst) = L := by
    rw [List.map_map]
    exact List.map_id L
  rw [hcert]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map]
  refine ⟨⟨⟨hLlen, hw.2⟩, ?_⟩, ?_⟩
  · rw [hfst, ascBelow_iff]
    refine ⟨hL_sort, fun v hv => ?_⟩
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
    exact u.isLt
  · intro e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨?_, fun t ht => ?_⟩, ?_⟩
    · rw [ascBelow_iff]
      refine ⟨List.pairwise_lt_range.filter _, fun t ht => ?_⟩
      have := List.mem_range.mp (List.mem_filter.mp ht).1
      omega
    · rw [hfst]
      exact (List.mem_filter.mp ht).2
    · have hu' : u ∈ S := (Finset.mem_sort _).mp hu
      have hkp := hk u hu'
      have hle : (S.filter fun w => (Graph (n, E, c)).Adj u w).card ≤
          ((List.range L.length).filter fun t => joined E u.val (L.getD t 0)).length := by
        refine (Finset.card_le_card_of_injOn (fun w : Fin n => L.idxOf w.val) ?_ ?_).trans
          (List.toFinset_card_le _)
        · intro w hw
          rw [Finset.mem_coe, Finset.mem_filter] at hw
          have hwL : w.val ∈ L := List.mem_map_of_mem ((Finset.mem_sort _).mpr hw.1)
          have hidx := List.idxOf_lt_length_iff.mpr hwL
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range,
            List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx, joined_iff]
          exact ⟨hidx, ((graph_adj u w).mp hw.2).2⟩
        · intro w hw w' hw' hww
          rw [Finset.mem_coe, Finset.mem_filter] at hw
          have hwL : w.val ∈ L := List.mem_map_of_mem ((Finset.mem_sort _).mpr hw.1)
          exact Fin.ext ((List.idxOf_inj hwL).mp hww)
      rw [hS] at hkp
      omega

/-! ### The size of a `k`-plex -/

/-- A `k`-plex with more than `k` vertices has no isolated vertex, so it has at most `k + 2 |E|`
vertices. -/
private theorem card_le_of_isKPlex {k n c : ℕ} {E : List (ℕ × ℕ)} {S : Finset (Fin n)}
    (hk : IsKPlex (Graph (n, E, c)) k S) : S.card ≤ k + 2 * E.length := by
  classical
  by_cases hS : S.card ≤ k
  · omega
  · have hsub : ∀ v ∈ S, (v : ℕ) ∈ E.flatMap fun e => [e.1, e.2] := by
      intro v hv
      have h1 := hk v hv
      have hpos : 0 < (S.filter fun u => (Graph (n, E, c)).Adj v u).card := by omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      have hadj := ((graph_adj v u).mp (Finset.mem_filter.mp hu).2).2
      rcases hadj with h | h
      · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
      · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
    have hle : S.card ≤ (E.flatMap fun e => [e.1, e.2]).toFinset.card :=
      Finset.card_le_card_of_injOn Fin.val (fun v hv => List.mem_toFinset.mpr (hsub v hv))
        (fun a _ b _ h => Fin.ext h)
    have hlen : ∀ l : List (ℕ × ℕ), (l.flatMap fun e => [e.1, e.2]).length = 2 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons e l ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
        omega
    have := List.toFinset_card_le (E.flatMap fun e => [e.1, e.2])
    rw [hlen] at this
    omega

/-! ### Polynomial-time checks on decoded inputs -/

private theorem checksAsc {α : Type} [BitstringEncoding α] {l : α → List ℕ} {n : α → ℕ}
    (hl : Reads l) (hn : Reads n) : Checks (fun x => ascBelow (l x) (n x) = true) := by
  have ha : PolyRaw (fun z : List ℕ × ℕ => ascBelow z.1 z.2) := by
    simp only [ascBelow, ← List.drop_one]
    apply PolyRaw.all_comp
    · exact (PolyRaw.fst.pair ((PolyRaw.fst.drop_comp (PolyRaw.const 1)).append
        PolyRaw.snd.singleton)).comp PolyRaw.zip
    · fun_prop
  obtain ⟨P, hp, ep⟩ := hl.pair hn
  exact ⟨_, hp.comp (polyDecodeThen ha.isPolyTime false), fun hd => by simp [ep hd]⟩

private theorem checkPoly (k : ℕ) : Checks (fun z : MaximumKPlexInstance × Certificate =>
    WellFormed z.1 ∧ check k z.1 z.2 = true) := by
  have h : Reads (fun z : MaximumKPlexInstance × Certificate => z) := Reads.self
  have hn := h.fst.fst
  have hE := h.fst.snd.fst
  have hc := h.fst.snd.snd
  have hpos := Checks.lt (Reads.const 0) hc
  apply Checks.and
  · unfold WellFormed
    apply Checks.and _ hpos
    apply Checks.and
    · have hd : PolyRaw (fun E : List (ℕ × ℕ) => decide (E.dedup = E)) := by fun_prop
      obtain ⟨E, he, ee⟩ := hE
      exact ⟨_, he.comp (polyDecodeThen hd.isPolyTime false), fun hx => by
        simp [ee hx, List.dedup_eq_self]⟩
    · apply Checks.all hE
      exact (Checks.lt Reads.self.snd.fst hn.lift).and ((Checks.lt Reads.self.snd.snd hn.lift).and
        ((Checks.eq Reads.self.snd.fst Reads.self.snd.snd).not.and
          (Checks.edge hE.lift Reads.self.snd.snd Reads.self.snd.fst).not))
  have hv : Reads (fun z : MaximumKPlexInstance × Certificate => z.2.map Prod.fst) := by
    have hm : PolyRaw (fun T : Certificate => T.map Prod.fst) := by fun_prop
    obtain ⟨T, ht, et⟩ := h.snd
    obtain ⟨F, hf, ef⟩ := Decodable.canon (α := Certificate)
    obtain ⟨M, hm, em⟩ := hm
    refine ⟨_, (ht.comp hf).comp hm, fun hd => ?_⟩
    simp only [Function.comp_apply, ef _ _ (et hd), em, bitDecode_bitEncode]
  simp only [check, entryOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, joined_iff]
  apply Checks.and (((Checks.lengthEq h.snd hc).and hpos).and (checksAsc hv hn))
  apply Checks.all h.snd
  have hj : Reads (fun z : (MaximumKPlexInstance × Certificate) × ℕ × List ℕ => z.2.2) :=
    Reads.self.snd.snd
  apply Checks.and _ (Checks.lt hc.lift (Decoded.Readable.add (Decoded.Readable.len hj)
    (Reads.const (k + 1))))
  apply Checks.and (checksAsc hj hc.lift)
  apply Checks.all hj
  have ht : Reads (fun z : ((MaximumKPlexInstance × Certificate) × ℕ × List ℕ) × ℕ =>
      (z.1.1.2.map Prod.fst).getD z.2 0) := Decoded.Readable.get hv.lift.lift Reads.self.snd 0
  exact (Checks.edge hE.lift.lift Reads.self.fst.snd.fst ht).or
    (Checks.edge hE.lift.lift ht Reads.self.fst.snd.fst)

/-! ### The certificate is short -/

private theorem length_encode_entry_le (v : ℕ) (J : List ℕ) (A : ℕ) (hv : v.size ≤ A)
    (hJ : ∀ t ∈ J, t.size ≤ A) :
    (bitEncode (v, J)).length ≤ 2 * A + 1 + J.length * (2 * A + 1) := by
  have h := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le J A hJ
  change (delimit (encodeNat v) ++ bitEncode J).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  omega

/-- On an encoding `x` of an instance with a `k`-plex `S` of size `c`, the certificate
`certificateOf E S` has at most `200 (|x| + k + 1)³` bits. -/
private theorem length_certificate_le {k n c : ℕ} {E : List (ℕ × ℕ)} {x : List Bool}
    (hx : bitDecode (α := MaximumKPlexInstance) x = some (n, E, c)) {S : Finset (Fin n)}
    (hS : S.card = c) (hk : IsKPlex (Graph (n, E, c)) k S) :
    (bitEncode (certificateOf E S)).length ≤ 200 * (x.length + (k + 1)) ^ 3 := by
  have hE := decoded_middle_list_length_le hx
  have hcS := card_le_of_isKPlex hk
  rw [hS] at hcS
  set m := x.length
  have hn : n.size ≤ m + 1 := by
    obtain ⟨N, r, hx', hN, -⟩ := decoded_pair_parts hx
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le N
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      show decodeNat N = n from Option.some.inj hN, BinaryNatEncoding.length_encodeNat] at h
    simp only [m, hx', List.length_append, length_delimit]
    omega
  have hc : c.size ≤ m + 1 := by
    have hcn : c ≤ n := by simpa [hS] using Finset.card_le_univ S
    exact (Nat.size_le_size hcn).trans hn
  have hlenL : (S.sort (· ≤ ·)).length = c := by rw [Finset.length_sort, hS]
  have hentry : ∀ e ∈ certificateOf E S,
      (bitEncode e).length ≤ (2 * (m + 1) + 1) * (c + 1) := by
    intro e he
    simp only [certificateOf, List.mem_map] at he
    obtain ⟨v, ⟨u, -, rfl⟩, rfl⟩ := he
    have hJ := length_encode_entry_le u.val ((List.range (S.sort (· ≤ ·)).length).filter
        fun t => joined E u.val (((S.sort (· ≤ ·)).map Fin.val).getD t 0)) (m + 1)
      ((Nat.size_le_size u.isLt.le).trans hn)
      (fun t ht => by
        have ht' := List.mem_range.mp (List.mem_filter.mp ht).1
        rw [hlenL] at ht'
        exact (Nat.size_le_size ht'.le).trans hc)
    have hJl : ((List.range (S.sort (· ≤ ·)).length).filter fun t =>
        joined E u.val (((S.sort (· ≤ ·)).map Fin.val).getD t 0)).length ≤ c :=
      (List.length_filter_le _ _).trans (by rw [List.length_range, hlenL])
    nlinarith
  have hT := length_bitEncode_list_le hentry
  have hTl : (certificateOf E S).length = c := by
    simp only [certificateOf, List.length_map, hlenL]
  rw [hTl] at hT
  set M := m + (k + 1)
  have h₁ : 2 * (m + 1) + 1 ≤ 3 * M := by omega
  have h₂ : c + 1 ≤ 2 * M := by omega
  have h₃ : (2 * (m + 1) + 1) * (c + 1) ≤ 6 * M ^ 2 := by nlinarith
  have h₄ : c * (2 * ((2 * (m + 1) + 1) * (c + 1)) + 1) ≤ 2 * M * (12 * M ^ 2 + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hM₃ : M ≤ M ^ 3 := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

/-! ### MAXIMUM K-PLEX belongs to NP -/

/-- **MAXIMUM $k$-PLEX belongs to NP for every natural number $k$.** Let $k$ be a natural number.
An instance is a triple $(n, E, c)$ of a natural number $n$, a list $E$ of pairs of natural numbers
and a natural number $c$. It is well formed when $c > 0$, no pair occurs twice in $E$, and every
pair $(u, v)$ in $E$ has $u < n$, $v < n$, $u \ne v$ and $(v, u) \notin E$; then $E$ lists the
edges of a simple graph $G$ on the vertices $\{0, \dots, n - 1\}$. A set $S$ of vertices is a
*$k$-plex* of $G$ when every vertex of $S$ is adjacent to at least $|S| - k$ vertices of $S$, where
the difference is $0$ when $|S| \le k$. The decision problem MAXIMUM $k$-PLEX accepts a bit string
exactly when it decodes, under the canonical bitstring encoding of such triples, to a well-formed
instance whose graph has a $k$-plex with exactly $c$ vertices. It belongs to NP: a yes-instance has
a polynomially bounded certificate checkable in polynomial time.

Source: derived here. -/
public theorem maximumKPlexDec_mem_NP (k : ℕ) : maximumKPlexDec k ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hi : PolyDecodable MaximumKPlexInstance := polyDecodable_prod hn
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn)
  have ht : PolyDecodable Certificate := polyDecodable_list
    (polyDecodable_prod hn (polyDecodable_list hn))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MaximumKPlexFeasible k i)
    (check := fun i T => WellFormed i ∧ check k i T = true) hi ht
    (Polynomial.C 200 * (Polynomial.X + Polynomial.C (k + 1)) ^ 3) (fun x => ?_)
    (checkPoly k) (fun i T h => ?_) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := MaximumKPlexInstance) x <;> simp [maximumKPlexDec, hx]
  · exact check_sound h.1.1 h.2
  · obtain ⟨n, E, c⟩ := i
    obtain ⟨hw, S, hS, hk⟩ := hg
    exact ⟨certificateOf E S, ⟨hw, check_complete hw hS hk⟩, by
      simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X] using length_certificate_le hx hS hk⟩

-- `hk` is kept from the wanted statement; the proof does not use it, as `maximumKPlexDec_mem_NP`
-- holds for every `k`.
set_option linter.unusedVariables false in
/-- **MAXIMUM K-PLEX belongs to NP for every fixed positive integer `k`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
@[nolint unusedArguments]
public theorem maximumKPlex_mem_NP (k : ℕ) (hk : 1 ≤ k) :
    maximumKPlexDec k ∈ Cslib.Complexity.NP :=
  maximumKPlexDec_mem_NP k

end MetaMathlibExt.Complexity.NPComplete.MaximumKPlex
