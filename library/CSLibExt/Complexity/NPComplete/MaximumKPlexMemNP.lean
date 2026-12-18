/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumKPlexDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MAXIMUM K-PLEX belongs to NP

A certificate for an instance `(n, E, c)` has two parts.

* A certificate of GRAPH COLORING for `(n, E, n)`, checked by
  `GraphColoring.Verification.gcCheck`. Every graph on `n` vertices is `n`-colorable, so this part
  only checks that the edge list `E` is well formed.
* A list `T` of pairs `(v, J)`: the vertices `v` of a `k`-plex `S` in increasing order, each with
  the increasing list `J` of the positions in `T` of its neighbours in `S`. The check `check`
  asks that `T` has `c` entries, that `c > 0`, that the vertices increase and are below `n`, and
  that for each entry the positions increase and are below `c`, each names a vertex joined to `v`
  by an edge of `E`, and there are at least `c - k` of them.

The vertex count is only compared, never unrolled. A `k`-plex with more than `k` vertices has no
isolated vertex, so its size is at most `k + 2 |E|`, and the certificate stays polynomially
bounded.

* `check_sound`, `check_complete`: a passing certificate on a well-formed edge list gives a
  well-formed instance with a `k`-plex of size `c`, and a `k`-plex of size `c` gives a passing
  certificate (`certificateOf`). With the GRAPH COLORING part, the certificate has at most
  `200 (|x| + k + 1)³` bits on an encoding `x` (`length_certificate_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `maximumKPlexDec_mem_NP`: MAXIMUM K-PLEX belongs to NP for every `k`, and
  `maximumKPlex_mem_NP` for every `k ≥ 1`.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumKPlex

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit polyPair)

/-! ### The check on decoded instances -/

/-- The certificate: the vertices `v` of a `k`-plex in increasing order, each with the positions
`J` of its neighbours in the list. -/
private abbrev Certificate := List (ℕ × List ℕ)

/-- Some edge of `E` joins `a` and `b`, in one orientation or the other. -/
private def joined (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  E.any fun e => (decide (e.1 = a) && decide (e.2 = b)) || (decide (e.1 = b) && decide (e.2 = a))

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
    joined E a b = true ↔ (a, b) ∈ E ∨ (b, a) ∈ E := by
  simp only [joined, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, y⟩, hm, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact Or.inl hm
    · exact Or.inr hm
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

private theorem ascBelow_iff (top : ℕ) : ∀ l : List ℕ,
    ascBelow l top = true ↔ l.Pairwise (· < ·) ∧ ∀ v ∈ l, v < top
  | [] => by simp [ascBelow]
  | [a] => by simp [ascBelow]
  | a :: b :: l => by
    have ih := ascBelow_iff top (b :: l)
    have he : ascBelow (a :: b :: l) top = (decide (a < b) && ascBelow (b :: l) top) := by
      simp [ascBelow]
    rw [he, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hab, hp, ht⟩
      refine ⟨List.Pairwise.cons (fun v hv => ?_) hp, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact hab
        · exact hab.trans (List.rel_of_pairwise_cons hp hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact hab.trans (ht _ (List.mem_cons_self ..))
        · exact ht _ hv
    · rintro ⟨hp, ht⟩
      exact ⟨List.rel_of_pairwise_cons hp (List.mem_cons_self ..), hp.of_cons,
        fun v hv => ht v (List.mem_cons_of_mem _ hv)⟩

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

/-! ### The check on raw bit strings -/

/-- The keys of consecutive frames of `xs` increase, and the last is below the key of `top`. -/
private def ascRaw (key : List Bool → List Bool) (xs top : List Bool) : Bool :=
  xs.isEmpty ||
    all2 (fun _ a b => decide (decodeNat (key a) < decodeNat (key b))) [] xs
      (afterFrame xs ++ delimit top)

/-- An edge `e` that joins `a` and `b`, read on `delimit (delimit a ++ b) ++ e`. -/
private def edgeRaw (ab e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame ab)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame ab))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame ab)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame ab)))

/-- The vertex at position `t` of the certificate `W` is joined to `v` by an edge of `E`, read on
`delimit (delimit v ++ (delimit W ++ E)) ++ t`. -/
private def adjRaw (ctx t : List Bool) : Bool :=
  anyF edgeRaw
    (delimit (firstFrame ctx) ++ firstFrame (frameAt t (firstFrame (afterFrame ctx))))
    (afterFrame (afterFrame ctx))

/-- An entry `e` of the certificate `W`, read on `delimit (delimit c ++ (delimit W ++ E)) ++ e`. -/
private def entryRaw (k : ℕ) (ctx e : List Bool) : Bool :=
  ascRaw id (afterFrame e) (firstFrame ctx) &&
    allF adjRaw (delimit (firstFrame e) ++ afterFrame ctx) (afterFrame e) &&
    frameLt (firstFrame ctx) (afterFrame e ++ List.replicate (k + 1) false)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (k : ℕ) (x w : List Bool) : Bool :=
  frameCountEq (afterFrame (afterFrame x)) w && !(afterFrame (afterFrame x)).isEmpty &&
    ascRaw firstFrame w (delimit (firstFrame x)) &&
    allF (entryRaw k) (delimit (afterFrame (afterFrame x)) ++
      (delimit w ++ firstFrame (afterFrame x))) w

/-! ### Delegating the edge list to GRAPH COLORING -/

-- The glue of this section, the map of an encoded instance `(n, E, c)` to the GRAPH COLORING
-- instance `(n, E, n)` and the fact that GRAPH COLORING accepts it exactly when the edge list is
-- well formed, is repeated in sibling membership proofs, which may later share one lemma.

/-- An encoded instance `(n, E, c)` to the encoded GRAPH COLORING instance `(n, E, n)`. -/
private def reduce (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

private theorem decode_pair_of {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β} (hp : bitDecode p = some a) (hr : bitDecode r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp [hp, hr]

private theorem decode_reduce {x : List Bool} {n c : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := MaximumKPlexInstance) x = some (n, E, c)) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (reduce x) = some (n, E, n) := by
  obtain ⟨N, r, rfl, hN, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Es, C, rfl, hE, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  simp only [reduce, firstFrame_delimit, afterFrame_delimit]
  exact decode_pair_of hN (decode_pair_of hE hN)

private theorem length_reduce_le {x : List Bool} {n c : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := MaximumKPlexInstance) x = some (n, E, c)) :
    (reduce x).length ≤ 2 * x.length := by
  obtain ⟨N, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Es, C, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  simp only [reduce, firstFrame_delimit, afterFrame_delimit, List.length_append, length_delimit]
  omega

/-- GRAPH COLORING accepts `(n, E, n)` exactly when the edge list is well formed: every graph on
`n` vertices is `n`-colorable. -/
private theorem graphColoringDec_reduce {x : List Bool} {n c : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := MaximumKPlexInstance) x = some (n, E, c)) (hw : WellFormed (n, E, c)) :
    GraphColoring.graphColoringDec (reduce x) = true := by
  classical
  unfold GraphColoring.graphColoringDec
  rw [decode_reduce hx]
  simp only [decide_eq_true_eq]
  refine ⟨hw.1, ?_⟩
  have h := (GraphColoring.Graph (n, E, n)).colorable_of_fintype
  rwa [Fintype.card_fin] at h

private theorem wellFormed_of_gcCheck {x w : List Bool} {n c : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := MaximumKPlexInstance) x = some (n, E, c))
    (h : GraphColoring.Verification.gcCheck (reduce x) w = true) :
    GraphColoring.WellFormed (n, E, n) := by
  unfold GraphColoring.Verification.gcCheck at h
  rw [decode_reduce hx] at h
  cases hw : bitDecode (α := List (ℕ × ℕ)) w with
  | none => rw [hw] at h; simp at h
  | some cs =>
    rw [hw] at h
    exact (GraphColoring.Verification.sound h).1

private theorem polyReduce : IsPolyTime reduce :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

-- A decoded list is a sequence of frames whose payloads decode, as in `FrameLoop`.
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem map_eq_of_forall₂ {α : Type} [BitstringEncoding α] (g : List Bool → ℕ)
    (f : α → ℕ) (hf : ∀ b a, bitDecode (α := α) b = some a → g b = f a) :
    ∀ {bs : List (List Bool)} {as : List α},
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as → bs.map g = as.map f
  | _, _, .nil => rfl
  | _, _, .cons hba h => by simp [hf _ _ hba, map_eq_of_forall₂ g f hf h]

private theorem firstFrame_delimit' (p : List Bool) : firstFrame (delimit p) = p := by
  simpa using firstFrame_delimit p []

private theorem ascRaw_eq {α : Type} [BitstringEncoding α] (key : List Bool → List Bool)
    (f : α → ℕ) (hf : ∀ b a, bitDecode (α := α) b = some a → decodeNat (key b) = f a)
    {xs : List Bool} {as : List α} (hxs : bitDecode (α := List α) xs = some as)
    (top : List Bool) :
    ascRaw key xs top = ascBelow (as.map f) (decodeNat (key top)) := by
  obtain ⟨bs, hb, hfa⟩ := frames_of_decode hxs
  have ex : xs = (bs.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hmap := map_eq_of_forall₂ (fun b => decodeNat (key b)) f hf hfa
  subst ex
  cases bs with
  | nil =>
    cases hfa
    rfl
  | cons b bs =>
    have hafter : afterFrame ((b :: bs).map delimit).flatten ++ delimit top =
        ((bs ++ [top]).map delimit).flatten := by
      simp
    have hne : (((b :: bs).map delimit).flatten).isEmpty = false := by
      cases b <;> rfl
    have hlen : decide ((b :: bs).length = (bs ++ [top]).length) = true := by simp
    have htail : ((b :: bs).map fun b => decodeNat (key b)).tail ++ [decodeNat (key top)] =
        (bs ++ [top]).map fun b => decodeNat (key b) := by simp
    rw [ascRaw, hne, Bool.false_or, hafter, all2_frames, ← hmap, ascBelow, hlen, Bool.true_and,
      htail, List.zip_map, List.all_map]
    rfl

private theorem replicate_false_eq (m : ℕ) :
    List.replicate m false = ((List.replicate m ([] : List Bool)).map delimit).flatten := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.replicate_succ, List.map_cons, List.flatten_cons, ← ih]
    rfl

private theorem frameLt_pad {J : List Bool} {Jl : List ℕ} (hJ : bitDecode J = some Jl)
    (C : List Bool) (m : ℕ) :
    frameLt C (J ++ List.replicate m false) = decide (decodeNat C < Jl.length + m) := by
  obtain ⟨bs, hb, hf⟩ := frames_of_decode hJ
  have ex : J = (bs.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hpad : J ++ List.replicate m false = ((bs ++ List.replicate m []).map delimit).flatten := by
    rw [List.map_append, List.flatten_append, ← ex, ← replicate_false_eq]
  unfold frameLt
  rw [hpad, undelimitBlocks_flatten_delimit]
  simp [hf.length_eq]

-- The vertex at a binary position of a decoded certificate, and `0` past its end.
private theorem frameAt_fst {W : List Bool} {T : Certificate} (hW : bitDecode W = some T)
    (t : List Bool) :
    decodeNat (firstFrame (frameAt t W)) = (T.map Prod.fst).getD (decodeNat t) 0 := by
  by_cases h : decodeNat t < T.length
  · have hd := frameAt_decode hW h
    rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
    generalize T[decodeNat t] = e at hd
    obtain ⟨v, J⟩ := e
    exact decodeNat_eq_of_decode (decode_pair_fields hd).1
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    obtain ⟨bs, hb, hf⟩ := frames_of_decode hW
    have he : frameAt t W = [] := by
      simp only [frameAt, hb]
      exact List.getD_eq_default _ _ (by rw [hf.length_eq]; omega)
    rw [he]
    rfl

private theorem edgeRaw_eq (A B e : List Bool) {p : ℕ × ℕ} (he : bitDecode e = some p) :
    edgeRaw (delimit A ++ B) e =
      ((decide (p.1 = decodeNat A) && decide (p.2 = decodeNat B)) ||
        (decide (p.1 = decodeNat B) && decide (p.2 = decodeNat A))) := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  simp only [edgeRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode h₁,
    decodeNat_eq_of_decode h₂]

private theorem adjRaw_eq (V W Es t : List Bool) {T : Certificate} {E : List (ℕ × ℕ)}
    (hW : bitDecode W = some T) (hE : bitDecode Es = some E) :
    adjRaw (delimit V ++ (delimit W ++ Es)) t =
      joined E (decodeNat V) ((T.map Prod.fst).getD (decodeNat t) 0) := by
  simp only [adjRaw, firstFrame_delimit, afterFrame_delimit]
  rw [anyF_decode hE (fun e p he => edgeRaw_eq _ _ e he), frameAt_fst hW]
  rfl

private theorem entryRaw_eq (k : ℕ) (C W Es e : List Bool) {T : Certificate}
    {E : List (ℕ × ℕ)} {entry : ℕ × List ℕ} (hW : bitDecode W = some T)
    (hE : bitDecode Es = some E) (he : bitDecode e = some entry) :
    entryRaw k (delimit C ++ (delimit W ++ Es)) e = entryOk k (decodeNat C) E T entry := by
  obtain ⟨v, J⟩ := entry
  obtain ⟨hv, hJ⟩ := decode_pair_fields he
  simp only [entryRaw, entryOk, firstFrame_delimit, afterFrame_delimit]
  rw [ascRaw_eq id id (fun b a hb => decodeNat_eq_of_decode hb) hJ, frameLt_pad hJ,
    allF_decode hJ (fun t a ht => by rw [adjRaw_eq _ _ _ t hW hE, decodeNat_eq_of_decode ht]),
    decodeNat_eq_of_decode hv, List.map_id]
  rfl

private theorem not_isEmpty_eq (C : List Bool) : (!C.isEmpty) = decide (0 < decodeNat C) := by
  cases C with
  | nil => rfl
  | cons b C =>
    have h : decodeNat (b :: C) ≠ 0 := fun h => by simpa using (decodeNat_eq_zero_iff _).mp h
    simp [Nat.pos_of_ne_zero h]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq (k : ℕ) {x w : List Bool} {n c : ℕ} {E : List (ℕ × ℕ)}
    {T : Certificate} (hx : bitDecode (α := MaximumKPlexInstance) x = some (n, E, c))
    (hw : bitDecode w = some T) : checkRaw k x w = check k (n, E, c) T := by
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hC⟩ := decode_pair_fields hx₁
  have en := decodeNat_eq_of_decode hN
  have ec := decodeNat_eq_of_decode hC
  simp only [checkRaw, check]
  rw [frameCountEq_decode hw, not_isEmpty_eq,
    ascRaw_eq firstFrame Prod.fst
      (fun b a hb => by
        obtain ⟨a₁, a₂⟩ := a
        exact decodeNat_eq_of_decode (decode_pair_fields hb).1) hw,
    allF_decode hw (fun e entry he => entryRaw_eq k _ _ _ e hw hE he),
    firstFrame_delimit', en, ec]

/-! ### The verifier is polynomial-time -/

private theorem polyAscRaw {key X Top : List Bool → List Bool} (hkey : IsPolyTime key)
    (hX : IsPolyTime X) (hTop : IsPolyTime Top) :
    IsPolyTime fun s => ascRaw key (X s) (Top s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hP : IsPolyTime fun s => decide (decodeNat (key (firstFrame (afterFrame s))) <
      decodeNat (key (afterFrame (afterFrame s)))) :=
    polyNatLt ((hA.comp hF).comp hkey) ((hA.comp hA).comp hkey)
  exact combine Bool.or (hX.comp polyIsEmpty)
    (polyAll2 (P := fun _ a b => decide (decodeNat (key a) < decodeNat (key b))) hP
      (polyConst []) hX (polyAppend (hX.comp hA) (hTop.comp polyDelimit)))

private theorem polyEdgeRaw : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.or
    (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
      (polyNatEq (hA.comp hA) (hF.comp hA)))
    (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
      (polyNatEq (hA.comp hA) (hF.comp hF)))

private theorem polyAdjRaw : IsPolyTime fun s => adjRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyAnyF polyEdgeRaw
    (polyPack (hF.comp hF) ((polyFrameAt hA ((hF.comp hA).comp hF)).comp hF))
    ((hF.comp hA).comp hA)

private theorem polyEntryRaw (k : ℕ) :
    IsPolyTime fun s => entryRaw k (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hid : IsPolyTime (id : List Bool → List Bool) :=
    isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  exact combine Bool.and (combine Bool.and
    (polyAscRaw hid (hA.comp hA) (hF.comp hF))
    (polyAllF polyAdjRaw (polyPack (hA.comp hF) (hF.comp hA)) (hA.comp hA)))
    (polyFrameLt (hF.comp hF) (polyAppend (hA.comp hA) (polyConst _)))

private theorem polyCheckRaw (k : ℕ) {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw k (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hC := (hX.comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameCountEq hC hW) (polyNotB (hC.comp polyIsEmpty)))
    (polyAscRaw hF hW ((hX.comp hF).comp polyDelimit)))
    (polyAllF (polyEntryRaw k) (polyPack hC (polyPack hW ((hX.comp hA).comp hF))) hW)

/-- **The verifier.** The instance and the second part `afterFrame w` of the certificate decode,
the first part `firstFrame w` passes the check of GRAPH COLORING for `(n, E, n)`, and the raw
check passes. -/
private def verify (k : ℕ) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaximumKPlexInstance) q.1).isSome &&
    (bitDecode (α := Certificate) (afterFrame q.2)).isSome &&
    GraphColoring.Verification.gcCheck (reduce q.1) (firstFrame q.2) &&
    checkRaw k q.1 (afterFrame q.2)

private theorem polyVerify (k : ℕ) : IsPolyTime (verify k) := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MaximumKPlexInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list polyDecodable_nat))
  have hgc := (polyPair (hX.comp polyReduce) (hW.comp polyFirstFrame)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX)
    (hcert _ (hW.comp polyAfterFrame))) hgc) (polyCheckRaw k hX (hW.comp polyAfterFrame))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_encode_entry_le (v : ℕ) (J : List ℕ) (A : ℕ) (hv : v.size ≤ A)
    (hJ : ∀ t ∈ J, t.size ≤ A) :
    (bitEncode (v, J)).length ≤ 2 * A + 1 + J.length * (2 * A + 1) := by
  have h := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le J A hJ
  change (delimit (encodeNat v) ++ bitEncode J).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  omega

private theorem length_encode_certificate_le (T : Certificate) (B : ℕ)
    (h : ∀ e ∈ T, (bitEncode e).length ≤ B) :
    (bitEncode T).length ≤ T.length * (2 * B + 1) := by
  induction T with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons e T ih =>
    have he := h e (List.mem_cons_self ..)
    have hT := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    change (delimit (bitEncode e) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons]
    nlinarith

/-- **The certificate is short.** On an encoding `x` of an instance with a `k`-plex `S` of size
`c`, the certificate built from a GRAPH COLORING certificate `w₁` of the size that
`GraphColoring.Verification.graphColoringDec_iff` gives and from `certificateOf E S` has at most
`200 (|x| + k + 1)³` bits. -/
private theorem length_certificate_le {k n c : ℕ} {E : List (ℕ × ℕ)} {x w₁ : List Bool}
    (hx : bitDecode (α := MaximumKPlexInstance) x = some (n, E, c)) {S : Finset (Fin n)}
    (hS : S.card = c) (hk : IsKPlex (Graph (n, E, c)) k S)
    (hw₁ : w₁.length ≤ 15 * ((reduce x).length + 1) ^ 2) :
    (delimit w₁ ++ bitEncode (certificateOf E S)).length ≤ 200 * (x.length + (k + 1)) ^ 3 := by
  have hred := length_reduce_le hx
  have hE := Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hcS := card_le_of_isKPlex hk
  rw [hS] at hcS
  obtain ⟨N, r, rfl, hN, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Es, C, rfl, -, hC⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  set m := (delimit N ++ (delimit Es ++ C)).length with hm
  have hNm : N.length ≤ m := by simp only [hm, List.length_append, length_delimit]; omega
  have hCm : C.length ≤ m := by simp only [hm, List.length_append, length_delimit]; omega
  have hn : n.size ≤ m + 1 := by
    rw [← decodeNat_eq_of_decode hN]
    exact (size_decodeNat_le N).trans (by omega)
  have hc : c.size ≤ m + 1 := by
    rw [← decodeNat_eq_of_decode hC]
    exact (size_decodeNat_le C).trans (by omega)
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
  have hT := length_encode_certificate_le _ _ hentry
  have hTl : (certificateOf E S).length = c := by
    simp only [certificateOf, List.length_map, hlenL]
  rw [hTl] at hT
  simp only [List.length_append, length_delimit]
  set M := m + (k + 1)
  have h₁ : 2 * (m + 1) + 1 ≤ 3 * M := by omega
  have h₂ : c + 1 ≤ 2 * M := by omega
  have h₃ : (2 * (m + 1) + 1) * (c + 1) ≤ 6 * M ^ 2 := by nlinarith
  have h₄ : c * (2 * ((2 * (m + 1) + 1) * (c + 1)) + 1) ≤ 2 * M * (12 * M ^ 2 + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₅ : w₁.length ≤ 15 * (2 * M) ^ 2 :=
    hw₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hM₁ : 1 ≤ M := by omega
  have hM₂ : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM₁ (by norm_num)
  have hM₃ : M ≤ M ^ 3 := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 3 := Nat.pow_le_pow_right hM₁ (by norm_num)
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
  refine ⟨Polynomial.C 200 * (Polynomial.X + Polynomial.C (k + 1)) ^ 3, verify k, polyVerify k,
    fun x => ?_⟩
  cases hx : bitDecode (α := MaximumKPlexInstance) x with
  | none => simp [maximumKPlexDec, hx, verify]
  | some i =>
    obtain ⟨n, E, c⟩ := i
    simp only [maximumKPlexDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hS, hk⟩
      obtain ⟨w₁, hw₁, hc₁⟩ := (GraphColoring.Verification.graphColoringDec_iff (reduce x)).mp
        (graphColoringDec_reduce hx hw)
      rw [GraphColoring.Verification.eval_witnessBound] at hw₁
      refine ⟨delimit w₁ ++ bitEncode (certificateOf E S), ?_, ?_⟩
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X]
        exact length_certificate_le hx hS hk hw₁
      · simp only [verify, hx, Option.isSome_some, firstFrame_delimit, afterFrame_delimit,
          bitDecode_bitEncode, hc₁, Bool.true_and]
        rw [checkRaw_eq k hx (bitDecode_bitEncode _)]
        exact check_complete hw hS hk
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨⟨-, hT⟩, hg⟩, hc⟩ := hv
      cases hT' : bitDecode (α := Certificate) (afterFrame w) with
      | none => simp [hT'] at hT
      | some T =>
        rw [checkRaw_eq k hx hT'] at hc
        exact check_sound (wellFormed_of_gcCheck hx hg) hc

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
