/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KernelDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# KERNEL belongs to NP

An instance `(n, A)` lists the arcs `A` of a digraph on the vertices `0, …, n - 1`. A certificate
is a pair `(T, W)`: a list `T` of vertices, and a list `W` with one pair `(j₁, j₂)` of indices
into `A` for each arc `(u, v)` of `A`. The check `check i C` asks that the instance is well formed;
that no arc joins two vertices that `T` lists; that `W` has one pair per arc; and that for each
arc `(u, v)` with indices `(j₁, j₂)`, `u` is listed in `T` or the arc of `A` at index `j₁` leaves
`u` for a vertex listed in `T`, and the same for `v` and `j₂`. Vertices are only compared, never
enumerated, so the certificate stays short when `n` is large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  kernel, the vertices below `n` that `T` lists together with the vertices on no arc; and a kernel
  `S` of a well-formed instance passes the certificate that lists the arc endpoints in `S` and
  gives, for both endpoints of each arc, the index of the first arc from that endpoint into `S`, or
  the number of arcs when there is none (`certificateOf`); this certificate has at most
  `11 (|x| + 1)²` bits on an encoding `x` (`length_certificateOf_le_of_decode`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`. Repeated arcs are found by the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`, run on the arcs with their binary
  numbers normalized (`canonArcs`).
* `kernel_mem_NP`: KERNEL belongs to NP.

The scaffolding of the verifier, a check on decoded instances read on raw bit strings through
`allF_decode`, `anyF_decode` and `all2_decode`, its polynomial-time proof `polyVerify` through
`MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw`, and the bound on the length of the
certificate, is adapted from `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. The test
for repeated entries through normalized frames and `countCheck` follows
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kernel

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyPair)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap
  delimit_append)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: a list `T` of vertices, and one pair of indices into the arc list per arc. -/
private abbrev Certificate := List ℕ × List (ℕ × ℕ)

/-- An arc `a` joins two different vertices below `n`. -/
private def arcOk (n : ℕ) (a : ℕ × ℕ) : Bool :=
  decide (a.1 < n) && decide (a.2 < n) && !decide (a.1 = a.2)

/-- An arc `a` does not join two vertices that `T` lists. -/
private def arcIndep (T : List ℕ) (a : ℕ × ℕ) : Bool :=
  !(T.contains a.1 && T.contains a.2)

/-- The vertex `u` is listed in `T`, or the arc of `A` at index `j` leaves `u` for a vertex listed
in `T`. -/
private def absorbed (A : List (ℕ × ℕ)) (T : List ℕ) (u j : ℕ) : Bool :=
  T.contains u || (decide (j < A.length) && decide ((A.getD j (0, 0)).1 = u) &&
    T.contains (A.getD j (0, 0)).2)

/-- Both endpoints of the arc `a` pass `absorbed` with the indices `jj`. -/
private def arcAbsorbed (A : List (ℕ × ℕ)) (T : List ℕ) (a jj : ℕ × ℕ) : Bool :=
  absorbed A T a.1 jj.1 && absorbed A T a.2 jj.2

/-- The check of a certificate against a decoded instance. -/
private def check (i : KernelInstance) (C : Certificate) : Bool :=
  decide i.2.Nodup && i.2.all (arcOk i.1) && i.2.all (arcIndep C.1) &&
    (decide (i.2.length = C.2.length) && (i.2.zip C.2).all fun p => arcAbsorbed i.2 C.1 p.1 p.2)

/-- **Soundness.** A passing certificate gives a well-formed instance with a kernel. -/
private theorem check_sound {i : KernelInstance} {C : Certificate} (h : check i C = true) :
    WellFormed i ∧ KernelFeasible i := by
  obtain ⟨n, A⟩ := i
  obtain ⟨T, W⟩ := C
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hnd, hok⟩, hind⟩, hlen, habs⟩ := h
  have hok' : ∀ a ∈ A, a.1 < n ∧ a.2 < n ∧ a.1 ≠ a.2 := by
    intro a ha
    have := hok a ha
    simp only [arcOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  refine ⟨⟨hnd, hok'⟩, ?_⟩
  -- The kernel: the vertices that `T` lists and the vertices on no arc.
  set S : Finset (Fin n) :=
    Finset.univ.filter fun v : Fin n => (v : ℕ) ∈ T ∨ ∀ a ∈ A, a.1 ≠ v ∧ a.2 ≠ v with hS
  refine ⟨S, fun u hu v hv huv => ?_, fun u hu => ?_⟩
  · change ((u : ℕ), (v : ℕ)) ∈ A at huv
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have hu' : (u : ℕ) ∈ T := hu.resolve_right fun h => (h _ huv).1 rfl
    have hv' : (v : ℕ) ∈ T := hv.resolve_right fun h => (h _ huv).2 rfl
    have := hind _ huv
    simp only [arcIndep] at this
    rw [List.contains_iff_mem.mpr hu', List.contains_iff_mem.mpr hv'] at this
    simp at this
  · simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_forall] at hu
    obtain ⟨huT, a, ha, hau⟩ := hu
    -- An index that passes `absorbed` for `u` names an arc from `u` into `S`.
    have key : ∀ j, absorbed A T u j = true → ∃ v ∈ S, (Graph (n, A)).Adj u v := by
      intro j hj
      simp only [absorbed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.contains_iff_mem] at hj
      rcases hj with hj | ⟨⟨hjl, hj1⟩, hj2⟩
      · exact absurd hj huT
      · rw [List.getD_eq_getElem _ _ hjl] at hj1 hj2
        have hmem := List.getElem_mem hjl
        refine ⟨⟨A[j].2, (hok' _ hmem).2.1⟩, by simp [hS, hj2], ?_⟩
        change ((u : ℕ), A[j].2) ∈ A
        rw [← hj1]
        exact hmem
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    have hkW : k < W.length := hlen ▸ hk
    have hz : (A[k], W[k]) ∈ A.zip W := by
      have hk' : k < (A.zip W).length := by simp [hk, hkW]
      have := List.getElem_mem hk'
      rwa [List.getElem_zip] at this
    have h2 := habs _ hz
    simp only [arcAbsorbed, Bool.and_eq_true] at h2
    by_cases h1 : A[k].1 = u
    · exact key _ (h1 ▸ h2.1)
    · have h1' : A[k].2 = u := by
        by_contra h3
        exact hau ⟨h1, h3⟩
      exact key _ (h1' ▸ h2.2)

/-- The index of the first arc of `A` from `u` to a vertex where `p` holds, or the length of `A`
when there is none. -/
private def witnessIdx (A : List (ℕ × ℕ)) (p : ℕ → Bool) (u : ℕ) : ℕ :=
  A.findIdx fun b => decide (b.1 = u) && p b.2

/-- The certificate of the vertex set where `p` holds: the arc endpoints where `p` holds, and for
each arc the witness indices of its two endpoints. -/
private def certificateOf (A : List (ℕ × ℕ)) (p : ℕ → Bool) : Certificate :=
  ((A.flatMap fun a => [a.1, a.2]).filter p,
    A.map fun a => (witnessIdx A p a.1, witnessIdx A p a.2))

private theorem mem_endpoints {A : List (ℕ × ℕ)} {v : ℕ} :
    v ∈ A.flatMap (fun a => [a.1, a.2]) ↔ ∃ a ∈ A, a.1 = v ∨ a.2 = v := by
  simp [eq_comm]

/-- **Completeness.** A kernel of a well-formed instance passes the certificate of its arc
endpoints. -/
private theorem check_complete {n : ℕ} {A : List (ℕ × ℕ)} (hw : WellFormed (n, A))
    (S : Finset (Fin n)) (hS₁ : ∀ u ∈ S, ∀ v ∈ S, ¬(Graph (n, A)).Adj u v)
    (hS₂ : ∀ u ∉ S, ∃ v ∈ S, (Graph (n, A)).Adj u v) :
    check (n, A) (certificateOf A fun v => decide (∃ h : v < n, (⟨v, h⟩ : Fin n) ∈ S)) =
      true := by
  obtain ⟨hnd, hok⟩ := hw
  set p : ℕ → Bool := fun v => decide (∃ h : v < n, (⟨v, h⟩ : Fin n) ∈ S) with hp
  -- On an arc endpoint, `T` lists exactly the vertices of `S`.
  have hT : ∀ a ∈ A, ∀ v, (a.1 = v ∨ a.2 = v) →
      (((A.flatMap fun a => [a.1, a.2]).filter p).contains v = true ↔ p v = true) := by
    intro a ha v hv
    rw [List.contains_iff_mem, List.mem_filter, mem_endpoints]
    exact ⟨fun h => h.2, fun h => ⟨⟨a, ha, hv⟩, h⟩⟩
  have habs : ∀ a ∈ A, ∀ u, (a.1 = u ∨ a.2 = u) →
      absorbed A ((A.flatMap fun a => [a.1, a.2]).filter p) u (witnessIdx A p u) = true := by
    intro a ha u hu
    have hun : u < n := by
      rcases hu with rfl | rfl
      · exact (hok a ha).1
      · exact (hok a ha).2.1
    by_cases hpu : p u = true
    · simp only [absorbed, (hT a ha u hu).mpr hpu, Bool.true_or]
    · have huS : (⟨u, hun⟩ : Fin n) ∉ S := fun h => hpu (by simp [hp, hun, h])
      obtain ⟨v, hvS, huv⟩ := hS₂ _ huS
      change (u, (v : ℕ)) ∈ A at huv
      have hex : ∃ b ∈ A, (decide (b.1 = u) && p b.2) = true :=
        ⟨_, huv, by simp [hp, v.isLt, hvS]⟩
      have hlt : witnessIdx A p u < A.length := List.findIdx_lt_length_of_exists hex
      have hget : (decide (A[witnessIdx A p u].1 = u) && p A[witnessIdx A p u].2) = true :=
        List.findIdx_getElem (w := hlt)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hget
      have hmem := List.getElem_mem hlt
      simp only [absorbed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine Or.inr ⟨⟨hlt, by rw [List.getD_eq_getElem _ _ hlt]; exact hget.1⟩, ?_⟩
      rw [List.getD_eq_getElem _ _ hlt]
      exact (hT _ hmem _ (Or.inr rfl)).mpr hget.2
  simp only [check, certificateOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.length_map]
  refine ⟨⟨⟨hnd, fun a ha => ?_⟩, fun a ha => ?_⟩, trivial, fun q hq => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hok a ha
    simp [arcOk, h1, h2, h3]
  · simp only [arcIndep, Bool.not_eq_true', Bool.and_eq_false_iff]
    by_contra hc
    simp only [not_or, Bool.not_eq_false] at hc
    have h1 := (hT a ha a.1 (Or.inl rfl)).mp hc.1
    have h2 := (hT a ha a.2 (Or.inr rfl)).mp hc.2
    simp only [hp, decide_eq_true_eq] at h1 h2
    obtain ⟨h1, hS1⟩ := h1
    obtain ⟨h2, hS2⟩ := h2
    exact hS₁ _ hS1 _ hS2 (show (a.1, a.2) ∈ A from ha)
  · rw [← List.map_prod_left_eq_zip] at hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    simp only [arcAbsorbed, Bool.and_eq_true]
    exact ⟨habs a ha a.1 (Or.inl rfl), habs a ha a.2 (Or.inr rfl)⟩

/-! ### The check on raw bit strings -/

/-- An arc `a`, read on `delimit N ++ a`: its two numbers are different and below `N`. -/
private def arcOkRaw (N a : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) < decodeNat N) &&
    decide (decodeNat (afterFrame a) < decodeNat N) &&
    !decide (decodeNat (firstFrame a) = decodeNat (afterFrame a))

/-- An entry `t` of a vertex list equal to the vertex `v`, read on `delimit v ++ t`. -/
private def natEqRaw (v t : List Bool) : Bool :=
  decide (decodeNat t = decodeNat v)

/-- The raw vertex list `T` lists the vertex `v`. -/
private def listedRaw (T v : List Bool) : Bool :=
  anyF natEqRaw v T

/-- An arc `a`, read on `delimit T ++ a`, does not join two vertices that `T` lists. -/
private def arcIndepRaw (T a : List Bool) : Bool :=
  !(listedRaw T (firstFrame a) && listedRaw T (afterFrame a))

/-- The vertex `u` is listed in `T`, or the arc of `A` at the binary index `j` leaves `u` for a
vertex listed in `T`. -/
private def absorbedRaw (A T u j : List Bool) : Bool :=
  listedRaw T u || (frameLt j A && decide (decodeNat (firstFrame (frameAt j A)) = decodeNat u) &&
    listedRaw T (afterFrame (frameAt j A)))

/-- An arc `a` with the indices `jj`, read on `delimit (delimit A ++ T) ++ delimit a ++ jj`. -/
private def arcAbsorbedRaw (c a jj : List Bool) : Bool :=
  absorbedRaw (firstFrame c) (afterFrame c) (firstFrame a) (firstFrame jj) &&
    absorbedRaw (firstFrame c) (afterFrame c) (afterFrame a) (afterFrame jj)

/-! ### Repeated arcs

The arcs of a decoded instance repeat exactly when their frames, with both binary numbers
normalized, repeat; `countCheck` decides that. Sibling membership proofs use the same glue, such as
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP` for the rows of its table. -/

/-- One step of the scan that normalizes the two binary numbers of an arc. The first component of
the state is `some false` before a marker bit of the first number, `some true` before one of its
payload bits and `none` in the second number; the second component records whether the last
payload bit read of the current number was `false`. -/
private def arcStep : Option Bool × Bool → Bool → (Option Bool × Bool) × List Bool
  | (some false, z), true => ((some true, z), [])
  | (some false, z), false => ((none, false), (if z then [true, true] else []) ++ [false])
  | (some true, _), b => ((some false, !b), [true, b])
  | (none, _), b => ((none, !b), [b])

/-- The final output of the scan that normalizes the two binary numbers of an arc. -/
private def arcFinish : Option Bool × Bool → List Bool
  | (none, z) => if z then [true] else []
  | _ => []

/-- The arcs with both binary numbers normalized. -/
private def canonArcs : List Bool → List Bool :=
  frameMap arcStep arcFinish (some false, false)

/-- The last bit of `p` is `false`, or `p` is empty and `z` holds. -/
private def lastFalse : List Bool → Bool → Bool
  | [], z => z
  | b :: p, _ => lastFalse p !b

private theorem lastFalse_not (p : List Bool) (b : Bool) :
    lastFalse p (!b) = decide ((b :: p).getLast? = some false) := by
  induction p generalizing b with
  | nil => cases b <;> rfl
  | cons c p ih => rw [lastFalse, ih c, List.getLast?_cons_cons]

private theorem lastFalse_false (p : List Bool) :
    lastFalse p false = decide (p.getLast? = some false) := by
  cases p with
  | nil => rfl
  | cons c p => rw [lastFalse, lastFalse_not]

private theorem scan_arc_snd (q : List Bool) (z : Bool) :
    scan arcStep arcFinish (none, z) q = q ++ (if lastFalse q z then [true] else []) := by
  induction q generalizing z with
  | nil => cases z <;> rfl
  | cons b q ih =>
    change [b] ++ scan arcStep arcFinish (none, !b) q = _
    rw [ih]
    rfl

private theorem scan_arc_fst (p r : List Bool) (z : Bool) :
    scan arcStep arcFinish (some false, z) (delimit p ++ r) =
      p.flatMap (fun b => [true, b]) ++ (if lastFalse p z then [true, true] else []) ++
        false :: scan arcStep arcFinish (none, false) r := by
  induction p generalizing z with
  | nil => cases z <;> rfl
  | cons b p ih =>
    change [true, b] ++ scan arcStep arcFinish (some false, !b) (delimit p ++ r) = _
    rw [ih, List.flatMap_cons]
    simp only [List.append_assoc]
    rfl

private theorem scan_arc (p r : List Bool) :
    scan arcStep arcFinish (some false, false) (delimit p ++ r) =
      delimit (normalizeNat p) ++ normalizeNat r := by
  rw [scan_arc_fst, scan_arc_snd, lastFalse_false, lastFalse_false]
  simp only [decide_eq_true_eq]
  unfold normalizeNat
  have hd := delimit_append p []
  have ht := delimit_append p [true]
  simp only [List.append_nil] at hd
  split_ifs <;> simp [hd, ht, delimit]

private theorem canonArcs_eq {x : List Bool} {A : List (ℕ × ℕ)} (h : bitDecode x = some A) :
    canonArcs x = ((A.map bitEncode).map delimit).flatten := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some A at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, canonArcs, frameMap_frames]
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons hba _ ih =>
    simp only [List.map_cons, List.flatten_cons, ih]
    congr 2
    obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hba
    have ep : decodeNat p = _ := Option.some.inj hp
    have er : decodeNat r = _ := Option.some.inj hr
    rw [scan_arc, normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode, ep, er]
    rfl

private theorem countCheck_frames (L : List (List Bool)) :
    countCheck false (L.map delimit).flatten [true, true] = decide L.Nodup := by
  simp only [countCheck, undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, decide_eq_true_eq, List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ L
    · have := h a ha
      omega
    · simp [List.count_eq_zero_of_not_mem ha]
  · intro h s _
    have := h s
    omega

private theorem nodupRaw_eq {x : List Bool} {A : List (ℕ × ℕ)} (h : bitDecode x = some A) :
    countCheck false (canonArcs x) [true, true] = decide A.Nodup := by
  have hinj : Function.Injective (bitEncode (α := ℕ × ℕ)) :=
    Computability.Encoding.encode_injective _
  rw [canonArcs_eq h, countCheck_frames]
  simp only [List.nodup_map_iff hinj]

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  countCheck false (canonArcs (afterFrame x)) [true, true] &&
    allF arcOkRaw (firstFrame x) (afterFrame x) &&
    allF arcIndepRaw (firstFrame w) (afterFrame x) &&
    all2 arcAbsorbedRaw (delimit (afterFrame x) ++ firstFrame w) (afterFrame x) (afterFrame w)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := KernelInstance) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem arcOkRaw_eq (N a : List Bool) {e : ℕ × ℕ} (ha : bitDecode a = some e) :
    arcOkRaw N a = arcOk (decodeNat N) e := by
  obtain ⟨u, v⟩ := e
  obtain ⟨hu, hv⟩ := decode_pair_fields ha
  have eu : decodeNat (firstFrame a) = u := Option.some.inj hu
  have ev : decodeNat (afterFrame a) = v := Option.some.inj hv
  simp only [arcOkRaw, arcOk, eu, ev]

private theorem listedRaw_eq {Tw : List Bool} {T : List ℕ} (hT : bitDecode Tw = some T)
    (v : List Bool) : listedRaw Tw v = T.contains (decodeNat v) := by
  rw [listedRaw, anyF_decode hT (Q := fun k => decide (k = decodeNat v))]
  · exact List.any_beq'
  intro t k ht
  have et : decodeNat t = k := Option.some.inj ht
  simp only [natEqRaw, et]

private theorem arcIndepRaw_eq {Tw : List Bool} {T : List ℕ} (hT : bitDecode Tw = some T)
    (a : List Bool) {e : ℕ × ℕ} (ha : bitDecode a = some e) :
    arcIndepRaw Tw a = arcIndep T e := by
  obtain ⟨u, v⟩ := e
  obtain ⟨hu, hv⟩ := decode_pair_fields ha
  have eu : decodeNat (firstFrame a) = u := Option.some.inj hu
  have ev : decodeNat (afterFrame a) = v := Option.some.inj hv
  simp only [arcIndepRaw, arcIndep, listedRaw_eq hT, eu, ev]

private theorem absorbedRaw_eq {Aw Tw : List Bool} {A : List (ℕ × ℕ)} {T : List ℕ}
    (hA : bitDecode Aw = some A) (hT : bitDecode Tw = some T) (u j : List Bool) :
    absorbedRaw Aw Tw u j = absorbed A T (decodeNat u) (decodeNat j) := by
  simp only [absorbedRaw, absorbed, listedRaw_eq hT, frameLt_decode hA]
  by_cases hj : decodeNat j < A.length
  · obtain ⟨hb₁, hb₂⟩ := decode_pair_fields (frameAt_decode hA hj)
    have e₁ : decodeNat (firstFrame (frameAt j Aw)) = A[decodeNat j].1 := Option.some.inj hb₁
    have e₂ : decodeNat (afterFrame (frameAt j Aw)) = A[decodeNat j].2 := Option.some.inj hb₂
    rw [List.getD_eq_getElem _ _ hj, e₁, e₂]
  · simp [hj]

private theorem arcAbsorbedRaw_eq {Aw Tw : List Bool} {A : List (ℕ × ℕ)} {T : List ℕ}
    (hA : bitDecode Aw = some A) (hT : bitDecode Tw = some T) (a jj : List Bool) {e f : ℕ × ℕ}
    (ha : bitDecode a = some e) (hjj : bitDecode jj = some f) :
    arcAbsorbedRaw (delimit Aw ++ Tw) a jj = arcAbsorbed A T e f := by
  obtain ⟨u, v⟩ := e
  obtain ⟨j₁, j₂⟩ := f
  obtain ⟨hu, hv⟩ := decode_pair_fields ha
  obtain ⟨hj₁, hj₂⟩ := decode_pair_fields hjj
  have eu : decodeNat (firstFrame a) = u := Option.some.inj hu
  have ev : decodeNat (afterFrame a) = v := Option.some.inj hv
  have ej₁ : decodeNat (firstFrame jj) = j₁ := Option.some.inj hj₁
  have ej₂ : decodeNat (afterFrame jj) = j₂ := Option.some.inj hj₂
  simp only [arcAbsorbedRaw, arcAbsorbed, firstFrame_delimit, afterFrame_delimit,
    absorbedRaw_eq hA hT, eu, ev, ej₁, ej₂]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : KernelInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : checkRaw x w = check i C := by
  obtain ⟨n, A⟩ := i
  obtain ⟨T, W⟩ := C
  obtain ⟨hN, hA⟩ := decode_pair_fields hx
  obtain ⟨hT, hW⟩ := decode_pair_fields hw
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  simp only [checkRaw, check]
  rw [nodupRaw_eq hA, allF_decode hA (fun a e ha => arcOkRaw_eq _ a ha),
    allF_decode hA (fun a e ha => arcIndepRaw_eq hT a ha),
    all2_decode hA hW (fun a jj e f ha hjj => arcAbsorbedRaw_eq hA hT a jj ha hjj), en]

private theorem verify_of_decode {x w : List Bool} {i : KernelInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : verify (x, w) = check i C := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := KernelInstance) x = none) (w : List Bool) : verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyListed {T v : List Bool → List Bool} (hT : IsPolyTime T)
    (hv : IsPolyTime v) : IsPolyTime fun s => listedRaw (T s) (v s) :=
  polyAnyF (P := natEqRaw) (polyNatEq polyAfterFrame polyFirstFrame) hv hT

private theorem polyAbsorbed {A T u j : List Bool → List Bool} (hA : IsPolyTime A)
    (hT : IsPolyTime T) (hu : IsPolyTime u) (hj : IsPolyTime j) :
    IsPolyTime fun s => absorbedRaw (A s) (T s) (u s) (j s) := by
  have hr := polyFrameAt hj hA
  exact combine Bool.or (polyListed hT hu)
    (combine Bool.and (combine Bool.and (polyFrameLt hj hA)
      (polyNatEq (hr.comp polyFirstFrame) hu)) (polyListed hT (hr.comp polyAfterFrame)))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hOk : IsPolyTime fun s => arcOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (hA.comp hF) hF) (polyNatLt (hA.comp hA) hF))
      (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA)))
  have hInd : IsPolyTime fun s => arcIndepRaw (firstFrame s) (afterFrame s) :=
    polyNotB (combine Bool.and (polyListed hF (hA.comp hF)) (polyListed hF (hA.comp hA)))
  have hAbs : IsPolyTime fun s => arcAbsorbedRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and
      (polyAbsorbed (hF.comp hF) (hF.comp hA) ((hA.comp hF).comp hF) ((hA.comp hA).comp hF))
      (polyAbsorbed (hF.comp hF) (hF.comp hA) ((hA.comp hF).comp hA) ((hA.comp hA).comp hA))
  have hN := hX.comp hF
  have hAs := hX.comp hA
  have hT := hW.comp hF
  have hWs := hW.comp hA
  have hnd := (polyPair (hAs.comp (polyFrameMap arcStep arcFinish (some false, false)))
    (polyConst [true, true])).comp (isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and hnd (polyAllF hOk hN hAs))
    (polyAllF hInd hT hAs)) (polyAll2 hAbs (polyPack hAs hT) hAs hWs)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hpair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hinst : PolyDecodable KernelInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list hpair)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_list hpair)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- The case `a = b` of the private lemma of the same name in `ConjunctiveBooleanQueryMemNP`. The
-- public `encoded_pairs_length` and `witness_length_le` of `GraphColoring.Membership` give the
-- exact length, and a bound for entries below a number; this bound uses the entries' bit sizes.
private theorem length_encode_pairs_le (W : List (ℕ × ℕ)) (m : ℕ)
    (h : ∀ q ∈ W, q.1.size ≤ m ∧ q.2.size ≤ m) :
    (bitEncode W).length ≤ W.length * (6 * m + 3) := by
  induction W with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons q W ih =>
    have hq := h q (by simp)
    have hW := ih fun r hr => h r (by simp [hr])
    change (delimit (bitEncode q) ++ bitEncode W).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

/-- **The certificate is short.** The certificate of a vertex set of a well-formed instance is at
most `11 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool} {n : ℕ} {A : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, A)) (hw : WellFormed (n, A)) (p : ℕ → Bool) :
    (bitEncode (certificateOf A p)).length ≤ 11 * (x.length + 1) ^ 2 := by
  obtain ⟨Np, Ap, rfl, hNp, hAp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have en : decodeNat Np = n := Option.some.inj hNp
  have hA : A.length ≤ Ap.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hAp
  have hsn : n.size ≤ Np.length + 1 := by
    rw [← en, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  have hTlen : ((A.flatMap fun a => [a.1, a.2]).filter p).length ≤ 2 * A.length := by
    refine (List.length_filter_le _ _).trans (le_of_eq ?_)
    simp [List.length_flatMap, mul_comm]
  have hTsize : ∀ v ∈ (A.flatMap fun a => [a.1, a.2]).filter p, v.size ≤ n.size := by
    intro v hv
    obtain ⟨a, ha, hav⟩ := mem_endpoints.mp (List.mem_filter.mp hv).1
    have := hw.2 a ha
    rcases hav with rfl | rfl
    · exact Nat.size_le_size this.1.le
    · exact Nat.size_le_size this.2.1.le
  have hT := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ _ hTsize
  have hWsize : ∀ q ∈ A.map (fun a => (witnessIdx A p a.1, witnessIdx A p a.2)),
      q.1.size ≤ A.length ∧ q.2.size ≤ A.length := by
    intro q hq
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hq
    have hle : ∀ m, m ≤ A.length → m.size ≤ A.length := fun m hm =>
      Nat.size_le.mpr (lt_of_le_of_lt hm Nat.lt_two_pow_self)
    exact ⟨hle _ List.findIdx_le_length, hle _ List.findIdx_le_length⟩
  have hW := length_encode_pairs_le _ _ hWsize
  change (delimit (bitEncode ((A.flatMap fun a => [a.1, a.2]).filter p)) ++
    bitEncode (A.map fun a => (witnessIdx A p a.1, witnessIdx A p a.2))).length ≤ _
  simp only [List.length_append, length_delimit, List.length_map] at hW ⊢
  set X := 2 * Np.length + 1 + Ap.length with hX
  have h₁ : ((A.flatMap fun a => [a.1, a.2]).filter p).length * (2 * n.size + 1) ≤
      (2 * A.length) * (2 * Np.length + 3) :=
    Nat.mul_le_mul hTlen (by omega)
  have h₂ : A.length * (2 * Np.length + 3) ≤ X * (X + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₃ : A.length * (6 * A.length + 3) ≤ X * (6 * X + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **KERNEL belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem kernel_mem_NP :
    kernelDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 11 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := KernelInstance) x with
  | none =>
    simp [kernelDec, hx, verify_of_decode_none_left hx]
  | some i =>
    obtain ⟨n, A⟩ := i
    simp only [kernelDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hS₁, hS₂⟩
      refine ⟨bitEncode (certificateOf A fun v => decide (∃ h : v < n, (⟨v, h⟩ : Fin n) ∈ S)),
        ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hw _
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw S hS₁ hS₂
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some C =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.Kernel
