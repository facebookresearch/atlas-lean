/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RootedTreeArrangementDefs
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.InducedPathMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.RootedTreeArrangement.PrefixLayout
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# ROOTED TREE ARRANGEMENT belongs to NP

`rootedTreeArrangement_mem_NP` states the membership. A certificate for an instance `(n, E, K)`
encodes a pair `(T, D)`:

* `T` lists a pair `(v, W v)` for each endpoint `v` of an edge, where the words `W v` are lists of
  vertices that form a prefix layout of `E` with cost at most `K` (`IsPrefixLayout`);
* `D` lists, for each edge of `E` in turn, the letters by which the longer of the words at its ends
  extends the shorter one.

`Verification.check` is the polynomial-time verifier of such certificates. It compares the words
without decoding their letters, so it accepts words over any letters.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RootedTreeArrangement

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification (gcCheck isPolyTime_gcCheck)

private abbrev Bits := List Bool

/-! ### The certificate -/

private def frames (L : List Bits) : Bits := (L.map delimit).flatten

private theorem undelimitBlocks_frames (L : List Bits) : undelimitBlocks (frames L) = some L :=
  undelimitBlocks_flatten_delimit L

private theorem frames_inj {A B : List Bits} (h : frames A = frames B) : A = B := by
  have := congrArg undelimitBlocks h
  simpa only [undelimitBlocks_frames, Option.some.injEq] using this

private theorem frames_append (A B : List Bits) : frames (A ++ B) = frames A ++ frames B := by
  simp [frames]

private theorem exists_suffix {A B : List Bits} {z : Bits} (h : frames A ++ z = frames B) :
    ∃ Z, z = frames Z ∧ B = A ++ Z := by
  induction A generalizing B with
  | nil => exact ⟨B, h, rfl⟩
  | cons a A ih =>
    cases B with
    | nil => cases a <;> simp [frames, delimit] at h
    | cons b B =>
      have h' : delimit a ++ (frames A ++ z) = delimit b ++ frames B := by
        simpa [frames] using h
      have hu := congrArg undelimit h'
      rw [undelimit_delimit, undelimit_delimit, Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, hu⟩ := hu
      obtain ⟨Z, hz, rfl⟩ := ih hu
      exact ⟨Z, hz, rfl⟩

-- The first entry of an encoded pair whose first entry is a number.
private def number (p : Bits) : ℕ := decodeNat (firstFrame p)

-- What the verifier checks for the payloads `T` and `D` of the two lists of a certificate. The
-- words in the records of `T` are only required to be framed: their letters are not decoded.
private structure Certified (E : List (ℕ × ℕ)) (K : ℕ) (T D : List Bits) : Prop where
  framed : ∀ p ∈ T, ∃ L, afterFrame p = frames L
  agree : ∀ p ∈ T, ∀ q ∈ T, (number p = number q ↔ afterFrame p = afterFrame q)
  length : E.length = D.length
  joins : ∀ r ∈ E.zip D, ∃ p ∈ T, ∃ q ∈ T, r.1.1 = number p ∧ r.1.2 = number q ∧
    (afterFrame p ++ r.2 = afterFrame q ∨ afterFrame q ++ r.2 = afterFrame p)
  cost : ∀ L, D.flatten = frames L → L.length ≤ K

-- The number of letters of a framed word.
private def frameCount (z : Bits) : ℕ := ((undelimitBlocks z).getD []).length

private theorem frameCount_frames (L : List Bits) : frameCount (frames L) = L.length := by
  rw [frameCount, undelimitBlocks_frames, Option.getD_some]

private theorem Certified.layout {E : List (ℕ × ℕ)} {K : ℕ} {T D : List Bits}
    (h : Certified E K T D) : ∃ W : ℕ → List Bits, IsPrefixLayout E K W := by
  classical
  -- The word of a vertex is read from any of its records.
  have hW (v : ℕ) : ∃ L, ∀ p ∈ T, number p = v → afterFrame p = frames L := by
    by_cases hv : ∃ p ∈ T, number p = v
    · obtain ⟨p, hp, rfl⟩ := hv
      obtain ⟨L, hL⟩ := h.framed p hp
      exact ⟨L, fun q hq he => ((h.agree q hq p hp).mp he).trans hL⟩
    · exact ⟨[], fun p hp he => absurd ⟨p, hp, he⟩ hv⟩
  choose W hW using hW
  -- Along each edge, one word extends the other by the letters in the entry of `D`.
  have key : ∀ r ∈ E.zip D, (∃ p ∈ T, number p = r.1.1) ∧ (∃ q ∈ T, number q = r.1.2) ∧
      (W r.1.1 <+: W r.1.2 ∨ W r.1.2 <+: W r.1.1) ∧ (∃ Z, r.2 = frames Z) ∧
        Nat.dist (W r.1.1).length (W r.1.2).length = frameCount r.2 := by
    intro r hr
    obtain ⟨p, hp, q, hq, h₁, h₂, h₃⟩ := h.joins r hr
    refine ⟨⟨p, hp, h₁.symm⟩, ⟨q, hq, h₂.symm⟩, ?_⟩
    rw [hW _ p hp h₁.symm, hW _ q hq h₂.symm] at h₃
    rcases h₃ with h₃ | h₃
    · obtain ⟨Z, hz, he⟩ := exists_suffix h₃
      refine ⟨Or.inl ⟨Z, he.symm⟩, ⟨Z, hz⟩, ?_⟩
      rw [hz, frameCount_frames, he, List.length_append]
      unfold Nat.dist
      omega
    · obtain ⟨Z, hz, he⟩ := exists_suffix h₃
      refine ⟨Or.inr ⟨Z, he.symm⟩, ⟨Z, hz⟩, ?_⟩
      rw [hz, frameCount_frames, he, List.length_append]
      unfold Nat.dist
      omega
  have hfst : (E.zip D).map Prod.fst = E := List.map_fst_zip h.length.le
  have hsnd : (E.zip D).map Prod.snd = D := List.map_snd_zip h.length.ge
  have hzip (e : ℕ × ℕ) (he : e ∈ E) : ∃ r ∈ E.zip D, r.1 = e := by
    rw [← hfst] at he
    exact List.mem_map.mp he
  have hrec (v : ℕ) (hv : v ∈ endpoints E) : ∃ p ∈ T, number p = v := by
    obtain ⟨e, he, rfl | rfl⟩ := exists_mem_of_mem_endpoints hv <;> obtain ⟨r, hr, rfl⟩ := hzip e he
    exacts [(key r hr).1, (key r hr).2.1]
  refine ⟨W, ⟨fun u hu v hv huv => ?_, fun e he => ?_, ?_⟩⟩
  · obtain ⟨p, hp, hp'⟩ := hrec u hu
    obtain ⟨q, hq, hq'⟩ := hrec v hv
    rw [← hp', ← hq']
    exact (h.agree p hp q hq).mpr (by rw [hW u p hp hp', hW v q hq hq', huv])
  · obtain ⟨r, hr, rfl⟩ := hzip e he
    exact (key r hr).2.2.1
  · have hsum (l : List Bits) (hl : ∀ z ∈ l, ∃ Z, z = frames Z) :
        ∃ L, l.flatten = frames L ∧ (l.map frameCount).sum = L.length := by
      induction l with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons z l ih =>
        obtain ⟨Z, rfl⟩ := hl z List.mem_cons_self
        obtain ⟨L, h₁, h₂⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        exact ⟨Z ++ L, by rw [List.flatten_cons, h₁, frames_append], by
          rw [List.map_cons, List.sum_cons, h₂, frameCount_frames, List.length_append]⟩
    obtain ⟨L, h₁, h₂⟩ := hsum D fun z hz => by
      rw [← hsnd] at hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      exact (key r hr).2.2.2.1
    refine le_of_eq_of_le ?_ (h.cost L h₁)
    rw [← h₂]
    conv_lhs => rw [← hfst]
    conv_rhs => rw [← hsnd]
    rw [List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun r hr => (key r hr).2.2.2.2)

-- What the longer of two comparable words has after the shorter one.
private def rest (a b : List ℕ) : List ℕ := if a <+: b then b.drop a.length else a.drop b.length

private theorem rest_spec {a b : List ℕ} (h : a <+: b ∨ b <+: a) :
    (a ++ rest a b = b ∨ b ++ rest a b = a) ∧ (rest a b).length = Nat.dist a.length b.length := by
  unfold rest
  split
  · rename_i hab
    obtain ⟨t, rfl⟩ := hab
    simp [Nat.dist]
  · rename_i hab
    obtain ⟨t, rfl⟩ := h.resolve_left hab
    simp [Nat.dist]

private theorem encode_eq_frames {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = frames (l.map bitEncode) := rfl

private theorem certified_of_layout {E : List (ℕ × ℕ)} {K : ℕ} {W : ℕ → List ℕ}
    (h : IsPrefixLayout E K W) :
    Certified E K ((endpoints E).map fun v => bitEncode (v, W v))
      (E.map fun e => bitEncode (rest (W e.1) (W e.2))) := by
  have hnum (v : ℕ) : number (bitEncode (v, W v)) = v := by
    change decodeNat (firstFrame (delimit (bitEncode v) ++ bitEncode (W v))) = v
    rw [firstFrame_delimit, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
  have hword (v : ℕ) : afterFrame (bitEncode (v, W v)) = bitEncode (W v) :=
    afterFrame_delimit _ _
  have hinj {a b : List ℕ} (hab : bitEncode a = bitEncode b) : a = b := by
    have := congrArg (bitDecode (α := List ℕ)) hab
    simpa using this
  constructor
  · intro p hp
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨_, (hword v).trans (encode_eq_frames _)⟩
  · intro p hp q hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
    rw [hnum, hnum, hword, hword]
    exact ⟨fun h => h ▸ rfl, fun he => h.injOn hu hv (hinj he)⟩
  · rw [List.length_map]
  · intro r hr
    rw [List.zip_eq_zipWith, List.zipWith_map_right, List.zipWith_self] at hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h₁, h₂⟩ := mem_endpoints he
    refine ⟨_, List.mem_map_of_mem h₁, _, List.mem_map_of_mem h₂, (hnum _).symm, (hnum _).symm, ?_⟩
    rw [hword, hword]
    refine (rest_spec (h.comparable e he)).1.imp (fun h => ?_) fun h => ?_
    · exact (ComplexityTheory.PolyTime.bitEncode_append _ _).symm.trans (congrArg _ h)
    · exact (ComplexityTheory.PolyTime.bitEncode_append _ _).symm.trans (congrArg _ h)
  · intro L hL
    have hflat (l : List (ℕ × ℕ)) :
        (l.map fun e => bitEncode (rest (W e.1) (W e.2))).flatten =
          bitEncode (l.flatMap fun e => rest (W e.1) (W e.2)) := by
      induction l with
      | nil => rfl
      | cons e l ih =>
        rw [List.map_cons, List.flatten_cons, ih, List.flatMap_cons,
          ComplexityTheory.PolyTime.bitEncode_append]
    rw [hflat, encode_eq_frames] at hL
    rw [← frames_inj hL, List.length_map, List.length_flatMap]
    refine le_of_eq_of_le (congrArg List.sum (List.map_congr_left fun e he => ?_)) h.cost
    exact (rest_spec (h.comparable e he)).2

/-! ### The verifier -/

-- Whether the encoded edge list `E` lists the edges of a simple graph on the vertices below `N`,
-- each edge once: the check of GRAPH COLORING with every endpoint as its own color.
public def edgesOk (N E : List Bool) : Bool := gcCheck (delimit N ++ (delimit E ++ N)) E

public theorem edgesOk_iff {N E : List Bool} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es) :
    edgesOk N E = true ↔ es.Nodup ∧
      ∀ e ∈ es, e.1 < decodeNat N ∧ e.2 < decodeNat N ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es := by
  have hN : bitDecode N = some (decodeNat N) := rfl
  have h : edgesOk N E = GraphColoring.Verification.ok (decodeNat N) (decodeNat N) es es := by
    simp only [edgesOk, gcCheck, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hN, hE, Option.map_some]
  rw [h]
  exact ⟨fun h => (GraphColoring.Verification.sound h).1,
    fun h => InducedPath.ok_self (K := decodeNat N) h⟩

public theorem polyEdgesOk {N E : List Bool → List Bool} (hN : IsPolyTime N) (hE : IsPolyTime E) :
    IsPolyTime fun s => edgesOk (N s) (E s) :=
  (polyPair (polyPack hN (polyPack hE hN)) hE).comp isPolyTime_gcCheck

-- Whether `P` holds for every payload, or for some payload, of the frames of `T`.
private def everyF (P : Bits → Bool) (T : Bits) : Bool := allF (fun _ => P) [] T

private def someF (P : Bits → Bool) (T : Bits) : Bool := anyF (fun _ => P) [] T

-- Whether two records agree: they have the same vertex exactly when they have the same word.
private def agree (p q : Bits) : Bool :=
  decide (number p = number q) == decide (afterFrame p = afterFrame q)

-- Whether `p` and `q` are records of the ends of the edge `e`, one word extending the other by `z`.
private def joins (e z p q : Bits) : Bool :=
  decide (number e = number p) && decide (decodeNat (afterFrame e) = number q) &&
    (decide (afterFrame p ++ z = afterFrame q) || decide (afterFrame q ++ z = afterFrame p))

-- The checks of `Certified`, for encoded lists `E`, `T` and `D` and an encoded bound `K`.
private def certCheck (E K T D : Bits) : Bool :=
  everyF (fun p => (undelimitBlocks (afterFrame p)).isSome && everyF (agree p) T) T &&
    all2 (fun T e z => someF (fun p => someF (joins e z p) T) T) T E D &&
    !frameLt K (unframeBits D)

-- Whether the certificate `w` shows that `x` encodes a yes-instance.
public def Verification.check (x w : List Bool) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  (bitDecode (α := RootedTreeArrangementInstance) x).isSome && edgesOk N E &&
    (!N.isEmpty && !K.isEmpty) && certCheck E K (firstFrame w) (afterFrame w)

private theorem undelimitBlocks_eq_some {x : Bits} {L : List Bits} :
    undelimitBlocks x = some L ↔ x = frames L :=
  ⟨blocks_decode_sound, fun h => h ▸ undelimitBlocks_frames L⟩

private theorem everyF_iff {P : Bits → Bool} {T : List Bits} :
    everyF P (frames T) = true ↔ ∀ p ∈ T, P p = true := by
  simp [everyF, allF, undelimitBlocks_frames]

private theorem someF_iff {P : Bits → Bool} {T : List Bits} :
    someF P (frames T) = true ↔ ∃ p ∈ T, P p = true := by
  simp [someF, anyF, undelimitBlocks_frames]

private theorem unframeBits_frames (D : List Bits) : unframeBits (frames D) = D.flatten := by
  unfold unframeBits frames
  induction D with
  | nil => simp
  | cons z D ih =>
    rw [List.map_cons, List.flatten_cons, blocks_frame, ih]
    simp

-- The payloads of an encoded edge list.
private theorem exists_records {r : Bits} {E : List (ℕ × ℕ)} (h : bitDecode r = some E) :
    ∃ L, r = frames L ∧ E = L.map fun e => (number e, decodeNat (afterFrame e)) := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some E at h
  obtain ⟨L, hL, hm⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨L, undelimitBlocks_eq_some.mp hL, ?_⟩
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hm hL
  induction hf with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨h₁, h₂⟩ := decode_pair_fields h
    rw [List.map_cons, ← ih]
    exact congrArg (· :: _) (Prod.ext (Option.some.inj h₁).symm (Option.some.inj h₂).symm)

private theorem certCheck_iff {eraw kraw traw draw : Bits} {E : List (ℕ × ℕ)}
    (he : bitDecode eraw = some E) :
    certCheck eraw kraw traw draw = true ↔ ∃ T D, traw = frames T ∧ draw = frames D ∧
      Certified E (decodeNat kraw) T D := by
  obtain ⟨R, rfl, rfl⟩ := exists_records he
  have hjoin (e z p q : Bits) : joins e z p q = true ↔ number e = number p ∧
      decodeNat (afterFrame e) = number q ∧
        (afterFrame p ++ z = afterFrame q ∨ afterFrame q ++ z = afterFrame p) := by
    simp only [joins, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
  have hagree (p q : Bits) : agree p q = true ↔
      (number p = number q ↔ afterFrame p = afterFrame q) := by
    rw [agree, beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  have hcheck (T D : List Bits) : certCheck (frames R) kraw (frames T) (frames D) = true ↔
      Certified (R.map fun e => (number e, decodeNat (afterFrame e))) (decodeNat kraw) T D := by
    have hframed (p : Bits) :
        (undelimitBlocks (afterFrame p)).isSome = true ↔ ∃ L, afterFrame p = frames L :=
      Option.isSome_iff_exists.trans (exists_congr fun _ => undelimitBlocks_eq_some)
    have hcost : (!frameLt kraw (unframeBits (frames D))) = true ↔
        ∀ L, D.flatten = frames L → L.length ≤ decodeNat kraw := by
      simp only [← undelimitBlocks_eq_some, unframeBits_frames, frameLt]
      cases undelimitBlocks D.flatten <;> simp
    have hzip : all2 (fun T e z => someF (fun p => someF (joins e z p) T) T) (frames T) (frames R)
        (frames D) = (decide (R.length = D.length) && (R.zip D).all fun r =>
          someF (fun p => someF (joins r.1 r.2 p) (frames T)) (frames T)) := all2_frames ..
    simp only [certCheck, Bool.and_eq_true, everyF_iff, hframed, hagree, hzip, hcost,
      decide_eq_true_eq, List.all_eq_true, someF_iff, hjoin]
    constructor
    · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
      refine ⟨fun p hp => (h₁ p hp).1, fun p hp => (h₁ p hp).2, by rwa [List.length_map], ?_, h₄⟩
      intro r hr
      rw [List.zip_map_left] at hr
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact h₃ t ht
    · intro h
      refine ⟨⟨fun p hp => ⟨h.framed p hp, h.agree p hp⟩, by simpa using h.length, fun r hr => ?_⟩,
        h.cost⟩
      refine h.joins (Prod.map (fun e => (number e, decodeNat (afterFrame e))) id r) ?_
      rw [List.zip_map_left]
      exact List.mem_map_of_mem hr
  constructor
  · intro h
    have h' := h
    simp only [certCheck, Bool.and_eq_true] at h'
    obtain ⟨T, hT⟩ : ∃ T, traw = frames T := by
      cases hT : undelimitBlocks traw with
      | none => simp [everyF, allF, hT] at h'
      | some T => exact ⟨T, undelimitBlocks_eq_some.mp hT⟩
    obtain ⟨D, hD⟩ : ∃ D, draw = frames D := by
      cases hD : undelimitBlocks draw with
      | none => simp [all2, hD] at h'
      | some D => exact ⟨D, undelimitBlocks_eq_some.mp hD⟩
    subst hT hD
    exact ⟨T, D, rfl, rfl, (hcheck T D).mp h⟩
  · rintro ⟨T, D, rfl, rfl, h⟩
    exact (hcheck T D).mpr h

private theorem check_iff {x w : Bits} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, K)) :
    Verification.check x w = true ↔ WellFormed (n, E, K) ∧ 0 < n ∧
      ∃ T D, firstFrame w = frames T ∧ afterFrame w = frames D ∧ Certified E K T D := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have hpos (p : Bits) : (!p.isEmpty) = true ↔ 0 < decodeNat p := by
    rw [Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
    simp
  simp only [Verification.check, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    edgesOk_iff he, certCheck_iff he, hpos, Option.some.inj hn, Option.some.inj hk, WellFormed]
  tauto

private theorem polyEvery {P : Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) {T : Bits → Bits}
    (hT : IsPolyTime T) : IsPolyTime fun s => everyF (P s) (T s) :=
  polyAllF hP ⟨Turing.idComputableInPolyTime bitEncode⟩ hT

private theorem polySome {P : Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) {T : Bits → Bits}
    (hT : IsPolyTime T) : IsPolyTime fun s => someF (P s) (T s) :=
  polyAnyF hP ⟨Turing.idComputableInPolyTime bitEncode⟩ hT

private theorem polySame {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (a s = b s) :=
  (polyPair ha hb).comp MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP.polyListEq

private theorem polyAgree {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => agree (p s) (q s) :=
  combine (· == ·) (polyNatEq (hp.comp polyFirstFrame) (hq.comp polyFirstFrame))
    (polySame (hp.comp polyAfterFrame) (hq.comp polyAfterFrame))

private theorem polyJoins {e z p q : Bits → Bits} (he : IsPolyTime e) (hz : IsPolyTime z)
    (hp : IsPolyTime p) (hq : IsPolyTime q) : IsPolyTime fun s => joins (e s) (z s) (p s) (q s) :=
  have f := polyFirstFrame
  have a := polyAfterFrame
  combine Bool.and (combine Bool.and (polyNatEq (he.comp f) (hp.comp f))
    (polyNatEq (he.comp a) (hq.comp f))) (combine Bool.or
      (polySame (polyAppend (hp.comp a) hz) (hq.comp a))
      (polySame (polyAppend (hq.comp a) hz) (hp.comp a)))

-- In each scan the first frame holds the data of the enclosing scans, and the current record
-- comes after it.
private theorem polyCertCheck {E K T D : Bits → Bits} (hE : IsPolyTime E) (hK : IsPolyTime K)
    (hT : IsPolyTime T) (hD : IsPolyTime D) :
    IsPolyTime fun s => certCheck (E s) (K s) (T s) (D s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have h₁ := polyEvery
    (P := fun s p => (undelimitBlocks (afterFrame p)).isSome && everyF (agree p) (T s))
    (combine Bool.and ((a.comp a).comp polyUndelimitBlocksIsSome)
      (polyEvery (P := fun s q => agree (afterFrame s) q) (polyAgree (f.comp a) a) (f.comp hT))) hT
  have h₂ := polyAll2 (P := fun T e z => someF (fun p => someF (joins e z p) T) T)
    (polySome (P := fun s p => someF (joins (firstFrame (afterFrame s)) (afterFrame (afterFrame s))
      p) (firstFrame s))
      (polySome (P := fun s q => joins (firstFrame (afterFrame (firstFrame s)))
        (afterFrame (afterFrame (firstFrame s))) (afterFrame s) q)
        (polyJoins ((f.comp f).comp (a.comp f)) ((f.comp f).comp (a.comp a)) (f.comp a) a)
        (f.comp f)) f) hT hE hD
  exact combine Bool.and (combine Bool.and h₁ h₂)
    (polyNotB (polyFrameLt hK (hD.comp (polyBlocks _ _ _))))

public theorem Verification.isPolyTime_check :
    IsPolyTime fun q : List Bool × List Bool => Verification.check q.1 q.2 := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have n := x.comp f
  have e := (x.comp a).comp f
  have k := (x.comp a).comp a
  have hi : PolyDecodable RootedTreeArrangementInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hi _ x) (polyEdgesOk n e))
    (combine Bool.and (polyNotB (n.comp polyIsEmpty)) (polyNotB (k.comp polyIsEmpty))))
      (polyCertCheck e k (w.comp f) (w.comp a))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    Verification.check]

/-! ### The size of certificates -/

private theorem length_word {l : List ℕ} {n c m : ℕ} (hl : l.length ≤ 2 * c)
    (ha : ∀ a ∈ l, a < n) (hc : c ≤ m) (hn : n.size ≤ m + 1) :
    (bitEncode l).length ≤ 4 * (m + 1) ^ 2 := by
  have h := list_nat_encode_length_le l (m + 1) fun a h =>
    (Nat.size_le_size (ha a h).le).trans hn
  have := h.trans (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left 2 hc)))
  nlinarith

private theorem length_certificate {x : Bits} {n K : ℕ} {E : List (ℕ × ℕ)} {W : ℕ → List ℕ}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (hW : ∀ v, (W v).length ≤ 2 * E.length ∧ ∀ a ∈ W v, a < n) :
    (bitEncode ((endpoints E).map fun v => (v, W v),
      E.map fun e => rest (W e.1) (W e.2))).length ≤ 100 * (x.length + 1) ^ 3 := by
  have he : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have h := MaximumWeightConnectedSubgraph.size_decodeNat_le p
    rw [Option.some.inj hp] at h
    simp only [List.length_append, length_delimit]
    omega
  have h₁ := MaximumWeightConnectedSubgraph.length_encode_list_le (7 * (x.length + 1) ^ 2)
    ((endpoints E).map fun v => (v, W v)) (by
      intro r hr
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      have hv := endpoints_lt (fun e he => ⟨(hw.1.2 e he).1, (hw.1.2 e he).2.1⟩) hv
      have := (Nat.size_le_size hv.le).trans hn
      have := length_word (hW v).1 (hW v).2 he hn
      change (delimit (bitEncode v) ++ bitEncode (W v)).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      nlinarith)
  have h₂ := MaximumWeightConnectedSubgraph.length_encode_list_le (4 * (x.length + 1) ^ 2)
    (E.map fun e => rest (W e.1) (W e.2)) (by
      intro r hr
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
      obtain ⟨v, hv⟩ : ∃ v, (rest (W e.1) (W e.2)).Sublist (W v) := by
        unfold rest
        split <;> exact ⟨_, List.drop_sublist _ _⟩
      exact length_word (hv.length_le.trans (hW v).1) (fun a ha => (hW v).2 a (hv.subset ha)) he hn)
  have hl : (endpoints E).length = 2 * E.length := by simp [endpoints, two_mul]
  rw [List.length_map, hl] at h₁
  rw [List.length_map] at h₂
  have h₁ := h₁.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 he))
  have h₂ := h₂.trans (Nat.mul_le_mul_right _ he)
  change (delimit (bitEncode ((endpoints E).map fun v => (v, W v))) ++
    bitEncode (E.map fun e => rest (W e.1) (W e.2))).length ≤ _
  rw [List.length_append, length_delimit]
  ring_nf at h₁ h₂ ⊢
  omega

public theorem Verification.dec_iff_check (x : List Bool) : rootedTreeArrangementDec x = true ↔
    ∃ w : List Bool, w.length ≤ 100 * (x.length + 1) ^ 3 ∧ Verification.check x w = true := by
  cases hx : bitDecode (α := RootedTreeArrangementInstance) x with
  | none => simp [rootedTreeArrangementDec, hx, Verification.check]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [rootedTreeArrangementDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨hn, W, hl, hW⟩ := exists_prefixLayout hw hf
      refine ⟨_, length_certificate hx hw hW,
        (check_iff hx).mpr ⟨hw, hn, _, _, ?_, ?_, certified_of_layout hl⟩⟩
      · exact (firstFrame_delimit _ _).trans (by rw [encode_eq_frames, List.map_map]; rfl)
      · exact (afterFrame_delimit _ _).trans (by rw [encode_eq_frames, List.map_map]; rfl)
    · rintro ⟨w, -, hv⟩
      obtain ⟨hw, hn, T, D, -, -, h⟩ := (check_iff hx).mp hv
      obtain ⟨W, hW⟩ := h.layout
      exact ⟨hw, feasible_of_prefixLayout hw hn hW⟩

/-- **ROOTED TREE ARRANGEMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem rootedTreeArrangement_mem_NP :
    rootedTreeArrangementDec ∈ MetaMathlibExt.ComplexityTheory.NP :=
  ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, _, Verification.isPolyTime_check, fun x => by
    simpa using Verification.dec_iff_check x⟩

end MetaMathlibExt.Complexity.NPComplete.RootedTreeArrangement
