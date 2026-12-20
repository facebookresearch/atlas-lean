/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumCutIntoBoundedSetsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# MINIMUM CUT INTO BOUNDED SETS belongs to NP

The binary vertex count can be exponentially larger than the input. The certificate lists only
terminals and edge endpoints, split between two lists. If both lists fit and `n ≤ 2B`, unlisted
vertices can fill out the partition without changing the cut.

Two further lists give the canonical endpoint pairs and each edge's contribution to the cut.
Checking them in lockstep with the input lets the verifier use the block multiplicity check for
simplicity and the SUBSET SUM verifier for the weight bound, with one extra number for slack.
Only certificate fields are required to be canonical: the instance may use any decodable payloads.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutIntoBoundedSets

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameCount
open Cslib.Complexity.Karp Cslib.Complexity.FramedCNF

private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Bits := List Bool
private abbrev Inst := MinimumCutIntoBoundedSetsInstance

private def ends (e : Edge) := (e.1, e.2.1)

private def charge (S : Finset ℕ) (e : Edge) : ℕ :=
  if (e.1 ∈ S ∧ e.2.1 ∉ S) ∨ (e.1 ∉ S ∧ e.2.1 ∈ S) then e.2.2 else 0

private theorem total (S : Finset ℕ) (E : List Edge) :
    (E.map (charge S)).sum = ((E.filter fun e =>
      decide ((e.1 ∈ S ∧ e.2.1 ∉ S) ∨ (e.1 ∉ S ∧ e.2.1 ∈ S))).map fun e => e.2.2).sum := by
  unfold charge
  rw [List.sum_map_ite]
  simp

/-- The two lists may repeat vertices, but must be disjoint and cover all endpoints. -/
private def Fits (i : Inst) (L R : List ℕ) (d : ℕ) : Prop :=
  WellFormed i ∧ i.1 ≤ 2 * i.2.2.2.2.1 ∧
  L.length ≤ i.2.2.2.2.1 ∧ R.length ≤ i.2.2.2.2.1 ∧
  i.2.2.1 ∈ L ∧ i.2.2.2.1 ∈ R ∧ (∀ v ∈ L, v ∉ R) ∧
  (∀ e ∈ i.2.1, (e.1 ∈ L ∨ e.1 ∈ R) ∧ (e.2.1 ∈ L ∨ e.2.1 ∈ R)) ∧
  d + (i.2.1.map (charge L.toFinset)).sum = i.2.2.2.2.2

/-- Extend the partial assignment, putting at least `n - B` vertices on the left. -/
private theorem sound {i : Inst} {L R : List ℕ} {d : ℕ} (h : Fits i L R d) :
    WellFormed i ∧ MinimumCutIntoBoundedSetsFeasible i := by
  obtain ⟨n, E, s, t, B, K⟩ := i
  obtain ⟨hw, hn, hl, hr, hs, ht, hd, hc, he⟩ := h
  refine ⟨hw, ?_⟩
  obtain ⟨-, hE, hsn, -⟩ := hw
  dsimp only [MinimumCutIntoBoundedSetsFeasible] at hn hl hr hs ht hc he hE hsn ⊢
  let A := Finset.range n ∩ L.toFinset
  let U := Finset.range n \ R.toFinset
  have hAU : A ⊆ U := by
    intro v hv
    obtain ⟨hv, hvL⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_sdiff.mpr ⟨hv, fun hvR => hd v (List.mem_toFinset.mp hvL)
      (List.mem_toFinset.mp hvR)⟩
  have ha := (Finset.card_le_card (show A ⊆ L.toFinset from Finset.inter_subset_right)).trans
    (L.toFinset_card_le.trans hl)
  have hu : n - B ≤ U.card := by
    have hb := Finset.le_card_sdiff R.toFinset (Finset.range n)
    rw [Finset.card_range] at hb
    exact (Nat.sub_le_sub_left (R.toFinset_card_le.trans hr) _).trans hb
  obtain ⟨S, hAS, hSU, hcard⟩ := Finset.exists_subsuperset_card_eq hAU
    (le_max_left A.card (n - B)) (max_le (Finset.card_le_card hAU) hu)
  have hsub : S ⊆ Finset.range n := hSU.trans Finset.sdiff_subset
  have agree (v : ℕ) (hv : v < n) (hside : v ∈ L ∨ v ∈ R) : v ∈ S ↔ v ∈ L.toFinset := by
    refine ⟨fun hS => List.mem_toFinset.mpr (hside.resolve_right fun hR =>
      (Finset.mem_sdiff.mp (hSU hS)).2 (List.mem_toFinset.mpr hR)), fun hvL => ?_⟩
    exact hAS (Finset.mem_inter.mpr ⟨Finset.mem_range.mpr hv, hvL⟩)
  refine ⟨S, hsub, hAS (by simp [A, hsn, hs]), fun htS =>
    (Finset.mem_sdiff.mp (hSU htS)).2 (List.mem_toFinset.mpr ht), ?_, ?_, ?_⟩
  · rw [hcard]
    exact max_le ha (by omega)
  · rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
    omega
  · have hm : E.map (charge S) = E.map (charge L.toFinset) := by
      refine List.map_congr_left fun e hmem => ?_
      obtain ⟨hu, hv, -⟩ := hE e hmem
      simp only [charge, agree _ hu (hc e hmem).1, agree _ hv (hc e hmem).2]
    rw [← total, hm]
    omega

/-- Restrict a partition to the terminals and endpoints; no list needs more than `2|E| + 2`
entries. -/
private theorem complete {i : Inst} (hw : WellFormed i) (hf : MinimumCutIntoBoundedSetsFeasible i) :
    ∃ L R d, Fits i L R d ∧ L.length ≤ 2 * i.2.1.length + 2 ∧ R.length ≤ 2 * i.2.1.length + 2 ∧
      (∀ v ∈ L, v < i.1) ∧ (∀ v ∈ R, v < i.1) := by
  obtain ⟨n, E, s, t, B, K⟩ := i
  obtain ⟨S, hsub, hs, ht, hl, hr, he⟩ := hf
  dsimp only at hsub hs ht hl hr he ⊢
  rw [← total] at he
  let T := (s :: t :: (E.map Prod.fst ++ E.map fun e => e.2.1)).toFinset
  let L := S ∩ T
  let R := (Finset.range n \ S) ∩ T
  have hT : T.card ≤ 2 * E.length + 2 := by
    unfold T
    refine (List.toFinset_card_le _).trans ?_
    simp only [List.length_cons, List.length_append, List.length_map]; omega
  have hL : L ⊆ S := Finset.inter_subset_left
  have hR : R ⊆ Finset.range n \ S := Finset.inter_subset_left
  have he' := hw.2.1
  have ht' := hw.2.2.2.1
  dsimp only at he' ht'
  have hmem (e : Edge) (h : e ∈ E) : e.1 ∈ T ∧ e.2.1 ∈ T := by
    simp only [T, List.mem_toFinset, List.mem_cons, List.mem_append]
    exact ⟨.inr (.inr (.inl (List.mem_map_of_mem h))),
      .inr (.inr (.inr (List.mem_map_of_mem h)))⟩
  have hcov (v : ℕ) (hv : v < n) (hm : v ∈ T) : v ∈ L.toList ∨ v ∈ R.toList := by
    by_cases h : v ∈ S <;> simp [L, R, h, hm, hv]
  have hm : E.map (charge L) = E.map (charge S) := by
    refine List.map_congr_left fun e h => ?_
    simp [charge, L, (hmem e h).1, (hmem e h).2]
  refine ⟨L.toList, R.toList, K - (E.map (charge S)).sum, ?_, ?_, ?_, ?_, ?_⟩
  · have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_range] at hcard
    refine ⟨hw, by change n ≤ 2 * B; omega, by simpa using (Finset.card_le_card hL).trans hl,
      by simpa using (Finset.card_le_card hR).trans hr, by simp [L, T, hs],
      by simp [R, T, ht, ht'], ?_, fun e h => ?_, ?_⟩
    · intro v hv hr'
      exact (Finset.mem_sdiff.mp (hR (Finset.mem_toList.mp hr'))).2 (hL (Finset.mem_toList.mp hv))
    · exact ⟨hcov _ (he' e h).1 (hmem e h).1, hcov _ (he' e h).2.1 (hmem e h).2⟩
    · simpa only [Finset.toList_toFinset, hm] using Nat.sub_add_cancel he
  · simpa using (Finset.card_le_card (show L ⊆ T from Finset.inter_subset_right)).trans hT
  · simpa using (Finset.card_le_card (show R ⊆ T from Finset.inter_subset_right)).trans hT
  · exact fun v hv => Finset.mem_range.mp (hsub (hL (Finset.mem_toList.mp hv)))
  · exact fun v hv => Finset.mem_range.mp (Finset.mem_sdiff.mp (hR (Finset.mem_toList.mp hv))).1

/-! ### Canonical lists witnessed by the certificate -/

/-- Compare each output frame with the prescribed image of the corresponding input frame.
Appending a high one makes binary comparison test literal equality, including trailing zeros. -/
private def mapped (f : Bits → Bits → Bits) (c x y : Bits) : Bool :=
  all2 (fun a b r => decide (decodeNat (f a b ++ [true]) = decodeNat (r ++ [true]))) c x y

private theorem mapped_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : Bits → Bits → Bits} {g : α → β} {c x y : Bits} {xs : List α}
    (hx : bitDecode x = some xs) (hg : ∀ b a, bitDecode b = some a → f c b = bitEncode (g a)) :
    mapped f c x y = true ↔ y = bitEncode (xs.map g) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at hx
  obtain ⟨bs, hb, ha⟩ := Option.bind_eq_some_iff.mp hx
  have hm : bs.map (f c) = (xs.map g).map bitEncode := by
    rw [← List.forall₂_eq_eq_eq, List.map_map, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff]
    exact (List.mapM_eq_some_iff_forall₂.mp ha).imp hg
  have hinj : Function.Injective (fun p : Bits => decodeNat (p ++ [true])) := by
    intro p q h
    simpa [← normalizeNat_eq_encode_decode, normalizeNat] using congrArg encodeNat h
  constructor
  · intro h
    simp only [mapped, all2, hb] at h
    cases hy : undelimitBlocks y with
    | none => simp [hy] at h
    | some rs =>
      simp only [hy, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      have hr : bs.map (f c) = rs := by
        rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
        exact List.forall₂_iff_zip.mpr ⟨h.1, fun {a b} hab => hinj (h.2 (a, b) hab)⟩
      rw [blocks_decode_sound hy, ← hr, hm]
      rfl
  · rintro rfl
    change all2 _ c x (((xs.map g).map bitEncode).map delimit).flatten = true
    rw [← hm, all2, hb, undelimitBlocks_flatten_delimit]
    simp only [List.length_map, decide_true, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
    rintro ⟨a, b⟩ hab
    have h : List.Forall₂ (fun u v => f c u = v) bs (bs.map (f c)) := by
      rw [← List.forall₂_map_left_iff, List.forall₂_eq_eq_eq]
    simp only [(List.forall₂_iff_zip.mp h).2 hab]

private theorem polyMapped {f : Bits → Bits → Bits} {c x y : Bits → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (firstFrame (afterFrame s)))
    (hc : IsPolyTime c) (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => mapped f (c s) (x s) (y s) :=
  polyAll2 (P := fun a b r => decide (decodeNat (f a b ++ [true]) = decodeNat (r ++ [true])))
    (polyNatEq (polyAppend hf (polyConst [true]))
      (polyAppend (polyAfterFrame.comp polyAfterFrame) (polyConst [true]))) hc hx hy

private theorem distinct_iff (ps : List (ℕ × ℕ)) :
    countCheck false (bitEncode ps) [true, true] = true ↔ ps.Nodup := by
  have h : Function.Injective (bitEncode (α := ℕ × ℕ)) :=
    fun a b he => by simpa using congrArg (bitDecode (α := ℕ × ℕ)) he
  change countCheck false ((ps.map bitEncode).map delimit).flatten _ = true ↔ _
  rw [countCheck, undelimitBlocks_flatten_delimit, ← List.nodup_map_iff h,
    List.nodup_iff_count_eq_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil]
  exact forall_congr' fun a => forall_congr' fun ha => by
    have := List.count_pos_iff.mpr ha
    omega

/-- Select every contribution, and the slack, in a SUBSET SUM instance. -/
private def budget (k d w : Bits) : Bool :=
  let z := delimit (normalizeNat d) ++ w
  SSVerify.ssCheck (delimit (normalizeNat k) ++ z) (marks [true] z)

private theorem budget_iff (k d : Bits) (ws : List ℕ) :
    budget k d (bitEncode ws) = true ↔ decodeNat d + ws.sum = decodeNat k := by
  let ns := decodeNat d :: ws
  have he : delimit (normalizeNat d) ++ bitEncode ws = bitEncode ns := by
    rw [normalizeNat_eq_encode_decode]; rfl
  have hm : marks [true] (bitEncode ns) = List.replicate ns.length true := by
    change marks [true] ((ns.map bitEncode).map delimit).flatten = _
    rw [marks_frames, List.length_map, List.flatten_replicate_singleton]
  have hi : delimit (normalizeNat k) ++ bitEncode ns = encodeSS ns (decodeNat k) := by
    rw [normalizeNat_eq_encode_decode, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
    rfl
  unfold budget
  dsimp only
  rw [he, hm, hi, SSVerify.ssCheck_encode, Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl]
  rfl

/-! ### Reading the checks on the actual encoding -/

private def member (v l : Bits) : Bool :=
  anyF (fun a b => decide (decodeNat a = decodeNat b)) v l

private theorem member_eq {l : Bits} {L : List ℕ} (hl : bitDecode l = some L) (v : Bits) :
    member v l = decide (decodeNat v ∈ L) := by
  rw [member, anyF_decode hl (Q := fun a => decide (decodeNat v = a)) fun b a h => by
    rw [show decodeNat b = a from Option.some.inj h]]
  rw [Bool.eq_iff_iff]
  simp [List.any_eq_true]

private def keyRaw (_ e : Bits) : Bits :=
  delimit (normalizeNat (firstFrame e)) ++ normalizeNat (firstFrame (afterFrame e))

private def chargeRaw (l e : Bits) : Bits :=
  if member (firstFrame e) l != member (firstFrame (afterFrame e)) l then
    normalizeNat (afterFrame (afterFrame e)) else []

private theorem edge_fields {e : Bits} {a : Edge} (h : bitDecode e = some a) :
    decodeNat (firstFrame e) = a.1 ∧ decodeNat (firstFrame (afterFrame e)) = a.2.1 ∧
      decodeNat (afterFrame (afterFrame e)) = a.2.2 := by
  obtain ⟨hu, h'⟩ := decode_pair_fields h
  obtain ⟨hv, hw⟩ := decode_pair_fields h'
  exact ⟨Option.some.inj hu, Option.some.inj hv, Option.some.inj hw⟩

private theorem keyRaw_eq (e : Bits) (a : Edge) (h : bitDecode e = some a) :
    keyRaw [] e = bitEncode (ends a) := by
  obtain ⟨hu, hv, -⟩ := edge_fields h
  rw [keyRaw, normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode, hu, hv]
  rfl

private theorem chargeRaw_eq {l : Bits} {L : List ℕ} (hl : bitDecode l = some L)
    (e : Bits) (a : Edge) (h : bitDecode e = some a) :
    chargeRaw l e = bitEncode (charge L.toFinset a) := by
  obtain ⟨hu, hv, hw⟩ := edge_fields h
  rw [chargeRaw, member_eq hl, member_eq hl, normalizeNat_eq_encode_decode, hu, hv, hw]
  by_cases h₁ : a.1 ∈ L <;> by_cases h₂ : a.2.1 ∈ L <;>
    simp [charge, h₁, h₂, BinaryNatEncoding.bitEncode_nat] <;> rfl

/-- The context packs `n` and the list of ordered pairs. Check the reverse pair is absent. -/
private def edgeRaw (c e : Bits) : Bool :=
  let u := firstFrame e
  let v := firstFrame (afterFrame e)
  decide (decodeNat u < decodeNat (firstFrame c)) &&
    (decide (decodeNat v < decodeNat (firstFrame c)) &&
    (!decide (decodeNat u = decodeNat v) &&
    (decide (0 < decodeNat (afterFrame (afterFrame e))) &&
    !anyF (fun p q => decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
      decide (decodeNat (afterFrame p) = decodeNat (afterFrame q)))
      (delimit v ++ u) (afterFrame c))))

private theorem edges_iff {x : Bits} {E : List Edge} (hx : bitDecode x = some E) (n : Bits) :
    allF edgeRaw (delimit n ++ bitEncode (E.map ends)) x = true ↔
      ∀ a ∈ E, a.1 < decodeNat n ∧ a.2.1 < decodeNat n ∧ a.1 ≠ a.2.1 ∧ 0 < a.2.2 ∧
        (a.2.1, a.1) ∉ E.map ends := by
  let Q := fun a : Edge => decide (a.1 < decodeNat n ∧ a.2.1 < decodeNat n ∧ a.1 ≠ a.2.1 ∧
    0 < a.2.2 ∧ (a.2.1, a.1) ∉ E.map ends)
  rw [allF_decode hx (Q := Q) ?_, List.all_eq_true]
  · simp [Q]
  intro e a he
  obtain ⟨hu, hv, hw⟩ := edge_fields he
  simp only [edgeRaw, firstFrame_delimit, afterFrame_delimit]
  rw [anyF_decode (bitDecode_bitEncode (E.map ends))
    (Q := fun b => decide (b = (a.2.1, a.1))) fun q b hq => by
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hq
      rw [Bool.eq_iff_iff]
      simp only [firstFrame_delimit, afterFrame_delimit, hv, hu,
        show decodeNat (firstFrame q) = b.1 from Option.some.inj h₁,
        show decodeNat (afterFrame q) = b.2 from Option.some.inj h₂,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h => Prod.ext h.1.symm h.2.symm, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩]
  rw [Bool.eq_iff_iff]
  simp [Q, hu, hv, hw]

private def covered (c e : Bits) : Bool :=
  let u := firstFrame e
  let v := firstFrame (afterFrame e)
  (member u (firstFrame c) || member u (afterFrame c)) &&
    (member v (firstFrame c) || member v (afterFrame c))

private theorem covered_iff {x l r : Bits} {E : List Edge} {L R : List ℕ}
    (hx : bitDecode x = some E) (hl : bitDecode l = some L) (hr : bitDecode r = some R) :
    allF covered (delimit l ++ r) x = true ↔
      ∀ e ∈ E, (e.1 ∈ L ∨ e.1 ∈ R) ∧ (e.2.1 ∈ L ∨ e.2.1 ∈ R) := by
  rw [allF_decode hx (Q := fun e => decide ((e.1 ∈ L ∨ e.1 ∈ R) ∧ (e.2.1 ∈ L ∨ e.2.1 ∈ R)))
    fun e a he => by
      obtain ⟨hu, hv, -⟩ := edge_fields he
      simp only [covered, firstFrame_delimit, afterFrame_delimit, member_eq hl, member_eq hr,
        hu, hv, Bool.decide_and, Bool.decide_or]]
  simp [List.all_eq_true]

private def parameters (n s t b k : Bits) : Bool :=
  decide (decodeNat s < decodeNat n) && (decide (decodeNat t < decodeNat n) &&
    (decide (0 < decodeNat b) && (!decide (decodeNat n < decodeNat b) &&
    (decide (0 < decodeNat k) && !decide (decodeNat (false :: normalizeNat b) < decodeNat n)))))

private theorem parameters_iff (n s t b k : Bits) :
    parameters n s t b k = true ↔
      (decodeNat s < decodeNat n ∧ decodeNat t < decodeNat n ∧ 0 < decodeNat b ∧
      decodeNat b ≤ decodeNat n ∧ 0 < decodeNat k) ∧ decodeNat n ≤ 2 * decodeNat b := by
  by_cases hb : 0 < decodeNat b
  · simp [parameters, normalizeNat_eq_encode_decode, ← Emit3.encodeNat_bit0 _ hb,
      decode_encodeNat, hb, and_assoc]
  · simp [parameters, hb]

/-- Fields of the certificate are the two sides, the keys, the slack and the charges. -/
private def check (n E s t b k l r p d w : Bits) : Bool :=
  mapped keyRaw [] E p && (mapped chargeRaw l E w &&
    (countCheck false p [true, true] && (allF edgeRaw (delimit n ++ p) E &&
    (parameters n s t b k && (!frameLt b l && (!frameLt b r &&
    (member s l && (member t r && (allF (fun a v => !member v a) r l &&
    (allF covered (delimit l ++ r) E && budget k d w))))))))))

private def run (x y : Bits) : Bool :=
  let a := afterFrame x
  let z := afterFrame a
  let u := afterFrame z
  let v := afterFrame u
  let c := afterFrame y
  let j := afterFrame c
  let m := afterFrame j
  check (firstFrame x) (firstFrame a) (firstFrame z) (firstFrame u) (firstFrame v) (afterFrame v)
    (firstFrame y) (firstFrame c) (firstFrame j) (firstFrame m) (afterFrame m)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome &&
    ((bitDecode (α := List ℕ) (firstFrame q.2)).isSome &&
    ((bitDecode (α := List ℕ) (firstFrame (afterFrame q.2))).isSome && run q.1 q.2))

private theorem check_iff {n E s t b k l r : Bits} {es : List Edge} {L R : List ℕ}
    (he : bitDecode E = some es) (hl : bitDecode l = some L) (hr : bitDecode r = some R)
    (p d w : Bits) : check n E s t b k l r p d w = true ↔
      p = bitEncode (es.map ends) ∧ w = bitEncode (es.map (charge L.toFinset)) ∧
      Fits (decodeNat n, es, decodeNat s, decodeNat t, decodeNat b, decodeNat k)
        L R (decodeNat d) := by
  rw [check, Bool.and_eq_true, mapped_iff he keyRaw_eq, Bool.and_eq_true,
    mapped_iff he (chargeRaw_eq hl)]
  refine and_congr_right fun hp => and_congr_right fun hw => ?_
  subst p w
  rw [allF_decode hl (Q := fun v => !decide (v ∈ R)) fun v a hv => by
    rw [member_eq hr, show decodeNat v = a from Option.some.inj hv]]
  simp only [Bool.and_eq_true, distinct_iff, edges_iff he, parameters_iff, frameLt_decode hl,
    frameLt_decode hr, member_eq hl, member_eq hr, List.all_eq_true, covered_iff he hl hr,
    budget_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt, Fits,
    WellFormed, and_assoc]
  rfl

private theorem run_iff {x y : Bits} {i : Inst} {L R : List ℕ}
    (hx : bitDecode x = some i) (hl : bitDecode (firstFrame y) = some L)
    (hr : bitDecode (firstFrame (afterFrame y)) = some R) :
    let j := afterFrame (afterFrame y)
    firstFrame j = bitEncode (i.2.1.map ends) ∧
      afterFrame (afterFrame j) = bitEncode (i.2.1.map (charge L.toFinset)) ∧
      Fits i L R (decodeNat (firstFrame (afterFrame j))) ↔ run x y = true := by
  obtain ⟨n, E, s, t, B, K⟩ := i
  obtain ⟨hn, ha⟩ := decode_pair_fields hx
  obtain ⟨he, hz⟩ := decode_pair_fields ha
  obtain ⟨hs, hu⟩ := decode_pair_fields hz
  obtain ⟨ht, hv⟩ := decode_pair_fields hu
  obtain ⟨hb, hk⟩ := decode_pair_fields hv
  dsimp only [run]
  rw [check_iff he hl hr, Option.some.inj hn, Option.some.inj hs, Option.some.inj ht,
    Option.some.inj hb, Option.some.inj hk]

/-! ### Polynomial time -/

private theorem polyMember {v l : Bits → Bits} (hv : IsPolyTime v) (hl : IsPolyTime l) :
    IsPolyTime fun s => member (v s) (l s) :=
  polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq polyFirstFrame polyAfterFrame) hv hl

private theorem polyEdge : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := a.comp f
  have v := (a.comp a).comp f
  have rev := combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  exact combine Bool.and (polyNatLt u (f.comp f)) (combine Bool.and (polyNatLt v (f.comp f))
    (combine Bool.and (polyNotB (polyNatEq u v)) (combine Bool.and
    (polyNatLt (polyConst []) ((a.comp a).comp a)) (polyNotB (polyAnyF (P := fun p q =>
      decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
      decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))) rev
      (polyPack v u) (f.comp a))))))

private theorem polyRun {X Y : Bits → Bits} (hx : IsPolyTime X) (hy : IsPolyTime Y) :
    IsPolyTime fun s => run (X s) (Y s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have norm := NormalizeMachine.isPolyTime_normalizeNat
  have nil := polyConst []
  have u := (a.comp f).comp f
  have v := ((a.comp f).comp a).comp f
  have key : IsPolyTime fun s => keyRaw (firstFrame s) (firstFrame (afterFrame s)) :=
    polyPack (u.comp norm) (v.comp norm)
  have ch : IsPolyTime fun s => chargeRaw (firstFrame s) (firstFrame (afterFrame s)) :=
    polyIte (combine (· != ·) (polyMember u f) (polyMember v f))
      ((((a.comp f).comp a).comp a).comp norm) nil
  have cov : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.or (polyMember (a.comp f) (f.comp f)) (polyMember (a.comp f) (f.comp a)))
      (combine Bool.or (polyMember ((a.comp a).comp f) (f.comp f))
        (polyMember ((a.comp a).comp f) (f.comp a)))
  have n := hx.comp f
  have E := (hx.comp a).comp f
  have z := (hx.comp a).comp a
  have b := ((z.comp a).comp a).comp f
  have k := ((z.comp a).comp a).comp a
  have l := hy.comp f
  have r := (hy.comp a).comp f
  have j := (hy.comp a).comp a
  have p := j.comp f
  have d := (j.comp a).comp f
  have w := (j.comp a).comp a
  have params := combine Bool.and (polyNatLt (z.comp f) n)
    (combine Bool.and (polyNatLt ((z.comp a).comp f) n) (combine Bool.and (polyNatLt nil b)
      (combine Bool.and (polyNotB (polyNatLt n b)) (combine Bool.and (polyNatLt nil k)
        (polyNotB (polyNatLt (polyAppend (polyConst [false]) (b.comp norm)) n))))))
  have nums := polyPack (d.comp norm) w
  have mask : IsPolyTime (marks [true]) := polyBlocks _ _ _
  have sum := (polyPair (polyPack (k.comp norm) nums) (nums.comp mask)).comp isPolyTime_ssCheck
  have dist := (polyPair p (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have disj := polyAllF (P := fun c e => !member e c) (polyNotB (polyMember a f)) r l
  exact combine Bool.and (polyMapped key nil E p) (combine Bool.and (polyMapped ch l E w)
    (combine Bool.and dist (combine Bool.and (polyAllF polyEdge (polyPack n p) E)
    (combine Bool.and params (combine Bool.and (polyNotB (polyFrameLt b l))
    (combine Bool.and (polyNotB (polyFrameLt b r)) (combine Bool.and (polyMember (z.comp f) l)
    (combine Bool.and (polyMember ((z.comp a).comp f) r) (combine Bool.and disj
    (combine Bool.and (polyAllF cov (polyPack l r) E) sum))))))))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have y := polyAfterFrame.comp hu
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have inst : PolyDecodable Inst := polyDecodable_prod nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat pair))
      (polyDecodable_prod nat (polyDecodable_prod nat pair)))
  have sides := polyDecodable_list nat
  have h := combine Bool.and (inst _ x) (combine Bool.and (sides _ (y.comp polyFirstFrame))
    (combine Bool.and (sides _ ((y.comp polyAfterFrame).comp polyFirstFrame)) (polyRun x y)))
  refine polyFromRaw h fun ⟨x, y⟩ => ?_
  have he : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Size of a witnessing certificate -/

private def certificate (E : List Edge) (L R : List ℕ) (d : ℕ) : Bits :=
  delimit (bitEncode L) ++ (delimit (bitEncode R) ++ (delimit (bitEncode (E.map ends)) ++
    (delimit (encodeNat d) ++ bitEncode (E.map (charge L.toFinset)))))

private theorem certificate_iff {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (L R : List ℕ) (d : ℕ) :
    verify (x, certificate i.2.1 L R d) = true ↔ Fits i L R d := by
  have hl : bitDecode (firstFrame (certificate i.2.1 L R d)) = some L := by
    simp [certificate]
  have hr : bitDecode (firstFrame (afterFrame (certificate i.2.1 L R d))) = some R := by
    simp [certificate]
  simp only [verify, hx, hl, hr, Option.isSome_some, Bool.true_and, ← run_iff hx hl hr]
  simp [certificate, decode_encodeNat]

private theorem keys_length {i : Inst} (hw : WellFormed i) {m : ℕ} (hn : i.1.size ≤ m) :
    (bitEncode (i.2.1.map ends)).length ≤ i.2.1.length * (6 * m + 3) := by
  change (((i.2.1.map ends).map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten]
  refine (List.sum_le_length_nsmul _ (6 * m + 3) ?_).trans (by simp)
  intro z hz
  simp only [List.mem_map] at hz
  obtain ⟨_, ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hz
  obtain ⟨hu, hv, -⟩ := hw.2.1 e he
  have h₁ := (Nat.size_le_size hu.le).trans hn
  have h₂ := (Nat.size_le_size hv.le).trans hn
  rw [length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
  dsimp only [ends]
  omega

private theorem certificate_length {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    {L R : List ℕ} {d : ℕ} (h : Fits i L R d)
    (hl : L.length ≤ 2 * i.2.1.length + 2) (hr : R.length ≤ 2 * i.2.1.length + 2)
    (hlv : ∀ v ∈ L, v < i.1) (hrv : ∀ v ∈ R, v < i.1) :
    (certificate i.2.1 L R d).length ≤ 50 * (x.length + 1) ^ 2 := by
  obtain ⟨hw, -, -, -, -, -, -, -, hsum⟩ := h
  have hfield {p : Bits} {a : ℕ} (ha : bitDecode p = some a) (hp : p.length ≤ x.length) :
      a.size ≤ x.length + 1 := by
    rw [← BinaryNatEncoding.length_encodeNat, ← (show decodeNat p = a from Option.some.inj ha),
      ← normalizeNat_eq_encode_decode]
    exact (length_normalizeNat_le _).trans (Nat.add_le_add_right hp _)
  have hn := hfield (decode_pair_fields hx).1 (by have := length_frames x; omega)
  have hk := hfield (decode_pair_fields (decode_pair_fields (decode_pair_fields
    (decode_pair_fields (decode_pair_fields hx).2).2).2).2).2 (by
      repeat' first | exact le_rfl | apply (length_afterFrame_le _).trans)
  have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hsides (A : List ℕ) (ha : A.length ≤ 2 * i.2.1.length + 2) (hv : ∀ v ∈ A, v < i.1) :
      (bitEncode A).length ≤ (2 * x.length + 2) * (2 * (x.length + 1) + 1) :=
    (list_nat_encode_length_le A (x.length + 1) fun v hmem =>
      (Nat.size_le_size (hv v hmem).le).trans hn).trans (Nat.mul_le_mul_right _ (by omega))
  have hL := hsides L hl hlv
  have hR := hsides R hr hrv
  have hp := (keys_length hw hn).trans (Nat.mul_le_mul_right _ he)
  have hd := (Nat.size_le_size (Nat.le.intro hsum)).trans hk
  have hwg := list_nat_encode_length_le (i.2.1.map (charge L.toFinset)) (x.length + 1)
    fun w hmem => (Nat.size_le_size ((List.le_sum_of_mem hmem).trans
      (by rw [← hsum]; exact Nat.le_add_left _ _))).trans hk
  rw [List.length_map] at hwg
  have hw' := hwg.trans (Nat.mul_le_mul_right _ he)
  simp only [certificate, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  ring_nf at hL hR hp hw' ⊢
  omega

/-- **MINIMUM CUT INTO BOUNDED SETS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumCutIntoBoundedSets_mem_NP :
    minimumCutIntoBoundedSetsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 50 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [minimumCutIntoBoundedSetsDec, hx, verify]
  | some i =>
    simp only [minimumCutIntoBoundedSetsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨L, R, d, h, hl, hr, hlv, hrv⟩ := complete hw hf
      exact ⟨certificate i.2.1 L R d, by simpa using certificate_length hx h hl hr hlv hrv,
        (certificate_iff hx L R d).mpr h⟩
    · rintro ⟨y, -, hv⟩
      simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at hv
      obtain ⟨-, ⟨L, hl⟩, ⟨R, hr⟩, hrn⟩ := hv
      exact sound ((run_iff hx hl hr).mpr hrn).2.2

end MetaMathlibExt.Complexity.NPComplete.MinimumCutIntoBoundedSets
