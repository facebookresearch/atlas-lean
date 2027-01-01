/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumCutIntoBoundedSetsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MINIMUM CUT INTO BOUNDED SETS belongs to NP

The binary vertex count can be exponentially larger than the input. The certificate lists only
terminals and edge endpoints, split between two lists. If both lists fit and `n ≤ 2B`, unlisted
vertices can fill out the partition without changing the cut.

Two further lists give the endpoint pairs and each edge's contribution to the cut. The verifier
compares them with the edges in lockstep, checks the pairs for duplicates and adds the charges
and a slack variable to obtain the budget. Comparisons use decoded values, not raw payloads.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutIntoBoundedSets

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.FramedCNF
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)
open DecodedInputTests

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

/-! ### Polynomial-time checks on decoded fields -/

private abbrev Cert := List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × List ℕ

private def check (i : Inst) (c : Cert) : Prop :=
  let (n, E, s, t, B, K) := i
  let (L, R, P, d, W) := c
  E.map ends = P ∧ E.map (charge L.toFinset) = W ∧ P.Nodup ∧
  (∀ e ∈ E, e.1 < n ∧ e.2.1 < n ∧ e.1 ≠ e.2.1 ∧ 0 < e.2.2 ∧ (e.2.1, e.1) ∉ P) ∧
  s < n ∧ t < n ∧ 0 < B ∧ B ≤ n ∧ 0 < K ∧ n ≤ 2 * B ∧
  L.length ≤ B ∧ R.length ≤ B ∧ s ∈ L ∧ t ∈ R ∧ (∀ v ∈ L, v ∉ R) ∧
  (∀ e ∈ E, (e.1 ∈ L ∨ e.1 ∈ R) ∧ (e.2.1 ∈ L ∨ e.2.1 ∈ R)) ∧ d + W.sum = K

private theorem check_iff (i : Inst) (L R : List ℕ) (P : List (ℕ × ℕ)) (d : ℕ) (W : List ℕ) :
    check i (L, R, P, d, W) ↔
      i.2.1.map ends = P ∧ i.2.1.map (charge L.toFinset) = W ∧ Fits i L R d := by
  dsimp only [check]
  refine and_congr_right fun hp => and_congr_right fun hw => ?_
  subst P W
  simp only [Fits, WellFormed, and_assoc]
  rfl

private def keyRaw (_ e : Bits) : Bits :=
  delimit (normalizeNat (firstFrame e)) ++ normalizeNat (firstFrame (afterFrame e))

private theorem readEnds {α : Type} [BitstringEncoding α] {e : α → Edge} (he : Reads e) :
    Reads (fun x => ends (e x)) := by
  obtain ⟨E, hE, h⟩ := he
  have norm := NormalizeMachine.isPolyTime_normalizeNat
  refine ⟨fun s => keyRaw [] (E s), polyPack ((hE.comp polyFirstFrame).comp norm)
    (((hE.comp polyAfterFrame).comp polyFirstFrame).comp norm), ?_⟩
  intro s x hx
  obtain ⟨hu, hvw⟩ := decode_pair_fields (h hx)
  simp only [keyRaw, normalizeNat_eq_encode_decode, Option.some.inj hu,
    Option.some.inj (decode_pair_fields hvw).1]
  exact bitDecode_bitEncode (ends (e x))

private theorem checkPoly : Checks (fun z : Inst × Cert => check z.1 z.2) := by
  have h : Reads (fun z : Inst × Cert => z) := Reads.self
  have hn := h.fst.fst
  have he := h.fst.snd.fst
  have hs := h.fst.snd.snd.fst
  have ht := h.fst.snd.snd.snd.fst
  have hb := h.fst.snd.snd.snd.snd.fst
  have hk := h.fst.snd.snd.snd.snd.snd
  have hl := h.snd.fst
  have hr := h.snd.snd.fst
  have hp := h.snd.snd.snd.fst
  have hd := h.snd.snd.snd.snd.fst
  have hw := h.snd.snd.snd.snd.snd
  dsimp only [check]
  apply Checks.and
  · simp only [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
    apply BusRouting.Reads.zip he hp
    simp only [Prod.ext_iff]
    have hkey := readEnds (Reads.self (α := (Inst × Cert) × Edge × ℕ × ℕ)).snd.fst
    exact (Checks.eq hkey.fst Reads.self.snd.snd.fst).and
      (Checks.eq hkey.snd Reads.self.snd.snd.snd)
  apply Checks.and
  · simp only [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
    apply BusRouting.Reads.zip he hw
    simp only [charge, List.mem_toFinset, ite_eq_iff]
    have he' := (Reads.self (α := (Inst × Cert) × Edge × ℕ)).snd.fst
    have hu := Checks.mem he'.fst hl.lift
    have hv := Checks.mem he'.snd.fst hl.lift
    have hc := (hu.and hv.not).or (hu.not.and hv)
    exact (hc.and (Checks.eq he'.snd.snd Reads.self.snd.snd)).or
      (hc.not.and (Checks.eq (Reads.const 0) Reads.self.snd.snd))
  apply Checks.and
  · obtain ⟨test, htest, hspec⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
    obtain ⟨_, hP, hdecode⟩ := hp
    exact ⟨_, hP.comp htest, fun hx => hspec _ _ (hdecode hx)⟩
  apply Checks.and
  · apply Checks.all he
    have e := (Reads.self (α := (Inst × Cert) × Edge)).snd
    apply Checks.and (Checks.lt e.fst hn.lift)
    apply Checks.and (Checks.lt e.snd.fst hn.lift)
    apply Checks.and (Checks.eq e.fst e.snd.fst).not
    exact (Checks.lt (Reads.const 0) e.snd.snd).and (Checks.edge hp.lift e.snd.fst e.fst).not
  apply Checks.and (Checks.lt hs hn)
  apply Checks.and (Checks.lt ht hn)
  apply Checks.and (Checks.lt (Reads.const 0) hb)
  apply Checks.and (Decoded.Test.le hb hn)
  apply Checks.and (Checks.lt (Reads.const 0) hk)
  simp only [two_mul]
  apply Checks.and (Decoded.Test.le hn (Decoded.Readable.add hb hb))
  apply Checks.and (Checks.lengthLe hl hb)
  apply Checks.and (Checks.lengthLe hr hb)
  apply Checks.and (Checks.mem hs hl)
  apply Checks.and (Checks.mem ht hr)
  apply Checks.and
  · apply Checks.all hl
    exact (Checks.mem Reads.self.snd hr.lift).not
  apply Checks.and
  · apply Checks.all he
    apply Checks.and
    · exact (Checks.mem Reads.self.snd.fst hl.lift).or (Checks.mem Reads.self.snd.fst hr.lift)
    · exact (Checks.mem Reads.self.snd.snd.fst hl.lift).or
        (Checks.mem Reads.self.snd.snd.fst hr.lift)
  exact Checks.eq (Decoded.Readable.add hd (Decoded.Readable.sum hw)) hk

/-! ### Encoded certificates -/

private def certificate (E : List Edge) (L R : List ℕ) (d : ℕ) : Bits :=
  bitEncode (L, R, E.map ends, d, E.map (charge L.toFinset))

-- Evaluate the same predicate on encoded examples, rejecting either malformed field.
private def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := Inst) q.1, bitDecode (α := Cert) q.2 with
  | some i, some c => @decide (check i c) (by unfold check; dsimp only; infer_instance)
  | _, _ => false

private theorem certificate_iff {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (L R : List ℕ) (d : ℕ) :
    verify (x, certificate i.2.1 L R d) = true ↔ Fits i L R d := by
  simp [verify, certificate, hx, check_iff]

private theorem certificate_length {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    {L R : List ℕ} {d : ℕ} (h : Fits i L R d)
    (hl : L.length ≤ 2 * i.2.1.length + 2) (hr : R.length ≤ 2 * i.2.1.length + 2)
    (hlv : ∀ v ∈ L, v < i.1) (hrv : ∀ v ∈ R, v < i.1) :
    (certificate i.2.1 L R d).length ≤ 50 * (x.length + 1) ^ 2 := by
  obtain ⟨hw, -, -, -, -, -, -, -, hsum⟩ := h
  have hfield {p : Bits} {a : ℕ} (ha : bitDecode p = some a) (hp : p.length ≤ x.length) :
      a.size ≤ x.length + 1 := by
    rw [← (show decodeNat p = a from Option.some.inj ha)]
    exact (MinimumEquivalentDigraph.size_decodeNat_le p).trans (Nat.add_le_add_right hp _)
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
  have hp : (bitEncode (i.2.1.map ends)).length ≤
      x.length * (2 * (3 * (x.length + 1) + 1) + 1) := by
    apply Decoded.list_bound (by simpa using he)
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hu, hv, -⟩ := hw.2.1 e he
    have := (Nat.size_le_size hu.le).trans hn
    have := (Nat.size_le_size hv.le).trans hn
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    dsimp only [ends]
    omega
  have hd := (Nat.size_le_size (Nat.le.intro hsum)).trans hk
  have hwg := list_nat_encode_length_le (i.2.1.map (charge L.toFinset)) (x.length + 1)
    fun w hmem => (Nat.size_le_size ((List.le_sum_of_mem hmem).trans
      (by rw [← hsum]; exact Nat.le_add_left _ _))).trans hk
  rw [List.length_map] at hwg
  have hw' := hwg.trans (Nat.mul_le_mul_right _ he)
  simp only [certificate, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  ring_nf at hL hR hp hw' ⊢
  omega

/-- **MINIMUM CUT INTO BOUNDED SETS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumCutIntoBoundedSets_mem_NP :
    minimumCutIntoBoundedSetsDec ∈ Cslib.Complexity.NP := by
  classical
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have sides := polyDecodable_list nat
  have hi : PolyDecodable Inst := polyDecodable_prod nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat pair))
      (polyDecodable_prod nat (polyDecodable_prod nat pair)))
  have hc : PolyDecodable Cert := polyDecodable_prod sides (polyDecodable_prod sides
    (polyDecodable_prod (polyDecodable_list pair) (polyDecodable_prod nat sides)))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MinimumCutIntoBoundedSetsFeasible i)
    (check := check) hi hc (Polynomial.C 50 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    checkPoly (fun i c h => ?_) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Inst) x <;> simp [minimumCutIntoBoundedSetsDec, hx]
  · obtain ⟨L, R, P, d, W⟩ := c
    exact sound ((check_iff i L R P d W).mp h).2.2
  · obtain ⟨L, R, d, hf, hl, hr, hlv, hrv⟩ := complete h.1 h.2
    refine ⟨(L, R, i.2.1.map ends, d, i.2.1.map (charge L.toFinset)),
      (check_iff ..).mpr ⟨rfl, rfl, hf⟩, ?_⟩
    simpa [certificate] using certificate_length hx hf hl hr hlv hrv

end MetaMathlibExt.Complexity.NPComplete.MinimumCutIntoBoundedSets
