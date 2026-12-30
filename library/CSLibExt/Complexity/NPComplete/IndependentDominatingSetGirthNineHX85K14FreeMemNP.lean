/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetGirthNineHX85K14FreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds

/-!
# Independent dominating sets on the graph class gc_529

The certificate consists of a DOMINATING SET certificate for the same restricted class,
a binary count and a list of the vertices omitted from the proposed independent dominating set.
The two sets need not coincide.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetGirthNineHX85K14Free

open IndependentDominatingSet (IndependentDominatingSetInstance IndependentDominatingSetFeasible)
open DominatingSetGirthNineHX85K14Free (dominatingSetGirthNineHX85K14FreeDec
  dominatingSetGirthNineHX85K14Free_mem_NP)
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)
open BitstringEncoding Computability ComplexityTheory
open IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Complexity.KeyTheorems.PHCollapse (Bits polyFromRaw polyLengthLe polySize)

/-! ## The omitted vertices -/

private def Valid (i : IndependentDominatingSetInstance) (l : List ℕ) : Prop :=
  l.Nodup ∧ i.1 ≤ i.2.2 + l.length ∧
    (∀ e ∈ i.2.1, e.1 ∈ l ∨ e.2 ∈ l) ∧
    ∀ a ∈ l, ∃ e ∈ i.2.1, (e.1 = a ∧ e.2 ∉ l) ∨ (e.2 = a ∧ e.1 ∉ l)

private theorem sound {i : IndependentDominatingSetInstance} {l : List ℕ} (hw : WellFormed i)
    (h : Valid i l) : IndependentDominatingSetFeasible i := by
  obtain ⟨hnd, hk, hcover, hdom⟩ := h
  let S := Finset.univ.filter fun v : Fin i.1 => v.val ∉ l
  have mem (v : Fin i.1) : v ∈ S ↔ v.val ∉ l := by simp [S]
  refine ⟨S, ?_, ?_, ?_⟩
  · have sub : l.toFinset ⊆ Sᶜ.image Fin.val := by
      intro a ha
      rw [List.mem_toFinset] at ha
      obtain ⟨e, he, h⟩ := hdom a ha
      have lt : a < i.1 := by
        obtain ⟨hl, hr, -⟩ := hw.1.2 e he
        rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
      exact Finset.mem_image.mpr ⟨⟨a, lt⟩, by simp [mem, ha], rfl⟩
    have hsize := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [List.toFinset_card_of_nodup hnd, Finset.card_compl, Fintype.card_fin] at hsize
    have hcard := Finset.card_le_univ S
    rw [Fintype.card_fin] at hcard
    omega
  · intro v
    by_cases hv : v.val ∈ l
    · right
      obtain ⟨e, he, h⟩ := hdom v.val hv
      obtain ⟨hl, hr, hn, -⟩ := hw.1.2 e he
      rcases h with ⟨ha, hu⟩ | ⟨ha, hu⟩
      · refine ⟨⟨e.2, hr⟩, (mem _).mpr hu, ?_⟩
        refine ⟨fun eq => hn (ha.trans (congrArg Fin.val eq).symm), .inr ?_⟩
        change (v.val, e.2) ∈ i.2.1
        rwa [← ha]
      · refine ⟨⟨e.1, hl⟩, (mem _).mpr hu, ?_⟩
        refine ⟨fun eq => hn ((congrArg Fin.val eq).trans ha.symm), .inl ?_⟩
        change (e.1, v.val) ∈ i.2.1
        rwa [← ha]
    · exact .inl ((mem v).mpr hv)
  · rintro u hu v hv _ ⟨-, h | h⟩
    · exact (hcover _ h).elim ((mem u).mp hu) ((mem v).mp hv)
    · exact (hcover _ h).elim ((mem v).mp hv) ((mem u).mp hu)

private theorem complete {i : IndependentDominatingSetInstance} (hw : WellFormed i)
    (hf : IndependentDominatingSetFeasible i) : ∃ l, Valid i l := by
  obtain ⟨S, hk, hdom, hind⟩ := hf
  let l := Sᶜ.toList.map Fin.val
  have mem (v : Fin i.1) : v.val ∈ l ↔ v ∉ S := by simp [l, Fin.val_inj]
  refine ⟨l, (Finset.nodup_toList _).map Fin.val_injective, ?_, ?_, ?_⟩
  · simp only [l, List.length_map, Finset.length_toList, Finset.card_compl, Fintype.card_fin]
    omega
  · rintro ⟨a, b⟩ he
    obtain ⟨ha, hb, hn, -⟩ := hw.1.2 _ he
    let u : Fin i.1 := ⟨a, ha⟩
    let v : Fin i.1 := ⟨b, hb⟩
    have hne : u ≠ v := fun h => hn (congrArg Fin.val h)
    by_cases hu : u ∈ S
    · exact .inr ((mem v).mpr fun hv => hind u hu v hv hne ⟨hne, .inl he⟩)
    · exact .inl ((mem u).mpr hu)
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    have hv' := Finset.mem_compl.mp (Finset.mem_toList.mp hv)
    obtain ⟨u, hu, -, h | h⟩ := (hdom v).resolve_left hv'
    · exact ⟨_, h, .inr ⟨rfl, fun h' => (mem u).mp h' hu⟩⟩
    · exact ⟨_, h, .inl ⟨rfl, fun h' => (mem u).mp h' hu⟩⟩

open Cslib.Complexity.FramedCNF in
private theorem short {x : Bits} {i : IndependentDominatingSetInstance} {l : List ℕ}
    (hx : bitDecode x = some i) (hw : WellFormed i) (h : Valid i l) :
    (delimit (encodeNat l.length) ++ bitEncode l).length ≤ 6 * (x.length + 1) ^ 2 := by
  obtain ⟨n, es, k⟩ := i
  have sub : l ⊆ es.map Prod.fst ++ es.map Prod.snd := by
    intro a ha
    obtain ⟨e, he, ⟨h₁, -⟩ | ⟨h₂, -⟩⟩ := h.2.2.2 a ha
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, h₁⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, h₂⟩)
  have hl := h.1.length_le_of_subset sub
  simp only [List.length_append, List.length_map] at hl
  have he := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    have hn : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
    have hb := length_normalizeNat_le (firstFrame x)
    rw [normalizeNat_eq_encode_decode, hn, BinaryNatEncoding.length_encodeNat] at hb
    have := length_frames x
    omega
  have hb := list_nat_encode_length_le l (x.length + 1) fun a ha => by
    obtain ⟨e, he, hr⟩ := h.2.2.2 a ha
    obtain ⟨hu, hv, -⟩ := hw.1.2 _ he
    apply le_trans _ hn
    apply Nat.size_le_size
    rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hu.le
    · exact hv.le
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  have hs : l.length.size ≤ l.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have hlen : l.length ≤ 2 * x.length := by omega
  nlinarith [Nat.mul_le_mul_right (2 * (x.length + 1) + 1) hlen]

/-! ## Checking the list on raw bit strings -/

private def touches (L e : Bits) : Bool :=
  natMemRaw L (firstFrame e) || natMemRaw L (afterFrame e)

-- The context holds the list of omissions and one omitted vertex.
private def crosses (c e : Bits) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
    !natMemRaw (firstFrame c) (afterFrame e)) ||
  (decide (decodeNat (afterFrame e) = decodeNat (afterFrame c)) &&
    !natMemRaw (firstFrame c) (firstFrame e))

private def dominated (c a : Bits) : Bool :=
  anyF crosses (delimit (afterFrame c) ++ a) (firstFrame c)

private def check (x d L : Bits) : Bool :=
  let E := firstFrame (afterFrame x)
  let k := afterFrame (afterFrame x)
  ((bitDecode (α := List ℕ) L).any fun l => decide l.Nodup) &&
    frameCountEq d L &&
    !decide (decodeNat k + decodeNat d < decodeNat (firstFrame x)) &&
    allF touches L E && allF dominated (delimit E ++ L) L

private theorem check_iff {x : Bits} {i : IndependentDominatingSetInstance}
    (hx : bitDecode x = some i) (d L : Bits) :
    check x d L = true ↔ ∃ l, bitDecode L = some l ∧ l.length = decodeNat d ∧ Valid i l := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hrest
  cases hl : bitDecode (α := List ℕ) L with
  | none => simp [check, hl]
  | some l =>
    have ht : allF touches L (firstFrame (afterFrame x)) =
        es.all fun e => decide (e.1 ∈ l ∨ e.2 ∈ l) := by
      apply allF_decode he
      rintro b ⟨u, v⟩ hb
      obtain ⟨hu, hv⟩ := decode_pair_fields hb
      apply Bool.eq_iff_iff.mpr
      simp [touches, natMemRaw_eq hl, Option.some.inj hu, Option.some.inj hv]
    have hd : allF dominated (delimit (firstFrame (afterFrame x)) ++ L) L =
        l.all fun a => es.any fun e => decide ((e.1 = a ∧ e.2 ∉ l) ∨ (e.2 = a ∧ e.1 ∉ l)) := by
      apply allF_decode hl
      intro b a hb
      simp only [dominated, firstFrame_delimit, afterFrame_delimit]
      apply anyF_decode he
      rintro r ⟨u, v⟩ hr
      obtain ⟨hu, hv⟩ := decode_pair_fields hr
      apply Bool.eq_iff_iff.mpr
      simp [crosses, natMemRaw_eq hl, Option.some.inj hb, Option.some.inj hu, Option.some.inj hv]
    by_cases h : l.length = decodeNat d <;>
      simp [check, hl, ht, hd, frameCountEq_decode hl, Option.some.inj hn, Option.some.inj hk,
        Valid, h, and_assoc]

private theorem polyCheck {x d L : Bits → Bits} (hx : IsPolyTime x) (hd : IsPolyTime d)
    (hl : IsPolyTime L) : IsPolyTime fun s => check (x s) (d s) (L s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have ht : IsPolyTime fun s => touches (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatMemRaw f (r.comp f)) (polyNatMemRaw f (r.comp r))
  have hc : IsPolyTime fun s => crosses (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (r.comp f) (f.comp r))
        (polyNotB (polyNatMemRaw (f.comp f) (r.comp r))))
      (combine Bool.and (polyNatEq (r.comp r) (f.comp r))
        (polyNotB (polyNatMemRaw (f.comp f) (r.comp f))))
  have hv : IsPolyTime fun s => dominated (firstFrame s) (afterFrame s) :=
    polyAnyF hc (polyPack (f.comp r) r) (f.comp f)
  have he := (hx.comp r).comp f
  have hb := polyNatLt (polyEncodeAdd ((hx.comp r).comp r) hd) (hx.comp f)
  simp only [decode_encodeNat] at hb
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (BanksWinner.polyNodupNat hl) (polyFrameCountEq hd hl)) (polyNotB hb))
    (polyAllF ht hl he)) (polyAllF hv (polyPack he hl) hl)

/-! ## The combined verifier -/

-- The first witness has its own length bound, not just the bound on the whole certificate.
private def verify (p : Polynomial ℕ) (R : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  let a := firstFrame q.2
  let w := afterFrame q.2
  decide (a.length ≤ p.eval q.1.length) && R (q.1, a) && check q.1 (firstFrame w) (afterFrame w)

private theorem polyVerify (p : Polynomial ℕ) {R : Bits × Bits → Bool} (hR : IsPolyTime R) :
    IsPolyTime (verify p R) := by
  have hu : IsPolyTime unframeBits := polyBlocks ..
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have ha := hw.comp polyFirstFrame
  have hr := hw.comp polyAfterFrame
  have h := combine Bool.and (combine Bool.and
    ((polyPair (hx.comp (polySize p)) ha).comp polyLengthLe) ((polyPair hx ha).comp hR))
    (polyCheck hx (hr.comp polyFirstFrame) (hr.comp polyAfterFrame))
  apply polyFromRaw h
  rintro ⟨x, w⟩
  have eq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [eq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    List.length_replicate, verify]

/-- **INDEPENDENT DOMINATING SET on the graph class gc_529 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem independentDominatingSetGirthNineHX85K14Free_mem_NP :
    independentDominatingSetGirthNineHX85K14FreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, spec⟩ := dominatingSetGirthNineHX85K14Free_mem_NP
  refine ⟨Polynomial.C 2 * p + 1 + Polynomial.C 6 * (Polynomial.X + 1) ^ 2,
    verify p R, polyVerify p hR, fun x => ?_⟩
  specialize spec x
  unfold dominatingSetGirthNineHX85K14FreeDec at spec
  unfold independentDominatingSetGirthNineHX85K14FreeDec
  cases hx : bitDecode (α := IndependentDominatingSetInstance) x with
  | none =>
    rw [hx] at spec
    constructor
    · simp
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact spec.mpr ⟨_, hv.1⟩
  | some i =>
    rw [hx] at spec
    simp only [decide_eq_true_eq] at spec ⊢
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨l, hl⟩ := complete hw hf
      obtain ⟨S, hk, hdom, -⟩ := hf
      obtain ⟨a, ha, hacc⟩ := spec.mp ⟨hw, S, hk, hdom⟩
      refine ⟨delimit a ++ (delimit (encodeNat l.length) ++ bitEncode l), ?_, ?_⟩
      · rw [List.length_append, length_delimit]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
        exact Nat.add_le_add (by omega) (short hx hw hl)
      · simp only [verify, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
          decide_eq_true_eq, check_iff hx]
        exact ⟨⟨ha, hacc⟩, l, bitDecode_bitEncode _, (decode_encodeNat _).symm, hl⟩
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq, check_iff hx] at hv
      obtain ⟨⟨ha, hacc⟩, l, -, -, hl⟩ := hv
      have hw := (spec.mpr ⟨_, ha, hacc⟩).1
      exact ⟨hw, sound hw hl⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetGirthNineHX85K14Free
