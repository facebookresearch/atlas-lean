/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueClawFreeDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Fin

/-!
# CLIQUE for claw-free graphs belongs to NP

The certificate lists `K` distinct vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueClawFree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF (length_normalizeNat_le normalizeNat_eq_encode_decode)
open ListChecks (distinctBy distinctBy_iff polyDistinctBy)

private abbrev Bits := List Bool

/-- The numbers with binary payloads `firstFrame e` and `afterFrame e`, canonical or not. -/
private def ends (e : Bits) : ℕ × ℕ := (decodeNat (firstFrame e), decodeNat (afterFrame e))

/-- If `e` decodes to the pair `p` of natural numbers, then `ends e` is `p`. -/
private theorem ends_decode {e : Bits} {p : ℕ × ℕ} (h : bitDecode e = some p) : ends e = p :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

/-- Test whether `E` is a sequence of complete frames and `ends b = ends e` for some payload `b`. -/
private def inListRaw (E e : Bits) : Bool := anyF (fun e b => decide (ends e = ends b)) e E

/-- Test whether the two numbers `ends e` are distinct and less than the value of `N`. -/
private def arcOkRaw (N e : Bits) : Bool :=
  decide ((ends e).1 < decodeNat N) && decide ((ends e).2 < decodeNat N) &&
    !decide ((ends e).1 = (ends e).2)

/-- Let `α` have a bitstring encoding and decidable equality. If `f b = a` whenever `b` decodes to
`a`, and `x` decodes to the list `as`, then `distinctBy f x` is true exactly when `as` has no
repeated entry. -/
private theorem distinct_iff {α : Type} [BitstringEncoding α] [DecidableEq α] {f : Bits → α}
    (hf : ∀ b a, bitDecode b = some a → f b = a) {x : Bits} {as : List α}
    (h : bitDecode x = some as) : distinctBy f x = true ↔ as.Nodup := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have he := List.forall₂_map_left_iff.mpr ((List.mapM_eq_some_iff_forall₂.mp hm).imp hf)
  rw [List.forall₂_eq_eq_eq] at he
  rw [distinctBy_iff f hb, he]

-- Read the two labels by value, including when either payload is noncanonical.
private theorem listed_iff {E : Bits} {es : List (ℕ × ℕ)} (he : bitDecode E = some es)
    (u v : Bits) : inListRaw E (delimit u ++ v) = true ↔ (decodeNat u, decodeNat v) ∈ es := by
  rw [inListRaw, anyF_decode (Q := fun e => decide ((decodeNat u, decodeNat v) = e)) he
    (fun _ _ hp => by rw [ends_decode hp, ends, firstFrame_delimit, afterFrame_delimit])]
  simp [List.any_eq_true]

private def simple (N E : Bits) : Bool :=
  distinctBy ends E && allF arcOkRaw N E &&
    allF (fun es e => !inListRaw es (delimit (afterFrame e) ++ firstFrame e)) E E

private theorem simple_iff {i : CliqueClawFreeInstance} {N E : Bits}
    (hn : decodeNat N = i.1) (he : bitDecode E = some i.2.1) :
    simple N E = true ↔ GraphColoring.WellFormed i := by
  rw [simple, allF_decode (P := arcOkRaw) he (fun _ _ hp => by rw [arcOkRaw, ends_decode hp, hn]),
    allF_decode (Q := fun e => decide ((e.2, e.1) ∉ i.2.1)) he]
  · simp only [distinct_iff (fun _ _ => ends_decode) he, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, GraphColoring.WellFormed,
      forall_and, and_assoc]
  · intro p e hp
    obtain ⟨ha, hb⟩ := decode_pair_fields hp
    rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, listed_iff he,
      Option.some.inj ha, Option.some.inj hb, decide_eq_true_eq]

private def compatible (ctx v : Bits) : Bool :=
  let u := firstFrame ctx
  let E := afterFrame ctx
  decide (decodeNat u = decodeNat v) ||
    (inListRaw E (delimit u ++ v) || inListRaw E (delimit v ++ u))

private def cliquePairs (E W : Bits) : Bool :=
  allF (fun ctx u => allF compatible (delimit u ++ firstFrame ctx) (afterFrame ctx))
    (delimit E ++ W) W

private theorem cliquePairs_iff {E W : Bits} {es : List (ℕ × ℕ)} {vs : List ℕ}
    (he : bitDecode E = some es) (hw : bitDecode W = some vs) :
    cliquePairs E W = true ↔ ∀ u ∈ vs, ∀ v ∈ vs, u ≠ v → (u, v) ∈ es ∨ (v, u) ∈ es := by
  let ok (u v : ℕ) := decide (u = v ∨ (u, v) ∈ es ∨ (v, u) ∈ es)
  rw [cliquePairs, allF_decode (Q := fun u => vs.all (ok u)) hw]
  · simp only [List.all_eq_true, ok, decide_eq_true_eq, or_iff_not_imp_left]
  · intro U u hu
    rw [firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hw fun V v hv => ?_
    rw [Bool.eq_iff_iff]
    simp only [compatible, firstFrame_delimit, afterFrame_delimit,
      Bool.or_eq_true, listed_iff he, ok, decide_eq_true_eq, Option.some.inj hu, Option.some.inj hv]

private def check (x w : Bits) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  (bitDecode (α := CliqueClawFreeInstance) x).isSome &&
    (bitDecode (α := List ℕ) w).isSome && simple N E && !K.isEmpty &&
    distinctBy decodeNat w && frameCountEq K w &&
    allF (fun n u => decide (decodeNat u < decodeNat n)) N w && cliquePairs E w

private theorem check_iff {i : CliqueClawFreeInstance} {x w : Bits} {vs : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some vs) :
    check x w = true ↔ GraphColoring.WellFormed i ∧ 0 < i.2.2 ∧ vs.Nodup ∧
      vs.length = i.2.2 ∧ (∀ u ∈ vs, u < i.1) ∧
      ∀ u ∈ vs, ∀ v ∈ vs, u ≠ v → (u, v) ∈ i.2.1 ∨ (v, u) ∈ i.2.1 := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have hb : allF (fun n u => decide (decodeNat u < decodeNat n)) (firstFrame x) w =
      vs.all fun u => decide (u < i.1) :=
    allF_decode hw fun _ _ hu => by rw [Option.some.inj hu, Option.some.inj hn]
  simp only [check, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    simple_iff (i := i) (Option.some.inj hn) he, Bool.not_eq_true', ← Bool.not_eq_true,
    List.isEmpty_iff, ← decodeNat_eq_zero_iff, frameCountEq_decode hw,
    distinct_iff (f := decodeNat) (fun _ _ h => Option.some.inj h) hw,
    Option.some.inj hk, Nat.pos_iff_ne_zero, hb, List.all_eq_true, decide_eq_true_eq,
    cliquePairs_iff he hw, and_assoc]

/-- Testing on `s` whether `firstFrame s` and `afterFrame s` have equal `ends` takes polynomial
time. -/
private theorem polySameEnds :
    IsPolyTime fun s => decide (ends (firstFrame s) = ends (afterFrame s)) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  simpa only [ends, Prod.mk.injEq, Bool.decide_and, Function.comp_apply] using
    combine Bool.and (polyNatEq (f.comp f) (g.comp f)) (polyNatEq (f.comp g) (g.comp g))

private theorem polyListed {E U V : Bits → Bits} (he : IsPolyTime E) (hu : IsPolyTime U)
    (hv : IsPolyTime V) : IsPolyTime fun s => inListRaw (E s) (delimit (U s) ++ V s) :=
  polyAnyF (P := fun e b => decide (ends e = ends b)) polySameEnds (polyPack hu hv) he

private theorem polyCliquePairs {E W : Bits → Bits} (he : IsPolyTime E) (hw : IsPolyTime W) :
    IsPolyTime fun s => cliquePairs (E s) (W s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hc : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (f.comp f) g) (combine Bool.or
      (polyListed (f.comp g) (f.comp f) g) (polyListed (f.comp g) g (f.comp f)))
  exact polyAllF (P := fun ctx u => allF compatible (delimit u ++ firstFrame ctx) (afterFrame ctx))
    (polyAllF hc (polyPack g (f.comp f)) (f.comp g)) (polyPack he hw) hw

private theorem polyCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => check (X s) (W s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hn := hx.comp f
  have he := (hx.comp g).comp f
  have hk := (hx.comp g).comp g
  have hi : PolyDecodable CliqueClawFreeInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) polyDecodable_nat)
  have ha : IsPolyTime fun s => arcOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (g.comp f) f) (polyNatLt (g.comp g) f))
      (polyNotB (polyNatEq (g.comp f) (g.comp g)))
  have hs := combine Bool.and (combine Bool.and (polyDistinctBy polySameEnds he)
    (polyAllF ha hn he)) (polyAllF
      (P := fun es e => !inListRaw es (delimit (afterFrame e) ++ firstFrame e))
      (polyNotB (polyListed f (g.comp g) (g.comp f))) he he)
  have hd := combine Bool.and (hi _ hx) (polyDecodable_list polyDecodable_nat _ hw)
  have hb := combine Bool.and (combine Bool.and hd hs) (polyNotB (hk.comp polyIsEmpty))
  have hl := combine Bool.and (combine Bool.and hb (polyDistinctBy (polyNatEq f g) hw))
    (polyFrameCountEq hk hw)
  exact combine Bool.and (combine Bool.and hl (polyAllF
    (P := fun n u => decide (decodeNat u < decodeNat n)) (polyNatLt g f) hn hw))
    (polyCliquePairs he hw)

/-- If `t` runs in polynomial time, so does checking the certificate and requiring `t` to return
`false` on the instance. Pair unpacking adapted from `CliqueHamiltonianMemNP`. -/
private theorem polyVerify {t : Bits → Bool} (ht : IsPolyTime t) :
    IsPolyTime fun q : Bits × Bits => check q.1 q.2 && !t q.1 := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  apply polyEncoded (polyBit (combine Bool.and (polyCheck hx hw) (polyNotB (hx.comp ht))))
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

-- A nonsingleton clique can use only edge endpoints. The size of each label, not
-- the numeric value of the vertex count, bounds its contribution to the certificate.
private theorem short {i : CliqueClawFreeInstance} {x : Bits} (hx : bitDecode x = some i)
    {S : Finset (Fin i.1)} (hc : (Graph i).IsClique (S : Set (Fin i.1))) :
    (bitEncode (S.toList.map Fin.val)).length ≤ (2 * x.length + 1) * (2 * (x.length + 1) + 1) := by
  have hlen : (S.toList.map Fin.val).length ≤ 2 * x.length + 1 := by
    by_cases hs : 1 < S.card
    · have hsub : S.toList.map Fin.val ⊆ i.2.1.map Prod.fst ++ i.2.1.map Prod.snd := by
        intro u hu
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
        obtain ⟨b, hb, hne⟩ := Finset.exists_mem_ne hs a
        rcases (hc (Finset.mem_toList.mp ha) hb hne.symm).2 with h | h
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩)
      have h := (S.nodup_toList.map Fin.val_injective).length_le_of_subset hsub
      have hm : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
      simp only [List.length_append, List.length_map] at h ⊢
      omega
    · rw [List.length_map, Finset.length_toList]
      omega
  have hn : i.1.size ≤ x.length + 1 := by
    have h := length_normalizeNat_le (firstFrame x)
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
      Option.some.inj (decode_pair_fields hx).1] at h
    have := length_frames x
    omega
  refine (list_nat_encode_length_le _ (x.length + 1) ?_).trans (Nat.mul_le_mul_right _ hlen)
  intro u hu
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
  exact (Nat.size_le_size a.isLt.le).trans hn

/-- **CLIQUE for claw-free graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cliqueClawFree_mem_NP :
    cliqueClawFreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨t, ht, htiff⟩ := GraphColoring.exists_isPolyTime_isIndContained
    (SimpleGraph.starGraph (0 : Fin 4))
    (SimpleGraph.connected_starGraph _).preconnected.exists_adj_of_nontrivial
  refine ⟨(2 * Polynomial.X + 1) * (2 * (Polynomial.X + 1) + 1), _, polyVerify ht, fun x => ?_⟩
  cases hx : bitDecode (α := CliqueClawFreeInstance) x with
  | none => simp [cliqueClawFreeDec, hx, check]
  | some i =>
    have hfree (h : GraphColoring.WellFormed i) : (!t x) = true ↔ (Graph i).IsClawFree := by
      rw [Bool.not_eq_true', ← Bool.not_eq_true, htiff x i hx h,
        SimpleGraph.isClawFree_iff_not_isIndContained]
      rfl
    simp only [cliqueClawFreeDec, hx, decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨hg, hf, hk, -⟩, T, hT, hc⟩
      obtain ⟨S, hs, hcard⟩ := Finset.exists_subset_card_eq hT
      have hcl : (Graph i).IsClique (S : Set (Fin i.1)) := hc.subset hs
      refine ⟨bitEncode (S.toList.map Fin.val), ?_, (check_iff hx (bitDecode_bitEncode _)).mpr
        ⟨hg, hk, S.nodup_toList.map Fin.val_injective, by simp [hcard], by simp, ?_⟩,
        (hfree hg).mpr hf⟩
      · simpa using short hx hcl
      · intro u hu v hv hne
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
        exact (hcl (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)
          (fun h => hne (congrArg Fin.val h))).2
    · rintro ⟨w, -, hw, ht'⟩
      cases hd : bitDecode (α := List ℕ) w with
      | none => simp [check, hd] at hw
      | some vs =>
        obtain ⟨hg, hk, hnd, hl, hb, hp⟩ := (check_iff hx hd).mp hw
        let S := vs.toFinset.attachFin (n := i.1) (by simpa using hb)
        have hcard : S.card = i.2.2 := by
          rw [Finset.card_attachFin, List.toFinset_card_of_nodup hnd, hl]
        have hn := Finset.card_le_univ S
        rw [Fintype.card_fin, hcard] at hn
        refine ⟨⟨hg, (hfree hg).mp ht', hk, hn⟩, S, hcard.ge, ?_⟩
        intro a ha b hb hab
        exact ⟨hab, hp a.val (List.mem_toFinset.mp ((Finset.mem_attachFin _).mp ha)) b.val
          (List.mem_toFinset.mp ((Finset.mem_attachFin _).mp hb)) (mt Fin.ext hab)⟩

end MetaMathlibExt.Complexity.NPComplete.CliqueClawFree
