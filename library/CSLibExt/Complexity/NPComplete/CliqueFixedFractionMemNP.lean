/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueFixedFractionDefs
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Fin

/-!
# CLIQUE of linear size belongs to NP

For every fixed fraction `0 < p / q < 1`, deciding whether a simple graph has a clique
of size at least `p / q` times its vertex count belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueFixedFraction

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

-- Repeating a sequence of frames multiplies the frame count by a fixed constant.
private def copies (k : ℕ) (s : List Bool) := (List.replicate k s).flatten

private theorem polyCopies (k : ℕ) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => copies k (f s) := by
  induction k with
  | zero => exact polyConst []
  | succ k ih =>
    simpa only [copies, List.replicate_succ, List.flatten_cons] using polyAppend hf ih

private theorem copies_count {r : List Bool} {l : List ℕ} (hr : bitDecode r = some l) (k : ℕ) :
    ∃ bs, undelimitBlocks (copies k r) = some bs ∧ bs.length = k * l.length := by
  rw [decode_list_nat] at hr
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp hr
  refine ⟨(List.replicate k xs).flatten, ?_, by simp [List.length_flatten]⟩
  rw [blocks_decode_sound hx]
  have he : copies k (xs.map delimit).flatten =
      (((List.replicate k xs).flatten).map delimit).flatten := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [copies, List.replicate_succ, List.flatten_cons, List.map_append,
        List.flatten_append] at ih ⊢
      rw [ih]
  rw [he, undelimitBlocks_flatten_delimit]

open BanksWinner (arcEqRaw nodupRaw nodupRaw_nat nodupRaw_pair polyNodupRaw)
open MinimumEquivalentDigraph (arcOk arcOkRaw arcOkRaw_eq polyArcOkRaw)

-- Compare decoded endpoints, not the possibly noncanonical binary payloads.
private theorem edgeSearch {r : List Bool} {E : List (ℕ × ℕ)} (hr : bitDecode r = some E)
    (a b : List Bool) :
    anyF arcEqRaw (delimit a ++ b) r = decide ((decodeNat a, decodeNat b) ∈ E) := by
  have h : anyF arcEqRaw (delimit a ++ b) r =
      E.any (fun e => decide (e = (decodeNat a, decodeNat b))) := by
    apply anyF_decode hr
    rintro v ⟨u, w⟩ hv
    obtain ⟨hu, hw⟩ := decode_pair_fields hv
    simp [arcEqRaw, Option.some.inj hu, Option.some.inj hw]
  rw [h, Bool.eq_iff_iff]
  simp

private def simpleEdge (c e : List Bool) : Bool :=
  arcOkRaw (firstFrame c) e &&
    !anyF arcEqRaw (delimit (afterFrame e) ++ firstFrame e) (afterFrame c)

private def joined (c b : List Bool) : Bool :=
  let a := afterFrame c
  let E := firstFrame c
  decide (decodeNat a = decodeNat b) || anyF arcEqRaw (delimit a ++ b) E ||
    anyF arcEqRaw (delimit b ++ a) E

private def cliqueRow (c a : List Bool) : Bool :=
  allF joined (delimit (firstFrame c) ++ a) (afterFrame c)

private def cliqueCheck (N E U : List Bool) : Bool :=
  nodupRaw false E && allF simpleEdge (delimit N ++ E) E && nodupRaw true U &&
    allF (fun n a => decide (decodeNat a < decodeNat n)) N U &&
    allF cliqueRow (delimit E ++ U) U

private theorem cliqueCheck_iff {N Er Ur : List Bool} {n : ℕ} {E : List (ℕ × ℕ)} {U : List ℕ}
    (hN : bitDecode N = some n) (hE : bitDecode Er = some E) (hU : bitDecode Ur = some U) :
    cliqueCheck N Er Ur = true ↔ WellFormed (n, E) ∧ U.Nodup ∧ (∀ a ∈ U, a < n) ∧
      ∀ a ∈ U, ∀ b ∈ U, a = b ∨ (a, b) ∈ E ∨ (b, a) ∈ E := by
  have edges : allF simpleEdge (delimit N ++ Er) Er =
      E.all (fun e => arcOk n e && !decide ((e.2, e.1) ∈ E)) := by
    apply allF_decode hE
    intro v e hv
    obtain ⟨hl, hr⟩ := decode_pair_fields hv
    simp only [simpleEdge, firstFrame_delimit, afterFrame_delimit, arcOkRaw_eq _ hv,
      edgeSearch hE, Option.some.inj hl, Option.some.inj hr, Option.some.inj hN]
  have vertices : allF (fun m a => decide (decodeNat a < decodeNat m)) N Ur =
      U.all (fun a => decide (a < n)) := by
    apply allF_decode hU
    intro v a hv
    rw [Option.some.inj hv, Option.some.inj hN]
  have rows : allF cliqueRow (delimit Er ++ Ur) Ur = U.all (fun a => U.all fun b =>
      decide (a = b) || decide ((a, b) ∈ E) || decide ((b, a) ∈ E)) := by
    apply allF_decode hU
    intro v a hv
    rw [cliqueRow, firstFrame_delimit, afterFrame_delimit]
    apply allF_decode hU
    intro w b hw
    simp only [joined, firstFrame_delimit, afterFrame_delimit, edgeSearch hE,
      Option.some.inj hv, Option.some.inj hw]
  rw [cliqueCheck, nodupRaw_pair hE, edges, nodupRaw_nat hU, vertices, rows]
  simp [WellFormed, arcOk, and_assoc, or_assoc]

private theorem polyCliqueCheck {N E U : List Bool → List Bool} (hN : IsPolyTime N)
    (hE : IsPolyTime E) (hU : IsPolyTime U) :
    IsPolyTime fun s => cliqueCheck (N s) (E s) (U s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have eq : IsPolyTime fun s => arcEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (g.comp f) (f.comp f)) (polyNatEq (g.comp g) (f.comp g))
  have endpoints : IsPolyTime fun s => arcOkRaw (firstFrame (firstFrame s)) (afterFrame s) := by
    simpa [Function.comp_def] using (polyPack (f.comp f) g).comp polyArcOkRaw
  have edge : IsPolyTime fun s => simpleEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and endpoints
      (polyNotB (polyAnyF eq (polyPack (g.comp g) (g.comp f)) (f.comp g)))
  have pair : IsPolyTime fun s => joined (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNatEq (f.comp g) g)
      (polyAnyF eq (polyPack (f.comp g) g) (f.comp f)))
      (polyAnyF eq (polyPack g (f.comp g)) (f.comp f))
  have row : IsPolyTime fun s => cliqueRow (firstFrame s) (afterFrame s) :=
    polyAllF pair (polyPack (f.comp f) g) (f.comp g)
  have lt : IsPolyTime fun s => decide (decodeNat (afterFrame s) < decodeNat (firstFrame s)) :=
    polyNatLt g f
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNodupRaw false hE) (polyAllF edge (polyPack hN hE) hE)) (polyNodupRaw true hU))
    (polyAllF (P := fun n a => decide (decodeNat a < decodeNat n)) lt hN hU))
    (polyAllF row (polyPack hE hU) hU)

-- The certificate supplies d = p * n, a list of n dummy entries and the clique vertices.
private def verify (p q : ℕ) (z : List Bool × List Bool) : Bool :=
  let N := firstFrame z.1
  let E := afterFrame z.1
  let D := firstFrame z.2
  let A := firstFrame (afterFrame z.2)
  let U := afterFrame (afterFrame z.2)
  (bitDecode (α := CliqueFixedFractionInstance) z.1).isSome &&
    (bitDecode (α := ℕ × List ℕ × List ℕ) z.2).isSome && cliqueCheck N E U &&
    frameCountEq N A && frameCountEq D (copies p A) &&
    (frameLt D (copies q U) || frameCountEq D (copies q U))

private theorem polyVerify (p q : ℕ) : IsPolyTime (verify p q) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := hx.comp polyFirstFrame
  have hd := hw.comp polyFirstFrame
  have ha := (hw.comp polyAfterFrame).comp polyFirstFrame
  have hv := (hw.comp polyAfterFrame).comp polyAfterFrame
  have hi : PolyDecodable CliqueFixedFractionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hl := polyDecodable_list polyDecodable_nat
  have hc : PolyDecodable (ℕ × List ℕ × List ℕ) :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hl hl)
  have hg := polyCliqueCheck hn (hx.comp polyAfterFrame) hv
  have hq := polyCopies q hv
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hi _ hx) (hc _ hw)) hg) (polyFrameCountEq hn ha))
    (polyFrameCountEq hd (polyCopies p ha)))
    (combine Bool.or (polyFrameLt hd hq) (polyFrameCountEq hd hq))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem verify_iff {x w : List Bool} {n d : ℕ} {E : List (ℕ × ℕ)} {A U : List ℕ}
    (p q : ℕ) (hx : bitDecode x = some (n, E)) (hw : bitDecode w = some (d, A, U)) :
    verify p q (x, w) = true ↔ WellFormed (n, E) ∧ U.Nodup ∧ (∀ a ∈ U, a < n) ∧
      (∀ a ∈ U, ∀ b ∈ U, a = b ∨ (a, b) ∈ E ∨ (b, a) ∈ E) ∧
      A.length = n ∧ p * A.length = d ∧ d ≤ q * U.length := by
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  obtain ⟨hD, hAU⟩ := decode_pair_fields hw
  obtain ⟨hA, hU⟩ := decode_pair_fields hAU
  obtain ⟨as, has, ha⟩ := copies_count hA p
  obtain ⟨us, hus, hu⟩ := copies_count hU q
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    cliqueCheck_iff hN hE hU, frameCountEq_decode hA]
  simp only [frameCountEq, frameLt, has, hus, ha, hu, Option.some.inj hN, Option.some.inj hD,
    Bool.or_eq_true, decide_eq_true_eq, WellFormed, and_assoc, le_iff_lt_or_eq,
    eq_comm (a := q * U.length) (b := d)]

-- Fix a vertex of a nonempty clique. Every other member must appear in the edge list.
private theorem clique_length_le {U : List ℕ} {E : List (ℕ × ℕ)} (hd : U.Nodup)
    (hj : ∀ a ∈ U, ∀ b ∈ U, a = b ∨ (a, b) ∈ E ∨ (b, a) ∈ E) :
    U.length ≤ 2 * E.length + 1 := by
  cases U with
  | nil => simp
  | cons a U =>
    have hsub : a :: U ⊆ a :: (E.map Prod.fst ++ E.map Prod.snd) := by
      intro b hb
      simp only [List.mem_cons, List.mem_append, List.mem_map]
      rcases hj a (by simp) b hb with rfl | h | h
      · exact .inl rfl
      · exact .inr (.inr ⟨(a, b), h, rfl⟩)
      · exact .inr (.inl ⟨(b, a), h, rfl⟩)
    simpa [two_mul] using (List.subperm_of_subset hd hsub).length_le

-- For `n ≤ m`, allow `q * m` bits for `p * n` and `m * (2 * m + 1)` bits for each list.
-- The first two fields are delimited, doubling their lengths and adding a bit each.
open Polynomial in
private noncomputable def bound (q : ℕ) : Polynomial ℕ :=
  let m := C q * (2 * X + 1)
  let listBits := m * (2 * m + 1)
  2 * (C q * m) + 1 + (2 * listBits + 1 + listBits)

private theorem complete {x : List Bool} {n p q : ℕ} {E : List (ℕ × ℕ)}
    (hp : 0 < p) (hpq : p < q) (hx : bitDecode x = some (n, E)) (hwf : WellFormed (n, E))
    (hf : CliqueFixedFractionFeasible p q (n, E)) :
    ∃ w, w.length ≤ (bound q).eval x.length ∧ verify p q (x, w) = true := by
  obtain ⟨k, hk, s, hs⟩ := hf
  let U := s.toList.map Fin.val
  have hd : U.Nodup := s.nodup_toList.map Fin.val_injective
  have hu : U.length = k := by simp [U, hs.card_eq]
  have hb : ∀ a ∈ U, a < n := by
    intro a ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact v.isLt
  have hj : ∀ a ∈ U, ∀ b ∈ U, a = b ∨ (a, b) ∈ E ∨ (b, a) ∈ E := by
    intro a ha b hb
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    by_cases h : u = v
    · exact Or.inl (congrArg Fin.val h)
    · have adj := hs.isClique (Finset.mem_toList.mp hu) (Finset.mem_toList.mp hv) h
      exact Or.inr adj.2
  refine ⟨bitEncode (p * n, List.range n, U), ?_,
    (verify_iff p q hx (bitDecode_bitEncode _)).mpr
      ⟨hwf, hd, hb, hj, List.length_range, by simp, by simpa [hu] using hk⟩⟩
  have hU : U.length ≤ n := by simpa [U] using s.card_le_univ
  have hn : n ≤ q * (2 * x.length + 1) := by
    calc
      n ≤ p * n := Nat.le_mul_of_pos_left n hp
      _ ≤ q * U.length := by simpa [hu] using hk
      _ ≤ q * (2 * x.length + 1) := Nat.mul_le_mul_left q ((clique_length_le hd hj).trans
        (by have := decoded_snd_list_length_le hx; omega))
  have hA := bounded_nat_list_encode_length_le (List.range n) n (by simp)
    (fun _ ha => List.mem_range.mp ha)
  have hV := bounded_nat_list_encode_length_le U n hU hb
  have hD : (p * n).size ≤ q * n :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.mul_le_mul_right n hpq.le)
  change (delimit (bitEncode (p * n)) ++ (delimit (bitEncode (List.range n)) ++
    bitEncode U)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  refine le_trans (b := 2 * (q * n) + 1 + (2 * (n * (2 * n + 1)) + 1 + n * (2 * n + 1)))
    (by omega) ?_
  simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
  gcongr

/-- **CLIQUE of linear size belongs to NP for every fixed fraction `r = p / q`, `0 < r < 1`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem cliqueFixedFraction_mem_NP (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    cliqueFixedFractionDec p q ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound q, verify p q, polyVerify p q, fun x => ?_⟩
  cases hx : bitDecode (α := CliqueFixedFractionInstance) x with
  | none => simp [cliqueFixedFractionDec, hx, verify]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [cliqueFixedFractionDec, hx, decide_eq_true_eq]
    constructor
    · exact fun h => complete hp hpq hx h.1 h.2
    rintro ⟨w, -, h⟩
    cases hw : bitDecode (α := ℕ × List ℕ × List ℕ) w with
    | none => simp [verify, hw] at h
    | some c =>
      obtain ⟨d, A, U⟩ := c
      obtain ⟨hwf, hd, hb, hj, ha, hD, hq⟩ := (verify_iff p q hx hw).mp h
      have hlt : ∀ a ∈ U.toFinset, a < n := by simpa using hb
      refine ⟨hwf, U.length, by simpa [← hD, ha] using hq, U.toFinset.attachFin hlt,
        ?_, by rw [Finset.card_attachFin, List.toFinset_card_of_nodup hd]⟩
      intro u hu v hv hne
      have hu' : u.val ∈ U := by simpa using hu
      have hv' : v.val ∈ U := by simpa using hv
      exact ⟨hne, (hj _ hu' _ hv').resolve_left (fun h => hne (Fin.ext h))⟩

end MetaMathlibExt.Complexity.NPComplete.CliqueFixedFraction
